#!/usr/bin/env python3
"""Run generated Rust nodes under an explicit FIFO test environment.

The pipe and loopback TCP modes use the same Rust node executable. This broker
is a test/development adapter, not a verified or authenticated network service.
Random draws use a seeded simulator and must not be used as cryptographic entropy.
"""
import argparse
from collections import deque
import json
import os
from pathlib import Path
import random
import selectors
import socket
import subprocess
import time

WORD_LIMIT = 2 ** 64
# keep: Arity of each effect this broker realizes; other effect codes are answered with fault 8.
BROKER_ARITY = {4: 2, 5: 1, 6: 2, 7: 1, 8: 1, 14: 1}


def is_word(value):
    return type(value) is int and 0 <= value < WORD_LIMIT


def well_formed(request):
    """A request whose shape the broker can interpret without guessing."""
    if not isinstance(request, dict):
        return False
    effect, args = request.get('effect'), request.get('arguments')
    if not is_word(effect) or not isinstance(args, list) or not all(map(is_word, args)):
        return False
    return effect not in BROKER_ARITY or len(args) == BROKER_ARITY[effect]


class Environment:
    def __init__(self, spec, send):
        self.channels = {}
        for name, channel in spec.get('channels', {}).items():
            capacity = channel['capacity']
            if type(capacity) is not int or capacity < 1:
                raise ValueError('channel capacity must be a positive integer')
            self.channels[int(name)] = {**channel, 'queue': deque()}
        self.send = send
        self.pending = {}
        self.completed = set()
        self.events = []
        self.random = random.Random(spec.get('seed', 0))
        self.clock = 0

    def reply(self, key, value=None, error=None):
        node, task, sequence = key
        self.send(node, {'task': task, 'sequence': sequence, 'value': value, 'error': error})
        self.pending.pop(key, None)

    def accept(self, node, message):
        if not isinstance(message, dict):
            raise ValueError('node frame is not a JSON object')
        if message.get('node') != node:
            raise ValueError('node tried to change its connection identity')
        kind = message.get('kind')
        if kind == 'hello':
            self.events.append(message)
            return
        task, sequence = message.get('task'), message.get('sequence')
        if not is_word(task):
            raise ValueError('node frame has an invalid task')
        if kind == 'complete':
            self.events.append(message)
            self.completed.add((node, task))
            return
        if not is_word(sequence):
            raise ValueError('node frame has an invalid sequence')
        key = (node, task, sequence)
        if kind == 'cancel':
            self.pending.pop(key, None)
            return
        if kind != 'request' or key in self.pending:
            raise ValueError('invalid or duplicate request')
        request = message.get('request')
        if not well_formed(request):
            # keep: Malformed effect: the requesting task observes invalid-instruction fault 2.
            self.events.append({'kind': 'rejected', 'node': node, 'task': task, 'sequence': sequence})
            self.reply(key, error=2)
            return
        self.pending[key] = request
        self.advance()

    def advance(self):
        changed = True
        while changed:
            changed = False
            for key, request in list(self.pending.items()):
                node = key[0]
                effect, args = request['effect'], request['arguments']
                if effect in (4, 5, 6):
                    channel = self.channels.get(args[0])
                    permission = 'senders' if effect == 4 else 'receivers'
                    if channel is None or node not in channel[permission]:
                        self.reply(key, error=6); changed = True
                    elif effect == 4 and len(channel['queue']) < channel['capacity']:
                        channel['queue'].append((node, args[1]))
                        self.events.append({'kind': 'sent', 'node': node, 'channel': args[0], 'value': args[1]})
                        self.reply(key, value=0); changed = True
                    elif effect != 4 and channel['queue']:
                        sender, value = channel['queue'].popleft()
                        self.events.append({'kind': 'delivered', 'node': node, 'sender': sender, 'channel': args[0], 'value': value})
                        self.reply(key, value=value); changed = True
                    elif effect == 6 and self.clock >= args[1]:
                        self.reply(key, error=7); changed = True
                elif effect == 7:
                    if self.clock >= args[0]:
                        self.reply(key, value=0); changed = True
                elif effect == 8:
                    if args[0] == 0:
                        self.reply(key, error=1)
                    else:
                        self.reply(key, value=self.random.randrange(args[0]))
                    changed = True
                elif effect == 14:
                    self.events.append({'kind': 'emitted', 'node': node, 'value': args[0]})
                    self.reply(key, value=0); changed = True
                else:
                    # keep: No unmodeled filesystem, payment or application service.
                    self.reply(key, error=8); changed = True


def run(binary, spec, tcp=False, timeout=10):
    nodes = spec['nodes']
    if not nodes or len(nodes) > 128:
        raise ValueError('run requires 1..128 nodes')
    processes, readers, writers, buffers, sockets = [], [], [], {}, []
    selector = selectors.DefaultSelector()
    listener = None
    started = time.monotonic()
    completed = set()

    def send(node, message):
        data = (json.dumps(message, separators=(',', ':')) + '\n').encode()
        if tcp:
            writers[node].sendall(data)
        else:
            writers[node].write(data)
            writers[node].flush()

    environment = Environment(spec, send)
    try:
        address = '-'
        if tcp:
            listener = socket.socket()
            listener.bind(('127.0.0.1', 0)); listener.listen()
            address = '127.0.0.1:' + str(listener.getsockname()[1])
        for node, config in enumerate(nodes):
            argv = [str(Path(binary).resolve()), config['entry'], str(node), address, *map(str, config.get('args', []))]
            process = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            processes.append(process)
            if tcp:
                remaining = timeout - (time.monotonic() - started)
                if remaining <= 0:
                    raise TimeoutError('nodes did not connect within the test limit')
                listener.settimeout(remaining)
                stream, _ = listener.accept(); sockets.append(stream)
                readers.append(stream); writers.append(stream)
            else:
                readers.append(process.stdout); writers.append(process.stdin)
            selector.register(readers[-1], selectors.EVENT_READ, node)
            buffers[node] = bytearray()
        while len(completed) < len(nodes):
            elapsed = time.monotonic() - started
            if elapsed >= timeout:
                raise TimeoutError('execution did not complete within the test limit; this is not a liveness refutation')
            environment.clock = int(elapsed * 1000)
            environment.advance()
            for ready, _ in selector.select(0.01):
                node = ready.data
                data = ready.fileobj.recv(65536) if tcp else os.read(ready.fd, 65536)
                if not data:
                    if buffers[node]:
                        raise ValueError('truncated node frame')
                    selector.unregister(ready.fileobj)
                    code = processes[node].wait(timeout=1)
                    if code:
                        raise RuntimeError(processes[node].stderr.read().decode())
                    if (node, 0) not in environment.completed:
                        raise RuntimeError(f'node {node} exited without reporting completion')
                    completed.add(node)
                    continue
                buffers[node].extend(data)
                while b'\n' in buffers[node]:
                    raw, _, rest = buffers[node].partition(b'\n')
                    if len(raw) + 1 > 65536:
                        raise ValueError('oversized node frame')
                    buffers[node] = bytearray(rest)
                    environment.accept(node, json.loads(raw))
                if len(buffers[node]) >= 65536:
                    raise ValueError('oversized node frame')
        statuses = [e for e in environment.events if e['kind'] == 'complete']
        return {'status': 'completed', 'transport': 'loopback-tcp' if tcp else 'pipes',
                'events': environment.events, 'faults': [e for e in statuses if e['status']['kind'] == 'fault'],
                'scope': 'Concrete execution only; no general safety, liveness or incentive claim.'}
    finally:
        selector.close()
        if listener:
            listener.close()
        for stream in sockets:
            stream.close()
        for process in processes:
            if process.poll() is None:
                process.terminate()
            try:
                process.wait(timeout=2)
            except subprocess.TimeoutExpired:
                process.kill(); process.wait()
            for pipe in (process.stdin, process.stdout, process.stderr):
                if pipe:
                    pipe.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('environment', type=Path)
    parser.add_argument('--tcp', action='store_true')
    parser.add_argument('--timeout', type=float, default=10)
    args = parser.parse_args()
    report = run(args.binary, json.loads(args.environment.read_text()), args.tcp, args.timeout)
    print(json.dumps(report, indent=2))
    return 1 if report['faults'] else 0


if __name__ == '__main__':
    raise SystemExit(main())

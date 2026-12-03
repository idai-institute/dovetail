#!/usr/bin/env python3
"""Run every example in docs/USER_GUIDE.md and compare with the shown output.

An example is a ```console block. Lines starting with "$ dovetail-auctions" are
commands; the lines after a command, up to the next command or the end of the
block, are its expected standard output.

- A last line "..." means the shown lines are a prefix of the output (an excerpt).
- A last line "[exit status N]" means the command must exit with status N
  (otherwise it must exit with 0).
- A command ending in "2>&1" also captures standard error.

Commands run from the lean2exec directory, so example input files are given as
docs/examples/<file>.json.

Usage: python3 tests/test_user_guide.py [--binary PATH] [--update]
--update rewrites the expected outputs from the current binary (maintainers only;
review the diff before committing). An excerpt keeps as many lines as it already
shows; a new excerpt keeps the lines before the first blank line of the output (the
result, without the guarantees).
"""
import argparse
import re
import shlex
import subprocess
import sys
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
GUIDE = PACKAGE / 'docs/USER_GUIDE.md'
PROGRAM = 'dovetail-auctions'
EXIT = re.compile(r'^\[exit status (\d+)\]$')


def parse(text):
    """Yield (block_start, block_end, examples) for every console block."""
    lines = text.split('\n')
    i = 0
    while i < len(lines):
        if lines[i].strip() == '```console':
            start = i + 1
            end = start
            while lines[end].strip() != '```':
                end += 1
            examples = []
            for line in lines[start:end]:
                if line.startswith(f'$ {PROGRAM}'):
                    examples.append([line[2:], []])
                elif examples:
                    examples[-1][1].append(line)
                else:
                    raise SystemExit(f'line {start + 1}: console block must start with a command')
            yield start, end, examples
            i = end + 1
        else:
            i += 1


def run(binary, command):
    merge = command.endswith('2>&1')
    if merge:
        command = command[:-4].rstrip()
    args = shlex.split(command)
    assert args[0] == PROGRAM, command
    result = subprocess.run([str(binary), *args[1:]], cwd=PACKAGE, text=True,
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT if merge else subprocess.PIPE, timeout=120)
    output = result.stdout
    return output.rstrip('\n').split('\n') if output else [], result.returncode


def check(binary, command, expected):
    shown = list(expected)
    status = 0
    if shown and (m := EXIT.match(shown[-1])):
        status = int(m.group(1))
        shown.pop()
    prefix = bool(shown) and shown[-1] == '...'
    if prefix:
        shown.pop()
    actual, code = run(binary, command)
    if code != status:
        return f'{command}: exit status {code}, expected {status}'
    if (actual[:len(shown)] if prefix else actual) != shown:
        got = actual[:len(shown)] if prefix else actual
        k = next((i for i, (e, a) in enumerate(zip(shown, got)) if e != a), min(len(shown), len(got)))
        e = shown[k] if k < len(shown) else '(end of output)'
        a = got[k] if k < len(got) else '(end of output)'
        return f'{command}: output differs at line {k + 1}\n  expected: {e!r}\n  actual:   {a!r}'
    return None


def check_interactive(binary):
    """Interactive mode: choose Vickrey, accept the defaults, stop, close."""
    result = subprocess.run([str(binary)], cwd=PACKAGE, text=True, input='2\n\n\nn\n\n',
                            capture_output=True, timeout=120)
    want = ['Winner: bidder 0 · price 2 (critical price)', 'Press Enter to close this window.']
    if result.returncode != 0 or not all(w in result.stdout for w in want):
        return f'interactive mode: exit status {result.returncode}, output:\n{result.stdout[-2000:]}'
    return None


def update(binary, text):
    lines = text.split('\n')
    for start, end, examples in reversed(list(parse(text))):
        new = []
        for command, expected in examples:
            status_line = [l for l in expected if EXIT.match(l)]
            prefix = '...' in expected
            actual, code = run(binary, command)
            # keep: An excerpt keeps as many lines as it shows; a new one keeps the result,
            # the lines before the first blank line.
            shown = [l for l in expected if l != '...' and not EXIT.match(l)]
            keep = len(shown) if shown else (actual.index('') if '' in actual else len(actual))
            body = actual[:keep] + ['...'] if prefix else actual
            new += [f'$ {command}'] + body + ([f'[exit status {code}]'] if code or status_line else [])
        lines[start:end] = new
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--binary', default=str(PACKAGE / '.lake/build/bin' / PROGRAM))
    parser.add_argument('--update', action='store_true')
    args = parser.parse_args()
    text = GUIDE.read_text()
    if args.update:
        GUIDE.write_text(update(args.binary, text))
        print('Updated docs/USER_GUIDE.md; review the diff.')
        return
    failures, count = [], 0
    for _, _, examples in parse(text):
        for command, expected in examples:
            count += 1
            if error := check(args.binary, command, expected):
                failures.append(error)
    count += 1
    if error := check_interactive(args.binary):
        failures.append(error)
    for f in failures:
        print('FAIL', f)
    if failures:
        sys.exit(1)
    print(f'Passed: {count - 1} user guide examples match the binary; interactive mode works.')


if __name__ == '__main__':
    main()

"""Native frontend/runtime regressions. Set DOVETAIL_RUST_LEAN=1 for proof checks.
Run this file through resource_limited_run.py when enabling Lean.
"""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('rust_runner', ROOT / 'scripts/run_rust_machine.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
spec = importlib.util.spec_from_file_location('rust_compiler', ROOT / 'scripts/rust_machine.py')
compiler = importlib.util.module_from_spec(spec)
spec.loader.exec_module(compiler)


class RustMachineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix='dovetail-rust-tests-')
        cls.directory = Path(cls.tmp.name)
        cls.evidence = {}
        for example in ('echo', 'tasks', 'arithmetic', 'paxos', 'auction', 'records', 'messages', 'buffer'):
            out = cls.directory / example
            command = [sys.executable, str(ROOT / 'scripts/rust_machine.py'), 'build',
                       str(ROOT / f'rust/examples/{example}.rs'), '--out', str(out)]
            result = subprocess.run(command, text=True, capture_output=True, timeout=120)
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            cls.evidence[example] = out

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def execute(self, example, environment):
        return runner.run(self.evidence[example] / 'node', environment, timeout=3)

    def test_echo_in_separate_native_processes(self):
        report = self.execute('echo', json.loads((ROOT / 'rust/examples/echo.json').read_text()))
        self.assertFalse(report['faults'])
        self.assertIn({'kind': 'emitted', 'node': 0, 'value': 42}, report['events'])

    def test_protocol_execution_smoke_tests_not_general_proofs(self):
        for name, expected in [('paxos', 42), ('auction', 2)]:
            report = self.execute(name, json.loads((ROOT / f'rust/examples/{name}.json').read_text()))
            self.assertFalse(report['faults'])
            self.assertIn({'kind': 'emitted', 'node': 0, 'value': expected}, report['events'])
        invalid = json.loads((ROOT / 'rust/examples/auction.json').read_text())
        invalid['nodes'][1]['args'][1] = 2**64 - 1
        report = self.execute('auction', invalid)
        self.assertFalse(report['faults'])
        self.assertEqual([e['status']['value'] for e in report['events'] if e['kind'] == 'complete'], [16] * 5)

    def test_cooperative_spawn_join_and_cancel(self):
        awaited = self.execute('tasks', {'nodes': [{'entry': 'awaits', 'args': [40]}]})
        self.assertEqual(awaited['events'][-1]['status'], {'kind': 'returned', 'value': 42})
        report = self.execute('tasks', {'nodes': [{'entry': 'parent', 'args': [41]}]})
        self.assertFalse(report['faults'])
        self.assertIn({'kind': 'emitted', 'node': 0, 'value': 42}, report['events'])
        report = self.execute('tasks', {'nodes': [{'entry': 'cancelled', 'args': [0]}],
                                      'channels': {'0': {'senders': [], 'receivers': [0], 'capacity': 1}}})
        self.assertFalse(report['faults'])
        child = [e for e in report['events'] if e['kind'] == 'complete' and e['task'] == 1]
        self.assertEqual(child[0]['status'], {'kind': 'cancelled'})

    def test_control_flow_short_circuit_and_u64_overflow(self):
        for entry, argument, value in [('counter', 0, 10), ('counter', 12, 12),
                                       ('choose', 4, 1), ('choose', 3, 0), ('short_circuit', 0, 1)]:
            report = self.execute('arithmetic', {'nodes': [{'entry': entry, 'args': [argument]}]})
            self.assertFalse(report['faults'])
            self.assertEqual(report['events'][-1]['status'], {'kind': 'returned', 'value': value})
        report = self.execute('arithmetic', {'nodes': [{'entry': 'overflow', 'args': [2**64-1]}]})
        self.assertEqual(report['faults'][0]['status'], {'kind': 'fault', 'code': 1})

    def test_no_assumed_channel_permissions(self):
        report = self.execute('echo', {'nodes': [{'entry': 'client', 'args': [42]}], 'channels': {}})
        self.assertEqual(report['faults'][0]['status'], {'kind': 'fault', 'code': 6})

    def test_arbitrary_environment_may_stall(self):
        with self.assertRaises(TimeoutError):
            runner.run(self.evidence['echo'] / 'node', {'nodes': [{'entry': 'echo', 'args': [0]}],
                       'channels': {'0': {'senders': [], 'receivers': [0], 'capacity': 1}}}, timeout=.2)

    def test_transport_rejects_oversized_and_truncated_frames(self):
        fake = self.directory / 'invalid-node'
        for tail, reason in [('x' * 65536 + '\n', 'oversized'), ('partial', 'truncated')]:
            # keep: The valid first frame must not hide an invalid following frame.
            output = json.dumps({'kind': 'hello', 'node': 0}) + '\n' + tail
            fake.write_text('#!' + sys.executable + '\nimport sys\nsys.stdout.write(' + repr(output) + ')\n')
            fake.chmod(0o700)
            with self.assertRaisesRegex(ValueError, reason):
                runner.run(fake, {'nodes': [{'entry': 'ignored'}]}, timeout=3)

    def test_frontend_rejects_unmodeled_syntax(self):
        extractor = ROOT / 'rust/target/debug/dovetail-extract'
        cases = [
            'pub async fn f(x: u64) -> u64 { let x = 3; x }',
            '#[cfg(any())] pub async fn f(x: u64) -> u64 { x }',
            'pub async fn f(x: u64) -> u64 { unsafe { x } }',
            'pub async fn f(x: u64) -> u64 { external::recv(x).await }',
            'pub async fn f(x: u64) -> u64 { [x][0] }',
        ]
        for i, source in enumerate(cases):
            path = self.directory / f'unsupported{i}.rs'; path.write_text(source)
            result = subprocess.run([extractor, path], text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0, source)
            self.assertIn('unsupported', result.stderr)

    def test_report_does_not_claim_source_or_runtime_verification(self):
        report = json.loads((self.evidence['echo'] / 'report.json').read_text())
        self.assertEqual(report['status'], 'compiled')
        self.assertEqual(report['runtime_correspondence'], 'not-proved')
        self.assertEqual(report['machine_encoding'], 'not-checked')

    def test_inferred_signed_arithmetic_is_rejected(self):
        path = self.directory / 'inferred.rs'
        path.write_text('pub async fn f(x: u64) -> u64 { let n = 2147483647; let m = n + 1; x }')
        result = subprocess.run([sys.executable, ROOT / 'scripts/rust_machine.py', 'build', path,
                                 '--out', self.directory / 'inferred'], text=True, capture_output=True)
        report = json.loads(result.stdout)
        self.assertEqual(report['status'], 'unsupported', result.stdout)
        self.assertIn('inferred type i32', report['reason'])

    def test_nested_loop_break_and_continue(self):
        path = self.directory / 'nested.rs'
        path.write_text('''pub async fn nested(limit: u64) -> u64 {
            let mut n = 0; let mut outer = 0;
            while outer < limit {
                outer = outer + 1; let mut inner: u64 = 0;
                loop {
                    inner = inner + 1;
                    dovetail_machine::yield_now().await;
                    if inner == 2 { continue; }
                    if inner == 4 { break; }
                    n = n + 1;
                }
            }
            n
        }''')
        out = self.directory / 'nested'
        command = 'check' if os.environ.get('DOVETAIL_RUST_LEAN') == '1' else 'build'
        result = subprocess.run([sys.executable, ROOT / 'scripts/rust_machine.py', command, path,
                                 '--out', out], text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = runner.run(out / 'node', {'nodes': [{'entry': 'nested', 'args': [3]}]}, timeout=3)
        self.assertEqual(report['events'][-1]['status'], {'kind': 'returned', 'value': 6})

    def test_records_arrays_simultaneous_assignment_and_scoped_borrows(self):
        report = self.execute('records', {'nodes': [{'entry': 'records', 'args': [39]}]})
        self.assertEqual(report['events'][-1]['status'], {'kind': 'returned', 'value': 42})
        path = self.directory / 'borrow.rs'
        path.write_text('''pub async fn f(x: u64) -> u64 {
            let mut n = x; let r = &mut n;
            dovetail_machine::yield_now().await; *r
        }''')
        result = subprocess.run([sys.executable, ROOT / 'scripts/rust_machine.py', 'build', path,
                                 '--out', self.directory / 'borrow'], text=True, capture_output=True)
        self.assertEqual(json.loads(result.stdout)['status'], 'unsupported', result.stdout)
        self.assertIn('before await', result.stdout)

    def test_enum_option_result_and_match_guards(self):
        for entry, argument, expected in [('messages', 20, 42), ('messages', 0, 2), ('rejection', 41, 42), ('nullary', 42, 42), ('helper_records', 40, 42), ('helper_records', 0, 0), ('aggregate_buffer', 0, 20), ('aggregate_buffer', 1, 40)]:
            report = self.execute('messages', {'nodes': [{'entry': entry, 'args': [argument]}]})
            self.assertEqual(report['events'][-1]['status'], {'kind': 'returned', 'value': expected})

    def test_bounded_buffers_and_dynamic_bounds_checks(self):
        report = self.execute('messages', {'nodes': [{'entry': 'aggregate_buffer', 'args': [2]}]})
        self.assertEqual(report['faults'][0]['status'], {'kind': 'fault', 'code': 1})
        for entry, argument, expected in [('buffer', 10, 40), ('bounds', 2, 30)]:
            report = self.execute('buffer', {'nodes': [{'entry': entry, 'args': [argument]}]})
            self.assertEqual(report['events'][-1]['status'], {'kind': 'returned', 'value': expected})
        for index in (3, 2**64 - 1):
            report = self.execute('buffer', {'nodes': [{'entry': 'bounds', 'args': [index]}]})
            self.assertEqual(report['faults'][0]['status'], {'kind': 'fault', 'code': 1})
        report = self.execute('buffer', {'nodes': [{'entry': 'assignment_order', 'args': [1]}]})
        self.assertIn({'kind': 'emitted', 'node': 0, 'value': 9}, report['events'])
        self.assertEqual(report['faults'][0]['status'], {'kind': 'fault', 'code': 1})

    def test_fifo_capacity_and_cancelled_receive(self):
        responses = []
        environment = runner.Environment({'channels': {'0': {'senders': [0], 'receivers': [1], 'capacity': 1}}},
                                         lambda n, r: responses.append((n, r)))
        def request(node, seq, effect, args):
            environment.accept(node, {'kind': 'request', 'node': node, 'task': 0, 'sequence': seq,
                                      'request': {'effect': effect, 'arguments': args}})
        request(0, 1, 4, [0, 10]); request(0, 2, 4, [0, 20])
        self.assertIn((0, 0, 2), environment.pending)
        request(1, 1, 5, [0]); request(1, 2, 5, [0])
        self.assertEqual([r['value'] for n, r in responses if n == 1], [10, 20])
        request(1, 3, 5, [0])
        environment.accept(1, {'kind': 'cancel', 'node': 1, 'task': 0, 'sequence': 3})
        request(0, 3, 4, [0, 30])
        self.assertEqual(list(environment.channels[0]['queue']), [(0, 30)])

    def test_malformed_requests_fault_instead_of_crashing(self):
        responses = []
        environment = runner.Environment({'channels': {'0': {'senders': [0], 'receivers': [0], 'capacity': 1}}},
                                         lambda n, r: responses.append(r))
        malformed = [{'effect': 4, 'arguments': []}, {'effect': 6, 'arguments': [0]},
                     {'effect': 4, 'arguments': [0, -1]}, {'effect': 5, 'arguments': ['0']},
                     {'effect': 8, 'arguments': [2 ** 64]}, {'effect': 4}, [4, 0, 1]]
        for seq, request in enumerate(malformed):
            environment.accept(0, {'kind': 'request', 'node': 0, 'task': 0, 'sequence': seq, 'request': request})
        self.assertEqual([r['error'] for r in responses], [2] * len(malformed))
        self.assertEqual(environment.pending, {})
        self.assertEqual(list(environment.channels[0]['queue']), [])
        for frame in [[], {'kind': 'request', 'node': 0, 'sequence': 1}, {'kind': 'complete', 'node': 0}]:
            with self.assertRaises(ValueError):
                environment.accept(0, frame)

    def test_exit_without_completion_is_not_success(self):
        fake = self.directory / 'silent-node'
        output = json.dumps({'kind': 'hello', 'node': 0}) + '\n'
        fake.write_text('#!' + sys.executable + '\nimport sys\nsys.stdout.write(' + repr(output) + ')\n')
        fake.chmod(0o700)
        with self.assertRaisesRegex(RuntimeError, 'without reporting completion'):
            runner.run(fake, {'nodes': [{'entry': 'ignored'}]}, timeout=3)

    @unittest.skipUnless(os.environ.get('DOVETAIL_RUST_LEAN') == '1', 'opt-in Lean integration')
    def test_extended_source_certificates(self):
        for example in ('records', 'messages', 'buffer', 'tasks'):
            result = subprocess.run([sys.executable, ROOT / 'scripts/rust_machine.py', 'recheck', self.evidence[example]],
                                    text=True, capture_output=True, timeout=350)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(result.stdout)['structured_source_lowering'], 'proved')

    @unittest.skipUnless(os.environ.get('DOVETAIL_RUST_LEAN') == '1', 'opt-in Lean integration')
    def test_compiled_auction_incentives_and_wrong_price(self):
        driver = ROOT / 'scripts/rust_machine.py'
        source = ROOT / 'rust/examples/auction.rs'
        claims = ROOT / 'rust/examples/auction-claims.json'
        out = self.directory / 'auction-proof'
        result = subprocess.run([sys.executable, driver, 'check', source, '--claims', claims,
                                 '--out', out, '--timeout', '600'], text=True, capture_output=True, timeout=650)
        report = json.loads(result.stdout)
        self.assertEqual(report['status'], 'proved', result.stdout)
        self.assertEqual([c['status'] for c in report['claims']], ['proved'] * 3)
        wrong = self.directory / 'wrong-price.rs'
        wrong.write_text(source.read_text().replace('price = highest; highest = b', 'price = 0; highest = b'))
        result = subprocess.run([sys.executable, driver, 'check', wrong, '--claims', claims,
                                 '--out', self.directory / 'wrong-price', '--timeout', '600'],
                                text=True, capture_output=True, timeout=650)
        self.assertEqual(json.loads(result.stdout)['status'], 'unknown', result.stdout)

    @unittest.skipUnless(os.environ.get('DOVETAIL_RUST_LEAN') == '1', 'opt-in Lean integration')
    def test_automatic_decidable_refutation_and_replay(self):
        claims = self.directory / 'search.json'
        claims.write_text(json.dumps([
            {'name': 'overflow-faults', 'statement': '(Expr.binary .add (.constant 18446744073709551615) (.constant 1)).eval [] = none'},
            {'name': 'overflow-succeeds', 'statement': '(Expr.binary .add (.constant 18446744073709551615) (.constant 1)).eval [] ≠ none'},
        ]))
        out = self.directory / 'searched'
        result = subprocess.run([sys.executable, ROOT / 'scripts/rust_machine.py', 'check',
            ROOT / 'rust/examples/echo.rs', '--claims', claims, '--out', out], text=True, capture_output=True, timeout=650)
        report = json.loads(result.stdout)
        self.assertEqual(report['status'], 'refuted', result.stdout)
        self.assertEqual([c['status'] for c in report['claims']], ['proved', 'refuted'])
        result = subprocess.run([sys.executable, ROOT / 'scripts/rust_machine.py', 'recheck', out],
            text=True, capture_output=True, timeout=350)
        self.assertEqual(json.loads(result.stdout)['status'], 'refuted', result.stdout)
        with self.assertRaises(ValueError):
            compiler.validate_resolved_claims([{'name': 'x', 'statement': 'False'}],
                [{'name': 'x', 'statement': 'True', 'proof': 'by decide'}])

    @unittest.skipUnless(os.environ.get('DOVETAIL_RUST_LEAN') == '1', 'opt-in Lean integration')
    def test_encoding_certificate_replay_false_claim_and_sorry_rejection(self):
        out = self.directory / 'checked'
        driver = ROOT / 'scripts/rust_machine.py'
        base = [sys.executable, str(driver), 'check', str(ROOT / 'rust/examples/arithmetic.rs')]
        result = subprocess.run([*base, '--out', str(out), '--timeout', '600'], text=True, capture_output=True, timeout=650)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        result = subprocess.run([sys.executable, str(driver), 'recheck', str(out), '--timeout', '600'], text=True, capture_output=True, timeout=650)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(result.stdout)['structured_source_lowering'], 'proved')
        # keep: Alter real lowering while preserving valid opcode encoding: only the
        # independently checked source correspondence can reject this mutation.
        source = json.loads((out / 'source-machine.json').read_text())
        branch = next(i for i in source['functions'][0]['code'] if i['op'] == 'branch')
        branch['yes'], branch['no'] = branch['no'], branch['yes']
        mutated = self.directory / 'mutated'; mutated.mkdir()
        (mutated / 'Generated.lean').write_text(compiler.lean_source(source, compiler.object_program(source), []))
        with self.assertRaises(RuntimeError):
            compiler.verify(mutated, source, [], 300)
        # keep: Changing a proved theorem's proposition must fail independently of
        # its axiom list. Statements are fixed before user proof code is loaded.
        original = json.loads((out / 'source-machine.json').read_text())
        forged = self.directory / 'forged-type'; forged.mkdir()
        false_claim = [{'name': 'false', 'statement': 'False', 'proof': 'by trivial'}]
        text = compiler.lean_source(original, compiler.object_program(original), false_claim)
        (forged / 'Generated.lean').write_text(text.replace('(Generated.request0)', 'True'))
        with self.assertRaisesRegex(RuntimeError, 'Wrong claim type'):
            compiler.verify(forged, original, false_claim, 300)
        for name, proof in [('false', 'by decide'), ('sorry', 'by sorry')]:
            claims = self.directory / f'{name}.json'
            claims.write_text(json.dumps([{'name': name, 'statement': 'False', 'proof': proof}]))
            result = subprocess.run([*base, '--out', str(self.directory / name), '--claims', str(claims)],
                                    text=True, capture_output=True, timeout=350)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(json.loads(result.stdout)['status'], 'unknown')
        refutation = self.directory / 'refutation.json'
        refutation.write_text(json.dumps([{'name': 'no-overflow',
            'statement': '(Expr.binary .add (.constant 18446744073709551615) (.constant 1)).eval [] ≠ none',
            'refutation': 'by decide'}]))
        refuted = self.directory / 'refuted'
        result = subprocess.run([*base, '--out', str(refuted), '--claims', str(refutation)], text=True, capture_output=True, timeout=350)
        self.assertEqual(json.loads(result.stdout)['status'], 'refuted', result.stdout)
        result = subprocess.run([sys.executable, str(driver), 'recheck', str(refuted)], text=True, capture_output=True, timeout=350)
        self.assertEqual(json.loads(result.stdout)['claims'][0]['status'], 'refuted', result.stdout)
        report_path = out / 'report.json'
        report_text = report_path.read_text()
        forged_boundary = json.loads(report_text)
        forged_boundary['runtime_correspondence'] = 'proved'
        report_path.write_text(json.dumps(forged_boundary))
        result = subprocess.run([sys.executable, str(driver), 'recheck', str(out)], text=True, capture_output=True)
        self.assertIn('trust boundary', json.loads(result.stdout)['reason'])
        report_path.write_text(report_text)
        changed_report = json.loads(report_text)
        changed_report['claims'] = [{'name': 'forged', 'statement': 'False', 'status': 'proved'}]
        report_path.write_text(json.dumps(changed_report))
        result = subprocess.run([sys.executable, str(driver), 'recheck', str(out)], text=True, capture_output=True, timeout=350)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('reported claims differ', result.stdout)
        report_path.write_text(report_text)
        source = out / 'source.rs'; source.write_text(source.read_text().replace('n + 1', 'n + 2'))
        result = subprocess.run([sys.executable, str(driver), 'recheck', str(out)], text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('evidence changed', result.stdout)


if __name__ == '__main__':
    unittest.main()

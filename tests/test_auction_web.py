"""Build the actual Rust auction, exercise all 256 profiles, and test the web API."""
import argparse
import http.client
import itertools
import json
from pathlib import Path
import sys
import tempfile
import threading
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import auction_web


class AuctionWebTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temporary = tempfile.TemporaryDirectory(prefix='dovetail-auction-web-test-')
        cls.addClassCleanup(cls.temporary.cleanup)
        output = Path(cls.temporary.name) / 'build'
        report = auction_web.compile_source(argparse.Namespace(command='build',
            source=auction_web.EXAMPLES / 'auction.rs', out=output, claims=None, timeout=300))
        if report['status'] != 'compiled':
            raise RuntimeError(report)
        cls.binary = output / 'node'
        cls.server = auction_web.make_server(cls.binary, 0)
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.thread.join(timeout=5)
        cls.server.server_close()

    def request(self, method='POST', path='/api/auction', body=None, headers=None):
        connection = http.client.HTTPConnection('127.0.0.1', self.server.server_port, timeout=15)
        try:
            connection.request(method, path, body, headers or {'Content-Type': 'application/json'})
            response = connection.getresponse()
            return response.status, response.read(), dict(response.getheaders())
        finally:
            connection.close()

    def test_all_valid_profiles_in_native_processes(self):
        # keep: Independent outcome oracle; production results come only from Rust.
        for profile in itertools.product(range(4), repeat=4):
            bids = list(profile)
            result = auction_web.execute_auction(self.binary, {'bids': bids, 'values': bids})
            winner = bids.index(max(bids))
            price = sorted(bids, reverse=True)[1]
            self.assertEqual(result['settlement'], {'status': 'settled', 'winner': winner,
                'price': price, 'utilities': [b - price if i == winner else 0 for i, b in enumerate(bids)]})
            self.assertEqual(result['trace']['transport'], 'loopback-tcp')
            self.assertEqual(len([e for e in result['trace']['events'] if e['kind'] == 'delivered']), 8)

    def test_http_deviation_and_abort(self):
        status, raw, _ = self.request(body=json.dumps({'bids': [3, 2, 2, 0], 'values': [1, 3, 2, 0]}))
        self.assertEqual(status, 200)
        result = json.loads(raw)
        self.assertEqual(result['settlement']['utilities'], [-1, 0, 0, 0])
        status, raw, _ = self.request(body=json.dumps({'bids': [4, 1, 2, 0], 'values': [3, 1, 2, 0]}))
        self.assertEqual(status, 200)
        result = json.loads(raw)
        self.assertEqual(result['settlement']['status'], 'aborted')
        self.assertFalse([e for e in result['trace']['events'] if e['kind'] == 'emitted'])
        self.assertEqual([e['status']['value'] for e in result['trace']['events'] if e['kind'] == 'complete'], [16] * 5)

    def test_input_and_origin_boundaries(self):
        invalid = [None, {}, {'bids': [1] * 4}, {'bids': [1] * 4, 'values': [1] * 4, 'binary': '/bin/false'}]
        invalid += [{'bids': bids, 'values': [1] * 4} for bids in
                    [[True, 1, 1, 1], [1.0, 1, 1, 1], [-1, 1, 1, 1], [5, 1, 1, 1], [1, 1, 1]]]
        invalid += [{'bids': [1] * 4, 'values': [4, 1, 1, 1]}]
        for payload in invalid:
            self.assertEqual(self.request(body=json.dumps(payload))[0], 400, payload)
        self.assertEqual(self.request(body='{')[0], 400)
        self.assertEqual(self.request(body=' ' * 1025)[0], 400)
        self.assertEqual(self.request(body='{}', headers={'Content-Type': 'text/plain'})[0], 400)
        self.assertEqual(self.request(body='{}', headers={'Content-Type': 'application/json', 'Origin': 'https://example.com'})[0], 403)
        self.assertEqual(self.request('GET', '/', headers={'Host': 'example.com'})[0], 403)

    def test_assets_and_no_filesystem_exposure(self):
        for route in auction_web.ROUTES:
            status, raw, headers = self.request('GET', route)
            self.assertEqual(status, 200, route)
            self.assertTrue(raw)
            self.assertEqual(headers['Cache-Control'], 'no-store')
        for route in ['/../Cargo.toml', '/api/missing', '/scripts/auction_web.py']:
            self.assertEqual(self.request('GET', route)[0], 404)


if __name__ == '__main__':
    unittest.main()

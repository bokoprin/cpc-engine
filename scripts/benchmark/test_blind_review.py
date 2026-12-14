import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from blind_review import check, prepare, DB


class BlindReviewTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        rev = 'a'*40
        self.src = self.root/rev
        self.src.mkdir()
        (self.src/DB).write_text('[]')
        (self.src/'a.c').write_bytes(b'int a();\r\nint b();\n')
        self.question = dict(id='E005', category='direct', file='a.c', symbol='a',
                             line=1, condition='caller', revision=rev, language='C',
                             repository='example/lib', secret='unpublished')
        self.out = self.root/'review'
        self.pin = prepare([self.question], self.root, self.out)
        self.key = self.out/'private.json'
        self.packet = self.out/'packet'
        self.rows = json.loads((self.packet/'answers.json').read_text())
        self.target = dict(file='a.c', line=2, symbol='b', relation='direct', path_evidence='L2')
        self.rows[0].update(reviewer='a', evidence='verified', targets=[self.target])

    def status(self):
        return list(check(self.key, self.pin, self.root, self.rows,
                          [dict(self.rows[0], reviewer='b')]).values())

    def test_neutral_packet(self):
        [question] = json.loads((self.packet/'questions.json').read_text())
        for field in ('category','original_id','secret'):
            self.assertNotIn(field, question)
        self.assertNotEqual(question['id'], self.question['id'])
        self.assertEqual(self.status(), ['agreement'])
        self.rows[0]['targets'] = None
        self.assertEqual(self.status(), ['incomplete'])

    def test_wrong_path_and_phantom_line(self):
        for change in (dict(file='../a.c'), dict(file=DB), dict(line=3), dict(line=True)):
            self.rows[0]['targets'] = [dict(self.target, **change)]
            with self.assertRaises(ValueError):
                self.status()

    def test_frozen_contents(self):
        for path in (self.src/DB, self.src/'a.c', self.key):
            original = path.read_bytes()
            path.write_bytes(original+b' ')
            with self.assertRaises(ValueError):
                self.status()
            path.write_bytes(original)

    def test_bad_pins(self):
        for change in (dict(source_sha256='0'*64), dict(revision='../repo'), dict(line=3),
                       dict(id=None), dict(id='  ')):
            with self.assertRaises(ValueError):
                prepare([dict(self.question, **change)], self.root, self.root/'bad')

    def test_sealed_requires_both_pins(self):
        self.assertNotIn(b'\r', self.key.read_bytes())
        [original] = json.loads(self.key.read_bytes())
        for name in ('source_sha256', 'db_sha256'):
            for value in (None, ''):
                data = json.dumps([dict(original, **{name:value})]).encode()
                self.key.write_bytes(data)
                self.pin = hashlib.sha256(data).hexdigest()
                with self.assertRaises(ValueError):
                    self.status()

    def test_gemini_profile_is_explicit_and_checks_locations(self):
        def review():
            return list(check(self.key, self.pin, self.root, self.rows, None, gemini=True).values())
        self.assertEqual(review(), ['incomplete'])
        self.rows[0]['reviewer'] = 'gemini-4-neon-high'
        self.assertEqual(review(), ['reviewed'])
        with self.assertRaises(ValueError):
            check(self.key, self.pin, self.root, self.rows, self.rows, gemini=True)
        self.rows[0]['targets'] = []
        self.assertEqual(review(), ['check_category'])
        self.rows[0]['targets'] = None
        self.assertEqual(review(), ['incomplete'])
        self.rows[0]['targets'] = [dict(self.target, line=9)]
        with self.assertRaises(ValueError):
            review()

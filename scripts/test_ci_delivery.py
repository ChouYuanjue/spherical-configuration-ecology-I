"""Routing and fail-closed cache checks. No Lean or network needed."""
from pathlib import Path
import hashlib
import json
import os
import tempfile
import unittest
from unittest.mock import patch
import zipfile
import ci_delivery as ci


class Routing(unittest.TestCase):
    def test_docs_and_claims(self):
        with patch.object(ci, 'changed_since', return_value={'docs/index.html','README.md','registry/claims.json'}), \
             patch.object(ci.gate, 'git', return_value=b'{}'):
            self.assertEqual(ci.push_plan('before'),('static',[]))

    def test_approved_merges(self):
        records=ci.load(ci.BASE/'registry/accepted.json')
        changed={ci.proof(k) for k in records if records[k]['scope']=='merged'}
        with patch.object(ci,'changed_since',return_value=changed), \
             patch.object(ci.gate,'git',return_value=json.dumps(records).encode()):
            self.assertEqual(ci.push_plan('before'),('receipts',[]))

    def test_affected(self):
        tasks=['M146','M881']
        self.assertEqual(ci.impacted({'formal/SphereTasks/Part1B.lean'},tasks),['M146'])
        self.assertEqual(ci.impacted({'formal/SphereTasks/Common.lean'},tasks),tasks)
        self.assertEqual(ci.impacted({'formal/lean-toolchain'},tasks),tasks)

    def test_report_tamper(self):
        row=ci.load(ci.BASE/'registry/accepted.json')['M146']
        report=ci.load(ci.BASE/row['evidence'])
        report['sha256'][ci.proof('M146')]='0'*64
        with self.assertRaises(SystemExit):
            ci.verify_record('M146',row,report,{ci.proof('M146')})

    def test_ignore_previous_toolchain(self):
        with patch.object(ci, 'read', side_effect=lambda p: 'unrelated-version' if p.name == 'lean-toolchain' else p.read_text(encoding='utf8')):
            self.assertEqual(ci.receipt_index(), {})

    def test_missing_archive(self):
        with patch.object(ci,'receipt_index',return_value={}):
            with self.assertRaisesRegex(SystemExit,'M881'):
                ci.restore({ci.proof('M881')})

    def test_cache_roundtrip_and_no_fallback(self):
        build=ci.build_local
        path='SphereProofs/M881'
        mod=path.replace('/','.')
        file=ci.proof('M881')
        with tempfile.TemporaryDirectory() as tmp, patch.object(build,'REQUIRED',set()), \
             patch.object(build,'run_lean',side_effect=AssertionError('unexpected compilation')) as compiler:
            root=Path(tmp)
            src=root/'formal'
            log=root/'logs'
            cache=root/'build'
            for p in (src,cache):
                (p/'SphereProofs').mkdir(parents=True)
            for rel in ('lean-toolchain','lake-manifest.json',path+'.lean'):
                (src/rel).write_bytes(b'test')
            (cache/(path+'.olean')).write_bytes(b'unit test only')
            (cache/(path+'.sha256')).write_text(hashlib.sha256(b'test'*3).hexdigest())
            with patch.object(ci,'LOG',log), patch.object(ci.gate,'BASE',root), \
                 patch.object(build,'CACHE',cache), patch.object(build,'HERE',src), \
                 patch.dict(os.environ,GITHUB_RUN_ID='1',GITHUB_RUN_ATTEMPT='1'):
                a=ci.gate.export_modules([file])
                (log/'archives').mkdir()
                with zipfile.ZipFile(log/'archives'/(a['name']+'.zip'),'w') as z:
                    for rel in (path+'.olean',path+'.sha256'):
                        z.write(log/'modules'/rel,rel)
                        (cache/rel).unlink()
                with patch.object(ci,'receipt_index',return_value={file:(a['name'],a['modules'][file])}):
                    ci.restore({file})
                    ci.gate.install_cache([file])
                    build.compile_modules([mod],{'TEST':'1'})
                    (src/(path+'.lean')).write_bytes(b'changed')
                    with self.assertRaisesRegex(SystemExit,'incompatible'):
                        build.compile_modules([mod],{'TEST':'1'})
                    a['modules'][file]['.olean']='0'*64
                    with self.assertRaisesRegex(SystemExit,'digest mismatch'):
                        ci.restore({file})
                compiler.assert_not_called()


if __name__=='__main__':
    unittest.main()

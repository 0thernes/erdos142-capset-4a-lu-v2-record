"""Portable candidate replay. Does not modify the repository."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys,tempfile
ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
def check(b,msg):
    if not b:raise RuntimeError(msg)
def run(*cmd,cwd,output=None):
    if output:
        with output.open('wb') as f:subprocess.run(cmd,cwd=cwd,stdout=f,check=True)
    else:subprocess.run(cmd,cwd=cwd,check=True)
def main():
    pa=argparse.ArgumentParser()
    g=pa.add_mutually_exclusive_group(required=True);g.add_argument('--full',action='store_true');g.add_argument('--quick',action='store_true')
    args=pa.parse_args()
    tables=ROOT/'tables.json'
    check(hashlib.sha256(tables.read_bytes()).hexdigest()=='d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f','pinned table digest')
    with tempfile.TemporaryDirectory(prefix='4a-review-') as x:
        d=Path(x);e=d/'endpoint_replay';e.mkdir()
        for n in ['row_minimum_profiles.cpp','discount_fresh.cpp','compare_discounts.py','direct_histogram_controls.py','binary_flags.py','extra_edges.json','whole_layout_dependencies.py','joint_tilt.py']:
            shutil.copyfile(HERE/n,d/n)
        for n in ['cubic_salvage.py','verify_grouped_variance.py','extended_variance_grid.py']:
            shutil.copyfile(HERE/'endpoint_replay'/n,e/n)
        shutil.copyfile(tables,d/'tables.json');shutil.copyfile(tables,e/'tables.json')
        ext='.exe' if os.name=='nt' else ''
        opts=['-std=c++17','-O3']+(['-static'] if os.name=='nt' else [])
        for label in ['row_minimum_profiles','discount_fresh']:
            run('g++',*opts,label+'.cpp','-o',label+ext,cwd=d)
        run(str(d/('row_minimum_profiles'+ext)),cwd=d,output=d/'generated_profiles.csv')
        expected=(HERE/'expected_profiles.csv').read_text(encoding='ascii').splitlines()
        generated=(d/'generated_profiles.csv').read_text(encoding='ascii').splitlines()
        check(expected==generated and len(generated)==11732,'profile mismatch')
        # Copy verified generated content, not a precomputed shortcut.
        shutil.copyfile(d/'generated_profiles.csv',e/'private_extended_counts.csv')
        run(str(d/('discount_fresh'+ext)),cwd=d,output=d/'discount_fresh.csv')
        run(sys.executable,'-B','compare_discounts.py',cwd=d)
        run(sys.executable,'-B','binary_flags.py',cwd=d)
        run(sys.executable,'-B','whole_layout_dependencies.py',cwd=d)
        run(sys.executable,'-B','joint_tilt.py',cwd=d)
        old=json.loads((HERE/'evidence/replay.json').read_text(encoding='utf-8-sig'))
        new=json.loads((d/'replay.json').read_text(encoding='utf-8-sig'))
        for k in ['dual_cases','dual_L_extra_bits_not_forced','R_pairs','L_pairs','retained_intersections']:
            check(old[k]==new[k],f'binary replay mismatch {k}')
        check(json.loads((d/'dependency_replay.json').read_text())==json.loads((HERE/'evidence/dependency_replay.json').read_text()),'dependency replay mismatch')
        check(json.loads((d/'joint_tilt.json').read_text())==json.loads((HERE/'evidence/joint_tilt.json').read_text()),'joint tilt replay mismatch')
        if args.full:
            run(sys.executable,'-B','direct_histogram_controls.py',cwd=d)
            check(json.loads((d/'direct_histogram_controls.json').read_text())==json.loads((HERE/'evidence/direct_histogram_controls.json').read_text()),'direct controls mismatch')
            run(sys.executable,'-B','cubic_salvage.py',cwd=e)
            a=json.loads((e/'tower_salvage.json').read_text());b=json.loads((HERE/'expected_endpoint.json').read_text())
            check(a==b,'endpoint mismatch')
            print('FULL PASS: all exact endpoint fields match',flush=True)
        else:print('QUICK PASS: full endpoint and direct histogram checks not requested',flush=True)
if __name__=='__main__':main()

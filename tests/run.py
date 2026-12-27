"""Serial hardware builds. Each invocation uses a fresh work directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess as sp
import tempfile
from prepare import prepare

FORMATS = dict(e5_h=(5,2,5,10,3,2), e4_h=(4,3,5,10,5,2),
               e5_b=(5,2,8,7,3,4), e4_b=(4,3,8,7,5,4),
               h_s=(5,10,8,23,2,0), b_s=(8,7,8,23,4,0))
FRONT = shlex.split(os.getenv('FRONT','yowasp-yosys'))
LIB_SHA = '8d540a4d4cf6d09d27c87ad067857a9c0c2eeb023ab7a56e058cd3113db4e9b1'
BUILD = Path('.build')
os.environ.update(TMPDIR=str(BUILD.resolve()), RAYON_NUM_THREADS='1',
                  YOWASP_CACHE_DIR=str((BUILD/'cache').resolve()),
                  YOWASP_MOUNT='/='+str(Path.cwd()))
def run(args, log=None, timeout=None):
    if not log:
        sp.run(args, check=True)
        return
    with log.open('w') as f:
        p=sp.run(args,stdout=f,stderr=sp.STDOUT,timeout=timeout)
    if p.returncode:
        print(log.read_text()[-2000:])
        p.check_returncode()

def rtl(work, pair, kind):
    dims=FORMATS[pair]
    params=' '.join(f'-G {key}={val}' for key,val in zip(('SE','SM','DE','DM','SRC','DST'),dims)
                    if kind=='probe' or (kind=='base')==(key in ('SRC','DST')))
    files=['rtl/round_norm.sv']
    if kind in ('probe','base'):
        files += [str(work/f'fpnew_{i}.sv') for i in ('pkg','classifier','rounding','sdotp_multi')]
        files += ['rtl/lzc.sv','rtl/base_top.sv']
    if kind in ('probe','zone'):
        files.append('rtl/exact_top.sv')
    if kind in ('probe','narrow'):
        files.append('rtl/exdot_opt.sv')
    if kind=='probe':
        files += [str(work/'local.sv'),str(work/'patched_top.sv'),'tests/probe.sv']
    if kind=='narrow':
        files.append('rtl/exdot_opt_top.sv')
    if kind=='zone':
        params += ' -G ZONES=1 -G FRONT=0'
    top=dict(probe='probe',base='base_top',zone='exact_top',narrow='exdot_opt_top')[kind]
    return f"read_slang --threads 1 -I {work} {params} {' '.join(files)} --top {top}",top

def synth(work,pair,kind):
    src,top=rtl(work,pair,kind)
    target=work/kind
    flow=f'{src}; synth -flatten -top {top}; opt -full; techmap; opt -fast; check -assert; write_blif {target}.blif'
    run(FRONT+['-p',flow],work/(kind+'.log'))
    if re.search(r'^\.(?:latch|subckt|gate|blackbox)',Path(str(target)+'.blif').read_text(),re.M):
        raise ValueError('non-combinational or incomplete map')
    flow=f'read_lib -w nangate.lib; read_blif {target}.blif; strash; dch -f; map; topo; stime -p; print_stats; print_gates'
    log=work/(kind+'.abc')
    run(['yosys-abc','-c',flow],log)
    out=re.sub(r'\x1b\[[0-9;]*m','',log.read_text())
    count,area=re.search(r'^TOTAL\s+Instance =\s*(\d+)\s+Area =\s*([\d.]+)',out,re.M).groups()
    gates,delay=re.search(r'WireLoad = "none".*?Gates =\s*(\d+).*?Delay =\s*([\d.]+) ps',out).groups()
    if count!=gates or not re.search(r'\blat =\s*0\b',out) or re.search('error:|failed to|unknown gate',out,re.I):
        raise ValueError('unexpected mapping')
    print(pair,kind,area,delay,gates,flush=True)

def compile_pair(work,pair):
    if pair=='tiny':
        src='read_slang --threads 1 -G SE=2 -G SM=1 -G DE=2 -G DM=3 --top exdot_opt_top rtl/round_norm.sv rtl/exdot_opt.sv rtl/exdot_opt_top.sv'
        sizes=(2,1,2,3)
        driver='tests/tiny.cpp'
    else:
        src,_=rtl(work,pair,'probe')
        sizes=FORMATS[pair]
        driver='tests/check.cpp'
    run(FRONT+['-p',f'{src}; opt; write_rtlil {work}/probe.il'],work/'slang.log')
    flow=f'read_rtlil {work}/probe.il; opt; splitnets -driver; opt_clean; check -assert; scc -expect 0; write_cxxrtl -g0 {work}/rtl.cpp'
    run(['yosys','-p',flow],work/'cxxrtl.log')
    inc=Path(sp.check_output(['yosys-config','--datdir'],text=True).strip())/'include/backends/cxxrtl/runtime'
    defines=[f'-D{k}={v}' for k,v in zip(('SEB','SFB','DEB','DFB'),sizes)]
    run([os.environ.get('CXX','clang++'),'-std=c++20','-O3','-Xclang','-fexperimental-max-bitint-width=1024','-isystem',str(inc),'-I'+str(work),
         *defines,driver,'-o',str(work/'check')],work/'compile.log')

def check_tools(action):
    if action=='proof':
        needed=[os.getenv('LEAN','lean')]
    else:
        if not FRONT:
            raise SystemExit('Set FRONT to the YoWASP Yosys command.')
        needed=[FRONT[0]]
        if action in ('equiv','map'):
            needed+=['yosys-abc']
        if action!='map':
            needed+=['yosys']
        if action not in ('equiv','map'):
            needed+=['yosys-config',os.getenv('CXX','clang++')]
    missing=[name for name in needed if not shutil.which(name)]
    if missing:
        raise SystemExit('Missing tool(s) '+', '.join(missing)+'. See REPRODUCE.md or use ./run exact for Python only.')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('action',choices=['smoke','study','map','build','proof','tiny','equiv','exact','near','normal','trace'],nargs='?',default='smoke')
    p.add_argument('pair',choices=list(FORMATS),nargs='?')
    p.add_argument('--kind',choices=['base','zone','narrow'])
    args=p.parse_args()
    if args.action!='exact':
        check_tools(args.action)
    if args.action in ('exact','smoke','study'):
        from exact import replay
        replay()
        if args.action=='exact':
            return
    BUILD.mkdir(exist_ok=True)
    if args.action=='equiv':
        if args.pair and args.pair not in list(FORMATS)[:4]:
            p.error('equivalence is configured for FP8 pairs')
        import sys
        os.execv(sys.executable,[sys.executable,'-B','tests/equivalence.py']+([args.pair] if args.pair else []))
    if args.action=='tiny':
        work=Path(os.path.relpath(tempfile.mkdtemp(dir=BUILD,prefix='tiny-')))
        compile_pair(work,'tiny')
        for first in range(0,16,4):
            run([str(work/'check'),str(first)])
        return
    if args.action=='proof':
        run(['sh','tests/proof.sh',os.path.relpath(tempfile.mkdtemp(dir=BUILD))])
        return
    if args.action=='map' and hashlib.sha256(Path('nangate.lib').read_bytes()).hexdigest()!=LIB_SHA:
        raise ValueError('wrong Nangate library')
    pairs=['e5_h','e5_b','e4_b','b_s'] if args.action=='near' else ['e5_b'] if args.action=='trace' else FORMATS
    if args.pair and args.pair not in pairs:
        p.error('no normal witness for this pair')
    if args.action=='normal':
        print('pair\tgroup\tmode\ttuples\tbase_words\tbase_status_only\twords_e_max\twords_first_sub\ttrial_words\tchecks',flush=True)
    for pair in ([args.pair] if args.pair else pairs):
        work=Path(os.path.relpath(tempfile.mkdtemp(dir=BUILD,prefix=pair+'-')))
        if args.action!='map' or args.kind in (None,'base'):
            prepare(work,Path('src'))
        if args.action=='map':
            for kind in ([args.kind] if args.kind else ['base','zone','narrow']):
                synth(work,pair,kind)
        else:
            compile_pair(work,pair)
            if args.action=='build':
                print(work/'check')
                continue
            for sub in ([args.action] if args.action in ('near','smoke','normal','trace') else ['smoke','random','classes','hard','sweep']):
                run([str(work/'check'),pair,sub])

if __name__=='__main__':
    main()

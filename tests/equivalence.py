"""All-input two-state comparison against the wider executable recurrence."""
import os
import sys
import tempfile
from pathlib import Path
from run import BUILD, FORMATS, FRONT, run

def netlist(path, pair, spec):
    params=' '.join(f'-G {k}={v}' for k,v in zip(['SE','SM','DE','DM'],FORMATS[pair]))
    top='window_spec' if spec else 'exdot_opt_top'
    files='tests/window_spec.sv' if spec else 'rtl/round_norm.sv rtl/exdot_opt.sv rtl/exdot_opt_top.sv'
    out=path/top
    run(FRONT+['-p',f'read_slang --threads 1 {params} --top {top} {files}; opt; write_rtlil {out}.il'],
        path/(top+'.slang'))
    flow=(f'read_rtlil {out}.il; synth -top {top} -flatten -noabc; opt_clean -purge; '
          f'check -assert; scc -expect 0; write_blif -noalias {out}.blif')
    run(['yosys','-p',flow],path/(top+'.yosys'))
    data=Path(str(out)+'.blif').read_text()
    ins = next(row for row in data.splitlines() if row.startswith('.inputs ')).split()[1:]
    outs = next(row for row in data.splitlines() if row.startswith('.outputs ')).split()[1:]
    expected = {f'{x}[{i}]' for x in 'abcd' for i in range(8)}
    expected.update(f'e[{i}]' for i in range(16))
    expected.update(['op_mod','rm[0]','rm[1]','rm[2]'])
    observed = {f'r[{i}]' for i in range(16)} | {f'f[{i}]' for i in range(5)}
    if set(ins)!=expected or set(outs)!=observed:
        raise ValueError('unexpected interface')
    if '.latch' in data or '.subckt' in data or data.count('$undef')>1:
        raise ValueError('incomplete map')
    return str(out)+'.blif'

def compare(pair):
    BUILD.mkdir(exist_ok=True)
    path=Path(os.path.relpath(tempfile.mkdtemp(dir=BUILD,prefix='cec-'+pair+'-')))
    a=netlist(path,pair,False)
    b=netlist(path,pair,True)
    log=path/'cec.log'
    run(['yosys-abc','-q',f'cec -T 23 {a} {b}'],log,timeout=48)
    msg=log.read_text().strip()
    print(pair,msg,flush=True)
    if not msg.startswith('Networks are equivalent.'):
        raise SystemExit('inconclusive check or counterexample')
if __name__=='__main__':
    for pair in sys.argv[1:] or list(FORMATS)[:4]:
        compare(pair)

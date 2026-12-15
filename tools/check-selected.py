"""Check reuse examples against the pinned public Lean source."""
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

VERIFIED = 'e8e8e654e64bc8fc11a6c5b2d0bd7181bf12ab09'
MATHLIB = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'

def rev(path):
    return sp.check_output(['git', '-C', path, 'rev-parse', 'HEAD'], text=True).strip()

replay, mathlib = (Path(p).resolve() for p in sys.argv[1:3])
assert rev(replay) == VERIFIED, 'Unexpected proof checkout'
assert rev(mathlib) == MATHLIB, 'Unexpected Mathlib checkout'
assert 'version 4.19.0' in sp.check_output(['lean', '--version'], text=True)
src = replay / 'src'
mods = (replay / 'modules.txt').read_text().split()
local = set(mods)
need, external = set(), set()
def relative(module):
    return Path(*module.split('.')).with_suffix('.lean')
def visit(module):
    if module in need:
        return
    need.add(module)
    for line in (src / relative(module)).read_text().splitlines():
        if line.startswith('import '):
            for dep in line.split('--', 1)[0].split()[1:]:
                if dep in local:
                    visit(dep)
                else:
                    external.add(dep)
for m in ('Assembly', 'Samples', 'MinSolve', 'Reader'):
    visit(m)
if '--cache-inputs' in sys.argv[3:]:
    print(' '.join(sorted(external)))
    sys.exit(0)
opts = ['lean', '--trust=0', '-j2', '-DwarningAsError=true']
env = os.environ.copy()
env.pop('OPENAI_API_KEY', None)
with tempfile.TemporaryDirectory() as temp:
    cache = Path(temp)
    mathlib_libs = [mathlib / '.lake/build/lib/lean',
                    *sorted(mathlib.glob('.lake/packages/*/.lake/build/lib/lean'))]
    env['LEAN_PATH'] = os.pathsep.join(map(str, [cache, *mathlib_libs]))
    for m in mods:
        if m not in need:
            continue
        f = relative(m)
        obj = cache / f.with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True, parents=True)
        sp.run([*opts,'-o',obj,f], cwd=src, env=env, check=True)
    example = Path(__file__).resolve().parents[1] / 'examples' / 'Calls.lean'
    sp.run([*opts,example.name], cwd=example.parent, env=env, check=True)
print(f'REUSE_CALLS_OK ({len(need)} original modules)')

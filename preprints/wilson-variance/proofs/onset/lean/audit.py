from pathlib import Path
import sys,subprocess,re
names=[]
for mod in sys.argv[1:]:
    source=Path(mod+'.lean').read_text().replace("@[simp] theorem ","theorem ")
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b',source),mod
    ns=[]
    for line in source.splitlines():
        if line.startswith('namespace '):ns.append(line.split()[1])
        if line.startswith('end '):assert ns.pop()==line.split()[1]
        if line.startswith('theorem '): names.append('.'.join(ns+[line.split()[1]]))
    assert not ns and source.count('theorem ')==sum(x.startswith('theorem ') for x in source.splitlines())
p=Path('Verify.lean')
p.write_text('import Endpoint\n'+''.join('#print axioms '+n+'\n' for n in names))
run=subprocess.run(['lean','-j2','-DwarningAsError=true',str(p)],text=True,stdout=subprocess.PIPE)
Path('../logs/axioms.log').write_text(run.stdout)
run.check_returncode()
seen=set()
for line in run.stdout.splitlines():
    m=re.fullmatch(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",line)
    if not m:
        m=re.fullmatch(r"'([\w.]+)' does not depend on any axioms",line)
        assert m,line
    else:
        assert set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'},line
    seen.add(m[1])
assert seen==set(names) and len(names)==len(seen)
print(len(seen),'theorems passed axiom audit')

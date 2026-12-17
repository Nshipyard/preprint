"""Clean, pinned Lean replay for the three priority manuscripts."""
import hashlib, json, os, re, subprocess, tempfile, sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
M=HERE.parent
S=M/"preprints/spectral-detection"
REV="81a5d257c8e410db227a6665ed08f64fea08e997"
GROUPS={'detection': (S/'lean',
        'Detection Matching Laws Extrema Sharp Contract Stability Visibility '
        'Bodies Boxes Laplace Dyadic Gapless Endpoints Gaussian Stretched '
        'Interior ContinuousTests Examples Cubic Contact Sampling Future Observation NodeRows LeftNode Converse Equality Boundary Announcement Witness Attainment')}
NAMES={'detection':'Detection'}
ALLOWED={'propext','Classical.choice','Quot.sound'}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(ok,msg):
    if not ok:
        raise ValueError(msg)

def run(cmd,cwd,env=None):
    proc=subprocess.run(cmd,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        proc.check_returncode()
    return proc.stdout.strip()

def validate(group,src,log):
    check(not re.search(r'^\s*(?:axiom\s|sorry\b|admit\b|#eval\b|#run_cmd\b)',src,re.M),
          'placeholder or executable command')
    expected=[NAMES[group]+'.'+n for n in re.findall(r'^#print axioms (\w+)\s*$',src,re.M)]
    parsed=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",log,re.M)
    check(expected and expected==[name for name,_ in parsed],'missing or mismatched axiom output')
    check(len(log.splitlines())==len(parsed),'unexpected compiler output')
    for name,ax in parsed:
        check(set(ax.split(', '))<=ALLOWED,'unapproved axiom in '+name)
    return expected

def audit_detection(folder,modules,out,compiler,env):
    """Load the full suite together and check every public theorem in the current layout."""
    names=[]
    imports=[]
    for mod in modules.split():
        imports.append('import '+mod)
        src=(folder/(mod+'.lean')).read_text()
        names.extend(re.findall(r'^theorem (\w+)\b',src,re.M))
    check(len(names)==len(set(names)) and names,'empty or duplicate theorem list')
    audit=Path(out)/'Audit.lean'
    audit.write_text('\n'.join(imports+['#print axioms Detection.'+n for n in names])+'\n')
    log=run([compiler,'-j1','-DwarningAsError=true',audit.name],out,env)
    validate('detection',''.join('#print axioms '+n+'\n' for n in names),log)
    print('Checked',len(names),'public theorem dependencies together',flush=True)

def replay(group):
    folder,modules=GROUPS[group]
    check({f.stem for f in folder.glob('*.lean')}==set(modules.split()),'unlisted or missing proof module')
    project=Path(os.environ['LEAN_PROJECT']).resolve()
    check(run(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],project)==REV,'Mathlib revision')
    check(not run(['git','-C','.lake/packages/mathlib','status','--porcelain','--untracked-files=no'],project),
          'local changes to tracked Mathlib files')
    compiler=run(['lake','env','which','lean'],project)
    version=run([compiler,'--version'],project)
    check('version 4.32.0,' in version,'Lean version')
    paths=run(['lake','env','printenv','LEAN_PATH'],project)
    data={'mathlib':REV,'compiler':version,'files':{}}
    with tempfile.TemporaryDirectory() as out:
        env=dict(os.environ,LEAN_PATH=out+os.pathsep+paths)
        for mod in modules.split():
            src=folder/(mod+'.lean')
            sha=digest(src)
            print('Checking',group,mod,flush=True)
            log=run([compiler,'-j1','-DwarningAsError=true','-o',str(Path(out)/(mod+'.olean')),src.name],folder,env)
            check(sha==digest(src),'file changed during replay')
            validate(group,src.read_text(),log)
            data['files'][mod]={'sha256':sha,'axioms':log}
        if group=='detection':
            audit_detection(folder,modules,out,compiler,env)
    return data

if __name__=='__main__':
    args=sys.argv[1:]
    verify='--check' in args
    if verify:
        args.remove('--check')
    for group in args or GROUPS:
        result=replay(group)
        dest=HERE/(group+'.json')
        if verify:
            saved=json.loads(dest.read_text())
            check(result['files']==saved['files'] and result['mathlib']==saved['mathlib'],
                  'proof sources or axiom reports differ from '+dest.name)
            print('Matched',dest.name,flush=True)
            continue
        dest.write_text(json.dumps(result,indent=2)+'\n')
        print('Saved',dest.name,flush=True)

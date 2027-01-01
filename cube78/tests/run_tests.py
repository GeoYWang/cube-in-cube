"""Runs the tests and writes logs/recheck.log, logs/rowrule.log, logs/extremal.log, logs/tamper_*.log, logs/fuzz.log and logs/fuzz_rows.log.   python3 run_tests.py       (run ../src/run_all.py first)"""
import sys, os, subprocess, tempfile, shutil
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here); import extremal
root = os.path.dirname(here); BIN,PR,LOGS = (os.path.join(root,x) for x in ('bin','problems','logs'))
def dump(name, every):
    """engine -> checker_dump: every k-th certificate and all row records go to files; the known extremal matrices are followed through the tree"""
    d = tempfile.mkdtemp(); p = os.path.join(d,'pipe'); os.mkfifo(p); prob = os.path.join(PR,name+'.prob'); extremal.write(name,os.path.join(d,'points'))
    e = subprocess.Popen([os.path.join(BIN,'engine'),prob,'100000','0','1','0','2','.1',p,str(10**13),'0','.25','4','60','.05','100','0'],stdout=subprocess.DEVNULL)
    c = subprocess.run([os.path.join(BIN,'checker_dump'),prob,p,'0','1','4',os.devnull,os.path.join(d,'cert'),str(every),os.path.join(d,'rows'),os.path.join(d,'points')],capture_output=True,text=True); e.wait()
    return d,prob,c.stdout.strip().split('\n')[-2:]
def main():
    subprocess.run(['g++','-O2','-std=c++17','-ffp-contract=off','-o',os.path.join(BIN,'checker_dump'),os.path.join(here,'checker_dump.cpp')],check=True); ok = True
    plan = [('V46',1,10**9),('D1',1,10**9),('D2',1,10**9),('D3',4,300),('D4',60,300),('E5',1200,300),('S2',1,300),('S3',100,300),('S4',2000,300),('S5',12000,300),('H57',8000,300)]      # (search, every k-th certificate is written, number that is re-checked)
    with open(os.path.join(LOGS,'recheck.log'),'w') as f, open(os.path.join(LOGS,'rowrule.log'),'w') as g, open(os.path.join(LOGS,'extremal.log'),'w') as h:
        for name,every,mx in plan:
            d,prob,last = dump(name,every); h.write('%s: %s\n'%(name,last[0])); h.flush(); ok &= last[0].startswith('points') and last[0].endswith('lost 0')
            r = subprocess.run([sys.executable,os.path.join(here,'recheck.py'),prob,os.path.join(d,'cert'),str(mx)],capture_output=True,text=True); ok &= r.returncode == 0; f.write(r.stdout); f.flush()
            ok &= last[1].startswith('PASS')
            if os.path.getsize(os.path.join(d,'rows')):
                r = subprocess.run([sys.executable,os.path.join(here,'rowrule_test.py'),prob,os.path.join(d,'rows'),'300','200'],capture_output=True,text=True); ok &= r.returncode == 0; g.write(r.stdout); g.flush()
            shutil.rmtree(d)
    for name,k in (('V46',10**6),('D3',10**6),('S2',10**6),('S3',40)):             # V46, D3, S2: every record is damaged in turn; S3: samples
        r = subprocess.run([sys.executable,os.path.join(here,'tamper.py'),os.path.join(PR,name+'.prob'),str(k)],capture_output=True,text=True); open(os.path.join(LOGS,'tamper_%s.log'%name),'w').write(r.stdout)
        ok &= r.returncode == 0
    subprocess.run(['g++','-O2','-std=c++17','-ffp-contract=off','-o',os.path.join(BIN,'fuzz_checker'),os.path.join(here,'fuzz_checker.cpp')],check=True)
    r = subprocess.run([os.path.join(BIN,'fuzz_checker'),'1000000','2'],capture_output=True,text=True); open(os.path.join(LOGS,'fuzz.log'),'w').write(r.stdout); ok &= r.returncode == 0
    subprocess.run(['g++','-O2','-std=c++17','-ffp-contract=off','-o',os.path.join(BIN,'fuzz_rows'),os.path.join(here,'fuzz_rows.cpp')],check=True)
    with open(os.path.join(LOGS,'fuzz_rows.log'),'w') as f:
        for pot,xmax in (('potential.txt','0.9'),('potential58.txt','0.55')):
            r = subprocess.run([os.path.join(BIN,'fuzz_rows'),os.path.join(PR,pot),xmax,'2000','1'],capture_output=True,text=True); f.write('%s, entries <= %s: %s'%(pot,xmax,r.stdout)); ok &= r.returncode == 0
    print('ALL TESTS OK' if ok else 'SOME TEST FAILED'); return ok
if __name__ == '__main__': sys.exit(0 if main() else 1)

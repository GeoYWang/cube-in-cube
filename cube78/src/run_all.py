"""Runs the complete computer-assisted part of the proofs of f(5,7), f(5,8) and f(6,8):   python3 run_all.py [name ...]
   names: constants local
          V46 H57                                       (5,7)
          row D1 D2 D3 D4 E5                            (6,8)
          row58 S2 S3 S4 S5                             (5,8)
   (default: all; about ten minutes on two cores, most of it for S5 and H57)
Needs g++ (C++17), Python 3 with numpy and scipy.  Output: ../problems, ../logs.  The last line is PASS only if every single step passed."""
import subprocess, sys, os, time, math
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here); root = os.path.dirname(here); PR = os.path.join(root,'problems'); LG = os.path.join(root,'logs'); BIN = os.path.join(root,'bin')
import data as D
FLAGS = ['-O3','-std=c++17','-ffp-contract=off']      # no fused multiply-add and no -march: then the search tree, and every number in the logs, does not depend on the processor
def sh(cmd, log):
    with open(log,'w') as f: return subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
def last(fn): return open(fn).read().strip().split('\n')[-1]
def main(names):
    allnames = ['constants','local','row','row58','V46','D1','D2','D3','D4','E5','S2','S3','S4','S5','H57']; names = names or allnames; res = {}
    for d in (PR,LG,BIN): os.makedirs(d,exist_ok=True)
    for p in ('engine','checker','rowlemma'):
        subprocess.run(['g++',*FLAGS,'-o',os.path.join(BIN,p),os.path.join(here,p+'.cpp')],check=True)
    subprocess.run([sys.executable,os.path.join(here,'problems.py'),PR],check=True)
    for name in names:
        t = time.time(); log = os.path.join(LG,name+'.log')
        if name == 'constants': rc = sh([sys.executable,os.path.join(here,'verify_constants.py'),PR],log)
        elif name == 'local': rc = sh([sys.executable,os.path.join(here,'local_lemmas.py'),PR],log)
        elif name in ('row','row58'):                            # row lemmas; for (5,8) the range x_1 <= 0.55 contains no critical row (the last three arguments switch the exception off)
            pot = os.path.join(PR,'potential%s.txt'%('' if name == 'row' else '58')); lam,nodes,vals,ast = (D.lam68,[D.node(k) for k in D.NODES],D.VALUES,D.ASTAR) if name == 'row' else (D.lam58,[D.node58(k) for k in D.NODES58],D.VALUES58,D.PIVOT58); lam = float(lam.mid())
            with open(pot,'w') as f:
                f.write('%.17g %d\n'%(lam,len(nodes)))
                for a,v in zip(nodes,vals): f.write('%.17g %.17g\n'%(float(a.mid()),float(v)))
            rc = sh([os.path.join(BIN,'rowlemma'),pot,'%.17g'%(math.sqrt(lam/8)-1e-9),str(float(ast))]+(['0.683','0.742','0.97'] if name == 'row' else ['2','3','0.97']),log)
        else:                                                    # engine -> named pipe -> checker
            pipe = os.path.join(LG,name+'.pipe'); prob = os.path.join(PR,name+'.prob')
            if os.path.exists(pipe): os.remove(pipe)
            os.mkfifo(pipe)
            with open(log,'w') as f, open(os.path.join(LG,name+'.engine.log'),'w') as g:
                c = subprocess.Popen([os.path.join(BIN,'checker'),prob,pipe,'0','1','4',os.devnull],stdout=f,stderr=subprocess.STDOUT)
                e = subprocess.Popen([os.path.join(BIN,'engine'),prob,'100000','0','1','0','2','.1',pipe,str(10**13),'0','.25','4','60','.05','100','0'],stdout=g,stderr=subprocess.STDOUT)
                e.wait(); rc = c.wait()
            os.remove(pipe)
        res[name] = rc == 0 and 'PASS' in last(log) and 'FAIL' not in last(log); print('%-10s %-4s %6.0f s   %s'%(name,'PASS' if res[name] else 'FAIL',time.time()-t,last(log)),flush=True)
    print('ALL PASS' if all(res.values()) else 'SOME STEP FAILED'); return all(res.values())
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1:]) else 1)

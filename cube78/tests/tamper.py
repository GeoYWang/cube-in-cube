"""Tamper test for checker.cpp.   python3 tamper.py problem.prob [trials]        (run ../src/run_all.py first: it compiles the programs)
A damaged certificate stream must be rejected, unless the damage leaves a valid proof.  (Example: for some leaves the bounds of the box alone contradict the condition on the
potential; then zero multipliers are a certificate, too.)  So if a damaged stream is accepted, all its certificates that are not in the original stream are verified in exact
rational arithmetic with recheck.py; if one of them fails, the test fails."""
import sys, os, struct, random, subprocess, tempfile, io, contextlib
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import recheck
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); BIN = os.path.join(root,'bin')

def parse(b, d, n):
    """list of [kind, bytes, offsets]"""
    out = []; p = 0; mult = 8*(d+n)
    while p < len(b):
        k = b[p]; q = p+1
        if k == 0: q += 10
        elif k == 1: q += mult
        elif k in (2,6): q += 4
        elif k == 8: q += 1
        elif k == 7: cn = struct.unpack('<i',b[q+mult:q+mult+4])[0]; q += mult+4+11*cn
        elif k not in (3,4,5): raise ValueError(k)
        out.append((k,p,q)); p = q
    return out

def main(prob, trials=40):
    H = struct.unpack('<24i',open(prob,'rb').read(96)); m,n = H[3],H[2]; d = m*(m+1)//2; mult = 8*(d+n); tmp = tempfile.mkdtemp(); s = os.path.join(tmp,'s'); rng = random.Random(7)
    subprocess.run([os.path.join(BIN,'engine'),prob,'100000','0','1','0','2','.1',s,str(10**13),'0','.25','4','60','.05','100','0'],stdout=subprocess.DEVNULL,check=True); b = open(s,'rb').read(); R = parse(b,d,n)
    def verdict(x):
        t = os.path.join(tmp,'t'); open(t,'wb').write(x); r = subprocess.run([os.path.join(BIN,'checker'),prob,t,'0','1','4',os.devnull],capture_output=True,text=True); return r.returncode == 0 and r.stdout.strip().split('\n')[-1].startswith('PASS')
    assert verdict(b),'the untouched stream must pass'; res = {}; DUMP = os.path.join(BIN,'checker_dump')
    if not os.path.exists(DUMP): subprocess.run(['g++','-O2','-std=c++17','-ffp-contract=off','-o',DUMP,os.path.join(root,'tests','checker_dump.cpp')],check=True)
    def certificates(x):
        t = os.path.join(tmp,'t'); c = os.path.join(tmp,'c'); open(t,'wb').write(x); subprocess.run([DUMP,prob,t,'0','1','4',os.devnull,c,'1',os.devnull],stdout=subprocess.DEVNULL); y = open(c,'rb').read(); z = 8*(2*n*m+d+n+1)
        return [y[a:a+z] for a in range(0,len(y),z)]
    orig = []
    def still_valid(x):                                 # all new certificates are verified exactly
        if not orig: orig.append(set(certificates(b)))
        new = [c for c in certificates(x) if c not in orig[0]]; f = os.path.join(tmp,'new'); open(f,'wb').write(b''.join(new))
        with contextlib.redirect_stdout(io.StringIO()): return bool(new) and recheck.main(prob,f)
    def test(name, make, kinds):
        c = [r for r in R if r[0] in kinds]; caught = valid = 0; k = min(trials,len(c))
        for r in rng.sample(c,k):
            x = make(r)
            if not verdict(x): caught += 1
            elif still_valid(x): valid += 1
        res[name] = (caught,valid,k)
    test('multipliers of a leaf set to zero',lambda r: b[:r[1]+1]+bytes(8*d)+b[r[1]+1+8*d:],(1,))
    def neg(r): v = list(struct.unpack('<%dd'%d,b[r[1]+1:r[1]+1+8*d])); return b[:r[1]+1]+struct.pack('<%dd'%d,*[-x for x in v])+b[r[1]+1+8*d:]
    test('multipliers of a leaf negated',neg,(1,))
    test('leaf replaced by "empty"',lambda r: b[:r[1]]+bytes([5])+b[r[2]:],(1,))
    test('leaf replaced by "inside local box 0"',lambda r: b[:r[1]]+bytes([2])+struct.pack('<i',0)+b[r[2]:],(1,))
    def cut(r):                                         # the first cut of a record removes the whole interval but a sliver
        o = r[1]+1+mult+4
        if o >= r[2]: return b[:-1]
        q,side,x = struct.unpack('<hbd',b[o:o+11]); return b[:o]+struct.pack('<hbd',q,side,x+(.3 if side == 0 else -.3))+b[o+11:]
    test('a cut moved by 0.3',cut,(7,))
    if H[11]:                                           # problems with the row rule
        for i in range(H[0]): test('leaf replaced by "row %d is good"'%(i+1),lambda r: b[:r[1]]+bytes([8,i])+b[r[2]:],(1,))
    test('a split or leaf record deleted',lambda r: b[:r[1]]+b[r[2]:],(0,1))
    test('stream truncated',lambda r: b[:r[1]],(1,))
    if H[11]: test('row record replaced by "empty"',lambda r: b[:r[1]]+bytes([5])+b[r[2]:],(8,))
    for k,(a,v,t) in res.items(): print('%-42s rejected %d of %d%s'%(k,a,t,', still a valid proof %d'%v if v else ''))
    ok = all(a+v == t for a,v,t in res.values()); print('TAMPER TEST '+('PASS' if ok else 'FAIL')); return ok
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1],int(sys.argv[2]) if len(sys.argv) > 2 else 40) else 1)

"""Independent check of the problem files, in exact rational arithmetic: every matrix that the proofs need (in canonical form, scaled) satisfies the conditions
written in the file and lies in the root box.  Does not use problems.py."""
import sys, os, struct
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import data as D
from exact import I, F, isqrt

def read(fn):
    b = open(fn,'rb').read(); H = struct.unpack('<24i',b[:96]); M,h,n,m,typ,nd,no,nb,ng,ngi,NK = H[:11]; N = n*m; pos = [96]
    def take(k,t): z = {'d':8,'i':4}[t]; v = struct.unpack('<%d%s'%(k,t),b[pos[0]:pos[0]+k*z]); pos[0] += k*z; return [F(x) for x in v] if t == 'd' else list(v)
    P = dict(M=M,h=h,n=n,m=m,typ=typ,ng=ng,nb=nb); P['T'],P['need'],P['cap'],_ = take(4,'d'); P['c'] = take(m,'d'); P['lo'] = take(N,'d'); P['hi'] = take(N,'d'); take(2*nb*N,'d')
    dq = take(nd,'i'); dp = take(nd,'i'); oa = take(no,'i'); ob = take(no,'i'); P['dom'] = set(zip(dq,dp)); P['ord'] = set(zip(oa,ob)); take(ng+1,'i'); take(ngi,'i'); take(ngi+ng,'d')
    P['KW'] = take(NK,'d'); P['KV'] = take(NK,'d'); RK = H[11]
    if RK: P['rlam'],P['rho'],_ = take(3,'d'); P['PT'] = take(RK,'d'); P['PV'] = take(RK,'d')
    P['RK'] = RK; assert pos[0] == len(b); return P

def check(P, M, h, n, lam, piv, kind):
    """piv: every active row has an entry > piv (rational);  kind: ('cap', cap, need) | ('none',) | ('potential', nodes, values, total) | ('rule', nodes, values, total, rho)"""
    m = M+h; s = isqrt(lam); sh = isqrt((lam-1).round()); one = F(1); ok = []
    A = lambda c,what: ok.append((bool(c),what))
    A((P['M'],P['h'],P['n'],P['m'],P['typ'],P['ng']) == (M,h,n,m,2,0),'shape')
    A(P['T']**2*lam.a >= 1,'T >= 1/s')
    A(all(P['c'][i] == 1 for i in range(M)) and (h == 0 or 0 < P['c'][M] and P['c'][M]**2 <= (1-I(1)/lam).a),'weights')
    A(P['dom'] == {(j*m+i,i*m+i) for i in range(M) for j in range(n) if j != i},'|U_ji| <= U_ii')
    srt = {((j+1)*m+M-1,j*m+M-1) if h else (j*m+M-1,(j+1)*m+M-1) for j in range(M,n-1)}
    A(P['ord'] == {(i*m+i,(i+1)*m+i+1) for i in range(M-1)}|srt,'order relations')
    nonneg = {j*m+M for j in range(n)} if h else {M*m+i for i in range(m)}|{j*m+M-1 for j in range(M+1,n)}       # sign conventions of the canonical form
    for j in range(n):
        for i in range(m):
            q = j*m+i; sc = sh if i >= M else s                                                                  # U_ji = x_ij / sc
            b = [one,(I(1)/sc).b]                                                                                # unit columns of U;  |x_ij| <= 1
            if j < M and i != j: b.append((I(1-piv)/sc).b)                                                       # column j of X contains a pivot > piv
            if i < M and i != j: b.append(isqrt((1-I(piv*piv)/lam).round()).b)                                    # column i of U contains its pivot
            B = min(b); A(P['hi'][q] >= B,'upper end %d %d'%(j,i))
            if i == j and i < M: A(0 < P['lo'][q] <= (I(piv)/s).a,'pivot %d'%i)
            elif q in nonneg: A(P['lo'][q] <= 0,'lower end %d %d'%(j,i))
            else: A(P['lo'][q] <= -B,'lower end %d %d'%(j,i))
    if kind[0] == 'cap': A(P['cap'] >= (kind[1]/s).b and P['need'] <= (kind[2]/s).a and not P['KW'],'cap and need')
    if kind[0] == 'none': A(P['need'] <= 0 and P['cap'] > 0 and not P['KW'],'no condition (C)')
    if kind[0] in ('potential','rule'):
        node,val,total = kind[1:4]
        A(P['need'] <= -total and len(P['KW']) == len(P['KV']) == len(node),'need')
        A(P['KW'][0] == 0 and all(w >= (t/s).b for w,t in zip(P['KW'][1:],node[1:])) and all(a < b for a,b in zip(P['KW'],P['KW'][1:])),'nodes rounded up')
        A(all(v <= V for v,V in zip(P['KV'],val)) and all(a <= b for a,b in zip(P['KV'],P['KV'][1:])),'values rounded down')
    if kind[0] == 'rule':                                                       # the row rule uses floating point values with a slack of 5e-10: 1e-14 is more than enough
        eps = F(1,10**14); near = lambda x,I_: I_.a-eps <= x <= I_.b+eps
        A(P['RK'] == len(node) and near(P['rlam'],lam) and P['rho'] <= kind[4]+eps and all(near(x,t) for x,t in zip(P['PT'],node)) and all(near(x,I(t)) for x,t in zip(P['PV'],val)),'data of the row rule')
    else: A(P['RK'] == 0,'no row rule')
    bad = [w for c,w in ok if not c]; return len(ok),bad

def main(d):
    s = D.s57; half = F(1,2); kap = lambda a: (s-1+2*a)/(s+a); h_ = lambda a: (s-a)*(s-1+2*a)/a                    # reflection lemma
    jobs = [('V46',4,0,6,D.lam57,half,('cap',kap(half)*half,h_(half))),('H57',4,1,6,D.lam57,half,('none',))]
    jobs += [('D%d'%M,M,0,M+2,D.lam68,D.ASTAR,('potential',[D.node(t) for t in D.NODES],D.VALUES,M)) for M in (1,2,3,4)]+[('E5',5,0,7,D.lam68,D.ASTAR,('none',))]
    N58 = [D.node58(t) for t in D.NODES58]; jobs += [('S%d'%M,M-1,1,M+2,D.lam58,D.PIVOT58,('rule',N58,D.VALUES58,M-F(5,8),D.RHO58)) for M in (2,3,4,5)]
    good = True
    for name,M,h,n,lam,piv,kind in jobs:
        P = read(os.path.join(d,name+'.prob')); k,bad = check(P,M,h,n,lam,piv,kind); bad += ['local boxes'] if P['nb'] and name not in ('H57','D1','D2','D3','D4','S2') else []; good &= not bad;    # those six are checked by local_lemmas.py
        print(name,'%d conditions'%k,'OK' if not bad else 'FAIL '+', '.join(bad[:5]))
    # inequalities between constants that are used in the text
    two = 2*h_(half); A = [(two.a > (5-3*D.lam57).b,'2 h(1/2) > 5 - 3 lambda_57'),((D.z2.sq()-(D.lam68-1)).a <= 0 <= (D.z2.sq()-(D.lam68-1)).b,'z2^2 = lambda_68 - 1'),
         (all((I(b-a)/(D.node(t2)-D.node(t1))).a >= F(21,100) for a,b,t1,t2 in zip(D.VALUES,D.VALUES[1:],D.NODES,D.NODES[1:])),'all slopes of P are >= 0.21'),
         (D.VALUES[0] == 0 and D.VALUES[-1] == F(3,4) and D.VALUES[D.NODES.index('z1')] == F(1,2) and D.VALUES[D.NODES.index('z2')] == F(1,4),'P(0)=0, P(z2)=1/4, P(z1)=1/2, P(1)=3/4')]
    # constants in the proof of the Local Row Lemma (x in [0.683,0.742], g in [0.97,1]); p(x) = z1-(1-x)s/sqrt(lam-x^2), p'(x) = s(lam-x)/(lam-x^2)^(3/2) is increasing
    # (all constants are checked for a neighbourhood that is larger by 1e-9, so that the rounding of its corners in rowlemma.cpp and checker.cpp does not matter)
    o9 = F(1,10**9); A += [(all(F(float(x)) >= x for x in (D.ASTAR,D.PIVOT58)),'the thresholds 0.9 and 0.55 are not rounded down')]
    L = D.lam68; r = D.s68; X0,X1,G0 = F(683,1000)-o9,F(742,1000)+o9,F(97,100)-o9; q = lambda n,d=1000: F(n,d); h1 = lambda x: isqrt((L-x*x).round()); dp = lambda x: r*(L-x)/((L-x*x)*h1(x)); t = r*isqrt(I(F(1,2))); node = [D.node(k) for k in D.NODES]; P = D.VALUES
    sl = [I(P[k+1]-P[k])/(node[k+1]-node[k]) for k in range(len(P)-1)]; inside = lambda lo,hi: [sl[k] for k in range(len(sl)) if node[k].b < hi and node[k+1].a > lo]; k1 = D.NODES.index('z1')
    zlo = (I(G0-X1)*r/h1(X1)).a; zhi = (I(1-X0)*r/h1(X0)).b; e2 = (L-2*X0*X0).b
    A += [((3*L*X0-2*X0*X0-L).a > 0 and (3*L*X1-2*X1*X1-L).a > 0,"p' increasing (3 lam x - 2x^2 - lam is concave in x and positive at both ends)"), (dp(X0).a >= q(823) and dp(X1).b <= q(869),"0.823 <= p' <= 0.869"),
          ((r/h1(X0)).a >= q(136,100),'s/h1 >= 1.36'), (zlo >= q(33,100) and zhi <= q(432),'0.33 <= new norm <= 0.432'), (all(e.a >= q(83,100) for e in sl[:k1] if e is not None and node[sl.index(e)+1].a > q(33,100)),'slopes >= 0.83 on [0.33,z1]'),
          (all(e.b <= q(758) for e in inside(node[k1].b,q(432))),'slopes <= 0.758 on [z1,0.432]'), (all(e.b <= q(235) for e in inside(q(96,100),F(1))),'slopes <= 0.235 on [0.96,1]'),
          (((I(1-X0)+q(293))/(h1(X1)+X0)).b < q(49,100) and max((I(x*(1-x))/h1(X1)).b for x in (X0,X1)) <= q(318) and all((I(x*(1-x))/h1(x)).b <= q(293) for x in (X0,X1)),'V < 0.49 (x(1-x)/sqrt(lam-x^2) is decreasing there)'),
          (q(758)*q(136,100)-q(235) >= q(795) and q(21,100)*q(51,100) >= q(107) and q(107)*(q(795)+q(235)) >= q(758)*q(145),'0.795, 0.107, 0.145'), (q(795) > q(235),'coefficient of sigma_1 nonnegative'),
          (((2*t+(X1-t))/(t+X0)).b <= q(10424,10000) and (t+X0).a >= q(1395),'(2t+u)/(t+x2) <= 1.0424, t+x2 >= 1.395'), (q(795)*q(823)-q(235)*q(869)*q(10424,10000) > 0 and q(235)*q(869)/q(1395) <= q(147) and e2 < q(83) and q(147)**2*q(83) < q(145)**2,'case x1 >= t'),
          ((2*t-(t-X0)).a >= q(139,100) and (t-X0).b <= q(3,100) and q(869)*q(103,100) <= q(896) and q(145)**2*q(139,100) >= q(17,100)**2 and q(896)**2*q(3,100) <= q(17,100)**2,'case x1 < t')]
    # ---------------- (5,8):  s = sqrt(lam), z1 = sqrt2-s, slopes c (left of z1), C, d;  Local Row Lemma with radius rho
    L = D.lam58; r = D.s58; t = D.t58; rho = D.RHO58+o9; T,V = N58,D.VALUES58; c,C,d = [I(b-a)/(y-x) for a,b,x,y in zip(V,V[1:],T,T[1:])]; h1 = lambda x: isqrt((L-x*x).round()); dp = lambda x: r*(L-x)/((L-x*x)*h1(x)); x0 = t-rho; x1 = t+rho
    zero = lambda e: e.a <= 0 <= e.b and e.b-e.a < F(1,10**40); w0 = 2*rho                                 # w = |u_1|+|u_2| <= 2 rho
    A += [(zero(r.sq()-L) and zero(2*t.sq()-L) and zero(D.z1_58-(isqrt(I(2))-r)) and zero((3*D.delta).sq()-(L-1)),'(5,8): s^2 = lam, 2t^2 = lam, z1 = sqrt2-s, (3 delta)^2 = lam-1'),
          (V[-1] == F(5,8) and V[1] == F(1,4) and min(c.a,C.a,d.a) >= d.a and d.a <= F(36,100) <= d.b and T[2].b < F(1,2),'(5,8): P(1)=5/8, P(z1)=1/4, smallest slope d = 0.36 on [0.3645,1]'),
          ((I(3*V[0])+c*3*D.delta).a >= F(3,8) and c.b+V[0] <= F(5,8) and C.a > c.b,'(5,8): one row:  3 P(0) + c sqrt(lam-1) >= 3/8 and P(z) >= P(0) + c z'),
          ((isqrt((L-F(1,4)).round())+F(1,2)).a >= (isqrt((L-1).round())+1).b,'(5,8): sqrt(lam-g^2)+g >= sqrt(lam-1)+1 at g = 1/2'),
          (dp(x0).a >= q(949) and dp(x1).b <= q(956) and (3*L*x0-2*x0*x0-L).a > 0 and (3*L*x1-2*x1*x1-L).a > 0,"(5,8): 0.949 <= p' <= 0.956"), (((r/h1(x0))).a >= q(141,100),'(5,8): s/h >= 1.41'),
          ((((1-x0)+(1-x0)*x1/h1(x1))/(h1(x1)+x0)).b <= q(33311,100000),'(5,8): V <= 0.33311'), ((d*(1-q(33311,100000))).a >= q(24,100) and (c*q(141,100)).a >= q(749),'(5,8): d(1-V) >= 0.24, c s/h >= 0.749'),
          ((2*t-rho).a >= q(15,10) and q(122,100)**2 <= q(15,10) and q(24,100)*q(122,100) >= q(2928,10000),'(5,8): eps >= 1.22 sqrt w'),
          ((C*q(956)).b <= q(8574) and (q(4287)+q(36,100)*q(6781,10000))**2*w0 <= q(2928,10000)**2 and q(956)/q(141,100) <= q(6781,10000) and (c*q(956)).b <= q(508),'(5,8): both u_i <= 0'),
          (q(508)**2*w0 <= q(2928,10000)**2,'(5,8): both u_i <= 0, e_2 >= 0'), ((c*q(949)).a >= q(504) and q(749)-q(36,100) >= q(389) and q(389)*q(504) >= q(36,100)*q(5445,10000) and q(389)*q(389) >= q(36,100)*q(42,100) and q(389)*q(24,100) >= q(36,100)*q(259),'(5,8): sigma_2 bound'),
          ((1+rho/q(15,10))/(1-rho/q(15,10)) <= q(1003) and 1/(q(15,10)*(1-rho/q(15,10))) <= q(668) and q(508)*q(1003) <= q(5096,10000) and q(508)*q(668) <= q(3394,10000) and q(3394,10000) <= q(499),'(5,8): some u_i > 0')]
    for c,w in A: good &= bool(c); print(w,'OK' if c else 'FAIL')
    print('CONSTANTS','PASS' if good else 'FAIL'); return good
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1]) else 1)

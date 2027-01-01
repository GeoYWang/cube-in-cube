"""The known extremal matrices in the canonical form of a search (floating point), as a list of points U.  They satisfy all conditions of the search, the condition on the column norms with equality.
So a correct tree cannot remove them by a certificate, a cut or an interval step: following them from the root box, we must arrive at a local box or at a leaf that is closed by the row rule.
checker_dump follows them; run_tests.py writes the result to logs/extremal.log."""
import sys, os, itertools, struct
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','src'))
import data as D
from exact import I, F

def remainder58(M):
    """the matrices that remain of the extremal 5 x 8 matrix when 5-M of its rows (t,-t) are eliminated: each eliminated row replaces two equal columns y, y (without the entries t, -t) by sqrt(2) y"""
    O,E = D.Z,D.ONE; a,b,c,t = D.delta*F(3,2),D.delta*F(1,2),2*D.delta,D.t58; pairs = [(a,b),(a,-b),(O,c)]
    for keep in itertools.combinations(range(3),M-2):
        col = [[E,O]+[O]*(M-2),[O,E]+[O]*(M-2)]
        for i,(p,q) in enumerate(pairs):
            if i in keep:
                for sg in (1,-1): col.append([p,q]+[t*sg if keep[k] == i else O for k in range(M-2)])
            else: col.append([D._r2*p,D._r2*q]+[O]*(M-2))
        yield [[x[i] for x in col] for i in range(M)]

def matrices(name):
    """(X, number of hub rows, lambda); the hub row is the last row of X, and its pure column is omitted"""
    if name == 'H57': X = D.extremal57(); return [([r[1:] for r in X[1:]]+[X[0][1:]],1,D.lam57)]
    if name[0] == 'D': return [(X,0,D.lam68) for X in D.tight68()[int(name[1:])]]
    if name[0] == 'S': return [([[x for l,x in enumerate(X[i]) if l != hub] for i in range(len(X)) if i != hub]+[[x for l,x in enumerate(X[hub]) if l != hub]],1,D.lam58) for X in remainder58(int(name[1:])) for hub in (0,1)]
    return []

def points(name):
    out = {}
    for X,h,lam in matrices(name):
        for U,_ in D.images(X,h,lam): out[tuple(round(x,9)+0.0 for x in U)] = U
    return [out[k] for k in sorted(out)]

def write(name, fn):
    P = points(name)
    with open(fn,'wb') as f:
        for U in P: f.write(struct.pack('<%dd'%len(U),*U))
    return len(P)

if __name__ == '__main__':
    for name in sys.argv[1:] or ['H57','D1','D2','D3','D4','S2','S3','S4','S5']: print(name,len(matrices(name)),'matrices',len(points(name)),'points')

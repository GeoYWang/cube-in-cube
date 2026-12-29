"""Check that a set of bb_general result files covers all 64 root boxes of one (m,n) run family, with the same
lo0, each complete (no time-out / unresolved), and report the bound min_file G (exact float targets).
Usage: python3 cover_check.py m n lo0 file1.pkl file2.pkl ...   (the files must also pass verify_general.py)"""
import sys, pickle, hashlib
from fractions import Fraction as F
m, n, lo0 = int(sys.argv[1]), int(sys.argv[2]), F(sys.argv[3])
seen = {}; nlocal = 0; Gmin = None; ok = True
for fn in sys.argv[4:]:
    D = pickle.load(open(fn, 'rb'))
    h = hashlib.sha256(open(fn, 'rb').read()).hexdigest()
    assert (D['m'], D['n']) == (m, n) and F(D['lo0']) == lo0
    if D['timed_out'] or D['unresolved']: ok = False; print('incomplete', fn)
    G = F(float(D['target']))
    Gmin = G if Gmin is None else min(Gmin, G)
    for r in D['roots']:
        if r in seen: print('root', r, 'covered twice:', seen[r], fn)
        seen[r] = fn
    nlocal += len(D['leaves_local'])
    print(fn, 'roots', D['roots'], 'target', D['target'], 'relax', D.get('relax'), 'split', D.get('split'),
          'R_LOC', D['R_LOC'], 'leaves', len(D['leaves_lp']) + len(D['leaves_lin']) + len(D['leaves_local']), 'sha256', h)
missing = [r for r in range(64) if r not in seen]
print('missing roots:', missing)
print('COVER', 'OK' if ok and not missing else 'FAIL', ' LP leaves: g >= G =', float(Gmin), '=', Gmin)
if nlocal:
    print('local leaves:', nlocal, '(g >= g* there by the local lemma, not G); so g >= min(G, g*) = g*, since G >= g* is asserted by the verifier;'
          ' hence f <= 1/g*. (1/G =', 1 / float(Gmin), 'is slightly below 1/g* and is NOT the bound.)')
else:
    print('no local leaves: g >= G, f <=', 1 / float(Gmin))

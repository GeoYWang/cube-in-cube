"""cover_check.py for bb46.py runs: the files must cover all 64 root boxes of bb46.root_boxes(P, G, canon) once,
with one canonical form, each complete (no time-out / unresolved); reports the bound min_file G and sha256 of each file.
Usage: python3 cover46.py m n canon file1.pkl ...   (the files must also pass verify46.py)"""
import sys, pickle, hashlib
from fractions import Fraction as F
m, n, canon = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
seen = {}; nlocal = 0; Gmin = None; ok = True; tg = set()
for fn in sys.argv[4:]:
    D = pickle.load(open(fn, 'rb'))
    h = hashlib.sha256(open(fn, 'rb').read()).hexdigest()
    assert (D['m'], D['n']) == (m, n) and D.get('canon', 1) == canon and D['root0'] == 'bb46.root_box'
    if D['timed_out'] or D['unresolved']: ok = False; print('incomplete', fn)
    G = F(float(D['target'])); tg.add(G)
    Gmin = G if Gmin is None else min(Gmin, G)
    for r in D['roots']:
        if r in seen: print('root', r, 'covered twice:', seen[r], fn); ok = False
        seen[r] = fn
    nlocal += len(D['leaves_local'])
    print(fn, 'roots', D['roots'], 'target', D['target'], 'relax', D.get('relax'), 'canon', D.get('canon', 1), 'R_LOC', D['R_LOC'],
          'leaves', len(D['leaves_lp']) + len(D['leaves_lin']) + len(D['leaves_local']), 'sha256', h)
missing = [r for r in range(64) if r not in seen]
print('missing roots:', missing)
if len(tg) > 1: print('NOTE: several targets; the root boxes depend on G, so all files must use one target'); ok = False
print('COVER', 'OK' if ok and not missing else 'FAIL', ' LP leaves: g >= G =', float(Gmin), '=', Gmin)
if nlocal:
    print('local leaves:', nlocal, '(g >= g* there by the local lemma, not G); so g >= min(G, g*) = g*, since G >= g* is asserted by the verifier;'
          ' hence f <= 1/g*. (1/G =', 1 / float(Gmin), 'is slightly below 1/g* and is NOT the bound.)')
else:
    print('no local leaves: g >= G, f <=', 1 / float(Gmin))

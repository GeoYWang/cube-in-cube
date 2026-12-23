"""Per-root status of the f(3,7) exact-value run (queue_run37_exact.sh) -> JSON.
A root counts as 'certified' iff its bb run completed (no time-out, no unresolved box), verify_general.py on its
leaf file printed TOTAL ... PASS with fail = 0, and the sha256 is recorded.  Also checks rigorously (60-digit
interval arithmetic on the isolating interval of opt_defs) that the target G0 = 0.70181463472205 (exact value of
the double) is >= g*(3,7), so a certified root proves g(U) >= g* for every orthonormal U in its root box
(LP leaves: g(U) >= G0 >= g*; local leaves: local lemma v2, R = 0.0095).
Usage: python3 f37_status.py RUNDIR out.json"""
import sys, os, json, re, glob
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import opt_defs
from mpmath import iv
iv.dps = 60
rund, out = sys.argv[1], sys.argv[2]
G0 = F(0.70181463472205)
_, giv = opt_defs.opt(3, 7)['iv']()
G_ok = bool(iv.mpf(G0.numerator) / G0.denominator >= giv)
roots = {}
for k in range(64):
    r = dict(state='pending')
    log = f'{rund}/root{k}.log'
    if os.path.exists(f'{rund}/claims/{k}'): r['state'] = 'running'
    if os.path.exists(log):
        lines = [l for l in open(log) if l.startswith('{')]
        if lines:
            d = json.loads(lines[-1])
            r.update({x: d.get(x) for x in ('lp', 'leaf_lp', 'leaf_lin', 'leaf_local', 'unresolved', 'sec', 'timed_out')})
            if 'timed_out' in d and d['timed_out']: r['state'] = 'timed_out'
    if os.path.exists(f'{rund}/root{k}.times'):
        r['times'] = ' '.join(open(f'{rund}/root{k}.times').read().split())
    vl = f'{rund}/root{k}.verify.log'
    if os.path.exists(vl):
        t = open(vl).read()
        m = re.search(r"TOTAL (\{.*\}) (PASS|FAIL)", t)
        if m:
            r['verify'] = m.group(2)
            r['verify_detail'] = m.group(1)
        else:
            r['verify'] = 'running'
    sh = f'{rund}/root{k}.sha256'
    if os.path.exists(sh) and open(sh).read().strip():
        r['sha256'], r['file'] = open(sh).read().split()[:2]
    if r.get('verify') == 'PASS' and r.get('sha256') and r.get('unresolved') == 0 and r.get('timed_out') is False:
        r['state'] = 'certified'
    elif r.get('verify') == 'FAIL':
        r['state'] = 'verify_FAIL'
    roots[k] = r
cert = [k for k in range(64) if roots[k]['state'] == 'certified']
summ = dict(problem='f(3,7) exact value: g(3,7) >= g* on all 64 root boxes', target_G0='0.70181463472205 (exact double ' + str(G0) + ')',
            G0_ge_gstar=G_ok, lemma_radius='0.0095 (local_general2.py, v2)', R_LOC=0.0094, lo0='3/8', relax='rlt', split='gap',
            certified=cert, n_certified=len(cert),
            not_certified=[k for k in range(64) if k not in cert],
            total_lp=sum(roots[k].get('lp') or 0 for k in cert),
            total_leaves=sum((roots[k].get('leaf_lp') or 0) + (roots[k].get('leaf_lin') or 0) + (roots[k].get('leaf_local') or 0) for k in cert),
            total_cpu_sec=sum(roots[k].get('sec') or 0 for k in cert), roots=roots)
json.dump(summ, open(out + '.tmp', 'w'), indent=1)
os.replace(out + '.tmp', out)
print('certified', len(cert), 'G0>=g*', G_ok, 'lp', summ['total_lp'], 'states',
      {s: sum(1 for k in roots if roots[k]['state'] == s) for s in set(r['state'] for r in roots.values())})

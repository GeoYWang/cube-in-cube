import sys, numpy as np, os
sys.path.insert(0,'/mnt/project-files/open-problems/cube-in-cube/code')
from fractions import Fraction as F
import bb_general, bb_rlt, bb, opt_defs, images
m,n=int(sys.argv[1]),int(sys.argv[2]); T=float(sys.argv[3]); lo0=F(sys.argv[4]); R=float(sys.argv[5]); dives=int(sys.argv[6]); rule=sys.argv[7]
rng=np.random.default_rng(int(sys.argv[8]) if len(sys.argv)>8 else 0)
P=bb_rlt.setup(m,n)
roots=bb_general.root_boxes(P,lo0)
if R>0:
    Wf,_=opt_defs.float_W(m,n); imgs,_=images.canonical_images(Wf)
else: imgs=np.zeros((0,P['N']))
ests=[]; depths=[]
for d in range(dives):
    k=rng.integers(64); l,h=roots[k]; w=64.0; est=0.0; depth=0
    while True:
        est+=w
        if bb.linear_infeasible(P,l,h): break
        if len(imgs) and np.all((l>=imgs-R)&(h<=imgs+R),axis=1).any(): break
        v,_,x=bb_rlt.solve(P,l,h,T,True)
        if v>=T+1e-9: break
        if (h-l).max()<2e-4: est=float('inf'); break
        if rule=='widest': q=int(np.argmax(h-l))
        else: q=int(np.argmax(bb_rlt.gap_scores(P,l,h,x)))
        mid=0.5*(l[q]+h[q])
        if rng.random()<0.5: h=h.copy(); h[q]=mid
        else: l=l.copy(); l[q]=mid
        w*=2; depth+=1
    ests.append(est); depths.append(depth)
e=np.array(ests)
print(sys.argv[1:], 'tree size est %.3g (log10 median %.2f, max %.3g) mean depth %.1f maxdepth %d'%(e.mean(), np.median(np.log10(e)), e.max(), np.mean(depths), max(depths)), flush=True)

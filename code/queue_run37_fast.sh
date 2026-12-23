#!/bin/bash
# (fast variant: bb_general_fast.py, stop file STOP_FAST) f(3,7) at the exact value: work queue over the 64 root boxes (atomic mkdir claims), one bb_general.py run per root
# at target G0 = 0.70181463472205 (>= g*), RELAX=rlt SPLIT=gap, root U11 >= 3/8, local balls R_LOC = 0.0094
# (lemma v2 proved for R = 0.0095). Each finished root is re-checked at once with verify_general.py (R = 0.0095)
# and its sha256 recorded. A root whose pkl already exists in RUNDIR (e.g. a symlink to an earlier run at the same
# target) is only verified. No new root is started after DEADLINE_START (epoch s); each bb run gets the time limit
# DEADLINE_END - now (a timed-out root is recorded as incomplete).
# Usage: RUNDIR=... ORDER="..." DEADLINE_START=... DEADLINE_END=... queue_run37_exact.sh
C=$(dirname $(readlink -f $0))
mkdir -p $RUNDIR/claims
for k in ${ORDER:-$(seq 0 63)}; do
  mkdir $RUNDIR/claims/$k 2>/dev/null || continue
  now=$(date +%s)
  if [ -e $RUNDIR/STOP_FAST ] || [ $now -ge $DEADLINE_START ]; then rmdir $RUNDIR/claims/$k; exit 0; fi
  pkl=$RUNDIR/root${k}_w0.pkl
  if [ ! -e $pkl ]; then
    tl=$(( DEADLINE_END - now ))
    echo "start $(date -u +%FT%TZ)" > $RUNDIR/root$k.times
    RELAX=rlt SPLIT=gap OMP_NUM_THREADS=1 python3 $C/bb_general_fast.py 3 7 0.70181463472205 3/8 0.0094 0 1 \
        $RUNDIR/root$k $tl $k > $RUNDIR/root$k.log 2>&1
    echo "end $(date -u +%FT%TZ)" >> $RUNDIR/root$k.times
  fi
  if grep -q '"timed_out": false' $RUNDIR/root$k.log 2>/dev/null || [ -L $pkl ]; then
    OMP_NUM_THREADS=1 python3 $C/verify_general.py 0.0095 $pkl > $RUNDIR/root$k.verify.log 2>&1
    sha256sum $(readlink -f $pkl) > $RUNDIR/root$k.sha256
  fi
  echo done > $RUNDIR/root$k.finished
done

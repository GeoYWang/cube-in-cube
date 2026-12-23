#!/bin/bash
# (copy of queue46.sh with MN="m n") work queue over the 64 root boxes of bb46.root_box (atomic mkdir claims), one bb46.py run per root at
# target $TARGET (RELAX=$RELAX, SPLIT=gap, local balls R_LOC=$RLOC, lemma radius $RLEM). Each finished root is re-checked
# at once with verify46.py and its sha256 recorded. No new root after DEADLINE_START (epoch s); each run gets the time
# limit DEADLINE_END - now (a timed-out root is recorded as incomplete).
# Usage: RUNDIR=... TARGET=... RELAX=rlt2 RLOC=0 RLEM=0 ORDER="..." DEADLINE_START=... DEADLINE_END=... queue46.sh
C=$(dirname $(readlink -f $0))
mkdir -p $RUNDIR/claims
for k in ${ORDER:-$(seq 0 63)}; do
  mkdir $RUNDIR/claims/$k 2>/dev/null || continue
  now=$(date +%s)
  if [ -e $RUNDIR/STOP ] || [ $now -ge $DEADLINE_START ]; then rmdir $RUNDIR/claims/$k; exit 0; fi
  pkl=$RUNDIR/root${k}_w0.pkl
  tl=$(( DEADLINE_END - now ))
  echo "start $(date -u +%FT%TZ)" > $RUNDIR/root$k.times
  RELAX=$RELAX SPLIT=gap OMP_NUM_THREADS=1 python3 $C/bb46.py $MN $TARGET $RLOC $RUNDIR/root$k $tl $k > $RUNDIR/root$k.log 2>&1
  echo "end $(date -u +%FT%TZ)" >> $RUNDIR/root$k.times
  if grep -q '"timed_out": false' $RUNDIR/root$k.log 2>/dev/null; then
    OMP_NUM_THREADS=1 python3 $C/verify46.py $RLEM $pkl > $RUNDIR/root$k.verify.log 2>&1
    sha256sum $pkl > $RUNDIR/root$k.sha256
  fi
  echo done > $RUNDIR/root$k.finished
done

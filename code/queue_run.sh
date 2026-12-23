#!/bin/bash
# Dynamic load balancing over the 64 root boxes: each worker claims the next unclaimed root (atomic mkdir)
# and runs bb_general.py on it alone (one pkl + log per root).
# Usage: queue_run.sh RUNDIR m n target lo0 R_LOC  [env RELAX, SPLIT passed through; env ORDER = root order]
RUNDIR=$1; shift
mkdir -p $RUNDIR/claims
C=$(dirname $0)/bb_general.py
for k in ${ORDER:-$(seq 0 63)}; do
  if mkdir $RUNDIR/claims/$k 2>/dev/null; then
    [ -e $RUNDIR/STOP ] && { rmdir $RUNDIR/claims/$k; exit 0; }
    OMP_NUM_THREADS=1 python3 $C $1 $2 $3 $4 $5 0 1 $RUNDIR/root$k 1e9 $k > $RUNDIR/root$k.log 2>&1
  fi
done

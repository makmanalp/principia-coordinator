#!/bin/sh
# $1 = list of classes ; bottom (self only, eventual) then flat (all six equal, eventual)
cd <repo>/work/price-game-dunce4
for c in $1; do
  dv=$(python3 -c "CL=['o1','o3','o4','o5','o26','o25'];print(','.join('0' if x=='$c' else '-' for x in CL))")
  python3 pg.py $c "$dv" 24 2 11 30000 14 110 bot_$c.out 2>>err.log
  python3 pg.py $c "0,0,0,0,0,0" 24 2 11 30000 14 110 flat_$c.out 2>>err.log
done
echo done > runB_$2.flag

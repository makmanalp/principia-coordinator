#!/bin/sh
# Regenerates lab_*.out (lab.c compiled to $LAB). ~15 min on one core.
LAB=${LAB:-<scratch>/Pandoro259/lab}
for lab in hit5 stay m3; do for k in 24 30 36 42 48; do
  $LAB $lab $k 18 1200 $k > work/m-8c878ae53ff9/lab_${lab}_k$k.out
done; done

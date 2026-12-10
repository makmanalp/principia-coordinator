#!/bin/zsh
# Finish the A = 1 (E = 3) cover search started by Lamebrain. Run: zsh finish_E3.sh
# Needs: branch 2 finished (cover_E3_b2.out non-empty) and branch 1 covered, either by b1 alone
# (cover_E3_b1.out non-empty) or by b1 up to its first line with r = 25 mod 27 plus the sub-run r25 (cover_E3_r25.out non-empty).
S=/private/tmp/claude-501/s/990722999094/scratchpad
W=<repo>/work/deep-slice-small-A
cd $S || exit 1
[ -s cover_E3_b2.out ] || { echo "branch 2 still running"; exit 1; }
cat cover_E3_b2.out cover_E3_b2.err
if [ -s cover_E3_b1.out ]; then cp cert_E3_b1.txt cert_E3_branch1.txt; cat cover_E3_b1.out cover_E3_b1.err
elif [ -s cover_E3_r25.out ] && awk '$2%27==25{f=1} END{exit !f}' cert_E3_b1.txt; then
  pkill -f "coverb 3 30 300000 cert_E3_b1"; awk 'NF==4 && $2%27!=25' cert_E3_b1.txt > cert_E3_branch1.txt; cat cert_E3_r25.txt >> cert_E3_branch1.txt; cat cover_E3_r25.out cover_E3_r25.err
else echo "branch 1 not covered yet"; exit 1; fi
python3 -I $W/verify_branch.py cert_E3_b2.txt 3 2 && python3 -I $W/verify_branch.py cert_E3_branch1.txt 3 1
wc -l cert_E3_b2.txt cert_E3_branch1.txt; shasum -a 256 cert_E3_b2.txt cert_E3_branch1.txt

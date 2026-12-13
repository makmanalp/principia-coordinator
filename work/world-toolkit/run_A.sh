#!/bin/sh
# usage: run_A.sh PART   (component test vs truth test on used pools of closed forests; pools are derived data, see NOTE.md)
cd "$(dirname "$0")"
WORLDS=-1,5,13,233,269,295,431,499,-139,-485
case $1 in
 k18)  python3 -I comp_cert.py pools/k18_used817.tsv 12795861003431698 "2^29*3^16" $WORLDS 150 --json logs/A_k18.json ;;
 r201) python3 -I comp_cert.py pools/R201_BAplus_used1040.tsv 4275050294570770 10820843684757504 $WORLDS 150 --json logs/A_r201.json ;;
 r329) python3 -I comp_cert.py pools/R329_BA_used1438.tsv 6980261215760146 10820843684757504 $WORLDS 150 --json logs/A_r329.json ;;
 k24)  python3 -I comp_cert.py "$2" 2366899515154 7044820107264 -1,5,499 8 --shuffles 2 --sizes 1,4,16,64,256,1024,4096,16384 --tag k24_used92283 --json logs/A_k24.json ;;
esac

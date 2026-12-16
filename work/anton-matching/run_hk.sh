#!/bin/bash
# usage: run_hk.sh q lg   (Hopcroft-Karp families, explicit edges)
q=$1; lg=$2
for spec in "0 1" "0 2" "0 4" "0 16" "1 2" "1 4" "1 16" "2 0" "3 0" "4 2" "5 1" "5 4"; do ./fast $q $lg hk $spec | cut -c1-230; done

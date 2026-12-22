#!/bin/sh
P=<home>/lean/collatz-local
LP="$P/ledger/build"
for d in $P/.lake/packages/*; do LP="$LP:$d/.lake/build/lib/lean"; done
LP="$LP:$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean"
LEAN_PATH=$LP /usr/bin/time -l $HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean "$1" 2>&1 | grep -v "^ *[0-9]* *\(page\|block\|vol\|invol\|signals\|messages\|swaps\|instructions\|cycles\|average\|involuntary\)" 

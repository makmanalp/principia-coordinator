#!/bin/sh
# Field-by-field: ref.py vs tail.c (all fields but steps). Worlds: 3x+13, 3x+5077565, 3x+1, (65,41).
set -e
cd "$(dirname "$0")"
chk() { python3 -I ref.py "$1" "$2" "$3" "$4" | awk '{print $1,$2,$3,$4,$5,$6}' > /tmp/p206_r.$$;
        ./tail "$1" "$2" range "$3" "$4" | awk '{print $1,$2,$3,$4,$5,$6}' > /tmp/p206_c.$$;
        if cmp -s /tmp/p206_r.$$ /tmp/p206_c.$$; then echo "MATCH d=$1 $2 [$3,$4] $(wc -l < /tmp/p206_c.$$) starts";
        else echo "DIFF d=$1 $2 [$3,$4]"; diff /tmp/p206_r.$$ /tmp/p206_c.$$ | head; fi; rm -f /tmp/p206_r.$$ /tmp/p206_c.$$; }
chk 13 full 1 5000
chk 13 term 1 5000
chk 5077565 full 1 3001
chk 5077565 term 1 3001
chk 1 full 1 3001
chk 420491770248316829 full 1 45
chk 420491770248316829 term 1 45
chk 420491770248316829 full 364625035073295549935 364625035073295549935

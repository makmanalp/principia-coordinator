seen=""; queue="Collatz/Community/Ledger/ThreeDeepDropRank"; n=0
while [ -n "$queue" ] && [ $n -lt 40 ]; do
  cur=${queue%% *}; if [ "$cur" = "$queue" ]; then queue=""; else queue=${queue#* }; fi
  case " $seen " in *" $cur "*) continue;; esac
  seen="$seen $cur"; n=$((n+1))
  out="deps/$(echo $cur | tr / _).lean"
  curl -s "https://principia-math.com/api/collatz/file?path=$cur.lean&raw=1" -o "$out"
  if grep -qE "def oddc|theorem affine_run" "$out"; then echo "FOUND $cur"; grep -nE "def oddc|theorem affine_run" "$out"; fi
  for i in $(grep -E "^import Collatz" "$out" | awk '{print $2}' | tr . /); do queue="$queue $i"; done
  queue=$(echo $queue)
done
echo $n

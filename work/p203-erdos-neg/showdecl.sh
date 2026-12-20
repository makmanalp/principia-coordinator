#!/bin/sh
# print the text of named declarations from touch2.tsv (name suffix match)
for n in "$@"; do
  awk -F'\t' -v n="$n" '$1 ~ ("\\." n "$") || $1==n {print $3, $4, $5, $1}' <repo>/work/p203-erdos-neg/touch2.tsv | while read sha line len q; do
    echo "=== $q (L$line)"; sed -n "${line},$((line+len-1))p" <repo>/log/lean_cache/files/$sha.lean
  done
done

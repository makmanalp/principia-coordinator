#!/bin/sh
# Pandoro344 control batch for part 19
cd "$(dirname "$0")"
for n in 2 3; do for xf in 0.2 0.35; do python3 -I control19.py 13 8 $n $xf 21203 1631 3262; done; done
for n in 1 2 3; do python3 -I control19.py 8 5 $n 0.2 5 7 11 13 17 19 23 25 29 31 35 37 41 43 47 49 53 55 59 61 65 67 71 73 77 79 83 85 89 91 95 97 101 103 107 109 113 115 119 121 125 127 131 133 137 139 143 145 149 151 155 157 161 163 167 169 173 175 179 181 185 187 191 193 197 199 233 247 269 299 325 377; done
for n in 3 4; do python3 -I control19.py 8 5 $n 0.5 2428309; done

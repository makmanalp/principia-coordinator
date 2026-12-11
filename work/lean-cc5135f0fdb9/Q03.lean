import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 3 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q005 : Tree :=
    (.three (.three (.three (.leaf "aJbaJbbaaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABA")
    (.leaf
    "aJbaJbaJbaJbabaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABABABBBABBBAJbaJbabababaJbaJbaaabababababajAAAAAAAAAAABBABkABBABAJbaJbabaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbbaaabababababajAAAAAAAAAAABBkABBBBABkABABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABBkbaJbaJbbaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBBBkABABBBkbaJbaJbaJbbbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBABkABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBBBABABJbbaJbabaJbaJbaJbbbaaabababababajAAAAAAAAAAABBkABBBBBkABABBBkABJbaJbaJbabbbaJbabaJbaJbabaabababababajAAAAAAAAAAABABBBkABBkABABBBkABBAJbaJbabaJbbababaJbaJaabababababajAAAAAAAAAAABBBkABABBkABBkABBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbabaJbaJbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "BaJbaJbabbaJbbaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABkA") (.leaf
    "aJbabaJbabbbbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbabaJbbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABkABBJbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABkA"))
    (.leaf
    "aJbaJbaJbaJbabaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBkbbbb"))))
    (.three (.leaf
    "aJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkbbaJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABA")
    (.leaf
    "aJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkbaJbaJbaJbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABBkABA")
    (.leaf
    "aJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBAJbaJbaJbaJbaJbaJbbbabababaJaabababababajAAAAAAAAAAABBBABBkABBBkABkABBABABAJbaJbabbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABkABBaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf
    "BaJbaJbabbaJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABABBkbaJbabaJbbabaJbaJbbaabababababajAAAAAAAAAAABkABBkABBABkABABBkABA")
    (.leaf
    "aJbaJbbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbaJbbaJbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABkABBkABBABBaJbaJbabaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkABkA"))
    (.leaf
    "aJbaJbaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBBkbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABA")
    (.leaf
    "BaJbaJbabaJbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkABkABBBkbaJbaJbaJbaabababababajAAAAAAAAAAA")))
    (.three (.three (.three (.three (.three (.leaf
    "aJbaJbbabaJbabaJbbaJbaabababababajAAAAAAAAAAABABABA") (.leaf
    "aJbabaJbabbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbbaJbaJbbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABkABkAbb")) (.leaf
    "aJbaJbbaJbbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbabbaaabababababajAAAAAAAAAAABBkABkABBBABBABBkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbabaJbabaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAb") (.leaf
    "aJbaJbaJbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBBBABJbaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbbb") (.leaf
    "aJbabaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")) (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBBABABaJbaJbababbbaJbaJaabababababajAAAAAAAAAAABBBkABBABABBBkABBkABBJbbbaJbaJbbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBBBJbbbbaabababababajAAAAAAAAAAABk")
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABBkABBBBJbbbbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBABBkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABA") (.leaf
    "BaJbaJbabaJbaJbababaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBkABABk"))
    (.three (.leaf "aJbaJbbaJbbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBABkA") (.leaf
    "aJbaJbaJbaJbababaJbaaabababababajAAAAAAAAAAABBABkABABBBkABA"))) (.three (.three (.three (.three
    (.leaf "aJbabaJbaJbbbbabaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbaJbaJbaJbbabaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABABkABkABkbb") (.leaf
    "BaJbaJbabbabaJbbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABABBaJbaJbaaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbaJbaJbabaJbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBABBBkABBBBkbbbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBkABkABBJbbbaJbbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbabbabaJbaJaabababababajAAAAAAAAAAABBBkABABABBBBABABBBBaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABA"))
    (.three (.leaf
    "aJbaJbaJbaJbabaJbbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABkABBABABBJbbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkABBBBkABABaJbaJbababbbaJbbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBBkABBkABkABBJbbbabbaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbbabaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABBkABkABBkABBJbaJbaJbaJbbabbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAABABkA")
    (.leaf
    "aJbaJbaJbaJbabaJbbabbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABBABBBkbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABBkABkABBJbbbabbaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbabaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBkABkABBJbbbabbaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbbaJbbababaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbbaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbaJbbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBABBBkbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABA")
    (.leaf
    "BaJbaJbabbabaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBABBBJbbbaJbaJbaJbbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABkABBBkABkABBBkbbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABJbaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABABBkABkABk")
    (.leaf "aJbabaJbaJbbbaJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbabbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABA"))) (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAAb")
    (.leaf
    "BaJbaJbaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABABBBaJbaJbabaJbabbaJbababaJaabababababajAAAAAAAAAAABBBABBkABkABBkABBkABkABk")
    (.three (.three (.leaf
    "aJbaJbbabaJbabaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABBkABABA") (.leaf
    "BaJbaJbabbabaJbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABABkABBkABAJbaJbaJbbbbabaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABkA")
    (.leaf
    "aJbaJbaJbaJbababaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABkABJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBBBABaJaabababababajAAAAAAAAAAABBBkABBaJbaJbaJbbabaJbbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbabaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "aJbabaJbaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBkABABA"))) (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABA") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkABBBkABBaJbaJbaJbbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABkABkABBaJbaJbabaJbaJbbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkABABBkABkABk")))

theorem q005_valid : validTree 4096 [2049] q005 324 52 = true := by decide +kernel

def q006 : Tree :=
    (.three (.three (.three (.leaf
    "aJbaJbbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAbbb") (.three (.leaf
    "BaJbaJbaJbbaJbaJbabbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAABABABABkABA")
    (.leaf
    "aJbaJbbaJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBBkABABaJbaJbababbaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbaJbbabaJaabababababajAAAAAAAAAAA"))) (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABkABBBABABaJbaJbababbaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbabaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbaJbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABBBBkABABaJbaJbababbbabbbaJaabababababajAAAAAAAAAAABBBBABABABBBBABaJaabababababajAAAAAAAAAAA")))
    (.leaf
    "aJbabaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBABaJbaJbaJbaJbaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkABBaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABk"))
    (.three (.three (.three (.leaf "BaJbaJbaJbbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABkABA")
    (.leaf
    "aJbaJbbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABBABBJbbaJbaJbaJbbbbaJaabababababajAAAAAAAAAAABBBBkABkA")
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABBBABABBBkbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf "aJbabaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.leaf
    "aJbaJbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkbbbb") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABkABBkABkABBaJbaJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABkABA"))
    (.three (.three (.leaf "BaJbaJbabbaJbbaJbabaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbaJbaJbbbabaJbaJaabababababajAAAAAAAAAAABBBkABABkABBkABBABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbaJbaJbaJbaJbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABBABaJbaJbaJbbaJbabbabbaJaabababababajAAAAAAAAAAABBBBBABBABkABABkABk"))
    (.leaf
    "BaJbaJbabbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbabaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "BaJbaJbabbaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABkABBBAJbaJbaJbbaJbaJbbaabababababajAAAAAAAAAAABkA")
    (.leaf
    "aJbaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABk")
    (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBkABABBABBABBJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABk"))
    (.three (.three (.three (.three (.leaf
    "aJbaJbaJbaJbababaJbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABJbaabababababajAAAAAAAAAAABABkABBkABA")
    (.leaf "BaJbaJbabbabababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkA") (.leaf
    "BaJbaJbabbaJbbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkA")) (.leaf
    "BaJbaJbaJbbbaJbabbaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABA") (.leaf
    "aJbaJbbabaJbaaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABABBBkbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf "aJbaJbbaJbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabbaaabababababajAAAAAAAAAAABBkABkABBBABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABA") (.three (.leaf
    "aJbaJbbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbabbaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbabaJbaJbbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbabbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbabbaJbbaJbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABABABBBBkABkABA")))
    (.three (.three (.leaf "aJbaJbbaJbbabaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAb")
    (.three (.leaf
    "aJbaJbaJbaJbabaJbbabaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBkABBABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbaJbababbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABBABBkABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabaJbaJbababbaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBkABkABkABBBABkABA"))
    (.leaf
    "aJbaJbbaJbaJbaJbababaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbaJbaJbaJbbbaaabababababajAAAAAAAAAAABBkABBBBBkABkABA") (.leaf
    "aJbaJbbaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb"))) (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA")))

theorem q006_valid : validTree 4096 [2049] q006 324 160 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

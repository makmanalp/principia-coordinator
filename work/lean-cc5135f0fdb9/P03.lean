import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 3 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece007 : Tree :=
    (.three (.three (.three (.leaf
    "BaJbaJbaJbbbabbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABBBkABBkABBaJbaJbaJbbababaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk") (.leaf
    "aJbabbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABBBJbbbaJbaJbaJbbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABkABBBkABkA"))
    (.three (.leaf
    "aJbabbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABABBBAJbaJbababaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABABBkbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBAJbaJbabaJbaJbaJbaJbbaJbabaaabababababajAAAAAAAAAAABBABBABkABABABBBkABABBJbbaJbaJbaJbbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAABBBBABBBBJbbbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbaJbabbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABkABkABABBAJbaJbababaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABABBABaJbaJbababaJbbabaJbaJaabababababajAAAAAAAAAAABBBkABABABkABBBJbbaJbaJbaaabababababajAAAAAAAAAAABBABkA")
    (.leaf
    "aJbaJbaJbaJbabaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBBABABBBAJbaJbababaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf
    "BaJbaJbaJbbbaJbbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBABBkABBBaJbaJbabaJbabbaJbaaabababababajAAAAAAAAAAABBABABBABBABABJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABkAb")
    (.leaf "aJbabaJbaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkABk") (.leaf
    "aJbabbabaJbbaJbaJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBkABBBaJbaJbaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAAb")
    (.leaf
    "BaJbaJbabbaJbaJbbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABABBkABkABBkbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAABABk")))
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABAJbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABkABABBBaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbaJbaJbaJbaJbbaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABkABkABBkABkA") (.leaf
    "aJbabaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkA") (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkABkABBABkABABBBBJbbbbbaJbaJbaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABkABABBBBJbbbbbaJbaJbaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABBkbaJbaJbbaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBBBkABABBBkbaJbaJbaJbbbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBABkABABBBBJbbbbbaJbaJbaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf "aJbabaJbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkABkA") (.three (.leaf
    "BaJbaJbabaJbaJbaJbbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABkABBABkABABBaJbaJbaJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBkABBBBBBJbbbbbbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABA")
    (.leaf
    "BaJbaJbaJbbbaJbbbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBBBAJaabababababajAAAAAAAAAAABBBkABBkbaJbaJbbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABABBaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABABaJbaJbababbaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbaJbababaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABBBkABBkbaJbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA")))
    (.three (.leaf "aJbaJbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkA") (.leaf
    "aJbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbbbaJbabaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABABBBBJbaJbaJbabaJbaJbbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABBABkABkA")
    (.leaf
    "aJbaJbaJbaJbaJbbabbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABBABBaJbaJbabaJbababaabababababajAAAAAAAAAAABABBBBABBABBkABABkABBJbbbaJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbabababaabababababajAAAAAAAAAAABABBBBkABABBkABBBBJbbbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkbb")))))

theorem piece007_valid : validTree 4096 [2049] piece007 972 796 = true := by decide +kernel

def piece008 : Tree :=
    (.three (.three (.three (.leaf
    "aJbaJbaJbaJbabaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkABkA")
    (.leaf "BaJbaJbabbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAAb") (.three
    (.leaf "BaJbaJbabaJbaJbabbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABkA") (.leaf
    "BaJbaJbabbaJbaJbbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBABaJaabababababajAAAAAAAAAAAb") (.leaf
    "aJbaJbbaJbaJbaJbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBBBBABBJbbaabababababajAAAAAAAAAAAb"))) (.leaf
    "aJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBAJbaJbabaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABBABBBBaJbaJbaJbbabaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBkABkABkAb")
    (.leaf
    "BaJbaJbabaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBABBBBBkbbaJbaJbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBkABBJbbaabababababajAAAAAAAAAAA"))
    (.three (.three (.three (.leaf
    "aJbabbaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABaJbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBBaJbaJbabaJbaJbbaabababababajAAAAAAAAAAABkABBkABBABBABABkA")
    (.three (.leaf
    "BaJbaJbaJbbbabbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAABBkA")
    (.leaf "aJbabbabaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbaJbabbababaJbaJbaaabababababajAAAAAAAAAAABBABkABBABkABABkABA")) (.leaf
    "aJbaJbbaJbaJbaJbbbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBABBkABBABBaJbaJbabaJbabaJbbbaaabababababajAAAAAAAAAAABBkABBBBBBBBABBBJbbbaabababababajAAAAAAAAAAABkAbabbabbb"))
    (.leaf "BaJbaJbaJbbaJbaJbababaaabababababajAAAAAAAAAAABBABBkABkABA") (.leaf
    "BaJbaJbaJbaJbaJbaJbbabaJbbaaabababababajAAAAAAAAAAABBkABABkABABkABA")) (.three (.leaf
    "aJbaJbbaJbaJbabbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBBABBJbbaabababababajAAAAAAAAAAABA")
    (.leaf
    "aJbaJbaJbaJbabaJbaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBABBBkABJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkAbabbb")
    (.leaf "aJbabbabaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbbb")) (.three (.leaf
    "aJbabbaJbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABkABA")
    (.leaf "aJbabaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA"))) (.three (.leaf
    "aJbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkbb") (.leaf
    "aJbaJbaJbaJbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBABBBJbbbaabababababajAAAAAAAAAAABkABkA") (.leaf
    "aJbaJbbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBBABJbaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABABaJbaJbaJbaJbaJbaJbbbbbaJaabababababajAAAAAAAAAAABBBBkABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABBBABABaJbaJbabaJbbbbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBBABJbaabababababajAAAAAAAAAAA")))

theorem piece008_valid : validTree 4096 [2049] piece008 972 256 = true := by decide +kernel

def piece009 : Tree :=
    (.three (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABABBBBBkbbbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBBABBBBJbbbbaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbabaJbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbbaJbbbaJbaaabababababajAAAAAAAAAAABBABABkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbaJbaJbbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABBABkABBABABkABkAbababaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbabbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABk")) (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABABABBBBBABBBBJbbbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAA") (.three
    (.leaf "aJbabbaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABkABkA") (.leaf
    "BaJbaJbabbaJbaJbbaJbbabaJbaJaabababababajAAAAAAAAAAABBBkABABABABBBBBABBBBJbbbbaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbabaJbaJbabbabaJbaJaabababababajAAAAAAAAAAABBBkABABABBBBBABBBBJbbbbaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "BaJbaJbabbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBBABBJbbbaJbabababbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkABkABBBBkABBkABBaJbaJbabaJbabaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABBkABkABBABBJbbbaJbabaJbaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABkABABJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABBaJbaJbabaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABkABkABBaJbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBABJbaJbaJbabbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABABkABBk")
    (.three (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABkABBaJbaJbabaJbaaabababababajAAAAAAAAAAABBABk")
    (.leaf "aJbabaJbaJbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABkABJbbaaabababababajAAAAAAAAAAAb")
    (.leaf
    "aJbaJbaJbaJbaJbbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBABBBkbbaJbabaJbaJbbaabababababajAAAAAAAAAAABkABBkABBABBkABBBABBkABBaJbaJbaJbbababaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABBBkbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbaJbbaJbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBBBkABABJbbaJbabbaJbabbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBkABBABkABABaJbaJbabaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkABkA"))
    (.three (.leaf
    "aJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBaJbaJbaJbbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABkABBBBJbbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbabaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABkA") (.leaf
    "aJbaJbbaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABABBABBkbaJbabaJbaJbbbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABBkABBABBBaJbaJbabaJbaJbbbaaabababababajAAAAAAAAAAABBkABBBBBAJaabababababajAAAAAAAAAAABBBABBkbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf
    "aJbabaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBkbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA"))
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABkABkABBBJbbbbbaJbaabababababajAAAAAAAAAAABABABBk")))

theorem piece009_valid : validTree 4096 [2049] piece009 972 580 = true := by decide +kernel

def piece010 : Tree :=
    (.three (.leaf "BaJbaJbaJbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBAJaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbabbaJbaJaabababababajAAAAAAAAAAA") (.leaf "BaJbaJbaJbbbabaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABkABJbbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBkABBBBJbbbbaabababababajAAAAAAAAAAA"))
    (.three (.three (.three (.leaf
    "aJbabaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABBBBABJbbaJbabaJbbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBAJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBAJaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "BaJbaJbabaJbaJbabbabababaJaabababababajAAAAAAAAAAABBBABBkABBBBBBBBkABBBBJbbbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbabaJbbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBBkABBABBABkABABBJbbbaJbaJbbabbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbabbaJbbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBBBAJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbaJbaJbabababaJbaaabababababajAAAAAAAAAAABBABkABABBBBBBBBkABBBBJbbbbaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbaJbabaJbbaJbaabababababajAAAAAAAAAAABABABk"))) (.three (.three (.leaf
    "aJbaJbaJbaJbaJbbabbabaJbaJaabababababajAAAAAAAAAAABBBkABABABBABBABABBBAJbaJbabababbabaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf "BaJbaJbabaJbaJbaJbbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABkABkABBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabbaJbaJbbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABBABBJbbaJbaJbaJbbbbaJaabababababajAAAAAAAAAAABBBBkABkABBBBBBBBkABBBBJbbbbaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf
    "aJbaJbbbaJbaJbaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABBBBkABABaJbaJbababbbabbbaJaabababababajAAAAAAAAAAABBBBABABABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbaJbababaJbabaaabababababajAAAAAAAAAAABBABBABBBBBBBABBBBJbbbbaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbabaJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBkABBABBBBABABaJbaJbababbbaJbaJaabababababajAAAAAAAAAAABBBkbaJbaJbaJbaabababababajAAAAAAAAAAABABkA"))
    (.leaf "BaJbaJbabbaJbabaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBABABk")
    (.leaf "aJbaJbbbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBABBBBJbbbbaabababababajAAAAAAAAAAA")) (.leaf
    "aJbabaJbaJbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBABBBBABJbbaJbabaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBBaJbaJbabaJbaJbbaabababababajAAAAAAAAAAABkABBkABBABBABkABABBJbbbaJbabaJbaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBABBBkABBkbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBJbbaabababababajAAAAAAAAAAABkA")))

theorem piece010_valid : validTree 4096 [2049] piece010 972 904 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive

import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 2 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece003 : Tree :=
    (.three (.three (.three (.three (.leaf
    "aJbabaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBkABBaJbaJbaJbbabaJbbbaJaabababababajAAAAAAAAAAABBBBABBABkABkAb")
    (.leaf
    "aJbabaJbaJbaJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBkABABkABkabbaJbabaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABBJbbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBBJbaJbaJbabaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABBBBaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBJbbbbbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABkABA"))
    (.leaf "aJbaJbbbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBkABBJbbaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf "BaJbaJbaJbbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBkABkA") (.leaf
    "aJbaJbbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkbb") (.leaf
    "BaJbaJbabbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABBkABkA")) (.three (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBABkABJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBaJbaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABBkABkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBABkABABBJbbaJbaJbabbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABBBBBABBJbbaabababababajAAAAAAAAAAABkA")
    (.leaf "BaJbaJbabaJbaJbaJbbbaJbbaJaabababababajAAAAAAAAAAABBBBBBABBJbbaabababababajAAAAAAAAAAABk")) (.three
    (.leaf "BaJbaJbaJbbbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABBkABkA") (.leaf
    "aJbaJbaJbaJbabaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBJbaJbaJbaJbbabbaabababababajAAAAAAAAAAABkABBBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbabbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABBBJbbbbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBABBBJbaJbaJbaJbbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABABBABkA")
    (.leaf "aJbabaJbaJbabaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkA") (.leaf
    "BaJbaJbabbaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBABBkABkA")))) (.three (.three (.leaf
    "BaJbaJbabaJbaJbabbaJbaaabababababajAAAAAAAAAAABBABABBABBkABkA") (.leaf
    "BaJbaJbabaJbaJbaJbbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABABBBBJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkABkA")
    (.three (.leaf
    "aJbabbbaJbaJbaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABABABABkABABaJbaJbabaJbbabbbbabaJaabababababajAAAAAAAAAAABBBABkABBBABBBkABBkABJbbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAAb")
    (.leaf "aJbaJbaJbaJbaJbbaJbbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABBkABkABkA") (.leaf
    "aJbabaJbaJbaJbbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBBBABBBJbbbaabababababajAAAAAAAAAAABkA")))
    (.three (.three (.leaf
    "aJbaJbbaJbaJbabaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABkABkABBBBJbbbbbbaJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbaJbaJbbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABABBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbbaJbbaJbbabaJbaJaabababababajAAAAAAAAAAABBBkABABABABBBJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBkABkABkA"))
    (.three (.three (.leaf
    "aJbabaJbaJbaJbbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBABABBBBBBkABJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbaJbbabbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAABA") (.leaf
    "aJbabbaJbaJbaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABABBBBBBkABJbaabababababajAAAAAAAAAAA")) (.leaf
    "aJbabbaJbaJbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABABABBBBBkbbbb")
    (.leaf "aJbabaJbaJbabaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBBBBkbbbb")) (.leaf
    "BaJbaJbabbaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABkABABaJbaJbaJbbaJbaJbbabaabababababajAAAAAAAAAAABABBkABBABBkABkA"))
    (.leaf "BaJbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABkA"))) (.three (.leaf
    "BaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBJbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABA")
    (.three (.leaf "aJbaJbbaJbaJbaaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbbaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABABBABBBJbbbaJbaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABkABA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbaJbaJbababbaabababababajAAAAAAAAAAABkABBBkABBABBBBBkABkABABBJbbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA")
    (.three (.leaf "aJbabbbaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBABBBJbbaJbaJbabaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBkABBBkABBABkA")))
    (.three (.three (.leaf
    "BaJbaJbaJbbbabaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABABBABBBJbbbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkA")
    (.leaf "BaJbaJbaJbbbabaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbbabaJbaabababababajAAAAAAAAAAABABkABkABABABBBABkABABkA")) (.leaf
    "aJbabbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbaJbaJbbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBkABABBJbaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABA")
    (.leaf
    "aJbabaJbaJbabaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABABBABBBJbaJbaJbaJbaJbaJbababaJbaaabababababajAAAAAAAAAAABBABkABABBBkABkABBBBBBkbbaJbaJbaJbbabaJbabaabababababajAAAAAAAAAAABABBBkABkABBABBABkA")
    (.leaf
    "aJbaJbaJbaJbaJbbaJbbaJbbaaabababababajAAAAAAAAAAABBkABABBkABABABBJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkA"))))
    (.leaf "aJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")) (.three (.three (.leaf
    "BaJbaJbabaJbaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBABkABABBJbbaJbaJbabbabaabababababajAAAAAAAAAAABABBkA")
    (.leaf
    "BaJbaJbabbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABBkbaJbabaJbaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbabbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABBAJbaJbabaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbaJbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABBkABBaJbaJbabaJbabaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA")))
    (.leaf "BaJbaJbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAA") (.three
    (.leaf "aJbaJbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf "aJbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABk"))))

theorem piece003_valid : validTree 4096 [2049] piece003 324 220 = true := by decide +kernel

def piece004 : Tree :=
    (.three (.leaf "aJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "BaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkbbbbb") (.three (.leaf
    "BaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.three (.three (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBkABkA") (.leaf
    "BaJbaJbaJbbbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABBBBBBkbbbbb") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABABBkABkA"))
    (.leaf "BaJbaJbabbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA") (.three (.three (.leaf
    "BaJbaJbabbaJbabaJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABkABABkA") (.leaf
    "BaJbaJbaJbbbaJbbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABBkABkA")
    (.leaf
    "aJbaJbaJbaJbaJbbabbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBBBBABBBJbbbaabababababajAAAAAAAAAAABkABkA"))
    (.leaf "BaJbaJbabaJbaJbaJbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABBkABkA") (.leaf
    "aJbaJbaJbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBkbbb"))) (.leaf
    "aJbabaJaabababababajAAAAAAAAAAA")))

theorem piece004_valid : validTree 4096 [2049] piece004 324 40 = true := by decide +kernel

def piece005 : Tree :=
    (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBkABBaJbaJbaJbbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABBBkABBJbbbaJbabaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBBABaJaabababababajAAAAAAAAAAAbabbb")
    (.three (.leaf "aJbaJbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABkA") (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBkABBBBJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.three (.leaf
    "BaJbaJbabaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABBkABBaJbaJbaJbbaJbbaJbaJbbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABABkABkABBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABk")
    (.leaf "aJbaJbbaJbaJbabaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBBBJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")))
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkABABkABBBBABABJbaJbaJbaJbbbababaaabababababajAAAAAAAAAAABBABBkABBABkABABBJbbaJbaJbabbaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABABABkABkAbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbabbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBkABBBkABBAJbaJbaJbaJbaJbabbaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkABkABBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbaJbababbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBkABBABBBaJbaJbaJbbabaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBBABBABBkABBaJbaJbaJbbababbabbaabababababajAAAAAAAAAAABkABBBBBkbbb"))
    (.three (.leaf "BaJbaJbabbaJbaJbbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABk") (.leaf
    "aJbabbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABk") (.leaf
    "aJbaJbaJbaJbabaJbaJbbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABkABBkABBkABBABBBBJbaJbaJbaJbbaJbbabbaJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAABBBBkbbb")))
    (.leaf "aJbabaJbaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbaJbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAABBBkbbabb")))

theorem piece005_valid : validTree 4096 [2049] piece005 972 148 = true := by decide +kernel

def piece006 : Tree :=
    (.three (.three (.three (.leaf "aJbaJbaJbaJbaJbbabaabababababajAAAAAAAAAAABABBkA") (.leaf
    "aJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBJbaJbaJbaJbbabaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABkABkABBBBBBkbbbaJbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABABABBkbaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABBABJbbaJbababaJbaJbaabababababajAAAAAAAAAAABABkABBBkA"))
    (.leaf "aJbaJbaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABkA") (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBkABkABkABABaJbaJbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA"))
    (.three (.three (.leaf
    "BaJbaJbabbaJbabaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAABBkABBBBBABkABkA")
    (.leaf "BaJbaJbaJbbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABkABkA") (.leaf
    "aJbaJbbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABABBBkbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkbbb"))
    (.leaf
    "BaJbaJbabaJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBABAJbaJbabbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkABBkABBBkABBAJbaJbabaaabababababajAAAAAAAAAAA")
    (.three (.three (.leaf "aJbaJbbaJbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABkABBkABkA") (.leaf
    "BaJbaJbaJbbbabbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABkABkA") (.leaf
    "aJbabaJbaJbababaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbaJbaJbaJbaJbbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBkABBBABABBBkbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBJbbbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbbaJbaJbbbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbabaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABBBABABBBkbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBJbbbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbabaJbaJbabbaaabababababajAAAAAAAAAAABBkA"))) (.three (.leaf
    "BaJbaJbabbaJbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABABBBBJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkA")
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbababaJbaJbaabababababajAAAAAAAAAAABABkABBBkABABBkABBBkABBAJbaJbaJbaJbaJbabbaJbbaaabababababajAAAAAAAAAAABBkABABBABkABBkABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbaJbbbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "aJbaJbbbaJbaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBkABABABBaJbaJbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbaJbbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABkABABABABBaJbaJbaaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbaJbbaJbaJbabaJbaJbabaabababababajAAAAAAAAAAABABBBkABBkABABABBaJbaJbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbabaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbb")
    (.leaf
    "BaJbaJbaJbbaJbaJbabababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABBkABBBkbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABkABkA")))))

theorem piece006_valid : validTree 4096 [2049] piece006 972 472 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive

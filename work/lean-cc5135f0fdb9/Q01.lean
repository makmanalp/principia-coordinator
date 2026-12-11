import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 1 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q001 : Tree :=
    (.leaf "A")

theorem q001_valid : validTree 4096 [2049] q001 2 3 = true := by decide +kernel

def q002 : Tree :=
    (.three (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAABBBBkABkABBk")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABkA")
    (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBkABABBAJbaJbababaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBABkABJbbaaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbabaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBkABkA")
    (.leaf "BaJbaJbaJbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABkA")) (.three (.leaf
    "BaJbaJbabbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBkABkA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbaJbaJbababbbaJaabababababajAAAAAAAAAAABBBBABkABkABBBBAJaabababababajAAAAAAAAAAABBBBkABkA"))
    (.three (.leaf "BaJbaJbabbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBkABkA") (.leaf
    "BaJbaJbabaJbaJbaJbbbaJbaabababababajAAAAAAAAAAABABABBBBBBABJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABBABABkABJbbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABJbaabababababajAAAAAAAAAAA"))))
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABBkABBaJbaJbaJbaJbaJbababaJbaJbaaabababababajAAAAAAAAAAABBABkABBABkABBABBBkABBJbaJbaJbabaJbaJbbaJbbaabababababajAAAAAAAAAAABkABBABBBABBkABBABaJbaJbabababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABABBaJbaJbabaJbabababbaJaabababababajAAAAAAAAAAABBBBBkABBBBJbbbbaabababababajAAAAAAAAAAABkABABBkA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBkbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABkA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABABABABaJbaJbababbaJbbabaJaabababababajAAAAAAAAAAABBBABABBBBABkABBJbbbaJbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBkABJbbaJbaJbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBJbbaabababababajAAAAAAAAAAABkA"))
    (.three (.leaf "aJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBBkbbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABkABBABJbbaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.three (.leaf "aJbaJbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABk") (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbababaJbaaabababababajAAAAAAAAAAABBABkABABBBkABkABBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBABkA") (.three (.leaf
    "aJbaJbbbaJbaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABABABBkABkABJbbaJbbbababaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabbaJbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbaJbabbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")))
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABkABABBJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA"))))

theorem q002_valid : validTree 4096 [2049] q002 324 4 = true := by decide +kernel

def q003 : Tree :=
    (.three (.three (.three (.leaf "aJbabbbbabbb") (.leaf
    "aJbaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA") (.leaf
    "BaJbaJbaJbbaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABkABABBJbbbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABkA") (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABABaJbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABkA"))
    (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABkABABBJbbaJbaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABABkA") (.leaf
    "BaJbaJbabbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABkA")) (.three (.leaf
    "aJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "BaJbaJbabaJbaJbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBkABABBABA")
    (.three (.leaf
    "aJbaJbaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkbb") (.leaf
    "aJbaJbaJbaJbabaJbaJbbaabababababajAAAAAAAAAAABkABBkA") (.three (.leaf
    "aJbaJbbaJbaJbaJbaJbaJbabaJbbaaabababababajAAAAAAAAAAABBkABABkABBkABBkABkA") (.leaf
    "aJbaJbaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBBkbbbbbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "aJbabaJbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkA")))) (.three (.three (.three
    (.leaf
    "aJbabbaJbaJbaJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBkABJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBAJaabababababajAAAAAAAAAAABBBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbabbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABkA") (.leaf
    "aJbabbbaJbaJbabaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbabbaJbaJbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbbbaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABkABBkABABBkABBaJbaJbaJbbabaJbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBkABBkABABBBJbbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABABkABJbbabaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbaJbbbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBkABABaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABABkABJbbabaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbaJbbaJbbabbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABABkABkABBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbbbaJbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbbaJbaJbaJbaJbbbbaJaabababababajAAAAAAAAAAABBBBkABkABBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbabaJbaJbabaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBBBBBBkABJbaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbaJbbbaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbabaJbbbaJaabababababajAAAAAAAAAAABBBBABBABkABkABkABABaJbaJbabaJbbaabababababajAAAAAAAAAAABA")
    (.leaf "BaJbaJbabbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBABkABABBJbbbaJbaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABABkA"))))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBBBkABABJbaJbaJbabbaJbabababbaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAABBBBABkABBkABBkABBaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABA")
    (.leaf "aJbabbbbbb") (.three (.leaf
    "aJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbaJbbbabaJbaJbaabababababajAAAAAAAAAAABABk") (.three (.leaf
    "aJbabbaJbaJbabaJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABkABBBBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbaJbbbaJbaJbaJbbaJbbaaabababababajAAAAAAAAAAABBkABABBk") (.leaf
    "aJbaJbbbbaJbaJbaJbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkABABBBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbabbaJbabbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbabaJbaJbbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABkABBABkABk") (.leaf
    "BaJbaJbabbaJbabaJbaJbabaJbababaaabababababajAAAAAAAAAAABBABBkABkABABBkABBABABABBBJbbbbaJbaJbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBABBBABABkABJbbabaJbbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABkABJbaJbaJbabaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABBBABkABkABkA")))
    (.three (.leaf "aJbabbaJbaJbabaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABk") (.leaf
    "BaJbaJbabaJbaJbaJbbbabaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABABBkABABABkA") (.leaf
    "aJbabaJbaJbaJbbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBkABBBkABABkABkAbabaJbbabaJaabababababajAAAAAAAAAAA")))
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBkABABABkA"))
    (.three (.three (.leaf
    "BaJbaJbabbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA")
    (.leaf "aJbaJbbbbaJbaJbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABABBaJbaJbaJbbababaJbaabababababajAAAAAAAAAAABABkA"))
    (.leaf "aJbabbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk") (.leaf
    "aJbabaJbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBBBkABJbaabababababajAAAAAAAAAAA")))))

theorem q003_valid : validTree 4096 [2049] q003 324 112 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

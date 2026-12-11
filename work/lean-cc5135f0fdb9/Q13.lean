import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 13 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q025 : Tree :=
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBaJbaJbabaJbabaJbaJbabaabababababajAAAAAAAAAAABABBBkABBkABABkABkA")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkA")
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABAJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbbabaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "aJbbaJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkA")) (.leaf
    "BaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBJbaJbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABBABBkABkABkabaJbabbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkA")
    (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBkABABAJbaJbaJbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABBkbaJbaJbbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBkABABBaJbaJbabaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBkABBBBBkABJbaJbaJbabbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABABABBkbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBJbbbbaaabababababajAAAAAAAAAAABBkABBk")))
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBABJbaJbaJbaJbbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABkABBBkABABBJbbbaJbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBkABAJbaJbaJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkABk")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkbaJbaJbaJbbaJbbaabababababajAAAAAAAAAAABkA")
    (.leaf "BaJbaJbabaJbbaaabababababajAAAAAAAAAAA")) (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbbabbaJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbabaJbaJbbaJaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABk")) (.leaf
    "BaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBaJbaJbabaJbaJbbaJbabaaabababababajAAAAAAAAAAABBABBABkABABABkABkA")
    (.leaf
    "BaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBaJbaJbaJbbaJbbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABkABBAJbaJbababaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBBBkbbbb")))
    (.three (.three (.three (.leaf
    "aJbaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBJbbaabababababajAAAAAAAAAAA") (.leaf
    "abaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbaJbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABBkABkABBBJbbbaJaabababababajAAAAAAAAAAA"))
    (.leaf "abaJbaJbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBkbbb")
    (.three (.three (.leaf "aJbbabaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkA") (.leaf
    "BaJbaJbabaJbbabaJbababbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBkABBABABBBBAJbaJbaJbbaJbaJbbbbbaJbaaabababababajAAAAAAAAAAABBABABABBABBBkABABBJbbbaJbabbaJbabaaabababababajAAAAAAAAAAABBABBABk")
    (.leaf
    "aJbbaJbbaJbbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "abaJbaJbaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkABABBk") (.leaf
    "aJbbaJbbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABA")) (.leaf
    "abaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA"))) (.three
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABkABBBkABABBJbbbaJbaJbbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABABBBBkABBBaJbaJbaJbbabaJbaJbbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkABABBkABABkABkA")
    (.leaf "aJbbabaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbbb") (.three (.leaf
    "aJbbabaJbabaJaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbaJbaJbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABBBBBkABABAJbaJbaJbbbaJbaJbabaJbbabbaJaabababababajAAAAAAAAAAABBBBBABBBJbbbaabababababajAAAAAAAAAAABkABkA")
    (.three (.three (.leaf "abaJbaJbaJbaJbaJbbabaJbbaaabababababajAAAAAAAAAAABBkABABkABA") (.leaf
    "abaJbaJbbaJbaJbababaaabababababajAAAAAAAAAAABBABBkA") (.leaf
    "BaJbaJbababaJbabbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABABABBBBkbbbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBABBBBkbbb"))
    (.leaf
    "aJbbaJbaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABBBBAJbaJbabaJbbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBAJaabababababajAAAAAAAAAAA"))))
    (.three (.leaf "aJbbaJbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "aJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA"))))

theorem q025_valid : validTree 4096 [2049] q025 324 260 = true := by decide +kernel

def q026 : Tree :=
    (.three (.three (.three (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkABABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBABABBBBkbbbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbabbaJbaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "abaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbabbaJbbabaJaabababababajAAAAAAAAAAABBBABABBBBABaJaabababababajAAAAAAAAAAABBBkbbbbb")
    (.leaf "abaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkbbbbb") (.leaf
    "aJbaJbaJbabaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABABABBABJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkbaJbaJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABkABk")))
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBABBaJbaJbaJbbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABBABBABJbaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.three (.three (.leaf
    "abaJbaJbaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBBkbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbabaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBABBBaJbaJbaJbbabaJbaJbbbaabababababajAAAAAAAAAAABkABkA"))
    (.leaf
    "abaJbaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkABABAJbaJbaJbbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABBBkbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABBaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAABBBkABBABBBaJbaJbaJbbabaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABABkABkA")))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkA")
    (.three (.leaf "BaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABA") (.leaf
    "BaJbaJbaJbaJbaJbabbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkABBBkABABaJbaJbabaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABBBkABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.leaf
    "BaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA"))
    (.three (.three (.leaf "aJbbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABA") (.leaf
    "abaJbaJbaJbaJbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABkABJbbaaabababababajAAAAAAAAAAABBkABABk")
    (.leaf "aJbbaJbaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkABk")) (.leaf
    "BaJbaJbabaJbbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBkABABaJbaJbababbbaJaabababababajAAAAAAAAAAABBBBABkABkA")))
    (.three (.three (.leaf
    "BaJbaJbabaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABkABJbbaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABk")) (.leaf
    "aJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk") (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "aJbbabbabbbb") (.leaf
    "aJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBaJbaJbabaJbaJbbbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABABAJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABkABkA"))))

theorem q026_valid : validTree 4096 [2049] q026 324 80 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

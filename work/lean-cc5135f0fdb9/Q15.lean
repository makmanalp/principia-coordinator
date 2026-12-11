import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 15 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q029 : Tree :=
    (.three (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "abaJbaJaabababababajAAAAAAAAAAA") (.three (.leaf "ababaJbaJbaJaabababababajAAAAAAAAAAA")
    (.three (.leaf "ababaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABk") (.leaf
    "BaJbaJbababaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABkABBkABBaJbaJbaaabababababajAAAAAAAAAAABBABAJbaJbaJbbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbabbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABABBBkABABABaJbaJbabaJbbbaJbaJbbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBkABBkABBBBABaJaabababababajAAAAAAAAAAAb"))
    (.leaf
    "BaJbaJbaJbbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkABBABAJbaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBABJbaabababababajAAAAAAAAAAA")))
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBABBBJbbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBABkABBBABBBkbbaJbabaJbaaabababababajAAAAAAAAAAABBABkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbabaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABkABkABBBJbbbbbaJbaabababababajAAAAAAAAAAABABABBkA")
    (.leaf "aJbbaJbaJbaJbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABkABBkA")) (.three
    (.leaf
    "abaJbaJbaJbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBABBABAJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBBBBABBBJbbbaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "BaJbaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf
    "aJbaJbaJbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAABk") (.leaf
    "aJbaJbaJbabbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbabbababaJaabababababajAAAAAAAAAAABBBABBABBBBBBkABJbaabababababajAAAAAAAAAAA") (.leaf
    "abaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABA") (.leaf
    "aJbaJbaJbaJbbbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBAJaabababababajAAAAAAAAAAA")))
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABBBBABaJaabababababajAAAAAAAAAAAb")
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkAb")
    (.leaf
    "BaJbaJbababaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBABBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf "abaJbaJbaJbabababaJaabababababajAAAAAAAAAAABBBABBkABBkA") (.leaf
    "aJbaJbaJbabbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABBBBABaJaabababababajAAAAAAAAAAAb")
    (.leaf
    "BaJbaJbababbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABBBBBBkABJbaabababababajAAAAAAAAAAA")))))
    (.three (.three (.three (.leaf
    "aJbaJbaJbabaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBBABaJaabababababajAAAAAAAAAAAb")
    (.leaf
    "BaJbaJbabaJbaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkABABBABAJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbaJbbaJbababbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABBBBABaJaabababababajAAAAAAAAAAABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbabbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABkA") (.leaf
    "abaJbbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBBBABJbaabababababajAAAAAAAAAAA")))
    (.leaf "aJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkbb") (.leaf
    "BaJbaJbababaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBBABJbaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkbbbbbbb") (.three (.three (.leaf
    "BaJbaJbababbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "ababaJbaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkABABkABJbaJbaJbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABBkA"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAABBBkABkABBBkABBABAJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbabaJbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkABBBkABBJbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbbbaJbbaJaabababababajAAAAAAAAAAABBBBBBABJbaabababababajAAAAAAAAAAABABABBBBBBBkABJbaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbababbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBBABJbaabababababajAAAAAAAAAAA"))))

theorem q029_valid : validTree 4096 [2049] q029 324 20 = true := by decide +kernel

def q030 : Tree :=
    (.three (.three (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBkABkABABJbaJbaJbaJbbaabababababajAAAAAAAAAAABkAb")
    (.three (.leaf "BaJbaJbabaJbbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkABBkABBBkA")
    (.leaf "abaJbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbabbbaJbaJaabababababajAAAAAAAAAAABBBkABBABABkABBABkABABJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkA"))
    (.three (.leaf "ababaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkA")
    (.leaf "BaJbaJbaJbaJbaJbaJbbbbaaabababababajAAAAAAAAAAABBkABBkABBkA"))) (.leaf
    "BaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkA") (.three (.leaf
    "aJbaJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBABJbbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBAJaabababababajAAAAAAAAAAABBBkA")
    (.three (.leaf
    "aJbbaJbabaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAABBk")
    (.leaf
    "aJbaJbaJbabaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBkbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABBBkA")
    (.leaf "BaJbaJbabaJbbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABBkABBBkA")) (.leaf
    "abaJbbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABBBBBkbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")))
    (.three (.three (.three (.three (.leaf
    "aJbbaJbabaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBkbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbabaJbaJbabaJbbaJbaabababababajAAAAAAAAAAABABABkABkABk") (.leaf
    "abaJbbaJbbaJbaJbaabababababajAAAAAAAAAAA")) (.three (.leaf
    "abaJbaJbaJbababbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBkABBABBBkA") (.leaf
    "aJbbaJbaJbbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABBBkABBaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbabaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBAJaabababababajAAAAAAAAAAABBBkABBBkA"))
    (.leaf
    "aJbbaJbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABBaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "abaJbaJbaJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbbaJbaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbaJbaJbabaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABJbaabababababajAAAAAAAAAAABABABBABABAJbaJbaJbbbbaJbbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBkABBkABkA")
    (.leaf
    "BaJbaJbababbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "BaJbaJbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAA") (.three
    (.leaf "abaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "BaJbaJbaJbaJbaJbabbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBkABBBBBABAJbaJbabbaJbabbaJaabababababajAAAAAAAAAAABBBBBkbbbaabababababajAAAAAAAAAAABA")
    (.leaf "aJbaJbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABkA")) (.leaf
    "aJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbbb")) (.three (.leaf
    "BaJbaJbaJbbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABBABAJbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkA")
    (.leaf "aJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkA") (.three (.leaf
    "abaJbbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbabbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABBBkABkABABABBJbbbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBkA")))) (.three (.leaf
    "BaJbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkA") (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABABABaJbaJbabaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAABkABBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.three (.three (.leaf
    "aJbaJbaJbabbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbaJbbbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBkABBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAAb")
    (.leaf
    "BaJbaJbabaJbbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAAb"))
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbabaJbaabababababajAAAAAAAAAAABABkABABBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAAb")
    (.leaf "abaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBkA")) (.leaf
    "aJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABJbbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBkA"))
    (.three (.three (.leaf
    "BaJbaJbaJbaJbaJbabbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABkABABBkABJbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABA")
    (.three (.leaf "abaJbbaJbaJbaJbabaabababababajAAAAAAAAAAA") (.leaf
    "ababaJbaJbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABkABBABAJbaJbaJbbbababaJbaJaabababababajAAAAAAAAAAABBBkABABBkABABkA")
    (.leaf "ababaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBkA")) (.leaf
    "ababaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABkABABABBJbbaJbaJbaJbbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBkABBBBJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABBBkA")
    (.leaf "BaJbaJbababaabababababajAAAAAAAAAAA"))))

theorem q030_valid : validTree 4096 [2049] q030 324 128 = true := by decide +kernel

def q031 : Tree :=
    (.three (.three (.three (.leaf "abaJbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkA") (.three (.leaf
    "abaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "BaJbaJbabaJbbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABABkABBBkA") (.leaf
    "BaJbaJbababbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABkABBBkA"))) (.leaf
    "aJbaJbaJbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkABBBkABBBJbbbaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbabaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABkABBBkA") (.leaf
    "BaJbaJbabaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABABABBJbbbaJbaJbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAABABABBBBABJbbaJbababaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABJbaJbaJbabaabababababajAAAAAAAAAAABABBBkA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABkABABABBJbbbaJbaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABABBBkbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBAJaabababababajAAAAAAAAAAA")))
    (.three (.three (.leaf
    "BaJbaJbababaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBBABJbaabababababajAAAAAAAAAAABABkABBBkA")
    (.leaf
    "BaJbaJbababbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABBABAJbaJbaJbbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBkABBBBJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk"))
    (.three (.leaf "aJbaJbaJbaJbbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbababaJaabababababajAAAAAAAAAAABBBABBkABkABBBkA") (.leaf
    "aJbaJbaJbabaJaabababababajAAAAAAAAAAAb")) (.leaf
    "BaJbaJbaJbbaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABkABABJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBkA"))
    (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABaJbaJbaJbbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABABABAJbaJbaJbbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABkABBBkA")
    (.leaf "aJbbaJbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBJbbaJbaJbaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABABkABkA")))

theorem q031_valid : validTree 4096 [2049] q031 324 236 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

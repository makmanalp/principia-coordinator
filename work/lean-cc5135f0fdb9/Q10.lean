import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 10 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q019 : Tree :=
    (.three (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkAb")
    (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABBJbbaabababababajAAAAAAAAAAABkABBABBkA")
    (.leaf
    "aJbababaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBBBBkABJbaabababababajAAAAAAAAAAABABk")))
    (.three (.three (.three (.leaf
    "BaJbaJbabbbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABABAJbaJbaJbbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABBBkABkABABk")
    (.leaf "aJbaJbbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkA") (.leaf
    "BaJbaJbabbbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABBkA")) (.leaf
    "aJbaJbbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABkA")
    (.leaf
    "aJbaJbbaJbabaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABkABBABBBABJbbaJbabaJbaabababababajAAAAAAAAAAABABkA"))
    (.leaf "aJbabaaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBkA") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBkA") (.leaf
    "BaJbaJbaJbbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABkABBkbaJbaJbaJbaaabababababajAAAAAAAAAAA")))
    (.three (.three (.leaf
    "aJbabaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBkABJbbaJbaJbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbabbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkA") (.leaf
    "BaJbaJbabbbbaJbabaJaabababababajAAAAAAAAAAA"))) (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABABJbbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABkA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABABABJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABABBaJbaJbaJbaJbaJbababbabaJaabababababajAAAAAAAAAAABBBABABkABBABkABABBaJbaJbaJbbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBJbbaabababababajAAAAAAAAAAABkA")))
    (.three (.three (.three (.leaf
    "BaJbaJbaJbbbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABkABABk") (.three (.leaf
    "BaJbaJbaJbbbbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABA") (.leaf
    "BaJbaJbabbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBABkABABk") (.three (.leaf
    "BaJbaJbabbbbaJbaJbbaJbaabababababajAAAAAAAAAAABA") (.leaf
    "aJbabaJbbababaJbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbaJbbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABABkABABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "aJbaJbbaJbaJbaJbaJbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABABBBkABBBJbbbbaJbababbaJaabababababajAAAAAAAAAAABBBBBkABBBABkABABk")
    (.leaf "aJbaJbaJbaJbabbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABBBABkABABk") (.leaf
    "BaJbaJbabbbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBABkABABk"))) (.three (.leaf
    "aJbabaJbbabaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbbaaabababababajAAAAAAAAAAABBkABABBkABBBABkABABk") (.three (.leaf
    "aJbabaJbbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "BaJbaJbaJbbbbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABBABAJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkbbbbbbaJbaJbaabababababajAAAAAAAAAAABABA")
    (.leaf "BaJbaJbaJbbbaJbaJbaJbbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBkABkABkABkA"))) (.leaf
    "aJbaJbbaJbaaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBABABJbbaJbabbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkABBkABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbabaJbaJbabaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "aJbaJbbaJbaJbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBkABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbababaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkbbbbbbb") (.three (.leaf
    "aJbaJbbaJbaJbbaJbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkABABBBkABBBABJbbaJbabababbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBABBABABkABBAJbaJbaJbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbababaJbababaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBBABkABABk")))
    (.leaf "BaJbaJbaJbbbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBABkABABk")) (.three
    (.three (.leaf
    "aJbabaJbbabaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBABBBBBABaJaabababababajAAAAAAAAAAABaJbaJbaJbbbaJbbaJbbaabababababajAAAAAAAAAAABkABBABBBBABkABABk")
    (.leaf
    "BaJbaJbabbbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABBABABkABBAJbaJbaJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBkA")) (.three (.three
    (.leaf
    "aJbabaJbbaJbaJbaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBBkABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbababaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABk") (.leaf
    "aJbabaJbbababaJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABkABBBkA")) (.three
    (.leaf "aJbababaJbabaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABkABBBkA") (.leaf
    "BaJbaJbaJbbbbaJbaJbababaaabababababajAAAAAAAAAAABBABBkABk") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbabaJbbaaabababababajAAAAAAAAAAABBkABABkABABk")) (.leaf
    "aJbaJbbaJbabaJbabaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABBABkABBBABBJbbaJbaJbabbbaJbaabababababajAAAAAAAAAAABABABBBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABaJbaJbaJbaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbaJbaJbabbaaabababababajAAAAAAAAAAABBk"))) (.three (.three (.leaf
    "BaJbaJbabbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABkABABk") (.leaf
    "aJbababaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk") (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBABaJaabababababajAAAAAAAAAAABBBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "aJbabaJbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkA")))) (.three (.leaf
    "BaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "aJbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbbaabababababajAAAAAAAAAAABkABBkABBABBABkABABk") (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkABBABkABABk"))
    (.three (.leaf "BaJbaJbaJbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBkA") (.three (.three (.leaf
    "BaJbaJbabbaJbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBkbbbb")
    (.three (.leaf "aJbababaJbabaJbbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbabbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABkABBBBABaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbaJbaJbaJbaJbaJbabbbaJbaabababababajAAAAAAAAAAABABABBBkABBBkABBkABAJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbaJbaJbabbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBJbbaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbababaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABABaJbaJbababbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBABkABBBBaJbaJbaJbbaJbbaJbbbbbaaabababababajAAAAAAAAAAABBkABBABABABBkABABaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBABkABABk")) (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABkABBBBBBABJbaabababababajAAAAAAAAAAABABk"))))

theorem q019_valid : validTree 4096 [2049] q019 324 316 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 2 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q004 : Tree :=
    (.three (.three (.three (.three (.leaf
    "aJbaJbaJbaJbaJbbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBBkABkABBaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.three (.leaf
    "BaJbaJbabaJbaJbabaJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBkABBABBBBJbbbaJbaJbaJbbabbbabaJaabababababajAAAAAAAAAAABBBABkABABkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbaJbababaJbabaaabababababajAAAAAAAAAAABBABBABBBBBBBABaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbababbaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBABaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbabaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABABBaJbaJbaJbbababaJbaJbabaabababababajAAAAAAAAAAABABBBkABBkABkABABkABBABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf
    "BaJbaJbabaJbaJbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBABBBBABJbbaJbabaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf
    "aJbabaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBkbaJbaJbabaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbabbaJbbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabbbaJbaabababababajAAAAAAAAAAABABABBBkABBBkABBkABAJbaJbabaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbabaJbbaaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbabaJbaJbabaJbbaJbaabababababajAAAAAAAAAAABABABkABkA")) (.leaf
    "aJbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABBaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABBBkABBaJbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABBBBABJbbaJbabaJbbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBBBBBAJaabababababajAAAAAAAAAAA")))
    (.three (.three (.leaf "aJbaJbbababaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbbabaJaabababababajAAAAAAAAAAABBBABABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBBABJbbaJbabaJbbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBBBBBABaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.three (.three (.leaf
    "aJbabaJbababaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABBABBkABkABBJbbbabbbbb") (.leaf
    "aJbabaJbabaJbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBABBkABkABBJbbbabbbbb") (.leaf
    "aJbabaJbaJbaJbaJbabaJbaJbababaaabababababajAAAAAAAAAAABBABBkABkABkABkABBBBBBkbbbbb")) (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBkABBBkABABkABkAbababaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbabbabaaabababababajAAAAAAAAAAABBABBBBBBBBBBAJaabababababajAAAAAAAAAAABaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBABABBBkABJbbaJbabaJbbbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBBBBABBJbbaabababababajAAAAAAAAAAABkAbabbbbb")
    (.leaf
    "aJbaJbbaJbaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBABBkABkABBJbbbabbbbb"))
    (.leaf
    "aJbaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.three (.leaf "aJbaJbbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA") (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABkABBBABJbaJbaJbabbbaJbaabababababajAAAAAAAAAAABABABBBkABBBAJbaJbaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABABBJbaJbaJbaJbbabaabababababajAAAAAAAAAAABABBkABBABkABk"))
    (.three (.three (.leaf "aJbabaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABA") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBkbaJbabaJbaJbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABkABABkABBBBJbbbbaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbababaJbaJbaaabababababajAAAAAAAAAAABBABkABBABkABBABBBAJbaJbabaJbaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbaJbbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABBBAJbaJbabaJbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbaJbbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBBBBBBABaJaabababababajAAAAAAAAAAAaJbabaJbbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABaJaabababababajAAAAAAAAAAABBBBkABABkABkabbaJbabaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABA")
    (.leaf "BaJbaJbaJbbbaJbaJbbaaabababababajAAAAAAAAAAABBkA")) (.leaf
    "aJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkbb")) (.leaf
    "BaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkA")) (.three (.three (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbabbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABkABBBBABBABkABk") (.leaf
    "BaJbaJbabbaJbbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBABBABkABk") (.leaf
    "aJbaJbbaJbbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABBABBBkbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABBABkABk"))
    (.leaf
    "BaJbaJbaJbbbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABBABkABk")
    (.leaf "BaJbaJbabbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBABkABk")) (.leaf
    "BaJbaJbaJbbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBABBABkABk")
    (.three (.leaf
    "BaJbaJbaJbbbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbabaJbaJbababaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBkABBJbbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbaJbbabbabaJbaabababababajAAAAAAAAAAABABkABkABkA") (.leaf
    "BaJbaJbaJbbbaJbabaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABBJbbaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbbaJbbaJbaJbaabababababajAAAAAAAAAAABA"))) (.leaf
    "aJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.three (.three (.leaf
    "aJbabaJbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBABBBkABBaJbaJbaJbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAAb")
    (.leaf "BaJbaJbaJbbaJbaJbabbaJbaabababababajAAAAAAAAAAABABABABBABBABkABk") (.three (.leaf
    "BaJbaJbabbaJbbaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABkABBAJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABkABk")
    (.leaf
    "aJbaJbaJbaJbabaJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkABBkbaJbabaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbababbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBABaJaabababababajAAAAAAAAAAA")))
    (.leaf "BaJbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABk") (.three (.leaf
    "aJbaJbbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkA") (.three
    (.leaf
    "aJbaJbbaJbaJbaJbabbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBJbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.leaf "aJbaJbaJbaJbababbbaJaabababababajAAAAAAAAAAABBBBABkABkA") (.leaf
    "aJbabaJbabaJbbaJbaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBABBABABBBkbaJbaJbabbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBAJaabababababajAAAAAAAAAAA")))))

theorem q004_valid : validTree 4096 [2049] q004 324 232 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

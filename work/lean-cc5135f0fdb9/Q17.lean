import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 17 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q034 : Tree :=
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABAJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBJbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkA")
    (.three (.three (.leaf
    "BaJbaJbababbaJbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.three (.leaf "BaJbaJbababbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABk") (.leaf
    "abababbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABBBABAJbaJbabaJbaJbabbaJbababaJaabababababajAAAAAAAAAAABBBABBkABkABBkABBABkABBkABk")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbabaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABBkABkABABBAJbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "abaJbaJbaJbabbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABkABA")
    (.three (.leaf "abababaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkA") (.leaf
    "BaJbaJbaJbaJbaJbaJbbbbbbaJbaaabababababajAAAAAAAAAAABBABABABBBkABkABk") (.leaf
    "ababaJbaJbaJbaJbbaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABkABkABBkbb")) (.leaf
    "BaJbaJbaJbbaJbabaJbaJbaJbababaJbaabababababajAAAAAAAAAAABABkABABABABBkABABBBBkbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")))
    (.leaf
    "BaJbaJbabaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBkbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.three (.leaf
    "BaJbaJbababaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBBkABkABBaJbaJbaJbbabbaJbaJbaabababababajAAAAAAAAAAABABkABBkA")
    (.three (.leaf "ababaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "BaJbaJbababbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABk") (.leaf
    "aJbbaJbaJbaJbaJbaJbbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBkABkABkABABBkA")) (.leaf
    "abaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkA"))) (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAA") (.three
    (.three (.leaf "abaJbaJbaJbabbbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbaJbaJbbaJbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBBBkABABBJbbbaJbabbaJbabbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBkABBABkABABaJbaJbabaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkA")
    (.leaf "abaJbbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkA")) (.leaf
    "BaJbaJbaJbaJbaJbabbbbaJaabababababajAAAAAAAAAAABBBBkABABkABk") (.three (.leaf
    "BaJbaJbabaJbbbaJbaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBkABABABBaJbaJbaaabababababajAAAAAAAAAAABBABkA")
    (.leaf "BaJbaJbabaJbbbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABkABk") (.leaf
    "aJbaJbaJbabbaJbabaaabababababajAAAAAAAAAAABBABBABkA"))) (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABkABBkABABaJbaJbababbaJbbabaJbabbaabababababajAAAAAAAAAAABkABBBABABABBkABBABJbbaJbaJbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABkABABkABA")))
    (.three (.three (.leaf "abaJbaJbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABA")
    (.three (.leaf "aJbbaJbabaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbbbabaJbaJaabababababajAAAAAAAAAAABBBkABABkABBk") (.leaf
    "aJbaJbaJbabaJbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABkABABBkABBaJbaJbaJbbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABkABBk"))
    (.leaf "aJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBk")) (.three (.three (.leaf
    "BaJbaJbababbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbaJbaJbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABBBkABkABA"))
    (.three (.three (.three (.leaf "abababaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBk") (.leaf
    "aJbbaJbaJbbbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBkABBk") (.leaf
    "BaJbaJbabaJbbbaJbabbaJbaaabababababajAAAAAAAAAAABBABABBABBBBkABBBABJbbaJbabababbaJaabababababajAAAAAAAAAAABBBBBkbbb"))
    (.leaf "aJbaJbaJbaJbaJbaJbabaJbababaaabababababajAAAAAAAAAAABBABBkABkABABBkABBkABBkA") (.leaf
    "aJbaJbaJbaJbbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAA")) (.leaf
    "abaJbbaJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "abaJbaJbaJbabaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBkABkABA") (.leaf
    "abaJbaJbaJbaJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBBkABkABA") (.leaf
    "aJbbaJbabbaJbaJbaabababababajAAAAAAAAAAA"))) (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBBJbbbbbbaabababababajAAAAAAAAAAABkA"))
    (.three (.leaf
    "BaJbaJbababaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA") (.three
    (.leaf
    "aJbaJbaJbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbbaJbaJbaJbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABABJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "ababaJbbaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.leaf
    "BaJbaJbaJbbaJbaJbbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBBBkbbbbb")
    (.leaf
    "BaJbaJbaJbbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBBBkbbbbb"))))
    (.three (.three (.leaf "abababbbabb") (.three (.leaf
    "aJbaJbaJbabbaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAABBkABBBBkbbb")
    (.leaf "abaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkbbb") (.leaf
    "aJbaJbaJbabaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBkABBkABBBJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkbbb"))
    (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBkABABBJbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABABBBJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk"))
    (.leaf "abababbbb") (.three (.three (.leaf "aJbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkA")
    (.leaf "abaJbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBkA") (.leaf
    "abababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk")) (.leaf
    "aJbaJbaJbabaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "BaJbaJbabaJbbaJbaJbaJbbbabaJaabababababajAAAAAAAAAAABBBABkABkABABBkABk") (.leaf
    "BaJbaJbabaJbbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBkABk") (.leaf "ababaJbbbbabbbb"))
    (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABABBAJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBBBABaJaabababababajAAAAAAAAAAAaJbabaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbaJbabaJbaJbaJbababaaabababababajAAAAAAAAAAABBABBkABkABkABABBkABk") (.leaf
    "BaJbaJbababbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBkABk")) (.three (.leaf
    "BaJbaJbababaJbaJbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAABBBkABBkABk")
    (.leaf "aJbbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABk") (.leaf
    "BaJbaJbababbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABkABBBJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkA"))))))

theorem q034_valid : validTree 4096 [2049] q034 324 272 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

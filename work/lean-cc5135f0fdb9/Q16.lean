import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 16 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q032 : Tree :=
    (.three (.three (.leaf "BaJbaJbababaJaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "aJbbaJbaJbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkABBBkA") (.three (.leaf
    "BaJbaJbabaJbbbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBABBkABABBJbbbaJbabbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.leaf
    "aJbbaJbaJbbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbaJbbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABABBaJbaJbabaJbaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBABBBBBBBABJbaabababababajAAAAAAAAAAABJbbaJbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBkABkABBJbbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbbaJbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "abaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.three (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBAJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABABABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf "ababaJbbaaabababababajAAAAAAAAAAA"))) (.leaf "abaJbbaJbaJbaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbbbaJaabababababajAAAAAAAAAAABBBBkABkABBBBBkABAJbaJbaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABkABBkA")
    (.three (.three (.leaf "ababaJbaJbaJbabaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbbbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBBBkbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBkbbbaJbaJbaJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbabbaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABkABBBkA")) (.leaf
    "BaJbaJbaJbaJbaJbabbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABkABBBBBkABAJbaJbaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABkABBkA")
    (.three (.three (.leaf "abababaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "ababaJbbaJbbaJbbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbababbabbaJbaJbaJbaabababababajAAAAAAAAAAABABkA")) (.leaf
    "aJbaJbaJbabaJbaJbabbaaabababababajAAAAAAAAAAABBkABkA") (.leaf
    "BaJbaJbaJbaJbaJbabbbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBABkABBaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkbb")))
    (.three (.leaf "BaJbaJbababbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABkA") (.leaf
    "ababaJbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBkABkABkABABBkABBaJbaJbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABBJbbbaJbababbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABAJbaJbaJbbbaaabababababajAAAAAAAAAAA"))))
    (.three (.leaf "aJbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkA") (.three (.leaf
    "aJbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbabaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBABaJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbabaJbaJbaJbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABBkABkABBBBBABAJbaJbaJbbbaJbbabaaabababababajAAAAAAAAAAABBABBBBkbbb")
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBABkABABkABJbbaJbbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbaJbaJbaJbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbaJbabbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBBBABkABBaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkA")))
    (.leaf
    "aJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBaJbaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBkA"))
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABkABBaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkA"))

theorem q032_valid : validTree 4096 [2049] q032 324 56 = true := by decide +kernel

def q033 : Tree :=
    (.three (.three (.three (.three (.leaf
    "aJbaJbaJbabaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABkABABBJbbaJbaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "aJbaJbaJbaJbbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABABkABBkA")) (.three (.leaf
    "BaJbaJbababbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABkA") (.three (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbbbaJbaaabababababajAAAAAAAAAAABBABABkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf
    "BaJbaJbababaJbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBBBABABkABJbbabaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbbbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBkABABaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABABkABJbbabaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbbaJbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBABkABBBBkbbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABABkABJbbabaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbababbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABABkABJbbabaaabababababajAAAAAAAAAAA")))
    (.leaf
    "BaJbaJbaJbbaJbabaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBkABkA"))
    (.three (.leaf
    "aJbbaJbaJbaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBkA")
    (.leaf
    "BaJbaJbabaJbbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf "aJbbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk"))) (.three (.leaf
    "BaJbaJbababaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABABBJbbaJbaJbaJbbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBkbbb")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABABaJbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABkABBkA")
    (.leaf
    "aJbbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABkABJbbaaabababababajAAAAAAAAAAABBkA"))
    (.three (.leaf "BaJbaJbaJbbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABkA") (.three
    (.leaf "abaJbbaJbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAbb") (.leaf
    "BaJbaJbabaJbbbaJbaaabababababajAAAAAAAAAAABBABABA") (.three (.leaf
    "BaJbaJbaJbbaJbababaJbabaabababababajAAAAAAAAAAABABBBkABABABBkA") (.leaf
    "ababaJbaJbaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABaJaabababababajAAAAAAAAAAAbb")
    (.leaf
    "BaJbaJbabaJbaJbaJbabaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBkABBBABBkABABBJbbbaJbabbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkA")))
    (.leaf
    "BaJbaJbaJbaJbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBBBkbaJbaJbaaabababababajAAAAAAAAAAA")))
    (.three (.three (.leaf
    "BaJbaJbababaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBABkABBaJbaJbabaJbaJbbababaJbaabababababajAAAAAAAAAAABABkABABkABBBABBkABABBJbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkABBaJbaJbaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABABBJbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABAJbaJbaJbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABkABBkA")
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBkABABaJbaJbabaJbbbaJbbaJaabababababajAAAAAAAAAAABBBBBBABBJbbaabababababajAAAAAAAAAAABk"))
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBkABABaJbaJbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbbaJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.three (.three
    (.leaf "abaJbbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.three (.leaf
    "aJbbaJbaJbbbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBBABkABBkA") (.leaf
    "aJbaJbaJbaJbbbaJbbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBAJaabababababajAAAAAAAAAAABBBBBABkABBkA")
    (.leaf "abaJbbaJbabbaabababababajAAAAAAAAAAA")) (.leaf
    "ababaJbaJbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbbaJbaJbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAb") (.leaf
    "abaJbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")) (.three (.leaf
    "BaJbaJbababbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABkABBkA") (.leaf
    "aJbbaJbabbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbabbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBBBkABBkABABBJbbbaJbabbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBABkABBkA"))))
    (.three (.three (.three (.three (.leaf
    "BaJbaJbababbaJbbabaJaabababababajAAAAAAAAAAABBBABABBBBABkABBJbbbaJbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkA")
    (.leaf "abababaJbbaJaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbaJbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABkABBkA") (.leaf
    "BaJbaJbaJbaJbaJbabbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBBBABaJaabababababajAAAAAAAAAAABBBBkbbaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf "ababaJbaJbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABABA")
    (.three (.leaf "abaJbbaJbabaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbaJbaJbbbabaJbaJaabababababajAAAAAAAAAAABBBkABABkABBkA") (.leaf
    "BaJbaJbabaJbbbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBABaJaabababababajAAAAAAAAAAABBBBkABkABBaJbaJbabaJbaJbbabababaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBkA"))
    (.leaf "abaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA")) (.three (.three (.leaf
    "BaJbaJbababaJbaJbabaJbbaJbaabababababajAAAAAAAAAAABABABkABkA") (.three (.leaf
    "BaJbaJbaJbbaJbabaJbbabaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABkABkA") (.leaf
    "aJbbaJbaJbbbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "abaJbaJbaJbaJbbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAA")) (.leaf
    "ababaJbbaJbaJbaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbabaJbbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBAJaabababababajAAAAAAAAAAABBBkA")
    (.leaf "aJbbaJbaJbbbaJaabababababajAAAAAAAAAAA"))) (.three (.leaf
    "aJbaJbaJbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAA")
    (.leaf "ababababbbb") (.leaf "BaJbaJbababbaJbaJaabababababajAAAAAAAAAAABBBkbb")) (.three (.three
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABBkABkABJbaJaabababababajAAAAAAAAAAAb")
    (.leaf "abaJbaJbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkA")) (.leaf
    "BaJbaJbaJbaJbaJbabbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBAJaabababababajAAAAAAAAAAAb")
    (.leaf "aJbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA"))))

theorem q033_valid : validTree 4096 [2049] q033 324 164 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

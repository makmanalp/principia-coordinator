import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 14 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q027 : Tree :=
    (.three (.three (.three (.three (.leaf
    "abaJbaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "aJbaJbaJbabaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABABkABk") (.three (.leaf
    "BaJbaJbaJbbaJbaJbbabaJbbaJbaaabababababajAAAAAAAAAAABBABABBBBABaJaabababababajAAAAAAAAAAAbbb")
    (.leaf
    "abaJbaJbaJbaJbababaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbaJbaJbabaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBBBBBBABBJbbaabababababajAAAAAAAAAAABk")))
    (.three (.leaf "BaJbaJbaJbbaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABkA") (.leaf
    "BaJbaJbabaJbbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.three (.leaf
    "aJbaJbaJbababaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABABABkABBBJbbaJbaJbaaabababababajAAAAAAAAAAABBABkA")
    (.leaf "abaJbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA") (.three
    (.leaf "aJbbabbbaJbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "abaJbabaJbaJbbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbabbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA"))))
    (.three (.three (.leaf
    "abaJbaJbbaJbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBkABBBBBBBkbbbbbbaJbaJbbaJbbaabababababajAAAAAAAAAAABkABBABBBABkA")
    (.leaf
    "abaJbaJbbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBABBkABkABBBBBBJbbbbbbbaJbbbbbaJaabababababajAAAAAAAAAAABBBBkbbb")
    (.leaf
    "BaJbaJbaJbaJbaJbabbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBkABBkABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAABABkA"))
    (.leaf
    "BaJbaJbababaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABABBABBaJbaJbabaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABkABkABBaJbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBJbaJbaJbaaabababababajAAAAAAAAAAABBABkA")
    (.leaf "aJbaJbaJbababaJbaabababababajAAAAAAAAAAABA"))) (.leaf
    "abaJbaJbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "abaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkbb") (.three (.leaf
    "aJbaJbaJbabaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABABkABBBJbbaJbaJbaaabababababajAAAAAAAAAAABBABkA")
    (.three (.leaf
    "abaJbaJbaJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABABBkABA")
    (.leaf "aJbbabbbababbbb") (.leaf "abaJbaJbbabaJbaJbaaabababababajAAAAAAAAAAABBABk")) (.leaf
    "abaJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABA")) (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbbaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkA") (.leaf
    "aJbbabaJbaJbaaabababababajAAAAAAAAAAA")))) (.three (.three (.three (.leaf
    "abaJbaJbbaJbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABABBkABABJbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBABABaJbaJbabaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbababaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkABkA") (.leaf
    "abaJbaJbbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk")) (.three (.leaf
    "abaJbaJbbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbabaJbabaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABABBaJbaJbaaabababababajAAAAAAAAAAABBABkA")
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbbababaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkABABABBBBJbbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkABkA")
    (.leaf "abaJbaJbbaJbbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "aJbbabbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA"))))
    (.three (.leaf
    "BaJbaJbabaJbbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBkABABBJbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkbbb")
    (.leaf
    "BaJbaJbaJbbaJbabaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBkABBBJbbbaJbaJbabbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBkABBkABBBkABABaJbaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf "abaJbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkA")) (.leaf
    "BaJbaJbaJbaJbaJbabbaaabababababajAAAAAAAAAAABBkABkA")) (.three (.three (.leaf
    "aJbbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbbaJbbbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbababaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkA")
    (.leaf
    "aJbbaJbaJbaJbabaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABBJbbaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbbaJbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbbaJbaJbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABABBJbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABkA")
    (.leaf
    "BaJbaJbababaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABkABJbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBkABBBkABABBJbbbaJbabaabababababajAAAAAAAAAAA"))
    (.three (.leaf "BaJbaJbaJbbaJbaJbbabaJbaabababababajAAAAAAAAAAABABkABk") (.leaf
    "abaJbabaJbaaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA"))) (.three (.three (.leaf
    "aJbbabaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA") (.leaf
    "aJbaJbaJbababaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABJbaJbaJbabaabababababajAAAAAAAAAAABABBBkbb")
    (.three (.leaf "aJbbabaJbaJbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABkA") (.leaf
    "BaJbaJbabaJbbabaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBkbb")
    (.leaf
    "BaJbaJbaJbaJbaJbabbabaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBkABkABJbaJaabababababajAAAAAAAAAAABBBkbb")))
    (.leaf "aJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.three (.leaf
    "BaJbaJbabaJbbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBABkABABkA")
    (.leaf "aJbbaJbbaJbaJbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbababaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBABBBBBkbbb")))) (.leaf
    "aJbaJaabababababajAAAAAAAAAAA"))

theorem q027_valid : validTree 4096 [2049] q027 324 188 = true := by decide +kernel

def q028 : Tree :=
    (.three (.three (.three (.leaf "abaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.three (.leaf
    "aJbbaJbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "BaJbaJbabaJbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.three (.leaf "BaJbaJbababaJbaJbbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBBBBBBBkbbbbbb") (.leaf
    "BaJbaJbababaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBkbaJbaJbaJbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBkABBABBkABBABaJbaJbababaJbbababaJaabababababajAAAAAAAAAAABBBABBABBABBkABkABkA")
    (.leaf "abaJbaJbbabaJbbaJaabababababajAAAAAAAAAAA"))) (.three (.leaf
    "BaJbaJbaJbaJbaJbabbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBkABkABkABJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBJbbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbababaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBkABBJbbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")))
    (.three (.three (.leaf "aJbbabbaJbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbbababaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABABBBkABABaJbaJbababbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBkABBABBBaJbaJbaJbbaJbbaJbbababaJbaJbaabababababajAAAAAAAAAAABABkABBBkABABBABBkABkABkA")
    (.leaf
    "BaJbaJbabaJbbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABkABJbbbaJbaabababababajAAAAAAAAAAA"))
    (.three (.leaf "aJbbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbababaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBkABJbaJbaJbabbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBkABBkABBJbbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbababaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABBABkABk")) (.leaf
    "aJbbaJbbaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABABBJbaJbaJbaJbbabaabababababajAAAAAAAAAAABABBkABBABkABk"))
    (.three (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABABaJbaJbababbbaJbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkABABBkABABBBBkbbbaJbaJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBkABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.leaf
    "aJbbaJbbbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABBkABBAJbaJbababaJbabbaaabababababajAAAAAAAAAAABBkABk")
    (.leaf "aJbaJbaJbabababaJaabababababajAAAAAAAAAAABBBABBkABBkA")) (.leaf
    "BaJbaJbabaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAABBkA"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABBABkABABBABBaJbaJbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABBBBaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA")
    (.leaf "BaJbaJbaJbbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBkA") (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBABBBBJbbbbaabababababajAAAAAAAAAAA"))
    (.three (.leaf "abaJbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbbaJbaJbaJbaaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbaJbaJbabbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBBkABkABABBJbbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABA")
    (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBBABBJbbaabababababajAAAAAAAAAAABaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbaJbaJbaJbaJbbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBkABBkABABBABABJbaJbaJbabaJbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBBBABaJaabababababajAAAAAAAAAAABBBBkABJbbaJbabaJbbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBJbbbbaabababababajAAAAAAAAAAABkABABBABABBkA")
    (.leaf
    "BaJbaJbabaJbbaJbaJbaJbabbaJbaaabababababajAAAAAAAAAAABBABABBABBkABABBBkABJbbaJbaJbaabababababajAAAAAAAAAAABABA"))
    (.three (.leaf
    "BaJbaJbababaJbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABJbaabababababajAAAAAAAAAAABABA")
    (.leaf
    "aJbaJbaJbaJbbaJbabbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABaJaabababababajAAAAAAAAAAABBBBkABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.three (.leaf
    "aJbbaJbbaJbaJbabaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBkABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbabbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBkA") (.leaf
    "BaJbaJbababaJbabababaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBBkbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABA"))))))
    (.three (.three (.three (.three (.leaf
    "aJbaJbaJbabaJbbaJbababaJaabababababajAAAAAAAAAAABBBABBkABkABBBABkABk") (.leaf
    "BaJbaJbababaJbabababaJbaJaabababababajAAAAAAAAAAABBBkABABBABABBkABBABBaJbaJbabaJbabaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBBABkABkABBBaJbaJbaJbbaJbbabbaJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAABBBBkABBABJbbaJbabaJbbabaaabababababajAAAAAAAAAAAb")
    (.leaf
    "aJbbaJbbaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf "abaJbabaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbaJbaJbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABABBBkABJbbaJbababbaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbaJbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf "abaJbaJbbabaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbaJbaJbabaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkA") (.three (.leaf
    "aJbbaJbaJbaJbabaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBkABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "abaJbaJbbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "aJbaJbaJbaJbbaJbabbaJbaJbaabababababajAAAAAAAAAAABABkABBkABBkA"))) (.three (.leaf
    "aJbbaJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkA") (.leaf
    "aJbbaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABk") (.leaf
    "BaJbaJbaJbbaJbabaJbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABkABBABBBABJbbaJbabaJbaabababababajAAAAAAAAAAABABkABABBABBBaJbaJbaJbbaJbbaJbbabaaabababababajAAAAAAAAAAABBABBBBkABBkABkABkA"))
    (.three (.leaf
    "BaJbaJbababaJbaJbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABkABBABkABBkbaJbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbabbaJbbaaabababababajAAAAAAAAAAABBkABABBABkABBkA") (.three (.leaf
    "aJbbaJbbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.leaf
    "aJbbabbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk") (.leaf
    "aJbbabaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABkABk")))) (.leaf
    "BaJbaJbabaaabababababajAAAAAAAAAAA")))

theorem q028_valid : validTree 4096 [2049] q028 324 296 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

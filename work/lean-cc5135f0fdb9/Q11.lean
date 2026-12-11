import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 11 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q020 : Tree :=
    (.three (.three (.leaf
    "BaJbaJbabaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBkABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf "abaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "aJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "abaJbababaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbababaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABJbaabababababajAAAAAAAAAAA")))
    (.three (.leaf "BaJbaJbabaJbbabaJaabababababajAAAAAAAAAAABBBABABBkA") (.three (.leaf
    "aJbaJbaJbabaJbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABk")
    (.leaf "aJbbaJbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.leaf "abaJbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABk") (.leaf
    "aJbaJbaJbaJbbaJbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBABBBJbbbaabababababajAAAAAAAAAAABk")
    (.leaf
    "BaJbaJbabaJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBABJbbaJbabaJbbaJbababaJbbaJbaabababababajAAAAAAAAAAABABABkABkABABBBBBBBBkABkABJbbaaabababababajAAAAAAAAAAA"))))
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABkABJbbaaabababababajAAAAAAAAAAA")
    (.three (.three (.leaf
    "BaJbaJbabaJbbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBBBABkABJbbaaabababababajAAAAAAAAAAA")
    (.leaf "abaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "aJbbabaJbaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABABABABBkbaJbabaJbbaJbabaJbbaabababababajAAAAAAAAAAABkABBkABABkA"))
    (.three (.three (.three (.leaf
    "aJbbaJbbaJbabaJbaJbbabaJbaJaabababababajAAAAAAAAAAABBBkABABABkABkA") (.leaf
    "aJbbabaJbaJbaJbabaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBkABkABBBJbbbaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbababaJbaJbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBkABBkABBABk"))
    (.leaf "abaJbaJbbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABBABk") (.leaf
    "aJbbaJbaJbaJbaJbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBBBBABaJaabababababajAAAAAAAAAAABBBkABk"))
    (.leaf
    "aJbaJbaJbabaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBBABJbbaJbabaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABABBkABAJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBAJbaJbababaJbababbaJaabababababajAAAAAAAAAAABBBBBkABBBkABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbbabaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbbabaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbababaJbaJbbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABBABABBBkABBBaJbaJbabaJbabbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBBBABBBBJbbbbaabababababajAAAAAAAAAAA")))
    (.leaf
    "aJbbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABABBJbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABAJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBABaJbaJbaJbaJbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABkABABBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.three (.three (.leaf "aJbbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABk") (.leaf
    "BaJbaJbababaJbabaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBBBBBABkABJbbaaabababababajAAAAAAAAAAA")
    (.leaf "abaJbaJbbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkABBABk")) (.leaf
    "aJbaJbaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkABA") (.leaf
    "aJbbabaJbbaJbaJaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBABkABJbbaaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbbababaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbbb") (.leaf
    "BaJbaJbaJbaJbaJbabbababaJbaJaabababababajAAAAAAAAAAABBBkABABBkABBBBBBABkABJbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbababaJbaJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABkABBBaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBABBkA"))))
    (.three (.three (.three (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABABABBaJbaJbaJbbababababbbaaabababababajAAAAAAAAAAABBkABBBABBBBBAJaabababababajAAAAAAAAAAABBBkABk")
    (.leaf
    "aJbbaJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABABBJbbbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbabaJbbaJbaaabababababajAAAAAAAAAAABBABABBBBkABBABaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABkABBJbbbaJbbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABJbaabababababajAAAAAAAAAAA"))
    (.leaf "abaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAA"))
    (.three (.three (.three (.leaf "BaJbaJbabaJbbaJbbbaJbaaabababababajAAAAAAAAAAABBABABkA") (.leaf
    "aJbbaJbaJbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABkABABk") (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBABkABBBBBBABkABJbbaaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbaJbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABk")) (.three (.leaf
    "aJbbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "abaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk") (.three (.leaf
    "aJbbaJbbaJbaJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbababbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbababaJbabaaabababababajAAAAAAAAAAABBABBABBBBBBBABaJaabababababajAAAAAAAAAAABBBkABBBABJbbaJbabababbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBkABkABkA")))
    (.three (.leaf
    "aJbaJbaJbaJbbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABBABkABBBJbbbbaJbaJaabababababajAAAAAAAAAAA")
    (.three (.three (.leaf "BaJbaJbabaJbbaJbbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBkA")
    (.leaf
    "aJbbaJbbaJbaJbaJbaJbababaJbaJbaaabababababajAAAAAAAAAAABBABkABBABkABBABBBAJbaJbabaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf "abaJbabaJbbbbaJbaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbbabaJbbaJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbbaJbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBkABk")) (.leaf
    "aJbbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABk"))) (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkA") (.three (.three (.leaf
    "BaJbaJbababaJbabaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABBJbbaabababababajAAAAAAAAAAA")
    (.leaf "aJbbababaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbaJbaJbbbbaaabababababajAAAAAAAAAAABBkABBkABBkABBkA")) (.three (.leaf
    "abaJbabaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBkA") (.leaf
    "BaJbaJbaJbbaJbabaJbabbabaJaabababababajAAAAAAAAAAABBBABABkABkABkA") (.leaf
    "abaJbababaJbaJbaaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbababaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf
    "aJbaJbaJbabaJbbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABBkABBBkABk") (.leaf
    "BaJbaJbabaJbbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABABkABBJbbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAA")
    (.leaf "abaJbaJbbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABBABk")) (.leaf
    "abaJbabaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "BaJbaJbababaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABkABA")))))

theorem q020_valid : validTree 4096 [2049] q020 324 8 = true := by decide +kernel

def q021 : Tree :=
    (.three (.three (.leaf "aJbaJbaJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABk")) (.leaf
    "BaJbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA")) (.three (.three
    (.leaf "aJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABk") (.leaf
    "aJbaJbaJbaJbaJbaJbabbbaJbaJaabababababajAAAAAAAAAAABBBkABBABABkABBABkABBBJbaJbaJbaJbbaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkABkABBkA")
    (.leaf "abaJbabaaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbbaJbbaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "abaJbaJbaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABABJbbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABkABA")
    (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABABABJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABABABaJbaJbababbaJbbaJbaJbabbaJbaaabababababajAAAAAAAAAAABBABABBABBkABBBBBBBABJbaabababababajAAAAAAAAAAABABABBaJbaJbaJbaJbaJbababbaJbaabababababajAAAAAAAAAAABABABABBaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBABkABJbbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbaJbbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABk")))
    (.three (.three (.three (.leaf
    "aJbaJbaJbaJbbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBkABABBJbbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBkABk")
    (.leaf
    "aJbbaJbaJbaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABkABABk")
    (.leaf "BaJbaJbababaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkbb")) (.leaf
    "abaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.three (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABABAJbaJbabbaJbaJbaJbbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBkABBBBABABBkABBJbbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABJbaabababababajAAAAAAAAAAABABABBBBkA")
    (.leaf
    "abaJbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABABAJbaJbaJbbbaJbaJbaJbbaJbaJbbabaaabababababajAAAAAAAAAAABBABBBBABaJaabababababajAAAAAAAAAAABBBBABJbaabababababajAAAAAAAAAAABABABBBBkA")
    (.leaf "aJbbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkA"))) (.three (.leaf
    "aJbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "BaJbaJbaJbaJbaJbabbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABBBBABaJaabababababajAAAAAAAAAAABBBkABABBJbbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABkABBABABBJbbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.leaf "aJbbababaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBBkABkABBkABkABkabbbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBkABk")
    (.leaf
    "BaJbaJbabaJbbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBABaJbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBABBkABk"))) (.three
    (.leaf
    "BaJbaJbaJbaJbaJbabbaJbaabababababajAAAAAAAAAAABABABABBABBBAJbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABkA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBkABk")
    (.leaf "aJbaJbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABk"))) (.three (.three
    (.leaf "BaJbaJbababaJbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABAJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABk")
    (.leaf "aJbbababbbbb")) (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAABkABBkABkA")
    (.three (.leaf "aJbbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkA") (.leaf
    "BaJbaJbabaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBBABJbaabababababajAAAAAAAAAAA"))
    (.leaf "abaJbabaJbaJaabababababajAAAAAAAAAAA")) (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbabababaJaabababababajAAAAAAAAAAABBBABBkABBkABBBBkABABBJbbaJbaJbabaabababababajAAAAAAAAAAAbb")
    (.leaf "aJbaJbaJbababbaJaabababababajAAAAAAAAAAABBBBBkbbb") (.leaf
    "abaJbaJbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABABkABkABBaJbaJbaJbbaJbbabaJbabbbabaJaabababababajAAAAAAAAAAABBBABkABABBkABBABBBABABJbbaJbaJbbbaJbbaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkABkABBkABkA")
    (.leaf "aJbaJbaJbabaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABBkABk"))))

theorem q021_valid : validTree 4096 [2049] q021 324 116 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

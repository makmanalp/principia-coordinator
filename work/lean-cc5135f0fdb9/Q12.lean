import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 12 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q022 : Tree :=
    (.three (.leaf "BaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABA") (.three (.leaf
    "aaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABJbbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABBABJbbaJbaJbbaJbabaJbbaJbaabababababajAAAAAAAAAAABABABkABkABkABABA")
    (.three (.leaf "BaJbaJbabaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABABA") (.three
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAABBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABaJaabababababajAAAAAAAAAAABBBBkABkABBBJbbbbaJbbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABkABBJbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABA")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABBkABkABJbaJaabababababajAAAAAAAAAAABBBkbbb")
    (.leaf "aJbbaJbbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkbbb")) (.leaf
    "aJbbaJbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")) (.three (.leaf
    "aJbbabaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABABk") (.leaf
    "aJbbaJbaJbaJbabaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAABBk")
    (.leaf "aJbaJbaJbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABA")))) (.three (.three (.leaf
    "aJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbbaJbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABkABBBJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABA")
    (.three (.leaf
    "BaJbaJbababaJbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABABBkABA")
    (.leaf
    "aJbbaJbaJbaJbabbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBBBABkABBBJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABA")
    (.three (.leaf "BaJbaJbabaJbbabbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABABBkABA") (.leaf
    "aJbaJbaJbaJbbaJbabaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBAJaabababababajAAAAAAAAAAABBBBBBBABJbaabababababajAAAAAAAAAAABABA")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbbaJbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBABkABABkABJbbaJbbaabababababajAAAAAAAAAAA")))
    (.leaf "aJbbaJbbaJbabaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbbaJbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABk")) (.three (.leaf
    "BaJbaJbababaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABA") (.leaf
    "aJbbabaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABkABJbbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABk")
    (.leaf "aJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABA")) (.leaf
    "BaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABA")))

theorem q022_valid : validTree 4096 [2049] q022 324 224 = true := by decide +kernel

def q023 : Tree :=
    (.three (.three (.three (.leaf "aJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABk") (.leaf
    "abaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA") (.leaf
    "BaJbaJbabaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbabaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBkABkABBBJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABk")
    (.leaf
    "abaJbaJbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBkABJbaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "BaJbaJbabaJbbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBAJaabababababajAAAAAAAAAAA") (.leaf
    "aJbbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkA") (.three (.leaf
    "aJbbaJbbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABBBJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbabaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABJbaabababababajAAAAAAAAAAA")))
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBBBBABaJaabababababajAAAAAAAAAAABBBkABABBJbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBBJbbbbbbaabababababajAAAAAAAAAAABk"))
    (.three (.three (.leaf
    "BaJbaJbababaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbabbaJbaabababababajAAAAAAAAAAABABABABBABBBAJbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABkABk")
    (.leaf
    "aJbbabaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABABBAJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBBkABBJbbaabababababajAAAAAAAAAAABk"))
    (.leaf "BaJbaJbababaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBAJaabababababajAAAAAAAAAAA") (.three
    (.leaf
    "BaJbaJbabaJbaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABaJaabababababajAAAAAAAAAAABBBABBaJbaJbaJbbabaJbbaJbbaabababababajAAAAAAAAAAABkABBABBBkABBABBBBABkABJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBJbbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBBBBBJbbbbbbaabababababajAAAAAAAAAAABk")
    (.leaf
    "BaJbaJbaJbaJbaJbabbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABBABBBBABkABJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBJbbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABaJaabababababajAAAAAAAAAAABBBBAJbaJbaJbbaJbabbaabababababajAAAAAAAAAAABkA")
    (.leaf "abaJbaJbbbaJaabababababajAAAAAAAAAAA")))) (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABkABJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBaJbaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABBkABkABBaJbaJbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBkABBJbbaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBk") (.leaf
    "BaJbaJbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBABkA")) (.three
    (.three (.three (.leaf
    "BaJbaJbababaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkbbb")
    (.leaf
    "aJbbaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBJbbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbbb")
    (.three (.leaf "aJbbaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "abaJbaJbbbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "abaJbabbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkbbb") (.leaf
    "aJbbaJbbabaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA") (.leaf
    "aJbbabaJbaJbbaJbabaabababababajAAAAAAAAAAA")))) (.three (.leaf
    "aJbbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabaJbbaJbbaaabababababajAAAAAAAAAAABBk") (.leaf
    "abaJbabaJbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABABkABkabbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBkABJbaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBBaJbaJbaJbbaJbbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBkABBBABBJbbbaJbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABABBBBABaJaabababababajAAAAAAAAAAAbaJbaJbaaabababababajAAAAAAAAAAABBABkA"))
    (.three (.three (.three (.leaf "abaJbabbbbbabbb") (.leaf
    "aJbaJbaJbabaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABBBABkABkABk") (.leaf
    "abaJbaJbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")) (.leaf
    "BaJbaJbabaJbaJbaJbababaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBkABkABBBJbbbbabbaJaabababababajAAAAAAAAAAABBBBBABkABBBBkbaJbaJbaaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbbabaJbaJbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABkABBABkABABaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBaJbaJbabaJbabaJbbaabababababajAAAAAAAAAAABkABBkABABABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbbaJbaJbaJbaJbaJbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBBBkbaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABk")
    (.leaf "BaJbaJbabaJbbabaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")))
    (.leaf "abaJbabbbbbb") (.three (.leaf
    "aJbaJbaJbabaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABABABBBABaJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkbb")
    (.leaf
    "BaJbaJbaJbaJbaJbabbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBABABBABkABBABJbbaJbababaJaabababababajAAAAAAAAAAABBBABBkABkABBaJbaJbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBJbbbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABk")
    (.leaf
    "abaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "aJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBaJbaJbabaJbaJbaJbaJbaJbbababaabababababajAAAAAAAAAAABABBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkABkA")
    (.leaf
    "aJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABaJbaJbabaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABABkABBBaJbaJbabaJbaJbbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBBABABBBBABaJaabababababajAAAAAAAAAAAbaJbaJbaaabababababajAAAAAAAAAAABBABkA")
    (.leaf "BaJbaJbaJbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABk"))))

theorem q023_valid : validTree 4096 [2049] q023 324 44 = true := by decide +kernel

def q024 : Tree :=
    (.three (.three (.three (.leaf
    "aJbaJbaJbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "abaJbabaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbaJbababaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBABBBBAJbaJbabaJbbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbabbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBkABBBkABABBABJbbaJbabaJbbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBABaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBAJaabababababajAAAAAAAAAAA")))
    (.leaf "abaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "aJbaJbaJbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABABBABJbbaJbabaJbbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBBBkbbbbbb")
    (.leaf "aJbbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "abaJbaJbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkA"))) (.three (.three (.three
    (.leaf "abaJbabaJbaJbaJbaabababababajAAAAAAAAAAABA") (.leaf
    "aJbbaJbbaJbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbbaJbaJbaJbababaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABBABkABkAb") (.leaf
    "aJbaJbaJbababaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBkABJbaJbaJbabbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBkABBkABBABBBBkbbbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbaJbbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf "aJbbabaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbbb") (.leaf
    "BaJbaJbababaJbabbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBBABBBJbbbaabababababajAAAAAAAAAAABA")
    (.leaf
    "BaJbaJbabaJbbaJbaJbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBBBkABBBBBJbbbbbbaJbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABABBABABkABkAbabaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABA"))
    (.leaf
    "BaJbaJbabaJbbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBABBBJbbbaabababababajAAAAAAAAAAABA"))
    (.leaf
    "BaJbaJbababaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBABABBJbbbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBAJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBJbbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABaJbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBBkABABaJbaJbabaJbbbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBABkABBJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABBJbbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbaJbbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "abaJbabbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABBBABBkbaJbaJbbabbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBkABkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbaJbbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABBBBBBkABBBJbbbaabababababajAAAAAAAAAAAb"))))
    (.three (.three (.leaf
    "BaJbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbbabaJbaJbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbaJbaJbbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkABkABABBBBBAJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbaJbababaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABABBABBBBkbbaJbaJbabbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbbabaJbaJbbaJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBABBkABkABBBBBBJbbbbbbbaJbbbbbaJaabababababajAAAAAAAAAAABBBBkABBBABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabaJbbabaJbaJbbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBABkABBBBABaJaabababababajAAAAAAAAAAABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabaJbbaJbbabbbaJbaJaabababababajAAAAAAAAAAABBBkABBABkABBkA")) (.leaf
    "abaJbaJbbbaJbaaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbaJbaJbabaJbbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbbaJbabaJbabaJbaabababababajAAAAAAAAAAABABkABABBBBkABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbabaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBkABBBBBAJaabababababajAAAAAAAAAAA"))))
    (.leaf "aJbbaJbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA")))

theorem q024_valid : validTree 4096 [2049] q024 324 152 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

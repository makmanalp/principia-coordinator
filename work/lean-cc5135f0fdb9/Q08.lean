import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 8 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q016 : Tree :=
    (.three (.three (.three (.leaf "aJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.three (.three
    (.leaf
    "BaJbaJbabbaJbaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBBJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBBABBkA")
    (.leaf "BaJbaJbaJbbbaJbaJbabaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABABkABkABkABBABk")
    (.leaf
    "aJbaJbaJbaJbabbbaJbabaJaabababababajAAAAAAAAAAABBBABBBABkABABBkABJbbaJbabaJbaaabababababajAAAAAAAAAAA"))
    (.leaf "aJbababaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbaJbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBABkABJbaJbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABkA"))
    (.leaf
    "BaJbaJbabaJbaJbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBABBBJbbbaabababababajAAAAAAAAAAABkABkABBABk"))
    (.leaf "BaJbaJbaJbbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbbaJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBBABaJbaJbaJbbaJbabbaabababababajAAAAAAAAAAABkABBBABBBBABJbaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABJbbaJbabaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbaJbbaabababababajAAAAAAAAAAABkA")) (.three (.three (.leaf
    "BaJbaJbaJbbbbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbaJbaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABABBkABABBaJbaJbaJbbabababaabababababajAAAAAAAAAAABABBBBkABBkABBkABBABk")
    (.leaf "aJbababaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkABBABk")) (.leaf
    "BaJbaJbaJbbbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "BaJbaJbabaJbaJbabaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkABkABBABk"))))
    (.three (.three (.leaf
    "BaJbaJbaJbbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBABBBJbbbaabababababajAAAAAAAAAAA")
    (.three (.three (.leaf
    "aJbaJbbaJbababbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBBABBBJbbbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABkABJbbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBkABBBJbbbaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbbbabaJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbabaJbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "aJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAA")) (.three
    (.leaf
    "BaJbaJbaJbbbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABABBkABBJbbaJbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABaJaabababababajAAAAAAAAAAABBBABABkA")
    (.leaf "BaJbaJbaJbbbbabaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABBABBABABBkABBJbbaJbaJbabaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABkABkABkbabaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbbb")))
    (.three (.three (.three (.leaf
    "aJbaJbaJbaJbaJbbbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABBkABBBkABBABk") (.three
    (.leaf
    "aJbaJbbaJbababaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBABkA")
    (.three (.leaf "aJbabaJbbbabbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABkA") (.leaf
    "BaJbaJbaJbbbbabbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBABkA") (.leaf
    "BaJbaJbabbbaJbaJbbaJbbababaJbaJaabababababajAAAAAAAAAAABBBkABABBkABBABBBBBAJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbababaJbaJbabbaaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbbbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABkA")) (.leaf
    "aJbaJbaJbaJbabbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABaJbaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkA")
    (.leaf "aJbaJbbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkA")) (.leaf
    "aJbaJbaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbaJbbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkABBABk") (.three (.leaf
    "aJbaJbaJbaJbabbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBkABBBkABBABk") (.leaf
    "aJbababaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABAJbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkABBABk")
    (.leaf
    "aJbababaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABABkABJbbabaJbbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBAJaabababababajAAAAAAAAAAABBBkABBABk"))
    (.leaf
    "BaJbaJbabaJbaJbaJbbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABABBBBBBkABJbaabababababajAAAAAAAAAAABABk")))
    (.three (.three (.three (.leaf
    "aJbaJbaJbaJbaJbbbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBkABkABBBkABBABk") (.leaf
    "aJbaJbaJbaJbabbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABaJbaJbabaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABABABBJbbaJbaJbaJbbbaJbbbaaabababababajAAAAAAAAAAABBkABBBBkABABBBBABJbbaJbababaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBkA")
    (.leaf "aJbababbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")) (.leaf
    "aJbababbaJbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABaJbaJbabaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABABJbbaJbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBJbbbbbaabababababajAAAAAAAAAAABkA"))
    (.leaf "aJbabaJbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbaJbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABkABkABABBABk")
    (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbababaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA"))))
    (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABABJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkA")
    (.three (.leaf
    "aJbaJbbaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABkABABJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABA")
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABBABBkABABJbaJbaJbaJbbbabbbaJaabababababajAAAAAAAAAAABBBBABJbaabababababajAAAAAAAAAAABABkABA")
    (.three (.leaf
    "aJbaJbaJbaJbaJbbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBBBABABkABJbbabaaabababababajAAAAAAAAAAA")
    (.leaf "aJbababaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABJbbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbababbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkbbb"))) (.three (.three
    (.leaf "BaJbaJbaJbbbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABA") (.leaf
    "BaJbaJbabbbaJbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbaaabababababajAAAAAAAAAAABBkABABBkABBBABBBABaJbaJbaJbbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABABABkABBaJbaJbaJbbaJbbbbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABBJbbaabababababajAAAAAAAAAAABkABBABkABBBkABk"))
    (.three (.leaf "aJbaJbaJbaJbabbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBABBBABBJbbaJbaJbabbbaJbbaJaabababababajAAAAAAAAAAABBBBBBJbbbbbbaJaabababababajAAAAAAAAAAABBBBkABBkABBBABBBJbbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBBkABk")
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBABBBkABABkABkAbabaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABBBJbbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBBkABk"))
    (.leaf
    "aJbaJbaJbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABkABABABBaJbaJbaJbbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABkABJbbbaJbaabababababajAAAAAAAAAAA"))))

theorem q016_valid : validTree 4096 [2049] q016 324 280 = true := by decide +kernel

def q017 : Tree :=
    (.three (.three (.leaf "aJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABk") (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBBABJbaJbaJbabbaJbaJbabababaJaabababababajAAAAAAAAAAABBBABBkABBkABBBkABABkABJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkbb")
    (.three (.leaf "aJbababaJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABk") (.leaf
    "BaJbaJbaJbbaJbaJbabaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABkABkABk") (.leaf
    "BaJbaJbabbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABA")) (.three (.leaf
    "BaJbaJbabbaJbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBAJbaJbababaJbaabababababajAAAAAAAAAAABABkABABABA")
    (.leaf
    "aJbaJbaJbaJbabaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABkABBBkABJbaJbaJbaJbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABABA")))
    (.three (.leaf "aJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABk") (.leaf
    "BaJbaJbabbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf
    "BaJbaJbabaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkA")))
    (.three (.three (.three (.leaf
    "BaJbaJbabaJbaJbabaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBBBJbbbbaabababababajAAAAAAAAAAABkABABBkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBBBJbbbbaabababababajAAAAAAAAAAABkABABBkA")
    (.leaf "aJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")) (.leaf
    "aJbabaJbbaJbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbbbbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABkABk") (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBABJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAA")))
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBJbbbbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABkABk")
    (.three (.three (.leaf
    "BaJbaJbaJbbbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABkABk") (.leaf
    "BaJbaJbabaJbaJbaJbaJbaJbabaJbbaaabababababajAAAAAAAAAAABBkABABkABBkABBkABkABk") (.three (.leaf
    "aJbabaJbbabaJbaaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbbbabaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "aJbaJbaJbaJbabbabaJbaJbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBBBkABBABBkABBABABJbbaJbaJbbbabbabbabbaJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAABBBkA")
    (.leaf
    "BaJbaJbaJbbbaJbaJbaJbbaJbbbaJbbaJaabababababajAAAAAAAAAAABBBBBBABBkABkABBBBBBBkABJbaabababababajAAAAAAAAAAABABk"))
    (.leaf "aJbaJbbaJbabaJbaJbbaaabababababajAAAAAAAAAAABBkABA"))) (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBAJaabababababajAAAAAAAAAAABBBBkABBABBkABk")
    (.three (.leaf "aJbabaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBkABk") (.leaf
    "BaJbaJbabbbaJbaJbaJbaabababababajAAAAAAAAAAABABk") (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbabbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBABkABkABBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "BaJbaJbabaJbaJbabaJbabbaJbaJbaabababababajAAAAAAAAAAABABkABBkABBkABBABBABBkABk") (.leaf
    "aJbababaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABaJaabababababajAAAAAAAAAAA")))))
    (.three (.three (.leaf "BaJbaJbabbbaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABk") (.leaf
    "aJbabaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkABkABBaJbaJbaJbbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBkABBBABABaJbaJbabaJbbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABABkABBBkABJbbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBkABk"))
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBABABBBJbbbbaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBkABBkABk")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBaJbaJbabaJbabbabaJaabababababajAAAAAAAAAAABBBABABkABkABkABkABkAbb")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBBBJbbbbbbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABBkABk"))
    (.three (.leaf "aJbabaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABBkABk") (.leaf
    "aJbaJbaJbaJbabbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABkABkAb") (.leaf
    "aJbabaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABBkABk"))
    (.leaf "BaJbaJbaJbbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAbb")) (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABk")))

theorem q017_valid : validTree 4096 [2049] q017 324 100 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

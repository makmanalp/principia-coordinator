import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file 9 of 18, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/

def q018 : Tree :=
    (.three (.three (.three (.three (.leaf "aJbabaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA")
    (.three (.leaf "BaJbaJbaJbbbbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABABBkABk")
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBBBABBkABABkABABk")
    (.leaf "aJbaJbbaJbabaJbabaabababababajAAAAAAAAAAA")) (.leaf
    "aJbababaJbaaabababababajAAAAAAAAAAA")) (.three (.leaf
    "BaJbaJbaJbbbbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabbbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABABBkABk") (.three (.leaf
    "aJbababaJbaJbbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABABBaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABABBkABk")
    (.leaf
    "aJbabaJbaJbaJbabaJbbaJbabaaabababababajAAAAAAAAAAABBABBABkABABBkABBBBkABABaJbaJbaJbaJbaJbabbbaJbbaJaabababababajAAAAAAAAAAABBBBBBABBBJbbbaabababababajAAAAAAAAAAABkA")
    (.leaf "BaJbaJbaJbbbbbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")) (.leaf
    "BaJbaJbabbbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABABBBJbaJbaJbabaJbabbbbaabababababajAAAAAAAAAAABkABABBBABBBkABBBkA"))
    (.three (.leaf "BaJbaJbabbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbabaJbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABABkABkAbabababaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkA")
    (.leaf "aJbaJbbaJbaJbaJbaJbabaJbbaaabababababajAAAAAAAAAAABBkABABkABBkABBkA"))) (.three (.leaf
    "aJbaJbaJbaJbabbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAABBBBABABBkABk")
    (.three (.leaf
    "aJbaJbbaJbaJbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBBABABBkABk")
    (.leaf "aJbabaJbbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABABBkABk") (.leaf
    "aJbaJbaJbaJbaJbbbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBAJaabababababajAAAAAAAAAAAbb"))
    (.leaf
    "aJbaJbaJbaJbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAABkAb")))
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "BaJbaJbabbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "aJbaJbbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA") (.three
    (.leaf
    "aJbabaJbaJbaJbaJbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkbaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBABABBkABk") (.leaf
    "aJbaJbbaJbaJbaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBJbbaabababababajAAAAAAAAAAABkABBkABBBBkbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBkABk"))
    (.leaf "BaJbaJbaJbbbbaJbaJbaaabababababajAAAAAAAAAAABBABkA")))) (.three (.three (.three (.three
    (.leaf
    "BaJbaJbabbbaJbaJbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABABABBkABk")
    (.leaf
    "aJbaJbaJbaJbabbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABkABBBBkABABBaJbaJbaJbbaJbbaJbabbaJbaabababababajAAAAAAAAAAABABABABBkABABkA")
    (.leaf "BaJbaJbaJbbaJbaJbaJbbabaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABkABkABkA")) (.leaf
    "BaJbaJbabaJbaJbaJbbabaJbaaabababababajAAAAAAAAAAABBABkABkABkA") (.leaf
    "BaJbaJbabaJbaJbaJbbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABk"))
    (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBBABaJaabababababajAAAAAAAAAAABBBkbbbbabb")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBABBABABBBkA")
    (.three (.leaf
    "aJbaJbaJbaJbabbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABkABBBBkbbbbabb") (.leaf
    "aJbababaJbabaJbaJbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABABkABBBBBkbbbbabb") (.three
    (.leaf "aJbababaJbaJbbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABkABBBBBkbbbbabb")
    (.leaf "aJbababaJbabaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkA") (.leaf
    "aJbaJbbaJbaJbbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABkA"))))
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABaJaabababababajAAAAAAAAAAABBBkABABaJbaJbaJbaJbaJbaJbbbaabababababajAAAAAAAAAAABkABkA"))
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBABBABBABABABJbbaJbaJbbbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBBBBABJbaabababababajAAAAAAAAAAABaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBkbbbbb") (.three (.leaf
    "aJbabaJbaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABBBJbaJbaJbaJbbaJbbababbaJaabababababajAAAAAAAAAAABBBBBkABBkABBkABkABkAbbbb")
    (.leaf
    "BaJbaJbabbbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "aJbabaJbbabaJaabababababajAAAAAAAAAAA"))) (.three (.three (.leaf
    "BaJbaJbabbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk") (.leaf
    "BaJbaJbabbaJbaJbaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "aJbababaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbbbaJbaJbaaabababababajAAAAAAAAAAABBABk") (.leaf
    "aJbaJbbaJbabaJbabbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBBABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABbababababajAAAAAAAAAA")))
    (.leaf
    "BaJbaJbabbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABk")
    (.three (.leaf
    "aJbababaJbaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkABABkABABBkbaJbabbbaJbbaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.three (.three (.leaf
    "aJbabaJbbabaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABABkA")
    (.leaf "BaJbaJbabbbaJbaJbaJbbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABBABABABkABABk") (.leaf
    "aJbabaJbbabbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABABkA")) (.leaf
    "BaJbaJbabaJbaJbaJbbabaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABkABkAb") (.leaf
    "aJbabaJbaJbaJbabaJbbaJbaaabababababajAAAAAAAAAAABBABABBBBkABBABaJbaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBABkABBJbbbaJbbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkbbbbb"))
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbaJbabaJbaabababababajAAAAAAAAAAABABkABABBBABBABBJbbaJbaJbaJbbbbaJaabababababajAAAAAAAAAAABBBBkABkABBBBaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBBBBBkABJbaabababababajAAAAAAAAAAABaabababababajAAAAAAAAAAA"))))
    (.three (.three (.three (.three (.leaf
    "BaJbaJbabbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkA") (.leaf
    "BaJbaJbabbbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABABkABABk") (.leaf
    "aJbabaJbaJbaJbabaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABABkABAJbaJbaaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbbaJbabaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABBBBkABABaJbaJbababaJbaJbaaabababababajAAAAAAAAAAABBABkABBABkA")
    (.leaf
    "aJbaJbbaJbaJbbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABkABBBaJbaJbaJbbaaabababababajAAAAAAAAAAABBkA"))
    (.leaf "aJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkbb") (.three (.leaf
    "BaJbaJbabbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABk")
    (.leaf
    "BaJbaJbabbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "aJbababaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABA"))) (.three (.three (.leaf
    "aJbabaJbbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.three (.leaf
    "aJbabaJbbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "aJbaJbbaJbaJbbaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBABBBkbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBBkbbbaJbaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbabbabaaabababababajAAAAAAAAAAABBABBBBBkbbbb")) (.leaf
    "BaJbaJbaJbbbbaJbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABkAb")) (.leaf
    "aJbaJbbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBABJbbaJbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABkABBABaJbaJbaJbbaJbaJbbbaJbaabababababajAAAAAAAAAAABABABBBBBBBABJbaabababababajAAAAAAAAAAABABk")
    (.leaf "BaJbaJbaJbbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")) (.leaf
    "aJbabaJbaJaabababababajAAAAAAAAAAA")))

theorem q018_valid : validTree 4096 [2049] q018 324 208 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFiveB

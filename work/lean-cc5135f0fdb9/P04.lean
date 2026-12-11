import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 4 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece011 : Tree :=
    (.three (.three (.leaf "BaJbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAA")
    (.three (.leaf "aJbaJbbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.three (.three (.leaf
    "BaJbaJbaJbbbababaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBBBBkbbbbbbb")
    (.three (.leaf "aJbaJbbbaJbbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBBBBBkbbbbbbb") (.leaf
    "aJbabbaJbaJbbabaJbaaabababababajAAAAAAAAAAABBABA") (.leaf
    "aJbabbaJbaJbbaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkA")) (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbabaJbabaabababababajAAAAAAAAAAABABBBkABABBABkABABkABABBkABBaJbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBJbbaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBBABBJbbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbaJbaJbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBkABBABBkABBkABBaJbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBJbbaabababababajAAAAAAAAAAA"))
    (.leaf
    "BaJbaJbabaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBABBkABBkABBaJbaJbaJbbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBBkABBJbbaabababababajAAAAAAAAAAA"))
    (.three (.three (.three (.leaf
    "aJbaJbbaJbaJbababaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBkABABBBBBkbaJbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBJbbbaJbaJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabbaJbabaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAABBkABBkA")
    (.leaf "BaJbaJbabaJbaJbaJbbbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkABBkABBBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbbaJbbaJbaJbaabababababajAAAAAAAAAAABABkA") (.three (.leaf
    "aJbabaJbaJbabbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABkABBBBkA") (.three (.leaf
    "aJbabbaJbaJbbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBABBBkABBBJbbbbaJbababbaJbabaabababababajAAAAAAAAAAABABBBABBkABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabbaJbabaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbbabbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABABBBBBkbaJbaJbaJbbaJbbaJbaabababababajAAAAAAAAAAABABABkABBABBABkABABaJbaJbababaJbabbabaaabababababajAAAAAAAAAAABBABBBBBkABABkA"))
    (.leaf
    "BaJbaJbabbaJbaJbbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBkABBBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "aJbaJbbaJbaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBBBkABJbbaJbaJbbaJbabbbaJbaJbaabababababajAAAAAAAAAAABABkABBABBBkABBABkABABaJbaJbabaJbbabaJbaaabababababajAAAAAAAAAAABBABkABk")
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbabababaJaabababababajAAAAAAAAAAABBBABBkABBkABBkABkABABBkbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkA")
    (.three (.leaf
    "aJbabbaJbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBkABBBABaJbaJbababababbabbaabababababajAAAAAAAAAAABkABBBBBkbbbb")
    (.leaf
    "aJbaJbbbaJbaJbaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBkABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBJbbaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "aJbabaJbaJbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABABABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbabaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBBABaJaabababababajAAAAAAAAAAA")))) (.three
    (.three (.leaf
    "BaJbaJbabaJbaJbaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABBBABBkABBAJbaJbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBAJaabababababajAAAAAAAAAAA")
    (.three (.leaf "BaJbaJbabaJbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABA") (.leaf
    "aJbabaJbaJbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkABABBBkA")) (.three (.leaf
    "aJbaJbbbaJbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBAJaabababababajAAAAAAAAAAABBBkA") (.leaf
    "aJbaJbbaJbaJbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.leaf
    "aJbabaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBkABBABAJbaJbaJbbbaJbbaabababababajAAAAAAAAAAABkA")))
    (.three (.leaf
    "BaJbaJbabbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBkABBAJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA")
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkABABBBBkABBkABBAJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabaJbaJbabbaaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBkABBkABBkbaJbabbaJbbaJbaJaabababababajAAAAAAAAAAABBBkA"))
    (.leaf
    "aJbabaJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBABAJbaJbabbaJbabaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBBkABBkABBBkA")
    (.leaf
    "BaJbaJbaJbbbaJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABBkABBAJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbaJbbaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkABBBBaJbaJbabaJbabbabaabababababajAAAAAAAAAAABABBkABABBBBBkbbbbaJbaJbaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbabbaJbabaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBABABBkABBJbbbaJbaJbbababbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkABkABBBABBkABBAJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbaJbbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBkABkABkAb"))) (.three (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBBkA") (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAABBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbbb") (.three (.leaf
    "aJbabaJbaJbaJbbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBABBABkABkAb")
    (.leaf
    "aJbaJbbaJbaJbaJbbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBkABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb")
    (.leaf "aJbaJbbaJbaJbabababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBABkABkAb"))))) (.three (.leaf
    "aJbaJbbaJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAABABABkABkAb")
    (.three (.leaf
    "aJbaJbaJbaJbaJbbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABJbaabababababajAAAAAAAAAAABABABkABkAb")
    (.leaf "aJbaJbaJbaJbabaJbababaJaabababababajAAAAAAAAAAABBBABBkABABkABkAb") (.three (.leaf
    "aJbabaJbaJbabbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBkABk") (.leaf
    "BaJbaJbabbaJbababaJbaaabababababajAAAAAAAAAAABBABkA") (.leaf
    "BaJbaJbabbaJbabaJbbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABkABBABBBBABaJaabababababajAAAAAAAAAAA"))))
    (.three (.leaf "BaJbaJbaJbbbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbabaJbaJbabbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBkABJbaabababababajAAAAAAAAAAABABkABABBAJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.three (.leaf
    "aJbaJbbbabaJbaJbaaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbbaJbaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBkA") (.leaf
    "aJbaJbbaJbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABABBkA"))) (.leaf
    "aJbabbaJbaJbaJaabababababajAAAAAAAAAAA"))))

theorem piece011_valid : validTree 4096 [2049] piece011 324 76 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive

import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 6 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece014 : Tree :=
    (.three (.three (.three (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABkABJbbaaabababababajAAAAAAAAAAABBkABABkA")
    (.three (.leaf
    "aJbabaJbaJbaJbaJbaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBABkABBABAJbaJbabbaJbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABJbaabababababajAAAAAAAAAAABABABABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabaJbaJbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABABkABBJbaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBBBkbaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABkA"))
    (.three (.leaf
    "aJbaJbaJbaJbababaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABABBABJbaJbaJbabbbbbbaJaabababababajAAAAAAAAAAABBBBkABBkABABABBaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbbaJbbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABkABJbbaaabababababajAAAAAAAAAAABBkABABkABBJbaJbaJbaaabababababajAAAAAAAAAAA")
    (.three (.three (.leaf
    "BaJbaJbabbabaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkA") (.leaf
    "aJbabaJbabaJbbaJbabaabababababajAAAAAAAAAAABA") (.leaf
    "aJbaJbbababaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABABkA")) (.leaf
    "aJbabaJbabaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABABkABBJbaJbaJbaaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbaJbaJbababbaaabababababajAAAAAAAAAAABBkA")))) (.three (.three (.leaf
    "BaJbaJbabbabaJbaJbaabababababajAAAAAAAAAAABA") (.leaf
    "aJbaJbaJbaJbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABABBBkABBaJbaJbaJbbababaJbaJbaabababababajAAAAAAAAAAABABkABBBkABABBk")
    (.leaf
    "aJbaJbbabaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABABkABBABBaJbaJbaJbbababaJbaJbaabababababajAAAAAAAAAAABABkABBBkABABBk"))
    (.three (.three (.leaf "BaJbaJbabbaJbbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBkABABkA") (.leaf
    "BaJbaJbabbabaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABABkA") (.leaf
    "aJbaJbbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABABkA")) (.leaf
    "BaJbaJbaJbaJbaJbaJbbabbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABABkABBBBBkbbbaJbaJbabababaJaabababababajAAAAAAAAAAABBBABBkABBkABBBABBkABBJbaJbaJbabaJbaJbbaJbbababaaabababababajAAAAAAAAAAABBABBkABBBBBBkABJbaabababababajAAAAAAAAAAAbb")
    (.three (.leaf
    "aJbabaJbaJbbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.leaf
    "aJbaJbbaJbaJbaJbaJbbaJbaJbabaaabababababajAAAAAAAAAAABBABBABBkABkABBkABABAJbaJbabbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBkbbb")
    (.three (.leaf
    "aJbaJbaJbaJbababbaJbbabaJaabababababajAAAAAAAAAAABBBABABBBBABkABBABBBAJbaJbabaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf
    "aJbaJbbabaJbaJbaJbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAAb")
    (.leaf "aJbaJbbabababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABkABJbbaaabababababajAAAAAAAAAAA")))) (.three
    (.three (.leaf
    "aJbaJbbaJbbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABABABBBkbaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABBk")
    (.leaf
    "aJbaJbaJbaJbaJbbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABaJaabababababajAAAAAAAAAAABBBBkABkABBBJbbbbaJbbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABkABBABBBAJbaJbabaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJbaJbbbaJbaabababababajAAAAAAAAAAABABABBBBBBkABJbaabababababajAAAAAAAAAAABABkABBABABBk"))
    (.leaf
    "aJbaJbbaJbbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABABABBBAJbaJbabababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABBk")
    (.leaf "BaJbaJbabbaJbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkABABkA"))) (.leaf
    "aJbaaabababababajAAAAAAAAAAA")) (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABkABBaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBkABBaJbaJbaJbbaJbbaJbaaabababababajAAAAAAAAAAABBABABBBkABkABk")
    (.three (.leaf "aJbaJbbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBBJbbbbaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")
    (.leaf
    "aJbaJbbaJbbaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABABkABBABaJbaJbababaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABABkABBaJbaJbaJbbaJbbbbaJaabababababajAAAAAAAAAAABBBBkABkABABBk"))
    (.three (.three (.leaf "aJbaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkA") (.leaf
    "BaJbaJbabaJbaJbaJbbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBJbbaabababababajAAAAAAAAAAABkABBkABBBBkABkA")
    (.leaf
    "aJbabaJbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABkABBABaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBAJbaJbababaJbbabaJbabbaabababababajAAAAAAAAAAABkABBBABABABBBkABkABk"))
    (.leaf "BaJbaJbabbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABkA") (.three (.leaf
    "BaJbaJbabaJbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAABBBBBBABJbaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "BaJbaJbaJbbaJbaJbabbaJbbabaJaabababababajAAAAAAAAAAABBBABABBBBABaJaabababababajAAAAAAAAAAABBBkbbbb") (.leaf
    "BaJbaJbaJbbbaJbaJbbababaJaabababababajAAAAAAAAAAABBBABBABBABkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABJbaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbaJbaJbaJbbaJbbbaJbaaabababababajAAAAAAAAAAABBABABkABBBkABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkbbbb"))))
    (.three (.three (.three (.leaf
    "BaJbaJbaJbbbaJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABABBkABkABJbbaJbbbabaabababababajAAAAAAAAAAABABBABBBkABBk")
    (.leaf
    "aJbaJbaJbaJbabaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBkABkABBBABJbaJbaJbabbbababaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAABBBABBBkABBk")
    (.leaf
    "aJbabaJbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABABBBkABBaJbaJbaJbbaJbbaJbabaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBkABBBkABAJbaJbabaabababababajAAAAAAAAAAABABBBkABBk"))
    (.leaf "BaJbaJbabbaaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBABkABkABkABBBkbbaJbabaJbaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBABkABkABkABBaJbaJbaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkABABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBABkABkABkABBBkABBaJbaJbaJbbababaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABkABJbbaaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "BaJbaJbabaJbaJbababaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABABBBABBkbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA")
    (.leaf "aJbabaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAA") (.three
    (.leaf "aJbabaJbababaJbaJaabababababajAAAAAAAAAAABBBkABABBABBk") (.leaf
    "aJbabaJbaJbaJbaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABBBBABkABBkbaJbbaJbabbabaJbbaabababababajAAAAAAAAAAABkABBkABkABABABBABBk")
    (.leaf
    "BaJbaJbabbaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBABBkbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkA")))
    (.leaf
    "BaJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBkABBJbaJbaJbaJbbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABABBBBBBJbbbbaJbaJbabaJbaJbbbbaabababababajAAAAAAAAAAABkABABBABkABABBBBBAJaabababababajAAAAAAAAAAA")))

theorem piece014_valid : validTree 4096 [2049] piece014 324 16 = true := by decide +kernel

def piece015 : Tree :=
    (.three (.three (.three (.leaf
    "BaJbaJbabbaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBBABABJbaJbaJbaJbbbababaJbbaJbbaabababababajAAAAAAAAAAABkABBABBBkABkABBBJbaJbaJbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABBABBkABkABBBJbbbbaJbbbbbaJaabababababajAAAAAAAAAAABBBBkABBBABkABk")
    (.leaf "BaJbaJbaJbbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBkA") (.leaf
    "BaJbaJbaJbaJbaJbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBABaJaabababababajAAAAAAAAAAABBBBBkABABJbbaJbabbaJbabbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABkABBBJbbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.leaf "BaJbaJbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkA") (.three (.leaf
    "aJbaJbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbaJbaJbaJbaJbaJbbaabababababajAAAAAAAAAAABkABBkABBkABABkABBkA") (.leaf
    "aJbabaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABkABBABBaJbaJbaJbaJbaJbabaJbbbaJbaabababababajAAAAAAAAAAABABABBBBBABaJaabababababajAAAAAAAAAAABBBBkABkABk")))
    (.three (.three (.leaf "aJbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkA") (.leaf
    "BaJbaJbabbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABkABk") (.leaf
    "BaJbaJbabaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABkABk")) (.three
    (.three (.leaf "BaJbaJbaJbbaJbaJbabbabaJaabababababajAAAAAAAAAAABBBABABkABkABBkA") (.leaf
    "BaJbaJbaJbaJbaJbaJbbabbabaJaabababababajAAAAAAAAAAABBBABABABkABBBJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBABkABk")
    (.leaf "aJbabaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkA")) (.three (.leaf
    "BaJbaJbabbaJbbaJbbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBBBABBBBJbbbbaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbaJbaJbaJbabaJbbbaJbaJaabababababajAAAAAAAAAAABBBkABBABBBBABABaJbaJbababbbaJbaJaabababababajAAAAAAAAAAABBBkABBABABBBkABBBkbaJbaJbabaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBAJbaJbababaJbababbaJaabababababajAAAAAAAAAAABBBBBkABBBkABkABBBBABaJaabababababajAAAAAAAAAAAaJbaJaabababababajAAAAAAAAAAA")
    (.three (.leaf
    "aJbaJbbabaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbbaJbbabaJaabababababajAAAAAAAAAAABBBABABBBBBkABkABk") (.leaf
    "aJbaJbbabaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA"))) (.leaf
    "aJbaJbbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABJbaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABABBkABkABBJbaJbaJbabaJbaJbbaJbabaJbaabababababajAAAAAAAAAAABABkABABBABBBkABkABkABABBaJbaJbabaJbabaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA"))
    (.three (.three (.three (.leaf
    "aJbabaJbababaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAAb") (.leaf
    "BaJbaJbaJbbaJbaJbabbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBkABkABkAb") (.leaf
    "BaJbaJbaJbbbaJbaJbbaJbbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABJbaabababababajAAAAAAAAAAABABABBABBABBBBBAJaabababababajAAAAAAAAAAA"))
    (.three (.leaf
    "aJbaJbaJbaJbabaJbbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABkABABJbbaJbabaJbaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABBBBBJbbbbbaabababababajAAAAAAAAAAABkABABABBBBBBBkbbbbbb")
    (.leaf "BaJbaJbabbabaJbaJbaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBBABaJaabababababajAAAAAAAAAAAbb")
    (.leaf "aJbabaJbababbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")) (.leaf
    "aJbabaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkbbbbbb")) (.three (.leaf
    "aJbaJbbababaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBABAJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABkABk")
    (.leaf "BaJbaJbabaJbaJbababaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBABBJbbaabababababajAAAAAAAAAAABkAbb")
    (.three (.leaf "BaJbaJbabbaJbbabaJbaaabababababajAAAAAAAAAAABBABk") (.leaf
    "BaJbaJbaJbbaJbaJbabbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBABABBBBkbbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBBBkABkABk")
    (.leaf "aJbabaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAA"))) (.three
    (.leaf "aJbaJbbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABkABk") (.three (.three (.leaf
    "BaJbaJbabbabaJbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAABkA") (.leaf
    "aJbabaJbaJbbaJbababaabababababajAAAAAAAAAAABA") (.leaf
    "aJbaJbbabaJbbabaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABABBBBBABkABk")) (.leaf
    "aJbabaJbaJbbaJbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBkABBABAJbaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBABkABk")
    (.leaf "aJbaJbbabaJbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBBBBABkABk")) (.leaf
    "aJbaJbaJbaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkABkAb")))) (.three (.three (.three (.three (.leaf
    "aJbaJbbabaJbbaJbaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbbaJbabaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABBBkABkABBABaJbaJbabaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkABA")
    (.leaf "BaJbaJbabbaJbbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBAJaabababababajAAAAAAAAAAA")) (.leaf
    "aJbaJbbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABkABBJbbbaJbbaJbaJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbabbaJaabababababajAAAAAAAAAAABBBBBkABkABBBBBABBJbbaabababababajAAAAAAAAAAABkABBkA"))
    (.three (.leaf
    "BaJbaJbabbaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbaJbbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABkABBABaJbaJbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABk"))
    (.leaf
    "BaJbaJbaJbaJbaJbabaJbabaJbabaJaabababababajAAAAAAAAAAABBBABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkABkABBBkABBaJbaJbaJbbabaJbbaJbaabababababajAAAAAAAAAAABABABkABA"))
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABJbbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABBkABBJbaJbaJbaJbbaJbbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBJbbaabababababajAAAAAAAAAAABkABBABBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBkABBAJbaJbaJbaJbaJbabbaaabababababajAAAAAAAAAAABBkABkABBBABBBBBAJaabababababajAAAAAAAAAAA")))

theorem piece015_valid : validTree 4096 [2049] piece015 324 124 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive

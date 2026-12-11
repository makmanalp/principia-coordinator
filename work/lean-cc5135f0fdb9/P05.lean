import Collatz.Community.Ledger.CrestClassSuffices

/-! Certificate pieces 5 of 22 for the crests `c ≡ 2049 (mod 4096)` (tree of note n-ff83474539, bf.py 5 16 400000 1048576,
found by computer search by @mali). Each piece is a subtree checked by the kernel at its own `(a, b)`. -/

namespace CollatzConjecture.CrestClassThinFive

open CrestClassSuffices TowerJumpIsCollatz

def piece012 : Tree :=
    (.three (.leaf "BaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkA") (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBkABABaJbaJbaJbbaJbaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBABkABJbbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABkABBABaJbaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBkbbababaJbbabaJaabababababajAAAAAAAAAAABBBABABBkABBkABBaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.three (.leaf
    "BaJbaJbabbaJbaJbaJbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBkABkABBJbbbaaabababababajAAAAAAAAAAABBkA") (.leaf
    "BaJbaJbabaJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkA") (.three
    (.leaf
    "BaJbaJbaJbbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.leaf
    "BaJbaJbabbaJbaJbaJbaJbabbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBBBABkABBABBBABBJbbbaJbabaJbaabababababajAAAAAAAAAAABABkABABaJbaJbabaJbbaJbbaJaabababababajAAAAAAAAAAABBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "aJbabbaJbaJbbaJaabababababajAAAAAAAAAAA"))) (.three (.three (.three (.leaf
    "aJbaJbbbaJbaJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbbaJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbaJbbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBBJbbbaabababababajAAAAAAAAAAAb")) (.leaf
    "aJbaJbaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABkABABaJbaJbababaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBAJaabababababajAAAAAAAAAAABBBkA")
    (.leaf
    "aJbaJbaJbaJbaJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBkABBBBBkABABaJbaJbabaJbbbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABkABBBABkABABaJbaJbababaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBAJaabababababajAAAAAAAAAAABBBkA"))
    (.leaf
    "aJbaJbbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBBkbbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABkABBJbbbaJbaJbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBABBBABaJbaJbaJbbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABABABkABBBBaJbaJbabaJbaJbbbaJbaaabababababajAAAAAAAAAAABBABABkABBkABkABkAb")
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbababaJbaabababababajAAAAAAAAAAABABkABABkABBBABBBABaJbaJbaJbbaJbabbaabababababajAAAAAAAAAAABkABBBABBBBABJbaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABABBkABkA")
    (.leaf
    "aJbaJbbbaJbaJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBBkABBAJbaJbaJbaJbaJbabbaaabababababajAAAAAAAAAAABBkABkABBBABBBBBkABABaJbaJbaJbbaJbaJbbaJbabaabababababajAAAAAAAAAAABABBBABBBABkABJbbaJbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBkABABkABBJbbaJbaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABkABkA")
    (.leaf
    "BaJbaJbaJbbbaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABABBkABBkbaJbaJbbbaJaabababababajAAAAAAAAAAA"))))
    (.three (.leaf "BaJbaJbabaabababababajAAAAAAAAAAA") (.three (.three (.leaf
    "aJbaJbbbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABk") (.leaf
    "BaJbaJbaJbaJbaJbaJbaJbaJbababbaaabababababajAAAAAAAAAAABBkABkABBABBkABABABBkABBkABBaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBaJbaJbabaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkbbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBBkABABBBBABaJaabababababajAAAAAAAAAAAbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBJbbbaJbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBBBBBkbbbbaJbaJbabaJaabababababajAAAAAAAAAAABBBABaJaabababababajAAAAAAAAAAA")
    (.three (.three (.leaf "BaJbaJbaJbbbaJbbaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBABkA") (.leaf
    "aJbabaJbaJbabbaJbaJbbaaabababababajAAAAAAAAAAABBkABABA") (.leaf
    "aJbabbaJbaJbbbaJbaaabababababajAAAAAAAAAAA")) (.leaf
    "BaJbaJbaJbbbaJbbaJbaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABBBABABkABBkA") (.leaf
    "BaJbaJbabbaJbaJbbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAABBBkA"))) (.three (.three
    (.leaf "BaJbaJbabbaJbababaJbaabababababajAAAAAAAAAAABABA") (.leaf
    "aJbabbaJbaJbaJbaJbabaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBABBBJbbbaabababababajAAAAAAAAAAABkABkABBBkABA")
    (.leaf "aJbabbaJbaJbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA")) (.leaf
    "BaJbaJbabaJbaJbabbbaJbaJaabababababajAAAAAAAAAAABBBkABBABABkABBkA") (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABkABABkABBBBJbbbbaJaabababababajAAAAAAAAAAA")
    (.leaf
    "aJbabbaJbaJbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABBBkABBBABaJbaJbababaJbbaJbabaaabababababajAAAAAAAAAAABBABaJaabababababajAAAAAAAAAAABBBABBBBBkABkABJbbaJbbabaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABkA")
    (.leaf
    "aJbaJbbaJbaJbaJbaJbaJbabbaaabababababajAAAAAAAAAAABBkABkABBBABBBBBkABkABABBaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAAaJaabababababajAAAAAAAAAAA")))
    (.leaf "aJbaJbbbaJbaJaabababababajAAAAAAAAAAA")) (.three (.three (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABABABkABABBkbaJbaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA")
    (.leaf
    "BaJbaJbabaJbaJbaJbbbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBABABABBkABBkABBaJbaJbaJbbababaJbaJbabaabababababajAAAAAAAAAAABABBBkABBkABkA")
    (.leaf
    "BaJbaJbaJbbaJbaJbababbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABABABBAJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABaJbaJbabaJbbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBABJbbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBkABABkABkAb"))
    (.three (.leaf
    "BaJbaJbaJbaJbaJbaJbbabababaJbaJaabababababajAAAAAAAAAAABBBkABABBABkABBkABkABABaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBBaJbaJbabaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABkABBBBBaJbaJbabaJbaJbbbaJbabaabababababajAAAAAAAAAAABABBBABkABkABkABkABkAb")
    (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbaJbbabaJaabababababajAAAAAAAAAAABBBABABBABABkABABBABkABBBaJbaJbabaJbaJbbbbaJaabababababajAAAAAAAAAAABBBBkABkABBBaJbaJbaJbbaaabababababajAAAAAAAAAAABBkABABABBAJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBBaJbaJbabaJbabbaJbbaJaabababababajAAAAAAAAAAABBBBBBkABAJbaJbaJbbbabaJbaJbaabababababajAAAAAAAAAAABABkABBBABABBkABABBJbbbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBkA")
    (.three (.leaf
    "BaJbaJbabbaJbaJbbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBABABABBAJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBJbaJbaJbabaJbabbbaJaabababababajAAAAAAAAAAABBBBABkABBBABABkABkAb")
    (.leaf
    "aJbaJbaJbaJbaJbbababaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABaJaabababababajAAAAAAAAAAABBBBABABBBJbbbaJbaJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBkABkA")
    (.leaf
    "aJbaJbbaJbaJbaJbbaJbabaJbaJbaabababababajAAAAAAAAAAABABkABBBkABBkABBBBABkABJbbaJbbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABkABkA")))
    (.leaf
    "aJbaJbaJbaJbabaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBkABBABJbaJbaJbabbbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBBBABaJaabababababajAAAAAAAAAAABBBABkABABaJbaJbaJbbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABkA"))))

theorem piece012_valid : validTree 4096 [2049] piece012 324 184 = true := by decide +kernel

def piece013 : Tree :=
    (.three (.three (.three (.leaf "BaJbaJbabbaJbaJbaabababababajAAAAAAAAAAA") (.three (.leaf
    "BaJbaJbaJbaJbaJbabaJbababaaabababababajAAAAAAAAAAABBABBkABkABABBkABBkA") (.three (.three (.leaf
    "BaJbaJbabaJbaJbabbaJbaJbabbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABBBABABBkbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBkABkABJbbabaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBAJaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbaJbbbabaJbbaJbaJbaJbabaabababababajAAAAAAAAAAABABBBkABBABBkABBkABBkA") (.leaf
    "aJbaJbbaJbaJbababbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBBABaJaabababababajAAAAAAAAAAAbb")) (.leaf
    "aJbabbaJbababaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkA") (.leaf
    "aJbaJbbbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkbb")) (.leaf
    "BaJbaJbaJbbaJbaJbababaabababababajAAAAAAAAAAABABBBBABaJaabababababajAAAAAAAAAAA")) (.three (.leaf
    "BaJbaJbabaJbaJbabaJbaJbabaJbaaabababababajAAAAAAAAAAABBABkABABABBBkABkABABBkABBaJbaJbaJbbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBJbbaabababababajAAAAAAAAAAA")
    (.leaf "aJbabbaJbaJbaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbaJbbaJbaabababababajAAAAAAAAAAABABABkABABABBBkABkABABBkABBaJbaJbaJbbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABBJbbaabababababajAAAAAAAAAAA")))
    (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbabaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBBABaJaabababababajAAAAAAAAAAABBBkABBkABBkA")
    (.leaf
    "BaJbaJbaJbbbaJbbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBkABkABABBkbaJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf
    "BaJbaJbaJbaJbaJbaJbbababaJbbaJaabababababajAAAAAAAAAAABBBBBBBBABBBBJbbbbaabababababajAAAAAAAAAAABkABABBkABBkA"))
    (.three (.leaf "BaJbaJbaJbbbabaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBkABBkA") (.leaf
    "aJbaJbbbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABABkABBJbaJbaJbaJbbabababaabababababajAAAAAAAAAAABABBBBkABBkABBkA")
    (.leaf "aJbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABBkABBkA")) (.three (.leaf
    "BaJbaJbaJbbbaJbaJbaJbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBkABBBkABkABJbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkA") (.leaf
    "aJbaJbaJbaJbaJbbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABkABJbbbaJbaabababababajAAAAAAAAAAABABABBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf "aJbabaJbaJbabaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBABkABA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABABBkABBkA") (.three (.leaf
    "aJbabaJbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABkABA") (.leaf
    "BaJbaJbabaJbaJbaJbbbbaJbaJaabababababajAAAAAAAAAAABBBkABBkABABBkABBkA") (.leaf
    "aJbaJbbbabaJbaJaabababababajAAAAAAAAAAA")))) (.three (.three (.leaf "aJbabaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbabaJbaJbaJbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBkABkABABBkABBaJbaJbaJbbaJbbaJbaJbaabababababajAAAAAAAAAAABABkABBkABk")
    (.leaf "BaJbaJbaJbbbabaJbaJaabababababajAAAAAAAAAAABBBkABABk")) (.three (.three (.leaf
    "BaJbaJbaJbbaJbaJbababaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAABBBBBABABkABBJbbbabaaabababababajAAAAAAAAAAA")
    (.leaf
    "BaJbaJbaJbbbaJbbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBABABkABBJbbbabaaabababababajAAAAAAAAAAA")
    (.leaf "BaJbaJbabbaJbababaJaabababababajAAAAAAAAAAABBBABBkABk")) (.leaf
    "BaJbaJbabbaJbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBABkABABBAJbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBBaJbaJbabaJbabaJbaJbabaabababababajAAAAAAAAAAABABBBkABBkABABkABkAb")
    (.leaf "BaJbaJbaJbbaJbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABABkABBJbbbabaaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbaJbaJbaaabababababajAAAAAAAAAAABBABk")) (.three (.three (.three (.leaf
    "aJbaJbbbabaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkAb") (.leaf
    "BaJbaJbabbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBAJaabababababajAAAAAAAAAAA") (.three (.leaf
    "aJbabaJbaJbabbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBBBkbbbb") (.leaf
    "aJbabaJbaJbaJbaJbaJbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBBBBABkABBkbababaJbbabbabbaJbaJaabababababajAAAAAAAAAAABBBkABBBABABABBkABBABAJbaJbaJbbbabbabaaabababababajAAAAAAAAAAABBABBBBBBABaJaabababababajAAAAAAAAAAA")
    (.leaf "aJbaJbbbababaJaabababababajAAAAAAAAAAA"))) (.three (.three (.leaf
    "aJbabaJbaJbabbaJbaJbaJbaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBkABBBBBBABJbaabababababajAAAAAAAAAAABABkABA")
    (.leaf "aJbabbaJbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBABBkA") (.leaf
    "BaJbaJbabbaJbaJbbaJbabaJbbaJaabababababajAAAAAAAAAAABBBBBBBBkABBBJbbbaabababababajAAAAAAAAAAABk")) (.leaf
    "BaJbaJbaJbbbababaJbaJbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABBBkABBABkABABBkABBaJbaJbaJbbabaJbaJbaJbaaabababababajAAAAAAAAAAABBABkABBkABBBBAJbaJbabaJbbaJbabaJbaJbaJbaabababababajAAAAAAAAAAABABkABBBBABBkABABABAJbaJbabaJbaJbaaabababababajAAAAAAAAAAABBABkABBABABaJbaJbaJbaabababababajAAAAAAAAAAABABkA")
    (.leaf "aJbabbaJbaJbbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABBBABBkA")) (.three (.leaf
    "BaJbaJbaJbbbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "aJbabaJbaJbaJbbbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABkABBBABBkA") (.leaf
    "BaJbaJbaJbbaJbaJbaJbaJbaJbabbaabababababajAAAAAAAAAAABkABBBABkABkABBBkABBkA"))) (.three (.three (.leaf
    "aJbabaJbaJbabbaJbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABkABABBABBkA") (.three (.leaf
    "aJbabaJbaJbaJbbbaJbaJbaaabababababajAAAAAAAAAAABBABkABBBkABBABBkA") (.leaf
    "aJbaJbbbabaJbbaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbaJbaJbabaJbbbaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBkABkABBBkABkABABBkbaJbaJbbaJaabababababajAAAAAAAAAAA"))
    (.leaf
    "aJbaJbaJbaJbaJbbaJbbaJbabaJaabababababajAAAAAAAAAAABBBABBBkABkABABBaJbaJbabaJbabaaabababababajAAAAAAAAAAABBABBABBBBkABABAJbaJbabbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABBkABBBBBAJaabababababajAAAAAAAAAAAabaJbaJbbaJaabababababajAAAAAAAAAAA"))
    (.leaf "aJbaJbbaJbaJbaJbaabababababajAAAAAAAAAAABABk") (.three (.leaf
    "aJbaJbaJbaJbabaJbaJbbaJbaJbbaJaabababababajAAAAAAAAAAABBBBBBBABkABBBJbbbbaaabababababajAAAAAAAAAAABBkABBkABBABBkA")
    (.leaf "BaJbaJbaJbbbaJbbaJbabaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABkABBBkABBkA") (.leaf
    "BaJbaJbaJbbbabaJbaJbaJbabaJbaJaabababababajAAAAAAAAAAABBBkABABBBABBBABBkbaJbaJbaJaabababababajAAAAAAAAAAABBBkABkABABBkbaJbabaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABaJaabababababajAAAAAAAAAAA")))
    (.three (.leaf
    "aJbaJbaJbaJbaJbaJbaJbababaJaabababababajAAAAAAAAAAABBBABBkABABBBkABBJbbbaJbaJbaabababababajAAAAAAAAAAABABkABBABBkA")
    (.leaf "BaJbaJbabaJbaJbaJbbbaJaabababababajAAAAAAAAAAABBBBABaJaabababababajAAAAAAAAAAA") (.leaf
    "BaJbaJbaJbbbaJbaJbaJbabaJaabababababajAAAAAAAAAAABBBABBBBABABkABBJbaJbaJbaJbbabababaabababababajAAAAAAAAAAABABBBBkABBkABBAJbaJbabaJbbaJbaJaabababababajAAAAAAAAAAABBBkABBBBBAJaabababababajAAAAAAAAAAA"))))

theorem piece013_valid : validTree 4096 [2049] piece013 324 292 = true := by decide +kernel

end CollatzConjecture.CrestClassThinFive

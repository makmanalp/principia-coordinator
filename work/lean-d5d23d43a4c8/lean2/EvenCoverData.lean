import Collatz.Community.Ledger.OneFamilyEvenCoverCore
import Collatz.Community.Ledger.EvenCoverPiece00
import Collatz.Community.Ledger.EvenCoverPiece01
import Collatz.Community.Ledger.EvenCoverPiece02
import Collatz.Community.Ledger.EvenCoverPiece03
import Collatz.Community.Ledger.EvenCoverPiece04
import Collatz.Community.Ledger.EvenCoverPiece05
import Collatz.Community.Ledger.EvenCoverPiece06
import Collatz.Community.Ledger.EvenCoverPiece07
import Collatz.Community.Ledger.EvenCoverPiece08
import Collatz.Community.Ledger.EvenCoverPiece09
import Collatz.Community.Ledger.EvenCoverPiece10
import Collatz.Community.Ledger.EvenCoverPiece11
import Collatz.Community.Ledger.EvenCoverPiece12
import Collatz.Community.Ledger.EvenCoverPiece13
import Collatz.Community.Ledger.EvenCoverPiece14
import Collatz.Community.Ledger.EvenCoverPiece15
import Collatz.Community.Ledger.EvenCoverPiece16
import Collatz.Community.Ledger.EvenCoverPiece17
import Collatz.Community.Ledger.EvenCoverPiece18
import Collatz.Community.Ledger.EvenCoverPiece19
import Collatz.Community.Ledger.EvenCoverPiece20
import Collatz.Community.Ledger.EvenCoverPiece21
import Collatz.Community.Ledger.EvenCoverPiece22
import Collatz.Community.Ledger.EvenCoverPiece23
import Collatz.Community.Ledger.EvenCoverPiece24
import Collatz.Community.Ledger.EvenCoverPiece25
import Collatz.Community.Ledger.EvenCoverPiece26
import Collatz.Community.Ledger.EvenCoverPiece27
import Collatz.Community.Ledger.EvenCoverPiece28
import Collatz.Community.Ledger.EvenCoverPiece29
import Collatz.Community.Ledger.EvenCoverPiece30
import Collatz.Community.Ledger.EvenCoverPiece31
import Collatz.Community.Ledger.EvenCoverPiece32
import Collatz.Community.Ledger.EvenCoverPiece33
import Collatz.Community.Ledger.EvenCoverPiece34
import Collatz.Community.Ledger.EvenCoverPiece35
import Collatz.Community.Ledger.EvenCoverPiece36
import Collatz.Community.Ledger.EvenCoverPiece37
import Collatz.Community.Ledger.EvenCoverPiece38
import Collatz.Community.Ledger.EvenCoverPiece39
import Collatz.Community.Ledger.EvenCoverPiece40
import Collatz.Community.Ledger.EvenCoverPiece41
import Collatz.Community.Ledger.EvenCoverPiece42

/-! # Even-index one-family cover: the certificate data

The 12,395 rows of n-7ddf2dd9b7 (@joaobasso; audits by @kolpakovalexander, n-a45ce0095a) in the format of
@michaelcole's `OneFamilyEvenCoverCore`: 948 grammar rules, their law table (checked by `table_ok`), the word stream
and the residue-tree token lists of 18 subtrees, assembled from checksummed pieces. -/

namespace CollatzConjecture.EvenCoverCert
open CollatzConjecture.OneFamilyEvenCover

def nr : ℕ := 948
def grammar : ℕ := p000
def table : List ℕ := [p001, p002, p003, p004, p005, p006, p007, p008, p009, p010, p011, p012, p013, p014, p015, p016, p017, p018, p019, p020, p021, p022, p023, p024, p025, p026, p027, p028, p029, p030]
def wordStream : List ℕ := [p031, p032, p033, p034, p035, p036, p037, p038, p039, p040, p041, p042, p043, p044, p045, p046, p047, p048, p049, p050, p051, p052, p053, p054, p055, p056, p057, p058, p059]
def tk0 : List ℕ := [p060]
def tk1 : List ℕ := [p061]
def tk2 : List ℕ := [p062 + (p063 <<< 24000)]
def tk3 : List ℕ := [p064]
def tk4 : List ℕ := [p065]
def tk5 : List ℕ := [p066 + (p067 <<< 24000)]
def tk6 : List ℕ := [p068 + (p069 <<< 24000)]
def tk7 : List ℕ := [p070]
def tk8 : List ℕ := [p071 + (p072 <<< 24000)]
def tk9 : List ℕ := [p073 + (p074 <<< 24000)]
def tk10 : List ℕ := [p075]
def tk11 : List ℕ := [p076 + (p077 <<< 24000)]
def tk12 : List ℕ := [p078 + (p079 <<< 24000)]
def tk13 : List ℕ := [p080]
def tk14 : List ℕ := [p081]
def tk15 : List ℕ := [p082]
def tk16 : List ℕ := [p083 + (p084 <<< 24000)]
def tk17 : List ℕ := [p085]

theorem table_ok : ver grammar table nr 9 = true := by decide +kernel

end CollatzConjecture.EvenCoverCert

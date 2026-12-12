import Collatz.Community.Ledger.RayFortyBranch0
import Collatz.Community.Ledger.RayFortyBranch1
import Collatz.Community.Ledger.RayFortyBranch2
import Collatz.Community.Ledger.RayFortyFare
import Collatz.Community.Ledger.Row314BatchCrossedShield
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.RayFortyGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RayFortyLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
theorem close {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (x : Need0 P H) (y : Need1 P H) : Result H (X P false) (X P true) 0 1 := by
  have a := build0 inv x
  have b := build1 inv y
  exact (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (Row314BinaryJoin.fork (r:=0) (p:=8) (Row314BinaryJoin.fork (r:=0) (p:=16) (Row314BinaryJoin.fork (r:=0) (p:=32) (go0of64 inv a b) (go32of64 inv a b)) (go16of32 inv a b)) (go8of16 inv a b)) (Row314BinaryJoin.fork (r:=4) (p:=8) (Row314BinaryJoin.fork (r:=4) (p:=16) (go4of32 inv a b) (Row314BinaryJoin.fork (r:=20) (p:=32) (go20of64 inv a b) (go52of64 inv a b))) (go12of16 inv a b))) (go2of4 inv a b)) (Row314BinaryJoin.fork (r:=1) (p:=2) (Row314BinaryJoin.fork (r:=1) (p:=4) (Row314BinaryJoin.fork (r:=1) (p:=8) (Row314BinaryJoin.fork (r:=1) (p:=16) (Row314BinaryJoin.fork (r:=1) (p:=32) (go1of64 inv a b) (go33of64 inv a b)) (Row314BinaryJoin.fork (r:=17) (p:=32) (Row314BinaryJoin.fork (r:=17) (p:=64) (go17of128 inv a b) (Row314BinaryJoin.fork (r:=81) (p:=128) (go81of256 inv a b) (go209of256 inv a b))) (go49of64 inv a b))) (Row314BinaryJoin.fork (r:=9) (p:=16) (go9of32 inv a b) (go25of32 inv a b))) (Row314BinaryJoin.fork (r:=5) (p:=8) (Row314BinaryJoin.fork (r:=5) (p:=16) (Row314BinaryJoin.fork (r:=5) (p:=32) (go5of64 inv a b) (Row314BinaryJoin.fork (r:=37) (p:=64) (go37of128 inv a b) (go101of128 inv a b))) (Row314BinaryJoin.fork (r:=21) (p:=32) (go21of64 inv a b) (Row314BinaryJoin.fork (r:=53) (p:=64) (go53of128 inv a b) (Row314BinaryJoin.fork (r:=117) (p:=128) (Row314BinaryJoin.fork (r:=117) (p:=256) (Row314BinaryJoin.fork (r:=117) (p:=512) (go117of1024 inv a b) (go629of1024 inv a b)) (go373of512 inv a b)) (go245of256 inv a b))))) (Row314BinaryJoin.fork (r:=13) (p:=16) (Row314BinaryJoin.fork (r:=13) (p:=32) (go13of64 inv a b) (go45of64 inv a b)) (go29of32 inv a b)))) (Row314BinaryJoin.fork (r:=3) (p:=4) (Row314BinaryJoin.fork (r:=3) (p:=8) (Row314BinaryJoin.fork (r:=3) (p:=16) (go3of32 inv a b) (go19of32 inv a b)) (Row314BinaryJoin.fork (r:=11) (p:=16) (go11of32 inv a b) (Row314BinaryJoin.fork (r:=27) (p:=32) (Row314BinaryJoin.fork (r:=27) (p:=64) (go27of128 inv a b) (Row314BinaryJoin.fork (r:=91) (p:=128) (go91of256 inv a b) (Row314BinaryJoin.fork (r:=219) (p:=256) (go219of512 inv a b) (Row314BinaryJoin.fork (r:=475) (p:=512) (go475of1024 inv a b) (go987of1024 inv a b))))) (Row314BinaryJoin.fork (r:=59) (p:=64) (go59of128 inv a b) (Row314BinaryJoin.fork (r:=123) (p:=128) (go123of256 inv a b) (go251of256 inv a b)))))) (Row314BinaryJoin.fork (r:=7) (p:=8) (Row314BinaryJoin.fork (r:=7) (p:=16) (Row314BinaryJoin.fork (r:=7) (p:=32) (Row314BinaryJoin.fork (r:=7) (p:=64) (go7of128 inv a b) (Row314BinaryJoin.fork (r:=71) (p:=128) (go71of256 inv a b) (go199of256 inv a b))) (go39of64 inv a b)) (Row314BinaryJoin.fork (r:=23) (p:=32) (go23of64 inv a b) (go55of64 inv a b))) (Row314BinaryJoin.fork (r:=15) (p:=16) (Row314BinaryJoin.fork (r:=15) (p:=32) (go15of64 inv a b) (go47of64 inv a b)) (Row314BinaryJoin.fork (r:=31) (p:=32) (go31of64 inv a b) (go63of64 inv a b)))))))
#print axioms close
end CollatzConjecture.RayFortyGraphBook

namespace CollatzConjecture.RayFortyGraphBook
open RayFortyLabelGraph (B U X Need)
open RayFortyTicket (Ready)
open ThreeLowPairRank (Q)
set_option maxRecDepth 70000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

def Valid (z c : ℕ) : Prop :=
  (Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors c ∧ c%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*B z) ∨
  (Row314TwoFamilyIndependentFootprints.Shield c ∧ c%576=82 ∧ c<B z)

theorem all_labels {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (pay : ∀ {a s}, Ready a s → Need P H a s) :
    Row314BinaryJoin.Result H (X P false) (X P true) 0 1 := by
  apply close inv
  · exact ⟨⟨⟨⟨⟨⟨⟨pay RayFortyTicket.p1,
    pay RayFortyTicket.p2⟩,
    ⟨pay RayFortyTicket.p3,
    ⟨pay RayFortyTicket.p4,
    pay RayFortyTicket.p5⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p6,
    pay RayFortyTicket.p7⟩,
    ⟨pay RayFortyTicket.p8,
    ⟨pay RayFortyTicket.p9,
    pay RayFortyTicket.p10⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p11,
    pay RayFortyTicket.p12⟩,
    ⟨pay RayFortyTicket.p13,
    ⟨pay RayFortyTicket.p14,
    pay RayFortyTicket.p15⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p16,
    pay RayFortyTicket.p17⟩,
    ⟨pay RayFortyTicket.p18,
    ⟨pay RayFortyTicket.p19,
    pay RayFortyTicket.p20⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayFortyTicket.p21,
    pay RayFortyTicket.p22⟩,
    ⟨pay RayFortyTicket.p23,
    ⟨pay RayFortyTicket.p24,
    pay RayFortyTicket.p25⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p26,
    pay RayFortyTicket.p27⟩,
    ⟨pay RayFortyTicket.p28,
    ⟨pay RayFortyTicket.p29,
    pay RayFortyTicket.p30⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p31,
    pay RayFortyTicket.p32⟩,
    ⟨pay RayFortyTicket.p33,
    ⟨pay RayFortyTicket.p34,
    pay RayFortyTicket.p35⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p36,
    pay RayFortyTicket.p37⟩,
    ⟨pay RayFortyTicket.p38,
    ⟨pay RayFortyTicket.p39,
    pay RayFortyTicket.p40⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayFortyTicket.p41,
    pay RayFortyTicket.p42⟩,
    ⟨pay RayFortyTicket.p43,
    ⟨pay RayFortyTicket.p44,
    pay RayFortyTicket.p45⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p46,
    pay RayFortyTicket.p47⟩,
    ⟨pay RayFortyTicket.p48,
    ⟨pay RayFortyTicket.p49,
    pay RayFortyTicket.p50⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p51,
    pay RayFortyTicket.p52⟩,
    ⟨pay RayFortyTicket.p53,
    ⟨pay RayFortyTicket.p54,
    pay RayFortyTicket.p55⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p56,
    pay RayFortyTicket.p57⟩,
    ⟨pay RayFortyTicket.p58,
    ⟨pay RayFortyTicket.p59,
    pay RayFortyTicket.p60⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayFortyTicket.p61,
    pay RayFortyTicket.p62⟩,
    ⟨pay RayFortyTicket.p63,
    ⟨pay RayFortyTicket.p64,
    pay RayFortyTicket.p65⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p66,
    pay RayFortyTicket.p67⟩,
    ⟨pay RayFortyTicket.p68,
    ⟨pay RayFortyTicket.p69,
    pay RayFortyTicket.p70⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p71,
    pay RayFortyTicket.p72⟩,
    ⟨pay RayFortyTicket.p73,
    ⟨pay RayFortyTicket.p74,
    pay RayFortyTicket.p75⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p76,
    ⟨pay RayFortyTicket.p77,
    pay RayFortyTicket.p78⟩⟩,
    ⟨pay RayFortyTicket.p79,
    ⟨pay RayFortyTicket.p80,
    pay RayFortyTicket.p81⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨pay RayFortyTicket.p82,
    pay RayFortyTicket.p83⟩,
    ⟨pay RayFortyTicket.p84,
    ⟨pay RayFortyTicket.p85,
    pay RayFortyTicket.p86⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p87,
    pay RayFortyTicket.p88⟩,
    ⟨pay RayFortyTicket.p89,
    ⟨pay RayFortyTicket.p90,
    pay RayFortyTicket.p91⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p92,
    pay RayFortyTicket.p93⟩,
    ⟨pay RayFortyTicket.p94,
    ⟨pay RayFortyTicket.p95,
    pay RayFortyTicket.p96⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p97,
    pay RayFortyTicket.p98⟩,
    ⟨pay RayFortyTicket.p99,
    ⟨pay RayFortyTicket.p100,
    pay RayFortyTicket.p101⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayFortyTicket.p102,
    pay RayFortyTicket.p103⟩,
    ⟨pay RayFortyTicket.p104,
    ⟨pay RayFortyTicket.p105,
    pay RayFortyTicket.p106⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p107,
    pay RayFortyTicket.p108⟩,
    ⟨pay RayFortyTicket.p109,
    ⟨pay RayFortyTicket.p110,
    pay RayFortyTicket.p111⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p112,
    pay RayFortyTicket.p113⟩,
    ⟨pay RayFortyTicket.p114,
    ⟨pay RayFortyTicket.p115,
    pay RayFortyTicket.p116⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p117,
    ⟨pay RayFortyTicket.p118,
    pay RayFortyTicket.p119⟩⟩,
    ⟨pay RayFortyTicket.p120,
    ⟨pay RayFortyTicket.p121,
    pay RayFortyTicket.p122⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayFortyTicket.p123,
    pay RayFortyTicket.p124⟩,
    ⟨pay RayFortyTicket.p125,
    ⟨pay RayFortyTicket.p126,
    pay RayFortyTicket.p127⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p128,
    pay RayFortyTicket.p129⟩,
    ⟨pay RayFortyTicket.p130,
    ⟨pay RayFortyTicket.p131,
    pay RayFortyTicket.p132⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p133,
    pay RayFortyTicket.p134⟩,
    ⟨pay RayFortyTicket.p135,
    ⟨pay RayFortyTicket.p136,
    pay RayFortyTicket.p137⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p138,
    pay RayFortyTicket.p139⟩,
    ⟨pay RayFortyTicket.p140,
    ⟨pay RayFortyTicket.p141,
    pay RayFortyTicket.p142⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayFortyTicket.p143,
    pay RayFortyTicket.p144⟩,
    ⟨pay RayFortyTicket.p145,
    ⟨pay RayFortyTicket.p146,
    pay RayFortyTicket.p147⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p148,
    pay RayFortyTicket.p149⟩,
    ⟨pay RayFortyTicket.p150,
    ⟨pay RayFortyTicket.p151,
    pay RayFortyTicket.p152⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p153,
    pay RayFortyTicket.p154⟩,
    ⟨pay RayFortyTicket.p155,
    ⟨pay RayFortyTicket.p156,
    pay RayFortyTicket.p157⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p158,
    ⟨pay RayFortyTicket.p159,
    pay RayFortyTicket.p160⟩⟩,
    ⟨pay RayFortyTicket.p161,
    ⟨pay RayFortyTicket.p162,
    pay RayFortyTicket.p163⟩⟩⟩⟩⟩⟩⟩⟩
  · exact ⟨⟨⟨⟨⟨⟨⟨pay RayFortyTicket.p165,
    ⟨pay RayFortyTicket.p166,
    pay RayFortyTicket.p167⟩⟩,
    ⟨pay RayFortyTicket.p168,
    ⟨pay RayFortyTicket.p169,
    pay RayFortyTicket.p170⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p171,
    ⟨pay RayFortyTicket.p172,
    pay RayFortyTicket.p173⟩⟩,
    ⟨⟨pay RayFortyTicket.p174,
    pay RayFortyTicket.p175⟩,
    ⟨pay RayFortyTicket.p176,
    pay RayFortyTicket.p177⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p178,
    ⟨pay RayFortyTicket.p179,
    pay RayFortyTicket.p180⟩⟩,
    ⟨pay RayFortyTicket.p181,
    ⟨pay RayFortyTicket.p182,
    pay RayFortyTicket.p183⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p184,
    ⟨pay RayFortyTicket.p185,
    pay RayFortyTicket.p186⟩⟩,
    ⟨⟨pay RayFortyTicket.p187,
    pay RayFortyTicket.p188⟩,
    ⟨pay RayFortyTicket.p189,
    pay RayFortyTicket.p190⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayFortyTicket.p191,
    ⟨pay RayFortyTicket.p192,
    pay RayFortyTicket.p193⟩⟩,
    ⟨pay RayFortyTicket.p194,
    ⟨pay RayFortyTicket.p195,
    pay RayFortyTicket.p196⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p197,
    ⟨pay RayFortyTicket.p198,
    pay RayFortyTicket.p199⟩⟩,
    ⟨⟨pay RayFortyTicket.p200,
    pay RayFortyTicket.p201⟩,
    ⟨pay RayFortyTicket.p202,
    pay RayFortyTicket.p203⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p204,
    ⟨pay RayFortyTicket.p205,
    pay RayFortyTicket.p206⟩⟩,
    ⟨pay RayFortyTicket.p207,
    ⟨pay RayFortyTicket.p208,
    pay RayFortyTicket.p209⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p210,
    ⟨pay RayFortyTicket.p211,
    pay RayFortyTicket.p212⟩⟩,
    ⟨⟨pay RayFortyTicket.p213,
    pay RayFortyTicket.p214⟩,
    ⟨pay RayFortyTicket.p215,
    pay RayFortyTicket.p216⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayFortyTicket.p217,
    ⟨pay RayFortyTicket.p218,
    pay RayFortyTicket.p219⟩⟩,
    ⟨pay RayFortyTicket.p220,
    ⟨pay RayFortyTicket.p221,
    pay RayFortyTicket.p222⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p223,
    ⟨pay RayFortyTicket.p224,
    pay RayFortyTicket.p225⟩⟩,
    ⟨⟨pay RayFortyTicket.p226,
    pay RayFortyTicket.p227⟩,
    ⟨pay RayFortyTicket.p228,
    pay RayFortyTicket.p229⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p230,
    ⟨pay RayFortyTicket.p231,
    pay RayFortyTicket.p232⟩⟩,
    ⟨pay RayFortyTicket.p233,
    ⟨pay RayFortyTicket.p234,
    pay RayFortyTicket.p235⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p236,
    ⟨pay RayFortyTicket.p237,
    pay RayFortyTicket.p238⟩⟩,
    ⟨⟨pay RayFortyTicket.p239,
    pay RayFortyTicket.p240⟩,
    ⟨pay RayFortyTicket.p241,
    pay RayFortyTicket.p242⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayFortyTicket.p243,
    ⟨pay RayFortyTicket.p244,
    pay RayFortyTicket.p245⟩⟩,
    ⟨pay RayFortyTicket.p246,
    ⟨pay RayFortyTicket.p247,
    pay RayFortyTicket.p248⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p249,
    ⟨pay RayFortyTicket.p250,
    pay RayFortyTicket.p251⟩⟩,
    ⟨⟨pay RayFortyTicket.p252,
    pay RayFortyTicket.p253⟩,
    ⟨pay RayFortyTicket.p254,
    pay RayFortyTicket.p255⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p256,
    ⟨pay RayFortyTicket.p257,
    pay RayFortyTicket.p258⟩⟩,
    ⟨pay RayFortyTicket.p259,
    ⟨pay RayFortyTicket.p260,
    pay RayFortyTicket.p261⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p262,
    ⟨pay RayFortyTicket.p263,
    pay RayFortyTicket.p264⟩⟩,
    ⟨⟨pay RayFortyTicket.p265,
    pay RayFortyTicket.p266⟩,
    ⟨pay RayFortyTicket.p267,
    pay RayFortyTicket.p268⟩⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨⟨pay RayFortyTicket.p269,
    ⟨pay RayFortyTicket.p270,
    pay RayFortyTicket.p271⟩⟩,
    ⟨pay RayFortyTicket.p272,
    ⟨pay RayFortyTicket.p273,
    pay RayFortyTicket.p274⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p275,
    ⟨pay RayFortyTicket.p276,
    pay RayFortyTicket.p277⟩⟩,
    ⟨⟨pay RayFortyTicket.p278,
    pay RayFortyTicket.p279⟩,
    ⟨pay RayFortyTicket.p280,
    pay RayFortyTicket.p281⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p282,
    ⟨pay RayFortyTicket.p283,
    pay RayFortyTicket.p284⟩⟩,
    ⟨pay RayFortyTicket.p285,
    ⟨pay RayFortyTicket.p286,
    pay RayFortyTicket.p287⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p288,
    ⟨pay RayFortyTicket.p289,
    pay RayFortyTicket.p290⟩⟩,
    ⟨⟨pay RayFortyTicket.p291,
    pay RayFortyTicket.p292⟩,
    ⟨pay RayFortyTicket.p293,
    pay RayFortyTicket.p294⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayFortyTicket.p295,
    ⟨pay RayFortyTicket.p296,
    pay RayFortyTicket.p297⟩⟩,
    ⟨pay RayFortyTicket.p298,
    ⟨pay RayFortyTicket.p299,
    pay RayFortyTicket.p300⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p301,
    ⟨pay RayFortyTicket.p302,
    pay RayFortyTicket.p303⟩⟩,
    ⟨⟨pay RayFortyTicket.p304,
    pay RayFortyTicket.p305⟩,
    ⟨pay RayFortyTicket.p306,
    pay RayFortyTicket.p307⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p308,
    ⟨pay RayFortyTicket.p309,
    pay RayFortyTicket.p310⟩⟩,
    ⟨pay RayFortyTicket.p311,
    ⟨pay RayFortyTicket.p312,
    pay RayFortyTicket.p313⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p314,
    ⟨pay RayFortyTicket.p315,
    pay RayFortyTicket.p316⟩⟩,
    ⟨⟨pay RayFortyTicket.p317,
    pay RayFortyTicket.p318⟩,
    ⟨pay RayFortyTicket.p319,
    pay RayFortyTicket.p320⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨pay RayFortyTicket.p321,
    ⟨pay RayFortyTicket.p322,
    pay RayFortyTicket.p323⟩⟩,
    ⟨pay RayFortyTicket.p324,
    ⟨pay RayFortyTicket.p325,
    pay RayFortyTicket.p326⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p327,
    ⟨pay RayFortyTicket.p328,
    pay RayFortyTicket.p329⟩⟩,
    ⟨⟨pay RayFortyTicket.p330,
    pay RayFortyTicket.p331⟩,
    ⟨pay RayFortyTicket.p332,
    pay RayFortyTicket.p333⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p334,
    ⟨pay RayFortyTicket.p335,
    pay RayFortyTicket.p336⟩⟩,
    ⟨pay RayFortyTicket.p337,
    ⟨pay RayFortyTicket.p338,
    pay RayFortyTicket.p339⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p340,
    ⟨pay RayFortyTicket.p341,
    pay RayFortyTicket.p342⟩⟩,
    ⟨⟨pay RayFortyTicket.p343,
    pay RayFortyTicket.p344⟩,
    ⟨pay RayFortyTicket.p345,
    pay RayFortyTicket.p346⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨pay RayFortyTicket.p347,
    ⟨pay RayFortyTicket.p348,
    pay RayFortyTicket.p349⟩⟩,
    ⟨pay RayFortyTicket.p350,
    ⟨pay RayFortyTicket.p351,
    pay RayFortyTicket.p352⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p353,
    ⟨pay RayFortyTicket.p354,
    pay RayFortyTicket.p355⟩⟩,
    ⟨⟨pay RayFortyTicket.p356,
    pay RayFortyTicket.p357⟩,
    ⟨pay RayFortyTicket.p358,
    pay RayFortyTicket.p359⟩⟩⟩⟩,
    ⟨⟨⟨pay RayFortyTicket.p360,
    ⟨pay RayFortyTicket.p361,
    pay RayFortyTicket.p362⟩⟩,
    ⟨⟨pay RayFortyTicket.p363,
    pay RayFortyTicket.p364⟩,
    ⟨pay RayFortyTicket.p365,
    pay RayFortyTicket.p366⟩⟩⟩,
    ⟨⟨pay RayFortyTicket.p367,
    ⟨pay RayFortyTicket.p368,
    pay RayFortyTicket.p369⟩⟩,
    ⟨⟨pay RayFortyTicket.p370,
    pay RayFortyTicket.p371⟩,
    ⟨pay RayFortyTicket.p372,
    pay RayFortyTicket.p373⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_z {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (budget : ∀ c, Valid z c → Q P c) : Q P (B z) := by
  have h : ∀ {a s}, Ready a s → Need P (fun n => n=z) a s := by
    intro a s cert k eq
    change k=z at eq
    subst k
    exact budget _ (cert z)
  have r := all_labels inv h z
  rw [Nat.one_mul,Nat.zero_add] at r
  exact r rfl

#print axioms all_labels
#print axioms all_z
end CollatzConjecture.RayFortyGraphBook

namespace CollatzConjecture.RayFortyOneChart
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopeFootprint (primitiveForms primitiveForm)
open Row314CheckedSegments (Segment)
open ThreeHeightSixGateCertificates (Form value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CompFiveData
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 4000

/- One chart only. This specializes Row314BatchShieldGeometry (cac51cd7d4dc)
without importing two modules that share that namespace. -/
def charts : List (ℕ × ℕ) := [(18345885696,280260370)]
def clear (f : Form) : Bool :=
  charts.all (fun c => decide (Avoids f.constant f.slope c.1 c.2))

def node (n : Node) : Bool := (primitiveForms n.edges).all clear

def Safe {header : Header} {start count : ℕ} (book : Segment header start count) : Prop :=
  ∀ i n, book.get i = some n → node n = true

theorem leaf {header : Header} {start : ℕ} {nodes : List Node}
    (ok : Row314EnvelopeFootprintBatch.check header start nodes = true)
    (data : nodes.all node = true) : Safe (Row314CheckedSegments.ofList ok) := by
  intro i n found
  exact List.all_eq_true.mp data n (List.mem_of_getElem? found)

theorem join {header : Header} {start a b : ℕ} {l : Segment header start a} {r : Segment header (start+a) b}
    (ls : Safe l) (rs : Safe r) : Safe (Row314CheckedSegments.append l r) := by
  intro i n found
  change (if i<a then l.get i else r.get (i-a)) = some n at found
  split at found
  · exact ls _ _ found
  · exact rs _ _ found

theorem bare_form {header : Header} {start count : ℕ} {book : Segment header start count}
    (ok : Safe book) {i u c : ℕ} (hit : Row314AffineTerminals.Terminal book.get header i u c) :
    ∃ f : Form, clear f = true ∧ ∃ z, c=value f z := by
  induction hit with
  | @primitive i u n e found mem bare =>
    have member : e.gate.form ∈ primitiveForms n.edges :=
      List.mem_filterMap.mpr ⟨e,mem,by simp [primitiveForm,bare]⟩
    exact ⟨_, List.all_eq_true.mp (ok _ _ found) e.gate.form member, u, rfl⟩
  | via _ _ _ _ _ _ _ ih => exact ih


theorem terminals {header : Header} {start count : ℕ} {book : Segment header start count}
    (ok : Safe book) {i u b : ℕ} (hit : Row314AffineTerminals.Terminal book.get header i u b)
    {m r : ℕ} (reg : (m,r) ∈ charts) : b % m ≠ r := by
  obtain ⟨f,checked,z,rfl⟩ := bare_form ok hit
  exact avoids_at (of_decide_eq_true (List.all_eq_true.mp checked (m,r) reg)) z

theorem safe0 : Safe Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))

theorem safe1 : Safe Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

theorem safe2 : Safe Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

theorem safe3 : Safe Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))

theorem safe4 : Safe Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

theorem safe5 : Safe Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))

theorem safe6 : Safe Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))

theorem safe7 : Safe Row314CompFiveGraph.part7 :=
  (join (join (join (join (leaf valid168 (by decide +kernel)) (join (leaf valid169 (by decide +kernel)) (leaf valid170 (by decide +kernel)))) (join (leaf valid171 (by decide +kernel)) (join (leaf valid172 (by decide +kernel)) (leaf valid173 (by decide +kernel))))) (join (join (leaf valid174 (by decide +kernel)) (join (leaf valid175 (by decide +kernel)) (leaf valid176 (by decide +kernel)))) (join (leaf valid177 (by decide +kernel)) (join (leaf valid178 (by decide +kernel)) (leaf valid179 (by decide +kernel)))))) (join (join (join (leaf valid180 (by decide +kernel)) (join (leaf valid181 (by decide +kernel)) (leaf valid182 (by decide +kernel)))) (join (leaf valid183 (by decide +kernel)) (join (leaf valid184 (by decide +kernel)) (leaf valid185 (by decide +kernel))))) (join (join (leaf valid186 (by decide +kernel)) (join (leaf valid187 (by decide +kernel)) (leaf valid188 (by decide +kernel)))) (join (leaf valid189 (by decide +kernel)) (join (leaf valid190 (by decide +kernel)) (leaf valid191 (by decide +kernel)))))))

theorem safe8 : Safe Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))

theorem safe9 : Safe Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))

theorem safe10 : Safe Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))

theorem safe11 : Safe Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))

theorem safe12 : Safe Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))

theorem safe13 : Safe Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))

theorem safe14 : Safe Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))

theorem safe15 : Safe Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))

theorem safe16 : Safe Row314CompFiveGraph.part16 :=
  (join (join (join (join (leaf valid384 (by decide +kernel)) (join (leaf valid385 (by decide +kernel)) (leaf valid386 (by decide +kernel)))) (join (leaf valid387 (by decide +kernel)) (join (leaf valid388 (by decide +kernel)) (leaf valid389 (by decide +kernel))))) (join (join (leaf valid390 (by decide +kernel)) (join (leaf valid391 (by decide +kernel)) (leaf valid392 (by decide +kernel)))) (join (leaf valid393 (by decide +kernel)) (join (leaf valid394 (by decide +kernel)) (leaf valid395 (by decide +kernel)))))) (join (join (join (leaf valid396 (by decide +kernel)) (join (leaf valid397 (by decide +kernel)) (leaf valid398 (by decide +kernel)))) (join (leaf valid399 (by decide +kernel)) (join (leaf valid400 (by decide +kernel)) (leaf valid401 (by decide +kernel))))) (join (join (leaf valid402 (by decide +kernel)) (join (leaf valid403 (by decide +kernel)) (leaf valid404 (by decide +kernel)))) (join (leaf valid405 (by decide +kernel)) (join (leaf valid406 (by decide +kernel)) (leaf valid407 (by decide +kernel)))))))

theorem safe17 : Safe Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

theorem safe18 : Safe Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

theorem safe19 : Safe Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))

theorem safe20 : Safe Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

theorem safe21 : Safe Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

theorem safe22 : Safe Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

theorem safe23 : Safe Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

theorem safe24 : Safe Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))

theorem safe25 : Safe Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))

theorem safe : Safe Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))

#print axioms safe
end CollatzConjecture.RayFortyOneChart

namespace CollatzConjecture.RayFortyClass1841
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open RayFortyLabelGraph (B)
open RayFortyGraphBook (Valid)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/- Definitionally FifthBatchPhysical.cost. Keep the common dependency
independent of either path for Row314BatchShieldGeometry. -/
noncomputable abbrev cost (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra
noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale
abbrev Mark (extra : ℕ → Prop) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
abbrev t (z : ℕ) := 1841+16384*z

theorem on_ray (z : ℕ) : B z=27023769890578+21134460321792*t z := by unfold B t;ring

theorem floor_stock {c : ℕ} (five : c%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised c)
    (floor : Row314StratifiedPrice.Floor LowDonors c) : stock c=c := by
  have keep : Keep c := (Row314TwoFamilyIndependentFootprints.protected_five_iff c).mpr (.inl floor)
  have unit : fee c=1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.at_floor grade five nr keep floor
  have eq : c=2098+2304*(c/2304) := by omega
  have live : ThreeRow224Price.Live c := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ c=c
  rw [ThreeRow314Price.at_open314 live (by omega),unit,Nat.one_mul]

theorem buyer (extra : ℕ → Prop) (z : ℕ) : cost extra (B z)=Row314CostedPointed.K*(2^30*B z) := by
  classical
  have clear : ¬Mark extra (B z) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold B;omega)
  have sh : Shield (B z) := by
    rw [on_ray]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 (t z))
  have sc : stock (B z)=2^30*B z := shield_stock (by unfold B;omega) sh
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

theorem wallet (extra : ℕ → Prop) {z c : ℕ} (valid : Valid z c) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (B z) := by
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  have buy (fit : stock c<2^30*B z) (physical : c<2^30*B z) :
      cost extra c<cost extra (B z) := by
    rw [buyer]
    by_cases hit : Mark extra c
    · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount hit]
      exact physical.trans_le (Nat.le_mul_of_pos_left _ k)
    rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained hit]
    exact Nat.mul_lt_mul_of_pos_left fit k
  rcases valid with ⟨fl,five,nr,lt⟩|⟨sh,one,lt⟩
  · exact ⟨by omega,by omega,buy (by rw [floor_stock five nr fl];exact lt) lt⟩
  · have sc : stock c=2^30*c := shield_stock one sh
    exact ⟨by omega,by omega,buy
      (by rw [sc];exact Nat.mul_lt_mul_of_pos_left lt (by decide))
      (lt.trans_le (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem all_extra {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ) (below : Below (cost extra) P (B z)) : Q P (B z) := by
  apply RayFortyGraphBook.all_z inv
  intro c valid
  obtain ⟨pos,one,lt⟩:=wallet extra valid
  exact below c pos one lt

theorem original_rank {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (B z)) : Q P (B z) :=
  all_extra inv Extra z below

theorem support (z : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (B z) → Q P (B z) :=
  fun _ inv => original_rank inv z

#print axioms buyer
#print axioms wallet
#print axioms all_extra
#print axioms original_rank
#print axioms support
end CollatzConjecture.RayFortyClass1841


#print axioms CollatzConjecture.RayFortyTicket.p1
#print axioms CollatzConjecture.RayFortyTicket.p2

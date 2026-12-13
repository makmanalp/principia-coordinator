import Collatz.Community.Ledger.TriplingJoint224225FiniteFrontier
import Collatz.Community.Ledger.TriplingGatesKernelBridge
import Collatz.Community.Ledger.TriplingJoint224225DonorSlots
import Collatz.Community.Ledger.TriplingJoint224225BankPack01
import Collatz.Community.Ledger.TriplingJoint224225BankBatch01
import Collatz.Community.Ledger.TriplingJoint224225BankBatch02
import Collatz.Community.Ledger.TriplingJoint224225BankBatch03
import Collatz.Community.Ledger.TriplingJoint224225BankBatch04
import Collatz.Community.Ledger.TriplingJoint224225BankBatch05
import Collatz.Community.Ledger.TriplingJoint224225BankBatch06
import Collatz.Community.Ledger.TriplingJoint224225BankBatch07
import Collatz.Community.Ledger.TriplingJoint224225BankBatch08
import Collatz.Community.Ledger.TriplingJoint224225BankBatch09
import Collatz.Community.Ledger.TriplingJoint224225BankBatch10
import Collatz.Community.Ledger.TriplingJoint224225BankBatch11
import Collatz.Community.Ledger.TriplingJoint224225BankBatch12
import Collatz.Community.Ledger.TriplingJoint224225BankBatch13

/-! Complete joint endpoint packet of SHA-256 7ab2ae07a5dd0306447b20b2479d40c020a84deb20d38299190043f2c52f6ba6.
Its 873 old positive blocks and 106 complete replacements use the literal
joint list, the original physical wallet and the canonical fork semantics. -/

namespace CollatzConjecture.TriplingJoint224225BankSlots
open TriplingJoint224225BankCodec
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private def table0 : List Entry := [
  ⟨(2,2), TriplingJoint224225BankPack02.u000x⟩,
  ⟨(3,16), TriplingJoint224225BankPack02.u001x⟩,
  ⟨(11,48), TriplingJoint224225BankPack02.u002x⟩,
  ⟨(27,864), TriplingJoint224225BankPack01.u003x⟩,
  ⟨(315,23328), TriplingJoint224225BankPack02.u004x⟩,
  ⟨(8091,23328), TriplingJoint224225BankPack02.u005x⟩,
  ⟨(15867,69984), TriplingJoint224225BankPack02.u006x⟩,
  ⟨(39195,69984), TriplingJoint224225BankPack02.u007x⟩,
  ⟨(62523,209952), TriplingJoint224225BankPack02.u008x⟩,
  ⟨(132507,209952), TriplingJoint224225BankPack02.u009x⟩,
  ⟨(202491,629856), TriplingJoint224225BankPack02.u010x⟩,
  ⟨(412443,1889568), TriplingJoint224225BankPack02.u011x⟩,
  ⟨(1042299,1889568), TriplingJoint224225BankPack02.u012x⟩,
  ⟨(1672155,5668704), TriplingJoint224225BankPack02.u013x⟩,
  ⟨(5451291,5668704), TriplingJoint224225BankPack02.u014x⟩,
  ⟨(622395,629856), TriplingJoint224225BankPack02.u015x⟩,
  ⟨(2907,7776), TriplingJoint224225BankPack02.u016x⟩,
  ⟨(5499,7776), TriplingJoint224225BankPack02.u017x⟩,
  ⟨(1179,2592), TriplingJoint224225BankPack02.u018x⟩,
  ⟨(2043,2592), TriplingJoint224225BankPack03.u019x⟩,
  ⟨(603,3456), TriplingJoint224225BankPack03.u020x⟩,
  ⟨(2331,20736), TriplingJoint224225BankPack03.u021x⟩,
  ⟨(9243,186624), TriplingJoint224225BankPack03.u022x⟩,
  ⟨(71451,186624), TriplingJoint224225BankPack03.u023x⟩,
  ⟨(133659,373248), TriplingJoint224225BankPack03.u024x⟩,
  ⟨(320283,746496), TriplingJoint224225BankPack03.u025x⟩,
  ⟨(14130459,17915904), TriplingJoint224225BankPack03.u026x⟩,
  ⟨(2186523,4478976), TriplingJoint224225BankPack03.u027x⟩,
  ⟨(3679515,4478976), TriplingJoint224225BankPack03.u028x⟩,
  ⟨(1440027,1492992), TriplingJoint224225BankPack03.u029x⟩,
  ⟨(29979,62208), TriplingJoint224225BankPack03.u030x⟩,
  ⟨(50715,62208), TriplingJoint224225BankPack03.u031x⟩]

private def table1 : List Entry := [
  ⟨(16155,82944), TriplingJoint224225BankPack03.u032x⟩,
  ⟨(57627,746496), TriplingJoint224225BankPack03.u033x⟩,
  ⟨(306459,2985984), TriplingJoint224225BankPack03.u034x⟩,
  ⟨(1052955,1492992), TriplingJoint224225BankPack03.u035x⟩,
  ⟨(555291,746496), TriplingJoint224225BankPack03.u036x⟩,
  ⟨(140571,248832), TriplingJoint224225BankPack03.u037x⟩,
  ⟨(223515,248832), TriplingJoint224225BankPack03.u038x⟩,
  ⟨(36891,248832), TriplingJoint224225BankPack03.u039x⟩,
  ⟨(119835,2239488), TriplingJoint224225BankPack03.u040x⟩,
  ⟨(3105819,6718464), TriplingJoint224225BankPack03.u041x⟩,
  ⟨(5345307,6718464), TriplingJoint224225BankPack03.u042x⟩,
  ⟨(1612827,2239488), TriplingJoint224225BankPack03.u043x⟩,
  ⟨(368667,746496), TriplingJoint224225BankPack03.u044x⟩,
  ⟨(617499,746496), TriplingJoint224225BankPack03.u045x⟩,
  ⟨(202779,746496), TriplingJoint224225BankPack03.u046x⟩,
  ⟨(451611,746496), TriplingJoint224225BankPack03.u047x⟩,
  ⟨(700443,1492992), TriplingJoint224225BankPack03.u048x⟩,
  ⟨(1446939,13436928), TriplingJoint224225BankPack03.u049x⟩,
  ⟨(5925915,13436928), TriplingJoint224225BankPack03.u050x⟩,
  ⟨(23841819,26873856), TriplingJoint224225BankPack03.u051x⟩,
  ⟨(2939931,40310784), TriplingJoint224225BankPack03.u052x⟩,
  ⟨(56687643,80621568), TriplingJoint224225BankPack03.u053x⟩,
  ⟨(29813787,40310784), TriplingJoint224225BankPack03.u054x⟩,
  ⟨(7418907,13436928), TriplingJoint224225BankPack03.u055x⟩,
  ⟨(11897883,40310784), TriplingJoint224225BankPack03.u056x⟩,
  ⟨(25334811,161243136), TriplingJoint224225BankPack03.u057x⟩,
  ⟨(105956379,1451188224), TriplingJoint224225BankPack03.u058x⟩,
  ⟨(589685787,5804752896), TriplingJoint224225BankPack03.u059x⟩,
  ⟨(2040874011,2902376448), TriplingJoint224225BankPack03.u060x⟩,
  ⟨(1073415195,2902376448), TriplingJoint224225BankPack03.u061x⟩,
  ⟨(2524603419,5804752896), TriplingJoint224225BankPack03.u062x⟩,
  ⟨(267199515,483729408), TriplingJoint224225BankPack03.u063x⟩]

private def table2 : List Entry := [
  ⟨(428442651,483729408), TriplingJoint224225BankPack03.u064x⟩,
  ⟨(65645595,80621568), TriplingJoint224225BankPack03.u065x⟩,
  ⟨(38771739,40310784), TriplingJoint224225BankPack03.u066x⟩,
  ⟨(4432923,4478976), TriplingJoint224225BankPack03.u067x⟩,
  ⟨(78363,82944), TriplingJoint224225BankPack03.u068x⟩,
  ⟨(5787,6912), TriplingJoint224225BankPack03.u069x⟩,
  ⟨(1467,1728), TriplingJoint224225BankPack03.u070x⟩,
  ⟨(171,288), TriplingJoint224225BankPack03.u071x⟩,
  ⟨(75,288), TriplingJoint224225BankPack03.u072x⟩,
  ⟨(219,576), TriplingJoint224225BankPack04.u073x⟩,
  ⟨(507,3456), TriplingJoint224225BankPack04.u074x⟩,
  ⟨(1659,3456), TriplingJoint224225BankPack04.u075x⟩,
  ⟨(2811,10368), TriplingJoint224225BankPack04.u076x⟩,
  ⟨(6267,10368), TriplingJoint224225BankPack04.u077x⟩,
  ⟨(9723,41472), TriplingJoint224225BankPack04.u078x⟩,
  ⟨(30459,82944), TriplingJoint224225BankPack04.u079x⟩,
  ⟨(71931,2985984), TriplingJoint224225BankPack04.u080x⟩,
  ⟨(4053243,8957952), TriplingJoint224225BankPack04.u081x⟩,
  ⟨(7039227,8957952), TriplingJoint224225BankPack04.u082x⟩,
  ⟨(2062587,2985984), TriplingJoint224225BankPack04.u083x⟩,
  ⟨(403707,995328), TriplingJoint224225BankPack04.u084x⟩,
  ⟨(735483,995328), TriplingJoint224225BankPack04.u085x⟩,
  ⟨(569595,663552), TriplingJoint224225BankPack04.u086x⟩,
  ⟨(154875,165888), TriplingJoint224225BankPack04.u087x⟩,
  ⟨(20091,20736), TriplingJoint224225BankPack04.u088x⟩,
  ⟨(1083,1152), TriplingJoint224225BankPack04.u089x⟩,
  ⟨(123,432), TriplingJoint224225BankPack04.u090x⟩,
  ⟨(267,864), TriplingJoint224225BankPack04.u091x⟩,
  ⟨(699,1728), TriplingJoint224225BankPack05.u092x⟩,
  ⟨(1563,82944), TriplingJoint224225BankPack05.u093x⟩,
  ⟨(43035,165888), TriplingJoint224225BankPack05.u094x⟩,
  ⟨(125979,4478976), TriplingJoint224225BankPack05.u095x⟩]

private def table3 : List Entry := [
  ⟨(1618971,4478976), TriplingJoint224225BankPack05.u096x⟩,
  ⟨(3111963,13436928), TriplingJoint224225BankPack05.u097x⟩,
  ⟨(7590939,362797056), TriplingJoint224225BankPack05.u098x⟩,
  ⟨(491320347,1088391168), TriplingJoint224225BankPack05.u099x⟩,
  ⟨(854117403,1088391168), TriplingJoint224225BankPack05.u100x⟩,
  ⟨(249455643,362797056), TriplingJoint224225BankPack05.u101x⟩,
  ⟨(47901723,120932352), TriplingJoint224225BankPack05.u102x⟩,
  ⟨(88212507,120932352), TriplingJoint224225BankPack05.u103x⟩,
  ⟨(21027867,40310784), TriplingJoint224225BankPack05.u104x⟩,
  ⟨(34464795,40310784), TriplingJoint224225BankPack05.u105x⟩,
  ⟨(12069915,13436928), TriplingJoint224225BankPack05.u106x⟩,
  ⟨(623643,1492992), TriplingJoint224225BankPack05.u107x⟩,
  ⟨(1121307,1492992), TriplingJoint224225BankPack05.u108x⟩,
  ⟨(291867,497664), TriplingJoint224225BankPack05.u109x⟩,
  ⟨(457755,497664), TriplingJoint224225BankPack05.u110x⟩,
  ⟨(22299,41472), TriplingJoint224225BankPack05.u111x⟩,
  ⟨(11931,20736), TriplingJoint224225BankPack05.u112x⟩,
  ⟨(5019,10368), TriplingJoint224225BankPack05.u113x⟩,
  ⟨(8475,10368), TriplingJoint224225BankPack05.u114x⟩,
  ⟨(3291,3456), TriplingJoint224225BankPack05.u115x⟩,
  ⟨(411,432), TriplingJoint224225BankPack05.u116x⟩,
  ⟨(43,288), TriplingJoint224225BankPack05.u117x⟩,
  ⟨(187,576), TriplingJoint224225BankPack05.u118x⟩,
  ⟨(475,1728), TriplingJoint224225BankPack05.u119x⟩,
  ⟨(1051,93312), TriplingJoint224225BankPack05.u120x⟩,
  ⟨(32155,279936), TriplingJoint224225BankPack05.u121x⟩,
  ⟨(125467,279936), TriplingJoint224225BankPack05.u122x⟩,
  ⟨(218779,559872), TriplingJoint224225BankPack05.u123x⟩,
  ⟨(498715,20155392), TriplingJoint224225BankPack05.u124x⟩,
  ⟨(7217179,20155392), TriplingJoint224225BankPack05.u125x⟩,
  ⟨(2738203,6718464), TriplingJoint224225BankPack05.u126x⟩,
  ⟨(4977691,20155392), TriplingJoint224225BankPack05.u127x⟩]

private def table4 : List Entry := [
  ⟨(11696155,60466176), TriplingJoint224225BankPack05.u128x⟩,
  ⟨(52006939,60466176), TriplingJoint224225BankPack05.u129x⟩,
  ⟨(18414619,20155392), TriplingJoint224225BankPack05.u130x⟩,
  ⟨(1618459,2239488), TriplingJoint224225BankPack05.u131x⟩,
  ⟨(1058587,1119744), TriplingJoint224225BankPack05.u132x⟩,
  ⟨(63259,93312), TriplingJoint224225BankPack05.u133x⟩,
  ⟨(11419,31104), TriplingJoint224225BankPack05.u134x⟩,
  ⟨(21787,31104), TriplingJoint224225BankPack05.u135x⟩,
  ⟨(4507,10368), TriplingJoint224225BankPack05.u136x⟩,
  ⟨(7963,10368), TriplingJoint224225BankPack05.u137x⟩,
  ⟨(2779,6912), TriplingJoint224225BankPack05.u138x⟩,
  ⟨(6235,165888), TriplingJoint224225BankPack06.u139x⟩,
  ⟨(89179,331776), TriplingJoint224225BankPack06.u140x⟩,
  ⟨(255067,1327104), TriplingJoint224225BankPack06.u141x⟩,
  ⟨(918619,322486272), TriplingJoint224225BankPack06.u142x⟩,
  ⟨(108414043,644972544), TriplingJoint224225BankPack06.u143x⟩,
  ⟨(215909467,322486272), TriplingJoint224225BankPack06.u144x⟩,
  ⟨(36750427,107495424), TriplingJoint224225BankPack06.u145x⟩,
  ⟨(72582235,322486272), TriplingJoint224225BankPack06.u146x⟩,
  ⟨(180077659,322486272), TriplingJoint224225BankPack06.u147x⟩,
  ⟨(287573083,967458816), TriplingJoint224225BankPack06.u148x⟩,
  ⟨(610059355,1934917632), TriplingJoint224225BankPack06.u149x⟩,
  ⟨(932545627,967458816), TriplingJoint224225BankPack06.u150x⟩,
  ⟨(12862555,35831808), TriplingJoint224225BankPack06.u151x⟩,
  ⟨(24806491,35831808), TriplingJoint224225BankPack06.u152x⟩,
  ⟨(4899931,11943936), TriplingJoint224225BankPack06.u153x⟩,
  ⟨(8881243,11943936), TriplingJoint224225BankPack06.u154x⟩,
  ⟨(2245723,3981312), TriplingJoint224225BankPack06.u155x⟩,
  ⟨(3572827,3981312), TriplingJoint224225BankPack06.u156x⟩,
  ⟨(586843,1990656), TriplingJoint224225BankPack06.u157x⟩,
  ⟨(1250395,1990656), TriplingJoint224225BankPack06.u158x⟩,
  ⟨(1913947,5971968), TriplingJoint224225BankPack06.u159x⟩]

private def table5 : List Entry := [
  ⟨(3904603,17915904), TriplingJoint224225BankPack06.u160x⟩,
  ⟨(9876571,35831808), TriplingJoint224225BankPack06.u161x⟩,
  ⟨(242783323,644972544), TriplingJoint224225BankPack06.u162x⟩,
  ⟨(457774171,644972544), TriplingJoint224225BankPack06.u163x⟩,
  ⟨(99456091,644972544), TriplingJoint224225BankPack06.u164x⟩,
  ⟨(314446939,644972544), TriplingJoint224225BankPack06.u165x⟩,
  ⟨(529437787,1934917632), TriplingJoint224225BankPack06.u166x⟩,
  ⟨(1174410331,1934917632), TriplingJoint224225BankPack06.u167x⟩,
  ⟨(171119707,214990848), TriplingJoint224225BankPack06.u168x⟩,
  ⟨(63624283,71663616), TriplingJoint224225BankPack06.u169x⟩,
  ⟨(15848539,17915904), TriplingJoint224225BankPack06.u170x⟩,
  ⟨(5895259,5971968), TriplingJoint224225BankPack06.u171x⟩,
  ⟨(33883,82944), TriplingJoint224225BankPack06.u172x⟩,
  ⟨(61531,82944), TriplingJoint224225BankPack06.u173x⟩,
  ⟨(20059,27648), TriplingJoint224225BankPack06.u174x⟩,
  ⟨(13147,13824), TriplingJoint224225BankPack06.u175x⟩,
  ⟨(1627,5184), TriplingJoint224225BankPack06.u176x⟩,
  ⟨(3355,5184), TriplingJoint224225BankPack06.u177x⟩,
  ⟨(5083,10368), TriplingJoint224225BankPack06.u178x⟩,
  ⟨(10267,165888), TriplingJoint224225BankPack06.u179x⟩,
  ⟨(93211,7962624), TriplingJoint224225BankPack06.u180x⟩,
  ⟨(4074523,31850496), TriplingJoint224225BankPack06.u181x⟩,
  ⟨(19999771,191102976), TriplingJoint224225BankPack06.u182x⟩,
  ⟨(83700763,191102976), TriplingJoint224225BankPack06.u183x⟩,
  ⟨(147401755,573308928), TriplingJoint224225BankPack06.u184x⟩,
  ⟨(338504731,2293235712), TriplingJoint224225BankPack06.u185x⟩,
  ⟨(3778358299,4586471424), TriplingJoint224225BankPack06.u186x⟩,
  ⟨(529607707,573308928), TriplingJoint224225BankPack06.u187x⟩,
  ⟨(51850267,63700992), TriplingJoint224225BankPack06.u188x⟩,
  ⟨(12037147,15925248), TriplingJoint224225BankPack06.u189x⟩,
  ⟨(1420315,3981312), TriplingJoint224225BankPack06.u190x⟩,
  ⟨(2747419,3981312), TriplingJoint224225BankPack06.u191x⟩]

private def table6 : List Entry := [
  ⟨(756763,1327104), TriplingJoint224225BankPack06.u192x⟩,
  ⟨(424987,663552), TriplingJoint224225BankPack06.u193x⟩,
  ⟨(259099,331776), TriplingJoint224225BankPack06.u194x⟩,
  ⟨(51739,82944), TriplingJoint224225BankPack06.u195x⟩,
  ⟨(31003,41472), TriplingJoint224225BankPack06.u196x⟩,
  ⟨(20635,20736), TriplingJoint224225BankPack06.u197x⟩,
  ⟨(91,144), TriplingJoint224225BankPack06.u198x⟩,
  ⟨(139,144), TriplingJoint224225BankPack06.u199x⟩,
  ⟨(7,576), TriplingJoint224225BankPack06.u200x⟩,
  ⟨(295,1152), TriplingJoint224225BankPack06.u201x⟩,
  ⟨(871,4608), TriplingJoint224225BankPack06.u202x⟩,
  ⟨(3175,27648), TriplingJoint224225BankPack06.u203x⟩,
  ⟨(12391,331776), TriplingJoint224225BankPack06.u204x⟩,
  ⟨(178279,995328), TriplingJoint224225BankPack06.u205x⟩,
  ⟨(510055,995328), TriplingJoint224225BankPack06.u206x⟩,
  ⟨(67687,165888), TriplingJoint224225BankPack06.u207x⟩,
  ⟨(122983,165888), TriplingJoint224225BankPack06.u208x⟩,
  ⟨(40039,55296), TriplingJoint224225BankPack06.u209x⟩,
  ⟨(21607,27648), TriplingJoint224225BankPack06.u210x⟩,
  ⟨(7783,9216), TriplingJoint224225BankPack06.u211x⟩,
  ⟨(2023,4608), TriplingJoint224225BankPack06.u212x⟩,
  ⟨(4327,13824), TriplingJoint224225BankPack06.u213x⟩,
  ⟨(8935,110592), TriplingJoint224225BankPack06.u214x⟩,
  ⟨(64231,221184), TriplingJoint224225BankPack06.u215x⟩,
  ⟨(174823,442368), TriplingJoint224225BankPack07.u216x⟩,
  ⟨(396007,2654208), TriplingJoint224225BankPack07.u217x⟩,
  ⟨(1723111,7962624), TriplingJoint224225BankPack07.u218x⟩,
  ⟨(4377319,7962624), TriplingJoint224225BankPack07.u219x⟩,
  ⟨(7031527,71663616), TriplingJoint224225BankPack07.u220x⟩,
  ⟨(30919399,1146617856), TriplingJoint224225BankPack07.u221x⟩,
  ⟨(604228327,3439853568), TriplingJoint224225BankPack07.u222x⟩,
  ⟨(1750846183,3439853568), TriplingJoint224225BankPack07.u223x⟩]

private def table7 : List Entry := [
  ⟨(6337317607,10319560704), TriplingJoint224225BankPack07.u224x⟩,
  ⟨(9777171175,10319560704), TriplingJoint224225BankPack07.u225x⟩,
  ⟨(317573863,573308928), TriplingJoint224225BankPack07.u226x⟩,
  ⟨(174246631,286654464), TriplingJoint224225BankPack07.u227x⟩,
  ⟨(102583015,143327232), TriplingJoint224225BankPack07.u228x⟩,
  ⟨(54807271,71663616), TriplingJoint224225BankPack07.u229x⟩,
  ⟨(14994151,23887872), TriplingJoint224225BankPack07.u230x⟩,
  ⟨(22956775,23887872), TriplingJoint224225BankPack07.u231x⟩,
  ⟨(838375,1327104), TriplingJoint224225BankPack07.u232x⟩,
  ⟨(1280743,1327104), TriplingJoint224225BankPack07.u233x⟩,
  ⟨(36583,55296), TriplingJoint224225BankPack07.u234x⟩,
  ⟨(22759,27648), TriplingJoint224225BankPack07.u235x⟩,
  ⟨(13543,13824), TriplingJoint224225BankPack07.u236x⟩,
  ⟨(151,288), TriplingJoint224225BankPack07.u237x⟩,
  ⟨(55,432), TriplingJoint224225BankPack07.u238x⟩,
  ⟨(199,432), TriplingJoint224225BankPack07.u239x⟩,
  ⟨(343,864), TriplingJoint224225BankPack07.u240x⟩,
  ⟨(775,1728), TriplingJoint224225BankPack07.u241x⟩,
  ⟨(1639,15552), TriplingJoint224225BankPack07.u242x⟩,
  ⟨(6823,15552), TriplingJoint224225BankPack07.u243x⟩,
  ⟨(12007,839808), TriplingJoint224225BankPack07.u244x⟩,
  ⟨(291943,839808), TriplingJoint224225BankPack07.u245x⟩,
  ⟨(571879,2519424), TriplingJoint224225BankPack07.u246x⟩,
  ⟨(1411687,2519424), TriplingJoint224225BankPack07.u247x⟩,
  ⟨(2251495,7558272), TriplingJoint224225BankPack07.u248x⟩,
  ⟨(7290343,7558272), TriplingJoint224225BankPack07.u249x⟩,
  ⟨(151975,279936), TriplingJoint224225BankPack07.u250x⟩,
  ⟨(58663,139968), TriplingJoint224225BankPack07.u251x⟩,
  ⟨(105319,139968), TriplingJoint224225BankPack07.u252x⟩,
  ⟨(27559,46656), TriplingJoint224225BankPack07.u253x⟩,
  ⟨(43111,46656), TriplingJoint224225BankPack07.u254x⟩,
  ⟨(3367,5184), TriplingJoint224225BankPack07.u255x⟩]

private def table8 : List Entry := [
  ⟨(5095,5184), TriplingJoint224225BankPack07.u256x⟩,
  ⟨(103,144), TriplingJoint224225BankPack07.u257x⟩,
  ⟨(23,48), TriplingJoint224225BankPack07.u258x⟩,
  ⟨(39,48), TriplingJoint224225BankPack07.u259x⟩,
  ⟨(15,576), TriplingJoint224225BankPack07.u260x⟩,
  ⟨(303,1728), TriplingJoint224225BankPack08.u261x⟩,
  ⟨(879,6912), TriplingJoint224225BankPack08.u262x⟩,
  ⟨(4335,41472), TriplingJoint224225BankPack08.u263x⟩,
  ⟨(18159,124416), TriplingJoint224225BankPack08.u264x⟩,
  ⟨(59631,373248), TriplingJoint224225BankPack08.u265x⟩,
  ⟨(184047,746496), TriplingJoint224225BankPack08.u266x⟩,
  ⟨(557295,1492992), TriplingJoint224225BankPack08.u267x⟩,
  ⟨(2796783,4478976), TriplingJoint224225BankPack08.u268x⟩,
  ⟨(4289775,4478976), TriplingJoint224225BankPack08.u269x⟩,
  ⟨(308463,373248), TriplingJoint224225BankPack08.u270x⟩,
  ⟨(101103,124416), TriplingJoint224225BankPack08.u271x⟩,
  ⟨(31983,41472), TriplingJoint224225BankPack09.u272x⟩,
  ⟨(11247,13824), TriplingJoint224225BankPack09.u273x⟩,
  ⟨(2607,3456), TriplingJoint224225BankPack09.u274x⟩,
  ⟨(1455,1728), TriplingJoint224225BankPack09.u275x⟩,
  ⟨(111,288), TriplingJoint224225BankPack09.u276x⟩,
  ⟨(207,576), TriplingJoint224225BankPack09.u277x⟩,
  ⟨(495,20736), TriplingJoint224225BankPack09.u278x⟩,
  ⟨(7407,186624), TriplingJoint224225BankPack10.u279x⟩,
  ⟨(69615,186624), TriplingJoint224225BankPack10.u280x⟩,
  ⟨(131823,4478976), TriplingJoint224225BankPack10.u281x⟩,
  ⟨(2371311,143327232), TriplingJoint224225BankPack10.u282x⟩,
  ⟨(74034927,1719926784), TriplingJoint224225BankPack10.u283x⟩,
  ⟨(1220652783,1719926784), TriplingJoint224225BankPack10.u284x⟩,
  ⟨(360689391,573308928), TriplingJoint224225BankPack10.u285x⟩,
  ⟨(217362159,286654464), TriplingJoint224225BankPack10.u286x⟩,
  ⟨(38203119,71663616), TriplingJoint224225BankPack10.u287x⟩]

private def table9 : List Entry := [
  ⟨(20287215,35831808), TriplingJoint224225BankPack10.u288x⟩,
  ⟨(11329263,17915904), TriplingJoint224225BankPack10.u289x⟩,
  ⟨(6850287,8957952), TriplingJoint224225BankPack10.u290x⟩,
  ⟨(1251567,2239488), TriplingJoint224225BankPack10.u291x⟩,
  ⟨(691695,1119744), TriplingJoint224225BankPack10.u292x⟩,
  ⟨(318447,559872), TriplingJoint224225BankPack10.u293x⟩,
  ⟨(505071,559872), TriplingJoint224225BankPack10.u294x⟩,
  ⟨(28143,62208), TriplingJoint224225BankPack10.u295x⟩,
  ⟨(48879,62208), TriplingJoint224225BankPack10.u296x⟩,
  ⟨(14319,41472), TriplingJoint224225BankPack10.u297x⟩,
  ⟨(35055,82944), TriplingJoint224225BankPack10.u298x⟩,
  ⟨(76527,248832), TriplingJoint224225BankPack10.u299x⟩,
  ⟨(159471,746496), TriplingJoint224225BankPack10.u300x⟩,
  ⟨(408303,2239488), TriplingJoint224225BankPack10.u301x⟩,
  ⟨(1154799,2239488), TriplingJoint224225BankPack10.u302x⟩,
  ⟨(1901295,6718464), TriplingJoint224225BankPack10.u303x⟩,
  ⟨(6380271,6718464), TriplingJoint224225BankPack10.u304x⟩,
  ⟨(657135,746496), TriplingJoint224225BankPack10.u305x⟩,
  ⟨(242415,248832), TriplingJoint224225BankPack10.u306x⟩,
  ⟨(2799,82944), TriplingJoint224225BankPack10.u307x⟩,
  ⟨(4523247,13436928), TriplingJoint224225BankPack10.u308x⟩,
  ⟨(9002223,13436928), TriplingJoint224225BankPack10.u309x⟩,
  ⟨(1537263,4478976), TriplingJoint224225BankPack10.u310x⟩,
  ⟨(3030255,4478976), TriplingJoint224225BankPack10.u311x⟩,
  ⟨(790767,1492992), TriplingJoint224225BankPack10.u312x⟩,
  ⟨(293103,746496), TriplingJoint224225BankPack10.u313x⟩,
  ⟨(541935,746496), TriplingJoint224225BankPack10.u314x⟩,
  ⟨(127215,248832), TriplingJoint224225BankPack10.u315x⟩,
  ⟨(210159,248832), TriplingJoint224225BankPack10.u316x⟩,
  ⟨(16623,41472), TriplingJoint224225BankPack10.u317x⟩,
  ⟨(30447,41472), TriplingJoint224225BankPack10.u318x⟩,
  ⟨(9711,13824), TriplingJoint224225BankPack10.u319x⟩]

private def table10 : List Entry := [
  ⟨(5103,6912), TriplingJoint224225BankPack10.u320x⟩,
  ⟨(1647,2304), TriplingJoint224225BankPack10.u321x⟩,
  ⟨(1071,1152), TriplingJoint224225BankPack11.u322x⟩,
  ⟨(63,576), (pair (a:=63) (s:=576) TriplingJoint224225BankPack11.u323x0 (pair (a:=639) (s:=1152) (pair (a:=639) (s:=2304) (triple (a:=639) (s:=4608) TriplingJoint224225BankPack11.u323x1000 TriplingJoint224225BankPack12.u323x1001 TriplingJoint224225BankPack12.u323x1002) TriplingJoint224225BankPack12.u323x101) TriplingJoint224225BankPack12.u323x11))⟩,
  ⟨(255,2304), TriplingJoint224225BankPack13.u324x⟩,
  ⟨(1407,6912), TriplingJoint224225BankPack13.u325x⟩,
  ⟨(3711,6912), TriplingJoint224225BankPack13.u326x⟩,
  ⟨(6015,13824), TriplingJoint224225BankPack13.u327x⟩,
  ⟨(12927,497664), TriplingJoint224225BankPack13.u328x⟩,
  ⟨(261759,1492992), TriplingJoint224225BankPack13.u329x⟩,
  ⟨(759423,1492992), TriplingJoint224225BankPack13.u330x⟩,
  ⟨(1257087,4478976), TriplingJoint224225BankPack14.u331x⟩,
  ⟨(2750079,4478976), TriplingJoint224225BankPack14.u332x⟩,
  ⟨(4243071,8957952), TriplingJoint224225BankPack14.u333x⟩,
  ⟨(8722047,17915904), TriplingJoint224225BankPack14.u334x⟩,
  ⟨(17679999,1289945088), TriplingJoint224225BankPack14.u335x⟩,
  ⟨(447661695,1289945088), TriplingJoint224225BankPack14.u336x⟩,
  ⟨(877643391,3869835264), TriplingJoint224225BankPack14.u337x⟩,
  ⟨(2167588479,69657034752), TriplingJoint224225BankPack14.u338x⟩,
  ⟨(25386600063,69657034752), TriplingJoint224225BankPack14.u339x⟩,
  ⟨(9907259007,69657034752), TriplingJoint224225BankPack14.u340x⟩,
  ⟨(33126270591,69657034752), TriplingJoint224225BankPack14.u341x⟩,
  ⟨(64084952703,92876046336), TriplingJoint224225BankPack14.u342x⟩,
  ⟨(40865941119,46438023168), TriplingJoint224225BankPack14.u343x⟩,
  ⟨(6037423743,7739670528), TriplingJoint224225BankPack14.u344x⟩,
  ⟨(3457533567,3869835264), TriplingJoint224225BankPack14.u345x⟩,
  ⟨(161007231,429981696), TriplingJoint224225BankPack14.u346x⟩,
  ⟨(304334463,429981696), TriplingJoint224225BankPack14.u347x⟩,
  ⟨(89343615,143327232), TriplingJoint224225BankPack14.u348x⟩,
  ⟨(53511807,71663616), TriplingJoint224225BankPack14.u349x⟩,
  ⟨(35595903,35831808), TriplingJoint224225BankPack14.u350x⟩,
  ⟨(95871,248832), TriplingJoint224225BankPack14.u351x⟩]

private def table11 : List Entry := [
  ⟨(178815,248832), TriplingJoint224225BankPack15.u352x⟩,
  ⟨(40575,82944), TriplingJoint224225BankPack15.u353x⟩,
  ⟨(68223,82944), TriplingJoint224225BankPack15.u354x⟩,
  ⟨(26751,27648), TriplingJoint224225BankPack15.u355x⟩,
  ⟨(831,6912), TriplingJoint224225BankPack15.u356x⟩,
  ⟨(4287,13824), TriplingJoint224225BankPack15.u357x⟩,
  ⟨(11199,27648), TriplingJoint224225BankPack15.u358x⟩,
  ⟨(25023,746496), TriplingJoint224225BankPack16.u359x⟩,
  ⟨(273855,4478976), TriplingJoint224225BankPack16.u360x⟩,
  ⟨(1766847,4478976), TriplingJoint224225BankPack16.u361x⟩,
  ⟨(3259839,13436928), TriplingJoint224225BankPack16.u362x⟩,
  ⟨(7738815,120932352), TriplingJoint224225BankPack16.u363x⟩,
  ⟨(168981951,725594112), TriplingJoint224225BankPack16.u364x⟩,
  ⟨(531779007,1451188224), TriplingJoint224225BankPack16.u365x⟩,
  ⟨(1257373119,2902376448), TriplingJoint224225BankPack16.u366x⟩,
  ⟨(88360383,120932352), TriplingJoint224225BankPack16.u367x⟩,
  ⟨(21175743,120932352), TriplingJoint224225BankPack16.u368x⟩,
  ⟨(61486527,120932352), TriplingJoint224225BankPack16.u369x⟩,
  ⟨(101797311,362797056), TriplingJoint224225BankPack16.u370x⟩,
  ⟨(222729663,725594112), TriplingJoint224225BankPack16.u371x⟩,
  ⟨(585526719,1451188224), TriplingJoint224225BankPack16.u372x⟩,
  ⟨(2762309055,2902376448), TriplingJoint224225BankPack16.u373x⟩,
  ⟨(343662015,362797056), TriplingJoint224225BankPack16.u374x⟩,
  ⟨(34612671,40310784), TriplingJoint224225BankPack16.u375x⟩,
  ⟨(12217791,13436928), TriplingJoint224225BankPack16.u376x⟩,
  ⟨(1020351,1492992), TriplingJoint224225BankPack16.u377x⟩,
  ⟨(522687,746496), TriplingJoint224225BankPack16.u378x⟩,
  ⟨(107967,248832), TriplingJoint224225BankPack16.u379x⟩,
  ⟨(190911,248832), TriplingJoint224225BankPack16.u380x⟩,
  ⟨(52671,331776), TriplingJoint224225BankPack16.u381x⟩,
  ⟨(218559,1990656), TriplingJoint224225BankPack16.u382x⟩,
  ⟨(1213887,5971968), TriplingJoint224225BankPack16.u383x⟩]

private def table12 : List Entry := [
  ⟨(3204543,11943936), TriplingJoint224225BankPack16.u384x⟩,
  ⟨(9176511,47775744), TriplingJoint224225BankPack16.u385x⟩,
  ⟨(33064383,95551488), TriplingJoint224225BankPack16.u386x⟩,
  ⟨(21120447,23887872), TriplingJoint224225BankPack16.u387x⟩,
  ⟨(5195199,23887872), TriplingJoint224225BankPack16.u388x⟩,
  ⟨(64914879,95551488), TriplingJoint224225BankPack16.u389x⟩,
  ⟨(41027007,47775744), TriplingJoint224225BankPack16.u390x⟩,
  ⟨(11167167,11943936), TriplingJoint224225BankPack16.u391x⟩,
  ⟨(3536319,8957952), TriplingJoint224225BankPack16.u392x⟩,
  ⟨(6522303,8957952), TriplingJoint224225BankPack16.u393x⟩,
  ⟨(1545663,2985984), TriplingJoint224225BankPack16.u394x⟩,
  ⟨(2540991,2985984), TriplingJoint224225BankPack16.u395x⟩,
  ⟨(882111,995328), TriplingJoint224225BankPack16.u396x⟩,
  ⟨(135615,165888), TriplingJoint224225BankPack16.u397x⟩,
  ⟨(80319,82944), TriplingJoint224225BankPack16.u398x⟩,
  ⟨(1983,3456), TriplingJoint224225BankPack16.u399x⟩,
  ⟨(3135,3456), TriplingJoint224225BankPack16.u400x⟩,
  ⟨(447,576), (triple (a:=447) (s:=576) TriplingJoint224225BankPack16.u401x0 TriplingJoint224225BankPack16.u401x1 TriplingJoint224225BankPack17.u401x2)⟩,
  ⟨(159,192), (pair (a:=159) (s:=192) (triple (a:=159) (s:=384) (triple (a:=159) (s:=1152) TriplingJoint224225BankPack17.u402x000 TriplingJoint224225BankPack18.u402x001 TriplingJoint224225BankPack18.u402x002) (triple (a:=543) (s:=1152) TriplingJoint224225BankPack19.u402x010 TriplingJoint224225BankPack19.u402x011 TriplingJoint224225BankPack20.u402x012) (pair (a:=927) (s:=1152) (pair (a:=927) (s:=2304) (pair (a:=927) (s:=4608) TriplingJoint224225BankPack20.u402x02000 (triple (a:=5535) (s:=9216) TriplingJoint224225BankPack20.u402x020010 (triple (a:=14751) (s:=27648) TriplingJoint224225BankPack21.u402x0200110 TriplingJoint224225BankPack21.u402x0200111 TriplingJoint224225BankPack21.u402x0200112) TriplingJoint224225BankPack22.u402x020012)) TriplingJoint224225BankPack22.u402x0201) TriplingJoint224225BankPack22.u402x021)) TriplingJoint224225BankPack22.u402x1)⟩,
  ⟨(31,144), TriplingJoint224225BankPack22.u403x⟩,
  ⟨(79,288), (pair (a:=79) (s:=288) TriplingJoint224225BankPack22.u404x0 (pair (a:=367) (s:=576) (triple (a:=367) (s:=1152) TriplingJoint224225BankPack23.u404x100 TriplingJoint224225BankPack23.u404x101 TriplingJoint224225BankPack23.u404x102) TriplingJoint224225BankPack23.u404x11))⟩,
  ⟨(223,1152), TriplingJoint224225BankPack23.u405x⟩,
  ⟨(799,10368), TriplingJoint224225BankPack24.u406x⟩,
  ⟨(4255,995328), TriplingJoint224225BankPack24.u407x⟩,
  ⟨(3322015,8957952), TriplingJoint224225BankPack24.u408x⟩,
  ⟨(6307999,8957952), TriplingJoint224225BankPack24.u409x⟩,
  ⟨(1331359,2985984), TriplingJoint224225BankPack24.u410x⟩,
  ⟨(2326687,2985984), TriplingJoint224225BankPack24.u411x⟩,
  ⟨(667807,995328), TriplingJoint224225BankPack24.u412x⟩,
  ⟨(170143,995328), TriplingJoint224225BankPack24.u413x⟩,
  ⟨(501919,995328), TriplingJoint224225BankPack24.u414x⟩,
  ⟨(833695,2985984), TriplingJoint224225BankPack24.u415x⟩]

private def table13 : List Entry := [
  ⟨(1829023,8957952), TriplingJoint224225BankPack24.u416x⟩,
  ⟨(7800991,8957952), TriplingJoint224225BankPack24.u417x⟩,
  ⟨(2824351,2985984), TriplingJoint224225BankPack24.u418x⟩,
  ⟨(87199,165888), TriplingJoint224225BankPack24.u419x⟩,
  ⟨(45727,82944), TriplingJoint224225BankPack24.u420x⟩,
  ⟨(24991,41472), TriplingJoint224225BankPack24.u421x⟩,
  ⟨(14623,41472), TriplingJoint224225BankPack24.u422x⟩,
  ⟨(35359,124416), TriplingJoint224225BankPack24.u423x⟩,
  ⟨(76831,124416), TriplingJoint224225BankPack24.u424x⟩,
  ⟨(118303,373248), TriplingJoint224225BankPack24.u425x⟩,
  ⟨(242719,1119744), TriplingJoint224225BankPack24.u426x⟩,
  ⟨(1735711,10077696), TriplingJoint224225BankPack24.u427x⟩,
  ⟨(8454175,10077696), TriplingJoint224225BankPack24.u428x⟩,
  ⟨(2855455,3359232), TriplingJoint224225BankPack24.u429x⟩,
  ⟨(989215,1119744), TriplingJoint224225BankPack24.u430x⟩,
  ⟨(367135,373248), TriplingJoint224225BankPack24.u431x⟩,
  ⟨(7711,31104), TriplingJoint224225BankPack24.u432x⟩,
  ⟨(18079,93312), TriplingJoint224225BankPack24.u433x⟩,
  ⟨(49183,839808), TriplingJoint224225BankPack24.u434x⟩,
  ⟨(329119,839808), TriplingJoint224225BankPack24.u435x⟩,
  ⟨(609055,5038848), TriplingJoint224225BankPack24.u436x⟩,
  ⟨(23283871,40310784), TriplingJoint224225BankPack24.u437x⟩,
  ⟨(13206175,20155392), TriplingJoint224225BankPack24.u438x⟩,
  ⟨(8167327,10077696), TriplingJoint224225BankPack24.u439x⟩,
  ⟨(1448863,2519424), TriplingJoint224225BankPack24.u440x⟩,
  ⟨(2288671,2519424), TriplingJoint224225BankPack24.u441x⟩,
  ⟨(142495,279936), TriplingJoint224225BankPack24.u442x⟩,
  ⟨(235807,279936), TriplingJoint224225BankPack24.u443x⟩,
  ⟨(80287,279936), TriplingJoint224225BankPack24.u444x⟩,
  ⟨(173599,839808), TriplingJoint224225BankPack24.u445x⟩,
  ⟨(453535,7558272), TriplingJoint224225BankPack24.u446x⟩,
  ⟨(2972959,22674816), TriplingJoint224225BankPack24.u447x⟩]

private def table14 : List Entry := [
  ⟨(10531231,22674816), TriplingJoint224225BankPack24.u448x⟩,
  ⟨(86113951,204073344), TriplingJoint224225BankPack24.u449x⟩,
  ⟨(63439135,68024448), TriplingJoint224225BankPack24.u450x⟩,
  ⟨(5492383,7558272), TriplingJoint224225BankPack24.u451x⟩,
  ⟨(1293343,2519424), TriplingJoint224225BankPack24.u452x⟩,
  ⟨(2133151,2519424), TriplingJoint224225BankPack24.u453x⟩,
  ⟨(733471,3359232), TriplingJoint224225BankPack24.u454x⟩,
  ⟨(2413087,6718464), TriplingJoint224225BankPack24.u455x⟩,
  ⟨(5772319,40310784), TriplingJoint224225BankPack24.u456x⟩,
  ⟨(59520031,120932352), TriplingJoint224225BankPack24.u457x⟩,
  ⟨(99830815,120932352), TriplingJoint224225BankPack24.u458x⟩,
  ⟨(32646175,120932352), TriplingJoint224225BankPack24.u459x⟩,
  ⟨(72956959,120932352), TriplingJoint224225BankPack24.u460x⟩,
  ⟨(12490783,13436928), TriplingJoint224225BankPack24.u461x⟩,
  ⟨(1573279,6718464), TriplingJoint224225BankPack24.u462x⟩,
  ⟨(4932511,60466176), TriplingJoint224225BankPack24.u463x⟩,
  ⟨(25087903,60466176), TriplingJoint224225BankPack24.u464x⟩,
  ⟨(31806367,60466176), TriplingJoint224225BankPack24.u465x⟩,
  ⟨(51961759,60466176), TriplingJoint224225BankPack24.u466x⟩,
  ⟨(18369439,20155392), TriplingJoint224225BankPack24.u467x⟩,
  ⟨(3252895,3359232), TriplingJoint224225BankPack24.u468x⟩,
  ⟨(266911,279936), TriplingJoint224225BankPack24.u469x⟩,
  ⟨(28447,31104), TriplingJoint224225BankPack24.u470x⟩,
  ⟨(1951,186624), TriplingJoint224225BankPack24.u471x⟩,
  ⟨(64159,186624), TriplingJoint224225BankPack24.u472x⟩,
  ⟨(126367,1679616), TriplingJoint224225BankPack24.u473x⟩,
  ⟨(686239,5038848), TriplingJoint224225BankPack24.u474x⟩,
  ⟨(32598943,90699264), TriplingJoint224225BankPack24.u475x⟩,
  ⟨(62832031,90699264), TriplingJoint224225BankPack24.u476x⟩,
  ⟨(17482399,60466176), TriplingJoint224225BankPack24.u477x⟩,
  ⟨(108181663,181398528), TriplingJoint224225BankPack24.u478x⟩,
  ⟨(168647839,181398528), TriplingJoint224225BankPack24.u479x⟩]

private def table15 : List Entry := [
  ⟨(7404703,15116544), TriplingJoint224225BankPack24.u480x⟩,
  ⟨(12443551,15116544), TriplingJoint224225BankPack24.u481x⟩,
  ⟨(4045471,5038848), TriplingJoint224225BankPack24.u482x⟩,
  ⟨(1246111,1679616), TriplingJoint224225BankPack24.u483x⟩,
  ⟨(312991,559872), TriplingJoint224225BankPack24.u484x⟩,
  ⟨(499615,559872), TriplingJoint224225BankPack24.u485x⟩,
  ⟨(22687,62208), TriplingJoint224225BankPack24.u486x⟩,
  ⟨(43423,62208), TriplingJoint224225BankPack24.u487x⟩,
  ⟨(12319,20736), TriplingJoint224225BankPack24.u488x⟩,
  ⟨(5407,10368), TriplingJoint224225BankPack25.u489x⟩,
  ⟨(8863,10368), TriplingJoint224225BankPack25.u490x⟩,
  ⟨(3103,6912), TriplingJoint224225BankPack25.u491x⟩,
  ⟨(6559,13824), TriplingJoint224225BankPack26.u492x⟩,
  ⟨(13471,27648), TriplingJoint224225BankPack26.u493x⟩,
  ⟨(27295,55296), TriplingJoint224225BankPack26.u494x⟩,
  ⟨(54943,331776), TriplingJoint224225BankPack26.u495x⟩,
  ⟨(165535,331776), TriplingJoint224225BankPack26.u496x⟩,
  ⟨(276127,11943936), TriplingJoint224225BankPack26.u497x⟩,
  ⟨(4257439,11943936), TriplingJoint224225BankPack26.u498x⟩,
  ⟨(8238751,35831808), TriplingJoint224225BankPack26.u499x⟩,
  ⟨(20182687,35831808), TriplingJoint224225BankPack26.u500x⟩,
  ⟨(32126623,107495424), TriplingJoint224225BankPack26.u501x⟩,
  ⟨(67958431,107495424), TriplingJoint224225BankPack26.u502x⟩,
  ⟨(103790239,322486272), TriplingJoint224225BankPack26.u503x⟩,
  ⟨(318781087,322486272), TriplingJoint224225BankPack26.u504x⟩,
  ⟨(1603231,3981312), TriplingJoint224225BankPack26.u505x⟩,
  ⟨(2930335,3981312), TriplingJoint224225BankPack26.u506x⟩,
  ⟨(939679,1327104), TriplingJoint224225BankPack26.u507x⟩,
  ⟨(607903,663552), TriplingJoint224225BankPack26.u508x⟩,
  ⟨(110239,110592), TriplingJoint224225BankPack26.u509x⟩,
  ⟨(511,2304), TriplingJoint224225BankPack26.u510x⟩,
  ⟨(1663,13824), TriplingJoint224225BankPack27.u511x⟩]

private def table16 : List Entry := [
  ⟨(6271,41472), TriplingJoint224225BankPack27.u512x⟩,
  ⟨(20095,41472), TriplingJoint224225BankPack27.u513x⟩,
  ⟨(33919,248832), TriplingJoint224225BankPack27.u514x⟩,
  ⟨(116863,248832), TriplingJoint224225BankPack27.u515x⟩,
  ⟨(199807,497664), TriplingJoint224225BankPack27.u516x⟩,
  ⟨(448639,17915904), TriplingJoint224225BankPack27.u517x⟩,
  ⟨(9406591,53747712), TriplingJoint224225BankPack27.u518x⟩,
  ⟨(27322495,322486272), TriplingJoint224225BankPack27.u519x⟩,
  ⟨(134817919,322486272), TriplingJoint224225BankPack27.u520x⟩,
  ⟨(242313343,1934917632), TriplingJoint224225BankPack27.u521x⟩,
  ⟨(887285887,3869835264), TriplingJoint224225BankPack27.u522x⟩,
  ⟨(2822203519,11609505792), TriplingJoint224225BankPack27.u523x⟩,
  ⟨(6692038783,23219011584), TriplingJoint224225BankPack27.u524x⟩,
  ⟨(18301544575,69657034752), TriplingJoint224225BankPack27.u525x⟩,
  ⟨(41520556159,278628139008), TriplingJoint224225BankPack27.u526x⟩,
  ⟨(111177590911,139314069504), TriplingJoint224225BankPack27.u527x⟩,
  ⟨(64739567743,69657034752), TriplingJoint224225BankPack27.u528x⟩,
  ⟨(10561874047,11609505792), TriplingJoint224225BankPack27.u529x⟩,
  ⟨(1209772159,1934917632), TriplingJoint224225BankPack27.u530x⟩,
  ⟨(1854744703,1934917632), TriplingJoint224225BankPack27.u531x⟩,
  ⟨(81070207,107495424), TriplingJoint224225BankPack27.u532x⟩,
  ⟨(45238399,53747712), TriplingJoint224225BankPack27.u533x⟩,
  ⟨(3434623,53747712), TriplingJoint224225BankPack27.u534x⟩,
  ⟨(21350527,107495424), TriplingJoint224225BankPack27.u535x⟩,
  ⟨(75098239,322486272), TriplingJoint224225BankPack27.u536x⟩,
  ⟨(182593663,3869835264), TriplingJoint224225BankPack27.u537x⟩,
  ⟨(1472538751,3869835264), TriplingJoint224225BankPack27.u538x⟩,
  ⟨(2762483839,11609505792), TriplingJoint224225BankPack27.u539x⟩,
  ⟨(10502154367,11609505792), TriplingJoint224225BankPack27.u540x⟩,
  ⟨(827566207,1289945088), TriplingJoint224225BankPack27.u541x⟩,
  ⟨(505079935,1289945088), TriplingJoint224225BankPack27.u542x⟩,
  ⟨(1150052479,3869835264), TriplingJoint224225BankPack27.u543x⟩]

private def table17 : List Entry := [
  ⟨(2439997567,3869835264), TriplingJoint224225BankPack27.u544x⟩,
  ⟨(7599777919,11609505792), TriplingJoint224225BankPack27.u545x⟩,
  ⟨(11469613183,11609505792), TriplingJoint224225BankPack27.u546x⟩,
  ⟨(290089087,322486272), TriplingJoint224225BankPack27.u547x⟩,
  ⟨(39266431,53747712), TriplingJoint224225BankPack27.u548x⟩,
  ⟨(12392575,17915904), TriplingJoint224225BankPack27.u549x⟩,
  ⟨(6420607,8957952), TriplingJoint224225BankPack27.u550x⟩,
  ⟨(1941631,2985984), TriplingJoint224225BankPack27.u551x⟩,
  ⟨(946303,2985984), TriplingJoint224225BankPack27.u552x⟩,
  ⟨(2439295,17915904), TriplingJoint224225BankPack27.u553x⟩,
  ⟨(11397247,53747712), TriplingJoint224225BankPack27.u554x⟩,
  ⟨(29313151,53747712), TriplingJoint224225BankPack27.u555x⟩,
  ⟨(47229055,322486272), TriplingJoint224225BankPack27.u556x⟩,
  ⟨(154724479,1934917632), TriplingJoint224225BankPack27.u557x⟩,
  ⟨(1444669567,1934917632), TriplingJoint224225BankPack27.u558x⟩,
  ⟨(477210751,644972544), TriplingJoint224225BankPack27.u559x⟩,
  ⟨(262219903,322486272), TriplingJoint224225BankPack27.u560x⟩,
  ⟨(100976767,107495424), TriplingJoint224225BankPack27.u561x⟩,
  ⟨(5425279,8957952), TriplingJoint224225BankPack27.u562x⟩,
  ⟨(8411263,8957952), TriplingJoint224225BankPack27.u563x⟩,
  ⟨(1443967,1492992), TriplingJoint224225BankPack27.u564x⟩,
  ⟨(75391,497664), TriplingJoint224225BankPack27.u565x⟩,
  ⟨(324223,1492992), TriplingJoint224225BankPack27.u566x⟩,
  ⟨(821887,2985984), TriplingJoint224225BankPack27.u567x⟩,
  ⟨(2314879,53747712), TriplingJoint224225BankPack27.u568x⟩,
  ⟨(20230783,53747712), TriplingJoint224225BankPack27.u569x⟩,
  ⟨(29188735,53747712), TriplingJoint224225BankPack27.u570x⟩,
  ⟨(47104639,53747712), TriplingJoint224225BankPack27.u571x⟩,
  ⟨(5300863,8957952), TriplingJoint224225BankPack27.u572x⟩,
  ⟨(8286847,53747712), TriplingJoint224225BankPack27.u573x⟩,
  ⟨(26202751,53747712), TriplingJoint224225BankPack27.u574x⟩,
  ⟨(17244799,17915904), TriplingJoint224225BankPack27.u575x⟩]

private def table18 : List Entry := [
  ⟨(1319551,53747712), TriplingJoint224225BankPack27.u576x⟩,
  ⟨(19235455,53747712), TriplingJoint224225BankPack27.u577x⟩,
  ⟨(28193407,53747712), TriplingJoint224225BankPack27.u578x⟩,
  ⟨(46109311,53747712), TriplingJoint224225BankPack27.u579x⟩,
  ⟨(4305535,8957952), TriplingJoint224225BankPack27.u580x⟩,
  ⟨(7291519,53747712), TriplingJoint224225BankPack27.u581x⟩,
  ⟨(25207423,53747712), TriplingJoint224225BankPack27.u582x⟩,
  ⟨(34165375,53747712), TriplingJoint224225BankPack27.u583x⟩,
  ⟨(52081279,53747712), TriplingJoint224225BankPack27.u584x⟩,
  ⟨(2812543,2985984), TriplingJoint224225BankPack27.u585x⟩,
  ⟨(158335,248832), TriplingJoint224225BankPack27.u586x⟩,
  ⟨(241279,248832), TriplingJoint224225BankPack27.u587x⟩,
  ⟨(10879,41472), TriplingJoint224225BankPack27.u588x⟩,
  ⟨(24703,165888), TriplingJoint224225BankPack27.u589x⟩,
  ⟨(107647,497664), TriplingJoint224225BankPack27.u590x⟩,
  ⟨(273535,497664), TriplingJoint224225BankPack27.u591x⟩,
  ⟨(2430079,3981312), TriplingJoint224225BankPack27.u592x⟩,
  ⟨(1434751,1990656), TriplingJoint224225BankPack27.u593x⟩,
  ⟨(1932415,1990656), TriplingJoint224225BankPack27.u594x⟩,
  ⟨(563839,995328), TriplingJoint224225BankPack27.u595x⟩,
  ⟨(232063,497664), TriplingJoint224225BankPack28.u596x⟩,
  ⟨(397951,497664), TriplingJoint224225BankPack28.u597x⟩,
  ⟨(149119,165888), TriplingJoint224225BankPack28.u598x⟩,
  ⟨(38527,41472), TriplingJoint224225BankPack28.u599x⟩,
  ⟨(3967,4608), TriplingJoint224225BankPack28.u600x⟩,
  ⟨(1087,2304), TriplingJoint224225BankPack28.u601x⟩,
  ⟨(2239,41472), TriplingJoint224225BankPack28.u602x⟩,
  ⟨(16063,41472), TriplingJoint224225BankPack28.u603x⟩,
  ⟨(29887,82944), TriplingJoint224225BankPack28.u604x⟩,
  ⟨(71359,165888), TriplingJoint224225BankPack28.u605x⟩,
  ⟨(154303,331776), TriplingJoint224225BankPack28.u606x⟩,
  ⟨(320191,995328), TriplingJoint224225BankPack28.u607x⟩]

private def table19 : List Entry := [
  ⟨(651967,995328), TriplingJoint224225BankPack28.u608x⟩,
  ⟨(983743,11943936), TriplingJoint224225BankPack28.u609x⟩,
  ⟨(6955711,23887872), TriplingJoint224225BankPack28.u610x⟩,
  ⟨(18899647,95551488), TriplingJoint224225BankPack28.u611x⟩,
  ⟨(66675391,286654464), TriplingJoint224225BankPack28.u612x⟩,
  ⟨(162226879,286654464), TriplingJoint224225BankPack28.u613x⟩,
  ⟨(42787519,47775744), TriplingJoint224225BankPack28.u614x⟩,
  ⟨(3969727,5971968), TriplingJoint224225BankPack28.u615x⟩,
  ⟨(1979071,2985984), TriplingJoint224225BankPack28.u616x⟩,
  ⟨(2974399,2985984), TriplingJoint224225BankPack28.u617x⟩,
  ⟨(6847,13824), TriplingJoint224225BankPack28.u618x⟩,
  ⟨(11455,13824), TriplingJoint224225BankPack28.u619x⟩,
  ⟨(4543,27648), TriplingJoint224225BankPack28.u620x⟩,
  ⟨(18367,165888), TriplingJoint224225BankPack28.u621x⟩,
  ⟨(101311,497664), TriplingJoint224225BankPack28.u622x⟩,
  ⟨(267199,497664), TriplingJoint224225BankPack28.u623x⟩,
  ⟨(433087,2985984), TriplingJoint224225BankPack28.u624x⟩,
  ⟨(1926079,8957952), TriplingJoint224225BankPack28.u625x⟩,
  ⟨(13870015,26873856), TriplingJoint224225BankPack28.u626x⟩,
  ⟨(7898047,8957952), TriplingJoint224225BankPack28.u627x⟩,
  ⟨(930751,1492992), TriplingJoint224225BankPack28.u628x⟩,
  ⟨(1428415,1492992), TriplingJoint224225BankPack28.u629x⟩,
  ⟨(46015,82944), TriplingJoint224225BankPack28.u630x⟩,
  ⟨(73663,82944), TriplingJoint224225BankPack29.u631x⟩,
  ⟨(9151,995328), TriplingJoint224225BankPack29.u632x⟩,
  ⟨(340927,1990656), TriplingJoint224225BankPack29.u633x⟩,
  ⟨(1336255,3981312), TriplingJoint224225BankPack29.u634x⟩,
  ⟨(3326911,71663616), TriplingJoint224225BankPack29.u635x⟩,
  ⟨(39158719,143327232), TriplingJoint224225BankPack29.u636x⟩,
  ⟨(15270847,35831808), TriplingJoint224225BankPack29.u637x⟩,
  ⟨(27214783,35831808), TriplingJoint224225BankPack29.u638x⟩,
  ⟨(7308223,11943936), TriplingJoint224225BankPack29.u639x⟩]

private def table20 : List Entry := [
  ⟨(11289535,11943936), TriplingJoint224225BankPack29.u640x⟩,
  ⟨(672703,23887872), TriplingJoint224225BankPack29.u641x⟩,
  ⟨(12616639,47775744), TriplingJoint224225BankPack29.u642x⟩,
  ⟨(6644671,11943936), TriplingJoint224225BankPack29.u643x⟩,
  ⟨(3658687,5971968), TriplingJoint224225BankPack29.u644x⟩,
  ⟨(1668031,26873856), TriplingJoint224225BankPack29.u645x⟩,
  ⟨(10625983,107495424), TriplingJoint224225BankPack29.u646x⟩,
  ⟨(64373695,214990848), TriplingJoint224225BankPack29.u647x⟩,
  ⟨(171869119,429981696), TriplingJoint224225BankPack29.u648x⟩,
  ⟨(37499839,53747712), TriplingJoint224225BankPack29.u649x⟩,
  ⟨(19583935,26873856), TriplingJoint224225BankPack29.u650x⟩,
  ⟨(4654015,8957952), TriplingJoint224225BankPack29.u651x⟩,
  ⟨(7639999,17915904), TriplingJoint224225BankPack29.u652x⟩,
  ⟨(16597951,71663616), TriplingJoint224225BankPack29.u653x⟩,
  ⟨(124093375,143327232), TriplingJoint224225BankPack29.u654x⟩,
  ⟨(34513855,35831808), TriplingJoint224225BankPack29.u655x⟩,
  ⟨(2663359,2985984), TriplingJoint224225BankPack29.u656x⟩,
  ⟨(175039,3981312), TriplingJoint224225BankPack29.u657x⟩,
  ⟨(10128319,31850496), TriplingJoint224225BankPack29.u658x⟩,
  ⟨(121605055,127401984), TriplingJoint224225BankPack29.u659x⟩,
  ⟨(1170367,1990656), TriplingJoint224225BankPack29.u660x⟩,
  ⟨(506815,995328), TriplingJoint224225BankPack29.u661x⟩,
  ⟨(838591,11943936), TriplingJoint224225BankPack29.u662x⟩,
  ⟨(4819903,11943936), TriplingJoint224225BankPack29.u663x⟩,
  ⟨(8801215,35831808), TriplingJoint224225BankPack29.u664x⟩,
  ⟨(20745151,322486272), TriplingJoint224225BankPack29.u665x⟩,
  ⟨(235735999,322486272), TriplingJoint224225BankPack29.u666x⟩,
  ⟨(56576959,107495424), TriplingJoint224225BankPack29.u667x⟩,
  ⟨(92408767,107495424), TriplingJoint224225BankPack29.u668x⟩,
  ⟨(32689087,35831808), TriplingJoint224225BankPack29.u669x⟩,
  ⟨(2829247,3981312), TriplingJoint224225BankPack29.u670x⟩,
  ⟨(1833919,1990656), TriplingJoint224225BankPack29.u671x⟩]

private def table21 : List Entry := [
  ⟨(92095,165888), TriplingJoint224225BankPack29.u672x⟩,
  ⟨(36799,82944), TriplingJoint224225BankPack29.u673x⟩,
  ⟨(64447,82944), TriplingJoint224225BankPack29.u674x⟩,
  ⟨(22975,165888), TriplingJoint224225BankPack29.u675x⟩,
  ⟨(78271,165888), TriplingJoint224225BankPack29.u676x⟩,
  ⟨(133567,995328), TriplingJoint224225BankPack29.u677x⟩,
  ⟨(465343,995328), TriplingJoint224225BankPack29.u678x⟩,
  ⟨(797119,2985984), TriplingJoint224225BankPack29.u679x⟩,
  ⟨(1792447,2985984), TriplingJoint224225BankPack29.u680x⟩,
  ⟨(2787775,26873856), TriplingJoint224225BankPack29.u681x⟩,
  ⟨(11745727,26873856), TriplingJoint224225BankPack29.u682x⟩,
  ⟨(20703679,53747712), TriplingJoint224225BankPack29.u683x⟩,
  ⟨(47577535,967458816), TriplingJoint224225BankPack29.u684x⟩,
  ⟨(370063807,967458816), TriplingJoint224225BankPack29.u685x⟩,
  ⟨(2627467711,3869835264), TriplingJoint224225BankPack29.u686x⟩,
  ⟨(1660008895,1934917632), TriplingJoint224225BankPack29.u687x⟩,
  ⟨(155072959,322486272), TriplingJoint224225BankPack29.u688x⟩,
  ⟨(101325247,107495424), TriplingJoint224225BankPack29.u689x⟩,
  ⟨(5773759,8957952), TriplingJoint224225BankPack29.u690x⟩,
  ⟨(8759743,8957952), TriplingJoint224225BankPack29.u691x⟩,
  ⟨(299455,2985984), TriplingJoint224225BankPack29.u692x⟩,
  ⟨(1294783,2985984), TriplingJoint224225BankPack29.u693x⟩,
  ⟨(2290111,5971968), TriplingJoint224225BankPack29.u694x⟩,
  ⟨(5276095,11943936), TriplingJoint224225BankPack29.u695x⟩,
  ⟨(11248063,47775744), TriplingJoint224225BankPack29.u696x⟩,
  ⟨(35135935,191102976), TriplingJoint224225BankPack29.u697x⟩,
  ⟨(895099327,1146617856), TriplingJoint224225BankPack29.u698x⟩,
  ⟨(321790399,382205952), TriplingJoint224225BankPack29.u699x⟩,
  ⟨(82911679,764411904), TriplingJoint224225BankPack29.u700x⟩,
  ⟨(465117631,3057647616), TriplingJoint224225BankPack29.u701x⟩,
  ⟨(1993941439,6115295232), TriplingJoint224225BankPack29.u702x⟩,
  ⟨(5051589055,146767085568), TriplingJoint224225BankPack29.u703x⟩]

private def table22 : List Entry := [
  ⟨(29512769983,48922361856), TriplingJoint224225BankPack29.u704x⟩,
  ⟨(17282179519,391378894848), TriplingJoint224225BankPack29.u705x⟩,
  ⟨(995729416639,1174136684544), TriplingJoint224225BankPack29.u706x⟩,
  ⟨(115126903231,195689447424), TriplingJoint224225BankPack29.u707x⟩,
  ⟨(66204541375,97844723712), TriplingJoint224225BankPack29.u708x⟩,
  ⟨(41743360447,48922361856), TriplingJoint224225BankPack29.u709x⟩,
  ⟨(11166884287,12230590464), TriplingJoint224225BankPack29.u710x⟩,
  ⟨(1229529535,1528823808), TriplingJoint224225BankPack29.u711x⟩,
  ⟨(274014655,382205952), TriplingJoint224225BankPack29.u712x⟩,
  ⟨(178463167,191102976), TriplingJoint224225BankPack29.u713x⟩,
  ⟨(23191999,23887872), TriplingJoint224225BankPack29.u714x⟩,
  ⟨(631231,995328), TriplingJoint224225BankPack29.u715x⟩,
  ⟨(963007,995328), TriplingJoint224225BankPack30.u716x⟩,
  ⟨(50623,17915904), TriplingJoint224225BankPack30.u717x⟩,
  ⟨(6022591,17915904), TriplingJoint224225BankPack30.u718x⟩,
  ⟨(11994559,53747712), TriplingJoint224225BankPack30.u719x⟩,
  ⟨(29910463,53747712), TriplingJoint224225BankPack30.u720x⟩,
  ⟨(47826367,107495424), TriplingJoint224225BankPack30.u721x⟩,
  ⟨(101574079,214990848), TriplingJoint224225BankPack30.u722x⟩,
  ⟨(209069503,1719926784), TriplingJoint224225BankPack30.u723x⟩,
  ⟨(1069032895,3439853568), TriplingJoint224225BankPack30.u724x⟩,
  ⟨(13108520383,13759414272), TriplingJoint224225BankPack30.u725x⟩,
  ⟨(639051199,859963392), TriplingJoint224225BankPack30.u726x⟩,
  ⟨(424060351,429981696), TriplingJoint224225BankPack30.u727x⟩,
  ⟨(3036607,5971968), TriplingJoint224225BankPack30.u728x⟩,
  ⟨(1045951,2985984), TriplingJoint224225BankPack30.u729x⟩,
  ⟨(2041279,2985984), TriplingJoint224225BankPack30.u730x⟩,
  ⟨(382399,995328), TriplingJoint224225BankPack30.u731x⟩,
  ⟨(714175,995328), TriplingJoint224225BankPack30.u732x⟩,
  ⟨(216511,331776), TriplingJoint224225BankPack30.u733x⟩,
  ⟨(105919,165888), TriplingJoint224225BankPack30.u734x⟩,
  ⟨(161215,165888), TriplingJoint224225BankPack30.u735x⟩]

private def table23 : List Entry := [
  ⟨(13759,41472), TriplingJoint224225BankPack30.u736x⟩,
  ⟨(27583,124416), TriplingJoint224225BankPack30.u737x⟩,
  ⟨(69055,124416), TriplingJoint224225BankPack30.u738x⟩,
  ⟨(110527,373248), TriplingJoint224225BankPack30.u739x⟩,
  ⟨(234943,373248), TriplingJoint224225BankPack30.u740x⟩,
  ⟨(359359,1119744), TriplingJoint224225BankPack30.u741x⟩,
  ⟨(732607,1119744), TriplingJoint224225BankPack30.u742x⟩,
  ⟨(1105855,20155392), TriplingJoint224225BankPack30.u743x⟩,
  ⟨(7824319,20155392), TriplingJoint224225BankPack30.u744x⟩,
  ⟨(5584831,6718464), TriplingJoint224225BankPack30.u745x⟩,
  ⟨(2225599,6718464), TriplingJoint224225BankPack30.u746x⟩,
  ⟨(11183551,20155392), TriplingJoint224225BankPack30.u747x⟩,
  ⟨(17902015,20155392), TriplingJoint224225BankPack30.u748x⟩,
  ⟨(41407,165888), TriplingJoint224225BankPack30.u749x⟩,
  ⟨(124351,497664), TriplingJoint224225BankPack30.u750x⟩,
  ⟨(290239,2985984), TriplingJoint224225BankPack30.u751x⟩,
  ⟨(1783231,5971968), TriplingJoint224225BankPack30.u752x⟩,
  ⟨(4769215,95551488), TriplingJoint224225BankPack30.u753x⟩,
  ⟨(52544959,382205952), TriplingJoint224225BankPack31.u754x⟩,
  ⟨(243647935,764411904), TriplingJoint224225BankPack31.u755x⟩,
  ⟨(1390265791,1528823808), TriplingJoint224225BankPack31.u756x⟩,
  ⟨(148096447,191102976), TriplingJoint224225BankPack31.u757x⟩,
  ⟨(28657087,286654464), TriplingJoint224225BankPack31.u758x⟩,
  ⟨(171984319,573308928), TriplingJoint224225BankPack31.u759x⟩,
  ⟨(76432831,143327232), TriplingJoint224225BankPack31.u760x⟩,
  ⟨(124208575,143327232), TriplingJoint224225BankPack31.u761x⟩,
  ⟨(16713151,23887872), TriplingJoint224225BankPack31.u762x⟩,
  ⟨(10741183,23887872), TriplingJoint224225BankPack31.u763x⟩,
  ⟨(22685119,95551488), TriplingJoint224225BankPack31.u764x⟩,
  ⟨(70460863,191102976), TriplingJoint224225BankPack31.u765x⟩,
  ⟨(166012351,573308928), TriplingJoint224225BankPack31.u766x⟩,
  ⟨(357115327,573308928), TriplingJoint224225BankPack31.u767x⟩]

private def table24 : List Entry := [
  ⟨(548218303,1719926784), TriplingJoint224225BankPack31.u768x⟩,
  ⟨(1121527231,1719926784), TriplingJoint224225BankPack31.u769x⟩,
  ⟨(6854616511,15479341056), TriplingJoint224225BankPack31.u770x⟩,
  ⟨(12014396863,15479341056), TriplingJoint224225BankPack31.u771x⟩,
  ⟨(5134689727,5159780352), TriplingJoint224225BankPack31.u772x⟩,
  ⟨(46572991,47775744), TriplingJoint224225BankPack31.u773x⟩,
  ⟨(787903,1492992), TriplingJoint224225BankPack31.u774x⟩,
  ⟨(1285567,1492992), TriplingJoint224225BankPack31.u775x⟩,
  ⟨(456127,497664), TriplingJoint224225BankPack31.u776x⟩,
  ⟨(82879,497664), TriplingJoint224225BankPack31.u777x⟩,
  ⟨(248767,497664), TriplingJoint224225BankPack31.u778x⟩,
  ⟨(414655,1492992), TriplingJoint224225BankPack31.u779x⟩,
  ⟨(912319,4478976), TriplingJoint224225BankPack31.u780x⟩,
  ⟨(2405311,4478976), TriplingJoint224225BankPack31.u781x⟩,
  ⟨(3898303,13436928), TriplingJoint224225BankPack31.u782x⟩,
  ⟨(8377279,40310784), TriplingJoint224225BankPack31.u783x⟩,
  ⟨(21814207,40310784), TriplingJoint224225BankPack31.u784x⟩,
  ⟨(35251135,80621568), TriplingJoint224225BankPack31.u785x⟩,
  ⟨(75561919,161243136), TriplingJoint224225BankPack31.u786x⟩,
  ⟨(12856255,13436928), TriplingJoint224225BankPack31.u787x⟩,
  ⟨(1409983,1492992), TriplingJoint224225BankPack31.u788x⟩,
  ⟨(165823,165888), TriplingJoint224225BankPack31.u789x⟩,
  ⟨(127,1728), (pair (a:=127) (s:=1728) TriplingJoint224225BankPack31.u790x0 TriplingJoint224225BankPack32.u790x1)⟩,
  ⟨(991,3456), TriplingJoint224225BankPack32.u791x⟩,
  ⟨(2719,62208), TriplingJoint224225BankPack32.u792x⟩,
  ⟨(23455,62208), TriplingJoint224225BankPack32.u793x⟩,
  ⟨(44191,186624), TriplingJoint224225BankPack32.u794x⟩,
  ⟨(106399,559872), TriplingJoint224225BankPack32.u795x⟩,
  ⟨(293023,5038848), TriplingJoint224225BankPack32.u796x⟩,
  ⟨(1972639,5038848), TriplingJoint224225BankPack32.u797x⟩,
  ⟨(13729951,30233088), TriplingJoint224225BankPack32.u798x⟩,
  ⟨(23807647,30233088), TriplingJoint224225BankPack32.u799x⟩]

private def table25 : List Entry := [
  ⟨(8691103,30233088), TriplingJoint224225BankPack32.u800x⟩,
  ⟨(28846495,30233088), TriplingJoint224225BankPack32.u801x⟩,
  ⟨(852895,1679616), TriplingJoint224225BankPack32.u802x⟩,
  ⟨(1412767,1679616), TriplingJoint224225BankPack32.u803x⟩,
  ⟨(479647,559872), TriplingJoint224225BankPack32.u804x⟩,
  ⟨(168607,186624), TriplingJoint224225BankPack32.u805x⟩,
  ⟨(9631,20736), TriplingJoint224225BankPack32.u806x⟩,
  ⟨(16543,20736), TriplingJoint224225BankPack32.u807x⟩,
  ⟨(6175,6912), TriplingJoint224225BankPack32.u808x⟩,
  ⟨(559,864), TriplingJoint224225BankPack32.u809x⟩,
  ⟨(271,432), TriplingJoint224225BankPack33.u810x⟩,
  ⟨(415,1296), TriplingJoint224225BankPack33.u811x⟩,
  ⟨(847,2592), TriplingJoint224225BankPack33.u812x⟩,
  ⟨(2143,5184), TriplingJoint224225BankPack33.u813x⟩,
  ⟨(4735,1119744), TriplingJoint224225BankPack33.u814x⟩,
  ⟨(377983,3359232), TriplingJoint224225BankPack33.u815x⟩,
  ⟨(1497727,30233088), TriplingJoint224225BankPack33.u816x⟩,
  ⟨(11575423,60466176), TriplingJoint224225BankPack33.u817x⟩,
  ⟨(41808511,544195584), TriplingJoint224225BankPack33.u818x⟩,
  ⟨(223207039,544195584), TriplingJoint224225BankPack33.u819x⟩,
  ⟨(404605567,1088391168), TriplingJoint224225BankPack33.u820x⟩,
  ⟨(948801151,4353564672), TriplingJoint224225BankPack33.u821x⟩,
  ⟨(2037192319,2176782336), TriplingJoint224225BankPack33.u822x⟩,
  ⟨(102274687,181398528), TriplingJoint224225BankPack33.u823x⟩,
  ⟨(162740863,181398528), TriplingJoint224225BankPack33.u824x⟩,
  ⟨(21653119,30233088), TriplingJoint224225BankPack33.u825x⟩,
  ⟨(4856959,10077696), TriplingJoint224225BankPack33.u826x⟩,
  ⟨(8216191,10077696), TriplingJoint224225BankPack33.u827x⟩,
  ⟨(2617471,3359232), TriplingJoint224225BankPack33.u828x⟩,
  ⟨(751231,1119744), TriplingJoint224225BankPack33.u829x⟩,
  ⟨(129151,373248), TriplingJoint224225BankPack33.u830x⟩,
  ⟨(253567,373248), TriplingJoint224225BankPack33.u831x⟩]

private def table26 : List Entry := [
  ⟨(46207,124416), TriplingJoint224225BankPack33.u832x⟩,
  ⟨(87679,124416), TriplingJoint224225BankPack33.u833x⟩,
  ⟨(25471,41472), TriplingJoint224225BankPack33.u834x⟩,
  ⟨(15103,20736), TriplingJoint224225BankPack33.u835x⟩,
  ⟨(9919,41472), TriplingJoint224225BankPack33.u836x⟩,
  ⟨(30655,165888), TriplingJoint224225BankPack33.u837x⟩,
  ⟨(113599,663552), TriplingJoint224225BankPack33.u838x⟩,
  ⟨(445375,5308416), TriplingJoint224225BankPack33.u839x⟩,
  ⟨(3099583,15925248), TriplingJoint224225BankPack33.u840x⟩,
  ⟨(8407999,15925248), TriplingJoint224225BankPack33.u841x⟩,
  ⟨(13716415,47775744), TriplingJoint224225BankPack33.u842x⟩,
  ⟨(29641663,3869835264), TriplingJoint224225BankPack33.u843x⟩,
  ⟨(2609531839,3869835264), TriplingJoint224225BankPack33.u844x⟩,
  ⟨(459623359,1289945088), TriplingJoint224225BankPack33.u845x⟩,
  ⟨(889605055,1289945088), TriplingJoint224225BankPack33.u846x⟩,
  ⟨(172968895,429981696), TriplingJoint224225BankPack33.u847x⟩,
  ⟨(316296127,429981696), TriplingJoint224225BankPack33.u848x⟩,
  ⟨(77417407,143327232), TriplingJoint224225BankPack33.u849x⟩,
  ⟨(125193151,143327232), TriplingJoint224225BankPack33.u850x⟩,
  ⟨(45566911,47775744), TriplingJoint224225BankPack33.u851x⟩,
  ⟨(1772479,2654208), TriplingJoint224225BankPack33.u852x⟩,
  ⟨(1108927,1327104), TriplingJoint224225BankPack33.u853x⟩,
  ⟨(279487,331776), TriplingJoint224225BankPack33.u854x⟩,
  ⟨(72127,165888), TriplingJoint224225BankPack34.u855x⟩,
  ⟨(155071,331776), TriplingJoint224225BankPack34.u856x⟩,
  ⟨(320959,3981312), TriplingJoint224225BankPack34.u857x⟩,
  ⟨(1648063,107495424), TriplingJoint224225BankPack34.u858x⟩,
  ⟨(37479871,107495424), TriplingJoint224225BankPack34.u859x⟩,
  ⟨(73311679,322486272), TriplingJoint224225BankPack34.u860x⟩,
  ⟨(288302527,322486272), TriplingJoint224225BankPack34.u861x⟩,
  ⟨(13591999,35831808), TriplingJoint224225BankPack34.u862x⟩,
  ⟨(25535935,35831808), TriplingJoint224225BankPack34.u863x⟩]

private def table27 : List Entry := [
  ⟨(5629375,11943936), TriplingJoint224225BankPack34.u864x⟩,
  ⟨(9610687,11943936), TriplingJoint224225BankPack34.u865x⟩,
  ⟨(2975167,3981312), TriplingJoint224225BankPack34.u866x⟩,
  ⟨(984511,1327104), TriplingJoint224225BankPack34.u867x⟩,
  ⟨(652735,663552), TriplingJoint224225BankPack34.u868x⟩,
  ⟨(20287,20736), TriplingJoint224225BankPack34.u869x⟩,
  ⟨(1279,1296), TriplingJoint224225BankPack34.u870x⟩,
  ⟨(47,48), TriplingJoint224225BankPack34.u871x⟩,
  ⟨(5,4), TriplingJoint224225BankPack34.u872x⟩]

def entries : List Entry := table0 ++ table1 ++ table2 ++ table3 ++ table4 ++ table5 ++ table6 ++ table7 ++ table8 ++ table9 ++ table10 ++ table11 ++ table12 ++ table13 ++ table14 ++ table15 ++ table16 ++ table17 ++ table18 ++ table19 ++ table20 ++ table21 ++ table22 ++ table23 ++ table24 ++ table25 ++ table26 ++ table27

theorem slot_count : entries.length = 873 := by decide +kernel
#print axioms slot_count
end CollatzConjecture.TriplingJoint224225BankSlots

namespace CollatzConjecture.TriplingJoint224225FrozenKnownBank
open TriplingJoint224225PartialCompletion TriplingJoint224225FiniteFrontier
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def origins : PartialCover → Nat → Nat → List Coord
  | .hole, _, _ => []
  | .known _, a, s => [(a,s)]
  | .two l r, a, s => origins l a (2*s) ++ origins r (a+s) (2*s)
  | .three l m r, a, s =>
      (origins l a (3*s) ++ origins m (a+s) (3*s)) ++ origins r (a+2*s) (3*s)

theorem installed_checked (bank : Coord → NCover) (t : PartialCover) (a s : Nat)
    (h : ∀ c ∈ origins t a s, TriplingChargedClassRank.gSafe TriplingJoint224225Seven.marks
      38 38 (bank c) c.1 c.2 = true) :
    checkedKnown TriplingJoint224225Seven.marks 38 38 (install bank t a s) a s = true := by
  induction t generalizing a s with
  | hole => rfl
  | known u => exact h (a,s) (by simp [origins])
  | two l r il ir =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨il _ _ (fun c hc => h c (List.mem_append_left _ hc)), ?_⟩
    exact ir _ _ (fun c hc => h c (List.mem_append_right _ hc))
  | three l m r il im ir =>
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Bool.and_eq_true_iff.mpr
      exact ⟨il _ _ (fun c hc => h c (List.mem_append_left _ (List.mem_append_left _ hc))),
             im _ _ (fun c hc => h c (List.mem_append_left _ (List.mem_append_right _ hc)))⟩
    · exact ir _ _ (fun c hc => h c (List.mem_append_right _ hc))

theorem literal_mask : TriplingJoint224225BankCodec.mask = TriplingJoint224225Seven.marks := by
  decide +kernel

/-- The ordered 873 table coordinates are the physical origins of the frozen shape. -/
theorem exact_origins : origins frozenShape 2 1 =
    TriplingJoint224225BankSlots.entries.map TriplingJoint224225BankCodec.Entry.origin := by
  decide +kernel

def bank (c : Coord) : NCover :=
  TriplingGatesKernelBridge.toCanonical
    (TriplingJoint224225BankCodec.lookup c TriplingJoint224225BankSlots.entries)

/-- All positively filled blocks of the frozen endpoint-106 packet are certified. -/
theorem checked : Frozen106KnownBank bank := by
  apply installed_checked bank frozenShape 2 1
  intro c hc
  rw [exact_origins] at hc
  rw [← literal_mask]
  exact TriplingGatesKernelBridge.canonical_accepts
    (TriplingJoint224225BankCodec.lookup_safe TriplingJoint224225BankSlots.entries c hc)

theorem certified_from_repairs (repairs : ∀ c ∈ frontier106, SevenObligation c) :
    TriplingJoint224225Seven.Certified :=
  certified_of_106 bank checked repairs

#print axioms literal_mask
#print axioms exact_origins
#print axioms checked
#print axioms certified_from_repairs
end CollatzConjecture.TriplingJoint224225FrozenKnownBank

namespace CollatzConjecture.TriplingJoint224225SevenInterval
open TriplingJoint224225PartialCompletion TriplingJoint224225FiniteFrontier
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem exact_donor_origins : frontier106 =
    TriplingJoint224225DonorSlots.entries.map TriplingJoint224225BankCodec.Entry.origin := by
  decide +kernel

def donor (c : Coord) : NCover :=
  TriplingGatesKernelBridge.toCanonical
    (TriplingJoint224225BankCodec.lookup c TriplingJoint224225DonorSlots.entries)

/-- The physical full tree is constructed using each archived literal replacement. -/
def cover : NCover :=
  fill donor (frozen106 TriplingJoint224225FrozenKnownBank.bank) 2 1

theorem checked : TriplingChargedClassRank.gSafe TriplingJoint224225Seven.marks 38 38 cover 2 1 = true := by
  apply fill_checked (frozen106 TriplingJoint224225FrozenKnownBank.bank) donor
    TriplingJoint224225FrozenKnownBank.checked
  intro c hc
  rw [exact_frontier,exact_donor_origins] at hc
  rw [← TriplingJoint224225FrozenKnownBank.literal_mask]
  exact TriplingGatesKernelBridge.canonical_accepts
    (TriplingJoint224225BankCodec.lookup_safe TriplingJoint224225DonorSlots.entries c hc)

theorem certified : TriplingJoint224225Seven.Certified := ⟨cover,checked⟩

theorem original_interval {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : Nat}
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B)
    (pos : 0 < n) (wallet : 38*n < TriplingJoint224225Seven.rank B) : P n ↔ P 1 :=
  TriplingChargedClassRank.interval_of checked hp
    (TriplingChargedClassRank.prices TriplingJoint224225Seven.marks) below pos wallet

theorem collatz (remaining : TriplingJoint224225Seven.Remaining ReachesOne) (n : Nat)
    (positive : 0 < n) : ReachesOne n :=
  TriplingJoint224225Seven.collatz certified remaining n positive

#print axioms exact_donor_origins
#print axioms checked
#print axioms certified
#print axioms original_interval
#print axioms collatz
end CollatzConjecture.TriplingJoint224225SevenInterval

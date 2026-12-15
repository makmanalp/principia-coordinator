map/reduce: 22 cells, 22 chunks, peak RSS per cell 111 MB (5x+1)
**Cheap-test controls: owner4575 (pair)**

| control | CONTROLS.md row | world | verdict | first witness |
|---|---|---|---|---|
| collatz | 0 | collatz | holds |  |
| w-1 | 1,12,16 | 3x+-1 | blind | n=1: fate(56368773752626)=17, fate(507318963773633)=1 |
| w5 | 1,2,12,18 | 3x+5 | blind | n=1: fate(56368773752626)=19, fate(507318963773633)=23 |
| w7 | 1,15,17 | 3x+7 | blind | n=3: fate(131513521563442)=5, fate(1183621694070977)=7 |
| w13 | 1 | 3x+13 | blind | n=1: fate(56368773752626)=283, fate(507318963773633)=1 |
| w31 | 1,17 | 3x+31 | blind | n=19: fate(732671504049970)=13, fate(6594043536449729)=31 |
| w37 | 1,17 | 3x+37 | blind | n=1: fate(56368773752626)=29, fate(507318963773633)=23 |
| w233 | 1 | 3x+233 | blind | n=1: fate(56368773752626)=5, fate(507318963773633)=1159 |
| w269 | 1 | 3x+269 | blind | n=1: fate(56368773752626)=331, fate(507318963773633)=179 |
| w-139 | 1 | 3x+-139 | blind | n=1: fate(56368773752626)=2707, fate(507318963773633)=-6422 |
| 5x+1 | 5 | 5x+1 | holds |  |
| matthews | 6 | matthews-example | holds |  |
| ouroboros | 7 | ouroboros | holds |  |
| planted3 | 4,11 | planted3^1 | holds |  |
| planted3pow | 4,11 | collatz | holds |  |
| plant5 | 13,19 | collatz | blind | n=5: fate(206658269374258)=5, fate(1859924424368321)=1 |
| visits5 | 13 | collatz | blind | n=5: fate(206658269374258)=True, fate(1859924424368321)=False |
| planted341 | 23 | collatz | blind | n=5: fate(206658269374258)=1, fate(1859924424368321)='pending' |
| mod5-w5 | 14 | 3x+5 | blind | n=2: fate(93941147658034)=False, fate(845470328922305)=True |
| pm17-w-1 | 19 | 3x+-1 | blind | n=1: fate(56368773752626)=(17, 91), fate(507318963773633)=(1, None) |
| pm5-w-1 | 19 | 3x+-1 | blind | n=1: fate(56368773752626)=(17, None), fate(507318963773633)=(1, None) |
| pm23-w5 | 19 | 3x+5 | blind | n=1: fate(56368773752626)=(19, None), fate(507318963773633)=(23, 121) |

Reading: blind on world-transfer rows: this mechanism holds for labels other than reaching 1; its content must come from elsewhere.

Tool: principia-coordinator 0.1.0 @ bca93e93, `principia controls check --kind pair`. A control result about a candidate is not a theorem about Collatz.

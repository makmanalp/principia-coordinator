map/reduce: 22 cells, 22 chunks, peak RSS per cell 97 MB (5x+1)
**Cheap-test controls: owner4244 (pair)**

| control | CONTROLS.md row | world | verdict | first witness |
|---|---|---|---|---|
| collatz | 0 | collatz | holds |  |
| w-1 | 1,12,16 | 3x+-1 | blind | n=3: fate(4355955935794)=5, fate(39203603422145)=1 |
| w5 | 1,2,12,18 | 3x+5 | blind | n=2: fate(3181819251250)=5, fate(28636373261249)=19 |
| w7 | 1,15,17 | 3x+7 | blind | n=5: fate(6704229304882)=5, fate(60338063743937)=7 |
| w13 | 1 | 3x+13 | blind | n=1: fate(2007682566706)=131, fate(18069143100353)=287 |
| w31 | 1,17 | 3x+31 | blind | n=12: fate(14923186096690)=13, fate(134308674870209)=31 |
| w37 | 1,17 | 3x+37 | blind | n=3: fate(4355955935794)=19, fate(39203603422145)=23 |
| w233 | 1 | 3x+233 | blind | n=3: fate(4355955935794)=5, fate(39203603422145)=1159 |
| w269 | 1 | 3x+269 | blind | n=1: fate(2007682566706)=55, fate(18069143100353)=331 |
| w-139 | 1 | 3x+-139 | blind | n=3: fate(4355955935794)=1495, fate(39203603422145)=-6422 |
| 5x+1 | 5 | 5x+1 | holds |  |
| matthews | 6 | matthews-example | holds |  |
| ouroboros | 7 | ouroboros | holds |  |
| planted3 | 4,11 | planted3^1 | holds |  |
| planted3pow | 4,11 | collatz | holds |  |
| plant5 | 13,19 | collatz | blind | n=11: fate(13749049412146)=5, fate(123741444709313)=1 |
| visits5 | 13 | collatz | blind | n=11: fate(13749049412146)=True, fate(123741444709313)=False |
| planted341 | 23 | collatz | blind | n=11: fate(13749049412146)=1, fate(123741444709313)='pending' |
| mod5-w5 | 14 | 3x+5 | blind | n=2: fate(3181819251250)=True, fate(28636373261249)=False |
| pm17-w-1 | 19 | 3x+-1 | blind | n=3: fate(4355955935794)=(5, None), fate(39203603422145)=(1, None) |
| pm5-w-1 | 19 | 3x+-1 | blind | n=3: fate(4355955935794)=(5, 7), fate(39203603422145)=(1, None) |
| pm23-w5 | 19 | 3x+5 | blind | n=2: fate(3181819251250)=(5, None), fate(28636373261249)=(19, None) |

Reading: blind on world-transfer rows: this mechanism holds for labels other than reaching 1; its content must come from elsewhere.

Tool: principia-coordinator 0.1.0 @ bca93e93, `principia controls check --kind pair`. A control result about a candidate is not a theorem about Collatz.

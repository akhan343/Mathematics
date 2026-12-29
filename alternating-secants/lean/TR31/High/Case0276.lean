module
public import TR31.Binary.Leaves0000
public import TR31.Binary.Leaves0030
public import TR31.Binary.Leaves0040
public import TR31.Binary.Leaves0050
public import TR31.Binary.Leaves0060
public import TR31.Binary.Leaves0080
public import TR31.Binary.Leaves0110
public import TR31.Binary.Leaves0180
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0210
public import TR31.Binary.Leaves0220
public import TR31.Binary.Leaves0230
public import TR31.Binary.Leaves0240
public import TR31.Binary.Leaves0250
public import TR31.Binary.Leaves0260
public import TR31.Binary.Leaves0280
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0340
public import TR31.Binary.Leaves0350
public import TR31.Binary.Leaves0360
public import TR31.Binary.Leaves0370
public import TR31.Binary.Leaves0440
public import TR31.Binary.Leaves0450
public import TR31.Binary.Leaves0460
public import TR31.Binary.Leaves0470
public import TR31.Binary.Leaves0490
public import TR31.Binary.Leaves0500
public import TR31.Binary.Leaves0510
public import TR31.Binary.Leaves0520
public import TR31.Binary.Leaves0530
public import TR31.Binary.Leaves0540
public import TR31.Binary.Leaves0550
public import TR31.Binary.Leaves0570
public import TR31.Binary.Leaves0610
public import TR31.Binary.Leaves0630
public import TR31.Binary.Leaves0640
public import TR31.Binary.Leaves0670
public import TR31.Binary.Leaves0680
public import TR31.Binary.Leaves0690
public import TR31.Binary.Leaves0700
public import TR31.Binary.Leaves0730
public import TR31.Binary.Leaves0740
public import TR31.Binary.Leaves0780
public import TR31.Binary.Leaves0800
public import TR31.Binary.Leaves0810
public import TR31.Binary.Leaves0820
public import TR31.Binary.Leaves0830
public import TR31.Binary.Leaves0860
public import TR31.Binary.Leaves0890
public import TR31.Binary.Leaves0960
public import TR31.Binary.Leaves0970
public import TR31.Binary.Leaves0980
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_6_29_3418 : fastRoot basic 6 29 3418 2709 707 1
    ⟨6,28,2709,707,0,0,[([4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350,524319,524335,524343,524347,524349,524350,524367,524431,524487,524491,524493,524494,1048607,1048623,1048631,1048635,1048637,1048638,1048655,1048719,1048775,1048779,1048781,1048782,2097183,2097199,2097207,2097211,2097213,2097214,2097231,2097295,2097351,2097355,2097357,2097358,4194335,4194351,4194359,4194363,4194365,4194366,4194383,4194447,4194503,4194507,4194509,4194510,8388639,8388655,8388663,8388667,8388669,8388670,8388687,8388751,8388807,8388811,8388813,8388814,16777247,16777263,16777271,16777275,16777277,16777278,16777295,16777359,16777415,16777419,16777421,16777422,33554463,33554479,33554487,33554491,33554493,33554494,33554511,33554575,33554631,33554635,33554637,33554638,67108895,67108911,67108919,67108923,67108925,67108926,67108943,67109007,67109063,67109067,67109069,67109070,134217759,134217775,134217783,134217787,134217789,134217790,134217807,134217871,134217927,134217931,134217933,134217934],1)]⟩ ⟨23,28,707,2709,0,0,[([268435252,268435256,268435281,268435297,268435312,268435345,268435361,268435376,268435393,268435394,268435396,268435400,268435408,268435424],1)]⟩
    (.cut ⟨576,149,0,66,0,[6]⟩
    (.cut ⟨401,569,0,284,0,[4]⟩
    (.cut ⟨340,483,0,241,0,[4]⟩
    (.cut ⟨285,411,0,205,0,[10]⟩
    (.cut ⟨261,233,0,70,0,[10]⟩
    (.cut ⟨181,363,0,181,0,[10]⟩
    (.cut ⟨172,182,0,91,0,[10]⟩
    (.cut ⟨115,264,0,132,0,[10]⟩
    (.cut ⟨94,192,0,81,0,[10]⟩
    (.cut ⟨65,190,0,95,0,[10]⟩
    (.cut ⟨42,161,0,6,0,[10]⟩
    (.cut ⟨65,1,0,0,0,[10]⟩
    (.cut ⟨49,2,0,1,0,[10]⟩
    (.cut ⟨30,30,0,2,0,[10]⟩
    (.cut ⟨0,117,0,6,0,[10]⟩
    (.cut ⟨18,2,0,0,0,[10]⟩
    (.num 6 12 TR31.Binary.Leaf0964.groups TR31.Binary.Leaf0964.valid) (.num 5 12 TR31.Binary.Leaf0545.groups TR31.Binary.Leaf0545.valid)) (.num 5 13 TR31.Binary.Leaf0813.groups TR31.Binary.Leaf0813.valid)) (.cut ⟨0,26,33,6,0,[3]⟩
    (.num 5 13 TR31.Binary.Leaf0644.groups TR31.Binary.Leaf0644.valid) .bc)) (.cut ⟨20,0,0,0,25,[3]⟩
    (.cut ⟨13,0,0,0,6,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0806.groups TR31.Binary.Leaf0806.valid) (.num 4 13 TR31.Binary.Leaf0215.groups TR31.Binary.Leaf0215.valid)) (.num 4 14 TR31.Binary.Leaf0258.groups TR31.Binary.Leaf0258.valid))) (.cut ⟨25,0,0,0,25,[]⟩
    (.cut ⟨18,0,0,0,0,[8]⟩
    (.cut ⟨0,13,87,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0739.groups TR31.Binary.Leaf0739.valid) .bc) (.num 4 14 TR31.Binary.Leaf0284.groups TR31.Binary.Leaf0284.valid)) (.num 4 15 TR31.Binary.Leaf0357.groups TR31.Binary.Leaf0357.valid))) .bc) .bc) .bc) .bc) .bc) .bc) .bc) .bc) .bc) .bc) .bc)
    (.cut ⟨609,1806,0,869,0,[4]⟩
    (.cut ⟨80,1288,0,0,0,[0]⟩
    (.num 3 26 TR31.Binary.Leaf0182.groups TR31.Binary.Leaf0182.valid) .bc) .bc) := by decide +kernel

theorem r_6_29_3418 (rules : Rules) : Goal 6 29 3418 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_29_3418

private theorem test_r_7_22_1609 : fastRoot basic 7 22 1609 1097 512 0
    ⟨7,21,1096,512,0,0,[([239,247,251,253,254,319,351,367,375,379,381,382,575,607,623,631,635,637,638,1087,1119,1135,1143,1147,1149,1150,2111,2143,2159,2167,2171,2173,2174,4159,4191,4207,4215,4219,4221,4222,8255,8287,8303,8311,8315,8317,8318,16447,16479,16495,16503,16507,16509,16510,32831,32863,32879,32887,32891,32893,32894,65599,65631,65647,65655,65659,65661,65662,131135,131167,131183,131191,131195,131197,131198,262207,262239,262255,262263,262267,262269,262270,524351,524383,524399,524407,524411,524413,524414,1048639,1048671,1048687,1048695,1048699,1048701,1048702],1)]⟩ ⟨15,21,511,1097,0,0,[([65279,65407,65471,65503,65519,65527,65531,65533,65534,81919,90111,94207,96255,97279,97791,98047,98175,98239,98271,98287,98295,98299,98301,98302,147455,155647,159743,161791,162815,163327,163583,163711,163775,163807,163823,163831,163835,163837,163838,278527,286719,290815,292863,293887,294399,294655,294783,294847,294879,294895,294903,294907,294909,294910,540671,548863,552959,555007,556031,556543,556799,556927,556991,557023,557039,557047,557051,557053,557054,1064959,1073151,1077247,1079295,1080319,1080831,1081087,1081215,1081279,1081311,1081327,1081335,1081339,1081341,1081342],1)]⟩
    (.cut ⟨373,102,0,28,0,[0]⟩
    (.cut ⟨248,274,0,137,0,[]⟩
    (.cut ⟨152,382,0,191,0,[]⟩
    (.cut ⟨111,264,0,132,0,[]⟩
    (.cut ⟨66,247,0,123,0,[]⟩
    (.cut ⟨78,0,0,0,0,[]⟩
    (.cut ⟨0,272,0,32,0,[]⟩
    (.cut ⟨34,0,0,0,0,[]⟩
    (.cut ⟨15,34,0,11,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0614.groups TR31.Binary.Leaf0614.valid) (.num 6 12 TR31.Binary.Leaf0962.groups TR31.Binary.Leaf0962.valid)) (.cut ⟨19,0,0,0,10,[]⟩
    (.num 6 12 TR31.Binary.Leaf0965.groups TR31.Binary.Leaf0965.valid) (.num 5 12 TR31.Binary.Leaf0536.groups TR31.Binary.Leaf0536.valid))) .bc) (.cut ⟨38,0,0,0,14,[]⟩
    (.cut ⟨26,0,0,0,15,[6]⟩
    (.cut ⟨14,0,12,0,6,[5]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0571.groups TR31.Binary.Leaf0571.valid)) (.num 5 13 TR31.Binary.Leaf0698.groups TR31.Binary.Leaf0698.valid)) (.cut ⟨16,0,0,0,8,[]⟩
    (.num 5 13 TR31.Binary.Leaf0744.groups TR31.Binary.Leaf0744.valid) (.num 4 13 TR31.Binary.Leaf0193.groups TR31.Binary.Leaf0193.valid)))) .bc) .bc) .bc) .bc) (.cut ⟨107,23,216,11,171,[0,4]⟩
    .bc (.cut ⟨0,14,353,7,6,[0,3]⟩
    (.cut ⟨37,0,0,0,12,[11]⟩
    (.cut ⟨0,64,49,32,5,[10]⟩
    (.cut ⟨24,0,0,0,4,[9]⟩
    (.cut ⟨20,0,0,0,7,[8]⟩
    (.cut ⟨0,40,19,0,10,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0687.groups TR31.Binary.Leaf0687.valid) .bc) (.num 4 14 TR31.Binary.Leaf0265.groups TR31.Binary.Leaf0265.valid)) (.num 4 15 TR31.Binary.Leaf0372.groups TR31.Binary.Leaf0372.valid)) .bc) (.cut ⟨11,0,0,0,6,[]⟩
    (.cut ⟨0,11,36,0,14,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0342.groups TR31.Binary.Leaf0342.valid) .bc) (.num 3 16 TR31.Binary.Leaf0051.groups TR31.Binary.Leaf0051.valid))) .bc)))
    (.cut ⟨369,731,0,233,0,[16]⟩
    (.cut ⟨142,159,0,0,0,[16]⟩
    .bc (.cut ⟨97,159,1,9,0,[]⟩
    (.cut ⟨33,97,0,30,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0114.groups TR31.Binary.Leaf0114.valid) (.cut ⟨33,4,0,2,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0066.groups TR31.Binary.Leaf0066.valid) (.cut ⟨24,30,0,10,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0042.groups TR31.Binary.Leaf0042.valid) (.num 4 15 TR31.Binary.Leaf0463.groups TR31.Binary.Leaf0463.valid)))) (.cut ⟨97,0,0,0,23,[11]⟩
    .bc (.cut ⟨67,6,0,0,0,[]⟩
    (.cut ⟨20,70,0,5,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0036.groups TR31.Binary.Leaf0036.valid) (.num 4 15 TR31.Binary.Leaf0453.groups TR31.Binary.Leaf0453.valid)) (.cut ⟨42,6,30,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0502.groups TR31.Binary.Leaf0502.valid) (.cut ⟨42,3,0,0,27,[]⟩
    .bc (.cut ⟨27,1,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0247.groups TR31.Binary.Leaf0247.valid) (.num 5 13 TR31.Binary.Leaf0868.groups TR31.Binary.Leaf0868.valid)))))))) (.cut ⟨266,136,114,0,2,[12]⟩
    (.cut ⟨103,189,12,5,6,[3]⟩
    .bc (.cut ⟨65,179,14,2,0,[11]⟩
    (.cut ⟨27,70,0,9,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0081.groups TR31.Binary.Leaf0081.valid) (.cut ⟨27,8,2,4,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0031.groups TR31.Binary.Leaf0031.valid) (.num 4 15 TR31.Binary.Leaf0478.groups TR31.Binary.Leaf0478.valid))) (.cut ⟨65,90,0,0,26,[10]⟩
    .bc (.cut ⟨39,92,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0495.groups TR31.Binary.Leaf0495.valid) (.cut ⟨39,0,11,0,6,[]⟩
    .bc (.cut ⟨24,0,11,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0243.groups TR31.Binary.Leaf0243.valid) (.num 5 13 TR31.Binary.Leaf0839.groups TR31.Binary.Leaf0839.valid))))))) .bc)) := by decide +kernel

theorem r_7_22_1609 (rules : Rules) : Goal 7 22 1609 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_22_1609

private theorem test_r_8_21_1938 : fastRoot basic 8 21 1938 1188 738 6
    ⟨8,20,1188,738,0,0,[([255,383,447,479,495,503,507,509,510,639,703,735,751,759,763,765,766,831,863,879,887,891,893,894,927,943,951,955,957,958,1151,1215,1247,1263,1271,1275,1277,1278,1343,1599,1823,1839,1847,1851,1853,1854,2175,2239,2271,2287,2295,2299,2301,2302,2367,2623,2847,2863,2871,2875,2877,2878,4223,4287,4319,4335,4343,4347,4349,4350,4415,4671,4895,4911,4919,4923,4925,4926,8319,8383,8415,8431,8439,8443,8445,8446,8511,8767,8991,9007,9015,9019,9021,9022,16511,16575,16607,16623,16631,16635,16637,16638,16703,16959,17183,17199,17207,17211,17213,17214,32895,32959,32991,33007,33015,33019,33021,33022,33087,33343,33567,33583,33591,33595,33597,33598,65663,65727,65759,65775,65783,65787,65789,65790,65855,66111,66335,66351,66359,66363,66365,66366,131199,131263,131295,131311,131319,131323,131325,131326,131391,131647,131871,131887,131895,131899,131901,131902,262271,262335,262367,262383,262391,262395,262397,262398,262463,262719,262943,262959,262967,262971,262973,262974,524415,524479,524511,524527,524535,524539,524541,524542,524607,524863,525087,525103,525111,525115,525117,525118],6)]⟩ ⟨13,20,738,1188,0,0,[([1047745,1047746,1047748,1047752,1047760,1047776,1047873,1047937,1048000,1048129,1048193,1048256,1048321,1048322,1048324,1048328,1048336,1048352,1048384,1048448],6)]⟩
    (.cut ⟨492,149,0,72,0,[6]⟩
    (.cut ⟨272,537,0,268,0,[7]⟩
    (.cut ⟨185,364,0,182,0,[6]⟩
    (.cut ⟨112,301,0,150,0,[]⟩
    .bc (.cut ⟨56,0,0,0,32,[5]⟩
    .bc (.cut ⟨0,135,44,0,4,[]⟩
    (.cut ⟨26,0,0,0,2,[6]⟩
    (.cut ⟨18,0,2,0,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0978.groups TR31.Binary.Leaf0978.valid) (.num 5 12 TR31.Binary.Leaf0550.groups TR31.Binary.Leaf0550.valid)) (.num 5 13 TR31.Binary.Leaf0699.groups TR31.Binary.Leaf0699.valid)) .bc))) .bc) .bc) (.cut ⟨177,1,232,0,206,[6,5]⟩
    .bc (.cut ⟨58,34,182,3,0,[0]⟩
    .bc (.cut ⟨26,0,0,0,13,[0,3]⟩
    (.cut ⟨0,31,137,15,39,[9]⟩
    (.cut ⟨0,16,73,8,0,[8]⟩
    (.cut ⟨16,0,0,0,19,[]⟩
    (.num 5 13 TR31.Binary.Leaf0807.groups TR31.Binary.Leaf0807.valid) (.num 4 13 TR31.Binary.Leaf0187.groups TR31.Binary.Leaf0187.valid)) .bc) .bc) (.cut ⟨3,1,0,0,1,[0]⟩
    (.num 4 15 TR31.Binary.Leaf0375.groups TR31.Binary.Leaf0375.valid) (.num 3 15 TR31.Binary.Leaf0006.groups TR31.Binary.Leaf0006.valid))))))
    (.cut ⟨494,596,0,200,0,[6]⟩
    (.cut ⟨183,544,0,93,0,[0]⟩
    (.cut ⟨42,527,0,100,0,[]⟩
    (.cut ⟨19,138,0,19,0,[]⟩
    .bc (.cut ⟨19,50,0,0,0,[10]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0511.groups TR31.Binary.Leaf0511.valid))) .bc) .bc) .bc) := by decide +kernel

theorem r_8_21_1938 (rules : Rules) : Goal 8 21 1938 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_8_21_1938

private theorem test_r_7_19_592 : fastRoot basic 7 19 592 374 218 0
    ⟨7,18,374,218,0,0,[]⟩ ⟨12,18,218,374,0,0,[]⟩
    (.cut ⟨159,0,0,0,0,[]⟩
    (.cut ⟨90,127,0,19,0,[]⟩
    (.cut ⟨59,111,0,41,0,[]⟩
    (.cut ⟨0,277,0,0,0,[]⟩
    (.cut ⟨33,5,0,2,0,[]⟩
    (.cut ⟨14,39,0,13,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0613.groups TR31.Binary.Leaf0613.valid) (.num 6 12 TR31.Binary.Leaf0967.groups TR31.Binary.Leaf0967.valid)) (.cut ⟨19,0,0,0,0,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0969.groups TR31.Binary.Leaf0969.valid) (.num 5 12 TR31.Binary.Leaf0527.groups TR31.Binary.Leaf0527.valid))) .bc) (.cut ⟨30,0,0,0,9,[4]⟩
    (.cut ⟨0,91,24,24,12,[6]⟩
    (.cut ⟨17,4,0,2,1,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0983.groups TR31.Binary.Leaf0983.valid) (.num 5 12 TR31.Binary.Leaf0552.groups TR31.Binary.Leaf0552.valid)) .bc) (.cut ⟨0,38,29,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0645.groups TR31.Binary.Leaf0645.valid) .bc))) (.cut ⟨9,89,100,7,12,[4]⟩
    (.cut ⟨35,0,0,0,0,[7]⟩
    (.cut ⟨27,0,0,0,3,[]⟩
    (.cut ⟨19,0,0,0,0,[5]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0529.groups TR31.Binary.Leaf0529.valid)) (.num 5 13 TR31.Binary.Leaf0670.groups TR31.Binary.Leaf0670.valid)) (.cut ⟨16,0,0,0,12,[]⟩
    (.num 5 13 TR31.Binary.Leaf0782.groups TR31.Binary.Leaf0782.valid) (.num 4 13 TR31.Binary.Leaf0190.groups TR31.Binary.Leaf0190.valid))) .bc)) (.cut ⟨68,0,0,0,14,[]⟩
    (.cut ⟨51,0,0,0,10,[8]⟩
    (.cut ⟨26,0,90,0,3,[7]⟩
    .bc (.cut ⟨0,0,108,0,1,[]⟩
    (.num 5 13 TR31.Binary.Leaf0692.groups TR31.Binary.Leaf0692.valid) .bc)) (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨16,0,0,0,9,[]⟩
    (.num 5 13 TR31.Binary.Leaf0809.groups TR31.Binary.Leaf0809.valid) (.num 4 13 TR31.Binary.Leaf0186.groups TR31.Binary.Leaf0186.valid)) (.num 4 14 TR31.Binary.Leaf0266.groups TR31.Binary.Leaf0266.valid))) (.cut ⟨25,0,0,0,20,[]⟩
    (.cut ⟨18,0,0,0,10,[8]⟩
    (.cut ⟨0,32,40,0,3,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0707.groups TR31.Binary.Leaf0707.valid) (.num 4 13 TR31.Binary.Leaf0224.groups TR31.Binary.Leaf0224.valid)) (.num 4 14 TR31.Binary.Leaf0283.groups TR31.Binary.Leaf0283.valid)) (.num 4 15 TR31.Binary.Leaf0360.groups TR31.Binary.Leaf0360.valid))))
    (.cut ⟨130,374,0,40,0,[]⟩
    (.cut ⟨57,130,0,5,0,[]⟩
    (.cut ⟨21,57,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0037.groups TR31.Binary.Leaf0037.valid) (.num 4 15 TR31.Binary.Leaf0448.groups TR31.Binary.Leaf0448.valid)) (.cut ⟨32,120,31,15,0,[9]⟩
    (.num 4 15 TR31.Binary.Leaf0500.groups TR31.Binary.Leaf0500.valid) (.cut ⟨32,12,28,6,0,[8]⟩
    .bc (.cut ⟨17,15,28,7,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0242.groups TR31.Binary.Leaf0242.valid) (.num 5 13 TR31.Binary.Leaf0820.groups TR31.Binary.Leaf0820.valid))))) (.cut ⟨77,235,70,56,9,[9]⟩
    (.cut ⟨53,0,0,0,0,[3]⟩
    .bc (.cut ⟨33,0,9,0,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0304.groups TR31.Binary.Leaf0304.valid) (.cut ⟨17,0,29,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0234.groups TR31.Binary.Leaf0234.valid) (.num 5 13 TR31.Binary.Leaf0818.groups TR31.Binary.Leaf0818.valid)))) (.cut ⟨77,33,0,16,33,[8]⟩
    .bc (.cut ⟨41,57,0,4,0,[7]⟩
    (.cut ⟨20,57,0,22,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0237.groups TR31.Binary.Leaf0237.valid) (.num 5 13 TR31.Binary.Leaf0864.groups TR31.Binary.Leaf0864.valid)) (.cut ⟨13,65,36,1,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0895.groups TR31.Binary.Leaf0895.valid) (.cut ⟨0,33,64,16,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0633.groups TR31.Binary.Leaf0633.valid) .bc)))))) := by decide +kernel

theorem r_7_19_592 (rules : Rules) : Goal 7 19 592 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_19_592

end TR31.Forest.High

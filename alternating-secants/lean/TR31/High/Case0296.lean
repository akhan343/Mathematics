module
public import TR31.Binary.Leaves0180
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0210
public import TR31.Binary.Leaves0230
public import TR31.Binary.Leaves0240
public import TR31.Binary.Leaves0260
public import TR31.Binary.Leaves0290
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0310
public import TR31.Binary.Leaves0480
public import TR31.Binary.Leaves0500
public import TR31.Binary.Leaves0510
public import TR31.Binary.Leaves0520
public import TR31.Binary.Leaves0530
public import TR31.Binary.Leaves0540
public import TR31.Binary.Leaves0550
public import TR31.Binary.Leaves0560
public import TR31.Binary.Leaves0570
public import TR31.Binary.Leaves0580
public import TR31.Binary.Leaves0590
public import TR31.Binary.Leaves0600
public import TR31.Binary.Leaves0610
public import TR31.Binary.Leaves0620
public import TR31.Binary.Leaves0630
public import TR31.Binary.Leaves0650
public import TR31.Binary.Leaves0660
public import TR31.Binary.Leaves0670
public import TR31.Binary.Leaves0680
public import TR31.Binary.Leaves0720
public import TR31.Binary.Leaves0730
public import TR31.Binary.Leaves0740
public import TR31.Binary.Leaves0750
public import TR31.Binary.Leaves0770
public import TR31.Binary.Leaves0800
public import TR31.Binary.Leaves0810
public import TR31.Binary.Leaves0820
public import TR31.Binary.Leaves0840
public import TR31.Binary.Leaves0850
public import TR31.Binary.Leaves0860
public import TR31.Binary.Leaves0870
public import TR31.Binary.Leaves0880
public import TR31.Binary.Leaves0890
public import TR31.Binary.Leaves0900
public import TR31.Binary.Leaves0910
public import TR31.Binary.Leaves0920
public import TR31.Binary.Leaves0930
public import TR31.Binary.Leaves0940
public import TR31.Binary.Leaves0950
public import TR31.Binary.Leaves0960
public import TR31.Binary.Leaves0970
public import TR31.Binary.Leaves0980
public import TR31.Binary.Leaves0990
public import TR31.Binary.Leaves1000
public import TR31.Binary.Leaves1010
public import TR31.Binary.Leaves1020
public import TR31.Binary.Leaves1030
public import TR31.Binary.Leaves1040
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_8_19_850 : fastRoot basic 8 19 850 492 358 0
    ⟨8,18,491,358,0,0,[([2302,4223,4287,4319,4335,4343,4347,4349,4350,8319,8383,8415,8431,8439,8443,8445,8446,16511,16575,16607,16623,16631,16635,16637,16638,32895,32959,32991,33007,33015,33019,33021,33022,65663,65727,65759,65775,65783,65787,65789,65790,131199,131263,131295,131311,131319,131323,131325,131326],1)]⟩ ⟨11,18,357,492,0,0,[([18175,18303,18367,18399,18415,18423,18427,18429,18430,33791,34303,34559,34687,34751,34783,34799,34807,34811,34813,34814,66559,67071,67327,67455,67519,67551,67567,67575,67579,67581,67582,132095,132607,132863,132991,133055,133087,133103,133111,133115,133117,133118],1)]⟩
    (.cut ⟨217,156,0,77,0,[12]⟩
    (.cut ⟨127,197,0,64,0,[12]⟩
    (.cut ⟨71,174,0,40,0,[12]⟩
    (.cut ⟨26,196,0,4,0,[12]⟩
    (.cut ⟨23,76,0,29,0,[12]⟩
    (.num 5 13 TR31.Binary.Leaf0883.groups TR31.Binary.Leaf0883.valid) (.cut ⟨8,18,28,2,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0628.groups TR31.Binary.Leaf0628.valid) (.num 6 12 TR31.Binary.Leaf1009.groups TR31.Binary.Leaf1009.valid))) (.cut ⟨26,17,25,8,12,[5]⟩
    .bc (.cut ⟨18,2,0,0,12,[4]⟩
    (.num 6 12 TR31.Binary.Leaf1018.groups TR31.Binary.Leaf1018.valid) (.num 5 12 TR31.Binary.Leaf0542.groups TR31.Binary.Leaf0542.valid)))) (.cut ⟨48,0,0,0,36,[5]⟩
    (.cut ⟨23,22,2,0,1,[5]⟩
    .bc (.cut ⟨0,22,38,11,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0923.groups TR31.Binary.Leaf0923.valid) .bc)) (.cut ⟨27,0,0,0,11,[]⟩
    (.cut ⟨0,67,0,33,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0939.groups TR31.Binary.Leaf0939.valid) .bc) (.num 5 13 TR31.Binary.Leaf0671.groups TR31.Binary.Leaf0671.valid)))) (.cut ⟨66,0,29,0,36,[5]⟩
    (.cut ⟨14,159,0,0,14,[6]⟩
    (.cut ⟨24,27,27,13,6,[5]⟩
    (.cut ⟨4,51,30,6,0,[4]⟩
    (.num 5 12 TR31.Binary.Leaf0598.groups TR31.Binary.Leaf0598.valid) (.num 6 12 TR31.Binary.Leaf1038.groups TR31.Binary.Leaf1038.valid)) (.cut ⟨18,0,0,0,3,[4]⟩
    (.num 6 12 TR31.Binary.Leaf1033.groups TR31.Binary.Leaf1033.valid) (.num 5 12 TR31.Binary.Leaf0541.groups TR31.Binary.Leaf0541.valid))) .bc) (.cut ⟨38,0,0,0,22,[]⟩
    (.cut ⟨0,90,23,45,0,[6]⟩
    (.cut ⟨20,0,0,0,12,[]⟩
    (.num 6 12 TR31.Binary.Leaf1016.groups TR31.Binary.Leaf1016.valid) (.num 5 12 TR31.Binary.Leaf0522.groups TR31.Binary.Leaf0522.valid)) .bc) (.cut ⟨16,0,0,0,13,[]⟩
    (.num 5 13 TR31.Binary.Leaf0743.groups TR31.Binary.Leaf0743.valid) (.num 4 13 TR31.Binary.Leaf0193.groups TR31.Binary.Leaf0193.valid))))) (.cut ⟨97,0,55,0,17,[5]⟩
    (.cut ⟨37,88,148,10,19,[7]⟩
    (.cut ⟨51,0,0,0,8,[6]⟩
    (.cut ⟨32,0,10,0,5,[5]⟩
    .bc (.cut ⟨20,0,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0984.groups TR31.Binary.Leaf0984.valid) (.num 5 12 TR31.Binary.Leaf0524.groups TR31.Binary.Leaf0524.valid))) (.cut ⟨28,0,0,0,1,[]⟩
    (.cut ⟨0,28,49,14,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0928.groups TR31.Binary.Leaf0928.valid) .bc) (.num 5 13 TR31.Binary.Leaf0661.groups TR31.Binary.Leaf0661.valid))) .bc) (.cut ⟨52,0,0,0,0,[]⟩
    (.cut ⟨0,61,175,0,0,[]⟩
    (.cut ⟨27,0,0,0,0,[]⟩
    (.cut ⟨18,0,0,0,0,[]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0515.groups TR31.Binary.Leaf0515.valid)) (.num 5 13 TR31.Binary.Leaf0669.groups TR31.Binary.Leaf0669.valid)) .bc) (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨16,0,0,0,1,[]⟩
    (.num 5 13 TR31.Binary.Leaf0805.groups TR31.Binary.Leaf0805.valid) (.num 4 13 TR31.Binary.Leaf0187.groups TR31.Binary.Leaf0187.valid)) (.num 4 14 TR31.Binary.Leaf0267.groups TR31.Binary.Leaf0267.valid)))))
    (.cut ⟨213,328,0,58,0,[15]⟩
    (.cut ⟨78,377,0,164,0,[15]⟩
    (.cut ⟨41,78,0,24,0,[14]⟩
    (.num 4 15 TR31.Binary.Leaf0480.groups TR31.Binary.Leaf0480.valid) (.cut ⟨23,30,25,2,0,[0,8]⟩
    (.num 4 14 TR31.Binary.Leaf0313.groups TR31.Binary.Leaf0313.valid) (.cut ⟨23,31,0,15,16,[0,7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0918.groups TR31.Binary.Leaf0918.valid)))) (.cut ⟨46,49,67,24,0,[8]⟩
    (.cut ⟨32,49,0,0,0,[]⟩
    .bc (.cut ⟨15,49,0,11,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0231.groups TR31.Binary.Leaf0231.valid) (.num 5 13 TR31.Binary.Leaf0848.groups TR31.Binary.Leaf0848.valid))) (.cut ⟨46,0,45,0,0,[7]⟩
    .bc (.cut ⟨19,24,45,12,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0902.groups TR31.Binary.Leaf0902.valid) (.cut ⟨19,0,5,0,12,[5]⟩
    .bc (.num 6 12 TR31.Binary.Leaf0953.groups TR31.Binary.Leaf0953.valid)))))) (.cut ⟨120,106,130,52,0,[8]⟩
    (.cut ⟨41,284,7,10,0,[]⟩
    (.cut ⟨32,41,8,8,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0303.groups TR31.Binary.Leaf0303.valid) (.cut ⟨17,25,28,3,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0244.groups TR31.Binary.Leaf0244.valid) (.num 5 13 TR31.Binary.Leaf0821.groups TR31.Binary.Leaf0821.valid))) (.cut ⟨41,47,29,8,15,[7]⟩
    .bc (.cut ⟨14,41,29,19,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0905.groups TR31.Binary.Leaf0905.valid) (.cut ⟨0,5,56,2,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0630.groups TR31.Binary.Leaf0630.valid) .bc)))) (.cut ⟨83,30,74,15,34,[7]⟩
    .bc (.cut ⟨31,52,111,0,0,[6]⟩
    (.cut ⟨25,46,0,23,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0907.groups TR31.Binary.Leaf0907.valid) (.cut ⟨10,0,23,0,1,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0582.groups TR31.Binary.Leaf0582.valid) (.num 6 12 TR31.Binary.Leaf0997.groups TR31.Binary.Leaf0997.valid))) (.cut ⟨31,33,12,16,0,[]⟩
    .bc (.cut ⟨15,0,4,0,3,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0961.groups TR31.Binary.Leaf0961.valid) (.num 5 12 TR31.Binary.Leaf0567.groups TR31.Binary.Leaf0567.valid))))))) := by decide +kernel

theorem r_8_19_850 (rules : Rules) : Goal 8 19 850 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_8_19_850

private theorem test_r_8_19_849 : fastRoot basic 8 19 849 480 357 6
    ⟨8,18,480,357,0,0,[([255,383,447,479,495,503,507,509,510,639,703,735,751,759,763,765,766,831,863,879,887,891,893,894,927,943,951,955,957,958,1151,1215,1247,1263,1271,1275,1277,1278,1343,1599,1823,1839,1847,1851,1853,1854,2175,2239,2271,2287,2295,2299,2301,2302,2367,2623,2847,2863,2871,2875,2877,2878,4223,4287,4319,4335,4343,4347,4349,4350,4415,4671,4895,4911,4919,4923,4925,4926,8319,8383,8415,8431,8439,8443,8445,8446,8511,8767,8991,9007,9015,9019,9021,9022,16511,16575,16607,16623,16631,16635,16637,16638,16703,16959,17183,17199,17207,17211,17213,17214,32895,32959,32991,33007,33015,33019,33021,33022,33087,33343,33567,33583,33591,33595,33597,33598,65663,65727,65759,65775,65783,65787,65789,65790,65855,66111,66335,66351,66359,66363,66365,66366,131199,131263,131295,131311,131319,131323,131325,131326,131391,131647,131871,131887,131895,131899,131901,131902],6)]⟩ ⟨11,18,357,480,0,0,[([261313,261314,261316,261320,261328,261344,261441,261505,261568,261697,261761,261824,261889,261890,261892,261896,261904,261920,261952,262016],6)]⟩
    (.cut ⟨217,117,0,55,0,[6]⟩
    (.cut ⟨119,215,0,107,0,[7]⟩
    (.cut ⟨69,180,0,33,0,[6]⟩
    (.cut ⟨25,204,0,14,0,[]⟩
    (.cut ⟨22,77,0,1,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0899.groups TR31.Binary.Leaf0899.valid) (.cut ⟨22,0,4,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0593.groups TR31.Binary.Leaf0593.valid) (.num 6 12 TR31.Binary.Leaf0930.groups TR31.Binary.Leaf0930.valid))) (.cut ⟨25,13,25,6,11,[5]⟩
    .bc (.cut ⟨19,0,0,0,9,[4]⟩
    (.num 6 12 TR31.Binary.Leaf1032.groups TR31.Binary.Leaf1032.valid) (.num 5 12 TR31.Binary.Leaf0525.groups TR31.Binary.Leaf0525.valid)))) (.cut ⟨14,96,69,0,3,[5]⟩
    (.cut ⟨27,35,0,13,0,[5]⟩
    (.cut ⟨8,63,1,8,1,[]⟩
    (.num 5 12 TR31.Binary.Leaf0583.groups TR31.Binary.Leaf0583.valid) (.num 6 12 TR31.Binary.Leaf1008.groups TR31.Binary.Leaf1008.valid)) (.cut ⟨17,0,0,0,7,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0995.groups TR31.Binary.Leaf0995.valid) (.num 5 12 TR31.Binary.Leaf0554.groups TR31.Binary.Leaf0554.valid))) .bc)) (.cut ⟨57,0,0,0,35,[0,5]⟩
    (.cut ⟨14,136,37,45,18,[6]⟩
    (.cut ⟨24,24,18,3,9,[5]⟩
    (.cut ⟨6,49,18,18,0,[4]⟩
    (.num 5 12 TR31.Binary.Leaf0596.groups TR31.Binary.Leaf0596.valid) (.num 6 12 TR31.Binary.Leaf1024.groups TR31.Binary.Leaf1024.valid)) (.cut ⟨20,0,0,0,6,[4]⟩
    (.num 6 12 TR31.Binary.Leaf1039.groups TR31.Binary.Leaf1039.valid) (.num 5 12 TR31.Binary.Leaf0519.groups TR31.Binary.Leaf0519.valid))) .bc) (.cut ⟨31,0,0,0,22,[0]⟩
    (.cut ⟨0,100,9,0,1,[6]⟩
    (.cut ⟨19,0,0,0,2,[5]⟩
    (.num 6 12 TR31.Binary.Leaf1022.groups TR31.Binary.Leaf1022.valid) (.num 5 12 TR31.Binary.Leaf0531.groups TR31.Binary.Leaf0531.valid)) .bc) (.cut ⟨10,0,0,0,13,[0]⟩
    (.num 5 13 TR31.Binary.Leaf0756.groups TR31.Binary.Leaf0756.valid) (.num 4 13 TR31.Binary.Leaf0216.groups TR31.Binary.Leaf0216.valid))))) (.cut ⟨95,3,50,0,1,[6,5]⟩
    (.cut ⟨66,0,105,0,45,[6,7]⟩
    .bc (.cut ⟨40,0,0,0,6,[]⟩
    (.cut ⟨26,18,0,0,1,[6]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0682.groups TR31.Binary.Leaf0682.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0721.groups TR31.Binary.Leaf0721.valid) (.num 4 13 TR31.Binary.Leaf0195.groups TR31.Binary.Leaf0195.valid)))) (.cut ⟨45,0,0,0,42,[0]⟩
    (.cut ⟨30,2,17,1,20,[7]⟩
    (.cut ⟨20,0,34,0,0,[6]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0777.groups TR31.Binary.Leaf0777.valid)) (.cut ⟨17,0,0,0,11,[3]⟩
    (.num 5 13 TR31.Binary.Leaf0811.groups TR31.Binary.Leaf0811.valid) (.num 4 13 TR31.Binary.Leaf0183.groups TR31.Binary.Leaf0183.valid))) (.cut ⟨14,0,0,0,0,[0]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0810.groups TR31.Binary.Leaf0810.valid) (.num 4 13 TR31.Binary.Leaf0186.groups TR31.Binary.Leaf0186.valid)) (.num 4 14 TR31.Binary.Leaf0266.groups TR31.Binary.Leaf0266.valid)))))
    (.cut ⟨212,320,0,0,0,[6]⟩
    (.cut ⟨78,372,0,111,0,[0]⟩
    (.cut ⟨42,84,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0502.groups TR31.Binary.Leaf0502.valid) (.cut ⟨21,84,25,10,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0298.groups TR31.Binary.Leaf0298.valid) (.cut ⟨21,32,10,16,0,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0876.groups TR31.Binary.Leaf0876.valid)))) (.cut ⟨43,117,67,23,0,[5,8]⟩
    (.cut ⟨35,28,0,0,0,[]⟩
    .bc (.cut ⟨19,28,0,14,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0236.groups TR31.Binary.Leaf0236.valid) (.num 5 13 TR31.Binary.Leaf0865.groups TR31.Binary.Leaf0865.valid))) (.cut ⟨43,10,51,5,0,[5,7]⟩
    .bc (.cut ⟨16,23,51,3,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0904.groups TR31.Binary.Leaf0904.valid) (.cut ⟨0,11,78,5,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0623.groups TR31.Binary.Leaf0623.valid) .bc))))) (.cut ⟨119,160,130,46,7,[0]⟩
    (.cut ⟨42,279,0,26,0,[6,4]⟩
    (.cut ⟨31,48,8,10,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0302.groups TR31.Binary.Leaf0302.valid) (.cut ⟨16,28,28,0,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0245.groups TR31.Binary.Leaf0245.valid) (.num 5 13 TR31.Binary.Leaf0822.groups TR31.Binary.Leaf0822.valid))) (.cut ⟨42,27,29,13,14,[5,7]⟩
    .bc (.cut ⟨16,27,29,13,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0912.groups TR31.Binary.Leaf0912.valid) (.cut ⟨0,7,55,3,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0624.groups TR31.Binary.Leaf0624.valid) .bc)))) (.cut ⟨57,34,178,17,21,[5,7]⟩
    (.cut ⟨27,137,2,2,0,[5,4]⟩
    (.cut ⟨19,27,22,3,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0236.groups TR31.Binary.Leaf0236.valid) (.num 5 13 TR31.Binary.Leaf0826.groups TR31.Binary.Leaf0826.valid)) (.cut ⟨0,133,58,24,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0901.groups TR31.Binary.Leaf0901.valid) .bc)) .bc))) := by decide +kernel

theorem r_8_19_849 (rules : Rules) : Goal 8 19 849 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_8_19_849

private theorem test_r_9_18_592 : fastRoot basic 9 18 592 296 296 0
    ⟨9,17,296,296,0,0,[]⟩ ⟨9,17,296,296,0,0,[]⟩
    (.cut ⟨143,236,0,24,0,[]⟩
    (.cut ⟨72,203,0,36,0,[]⟩
    (.cut ⟨44,72,0,18,0,[]⟩
    (.cut ⟨21,44,0,6,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0238.groups TR31.Binary.Leaf0238.valid) (.num 5 13 TR31.Binary.Leaf0861.groups TR31.Binary.Leaf0861.valid)) (.cut ⟨19,36,37,0,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0914.groups TR31.Binary.Leaf0914.valid) (.cut ⟨19,0,23,0,0,[]⟩
    .bc (.num 6 12 TR31.Binary.Leaf0955.groups TR31.Binary.Leaf0955.valid)))) (.cut ⟨27,128,54,46,13,[6]⟩
    (.cut ⟨20,66,0,16,0,[4]⟩
    (.num 5 13 TR31.Binary.Leaf0871.groups TR31.Binary.Leaf0871.valid) (.cut ⟨20,0,0,0,19,[5]⟩
    .bc (.num 6 12 TR31.Binary.Leaf0941.groups TR31.Binary.Leaf0941.valid))) (.cut ⟨0,53,99,0,0,[5]⟩
    (.cut ⟨6,65,0,0,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0604.groups TR31.Binary.Leaf0604.valid) (.num 6 12 TR31.Binary.Leaf1031.groups TR31.Binary.Leaf1031.valid)) .bc))) (.cut ⟨71,94,76,39,38,[6]⟩
    (.cut ⟨24,170,1,7,0,[5]⟩
    (.cut ⟨21,43,38,13,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0904.groups TR31.Binary.Leaf0904.valid) (.cut ⟨21,7,0,3,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0588.groups TR31.Binary.Leaf0588.valid) (.num 6 12 TR31.Binary.Leaf0932.groups TR31.Binary.Leaf0932.valid))) (.cut ⟨0,78,87,2,0,[5]⟩
    (.cut ⟨3,85,0,18,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0602.groups TR31.Binary.Leaf0602.valid) (.num 6 12 TR31.Binary.Leaf1041.groups TR31.Binary.Leaf1041.valid)) .bc)) (.cut ⟨47,18,0,3,0,[5]⟩
    (.cut ⟨24,67,0,33,48,[]⟩
    .bc (.cut ⟨10,0,0,0,0,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0968.groups TR31.Binary.Leaf0968.valid) (.num 5 12 TR31.Binary.Leaf0579.groups TR31.Binary.Leaf0579.valid))) (.cut ⟨26,0,0,0,7,[4]⟩
    (.cut ⟨0,69,8,0,1,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0935.groups TR31.Binary.Leaf0935.valid) (.num 5 12 TR31.Binary.Leaf0587.groups TR31.Binary.Leaf0587.valid)) (.num 5 13 TR31.Binary.Leaf0688.groups TR31.Binary.Leaf0688.valid)))))
    (.cut ⟨143,236,0,24,0,[]⟩
    (.cut ⟨72,203,0,36,0,[]⟩
    (.cut ⟨44,72,0,18,0,[]⟩
    (.cut ⟨21,44,0,6,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0238.groups TR31.Binary.Leaf0238.valid) (.num 5 13 TR31.Binary.Leaf0861.groups TR31.Binary.Leaf0861.valid)) (.cut ⟨19,36,37,0,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0914.groups TR31.Binary.Leaf0914.valid) (.cut ⟨19,0,23,0,0,[]⟩
    .bc (.num 6 12 TR31.Binary.Leaf0955.groups TR31.Binary.Leaf0955.valid)))) (.cut ⟨27,128,54,46,13,[6]⟩
    (.cut ⟨20,66,0,16,0,[4]⟩
    (.num 5 13 TR31.Binary.Leaf0871.groups TR31.Binary.Leaf0871.valid) (.cut ⟨20,0,0,0,19,[5]⟩
    .bc (.num 6 12 TR31.Binary.Leaf0941.groups TR31.Binary.Leaf0941.valid))) (.cut ⟨0,53,99,0,0,[5]⟩
    (.cut ⟨6,65,0,0,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0604.groups TR31.Binary.Leaf0604.valid) (.num 6 12 TR31.Binary.Leaf1031.groups TR31.Binary.Leaf1031.valid)) .bc))) (.cut ⟨71,94,76,39,38,[6]⟩
    (.cut ⟨24,170,1,7,0,[5]⟩
    (.cut ⟨21,43,38,13,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0904.groups TR31.Binary.Leaf0904.valid) (.cut ⟨21,7,0,3,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0588.groups TR31.Binary.Leaf0588.valid) (.num 6 12 TR31.Binary.Leaf0932.groups TR31.Binary.Leaf0932.valid))) (.cut ⟨0,78,87,2,0,[5]⟩
    (.cut ⟨3,85,0,18,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0602.groups TR31.Binary.Leaf0602.valid) (.num 6 12 TR31.Binary.Leaf1041.groups TR31.Binary.Leaf1041.valid)) .bc)) (.cut ⟨47,18,0,3,0,[5]⟩
    (.cut ⟨24,67,0,33,48,[]⟩
    .bc (.cut ⟨10,0,0,0,0,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0968.groups TR31.Binary.Leaf0968.valid) (.num 5 12 TR31.Binary.Leaf0579.groups TR31.Binary.Leaf0579.valid))) (.cut ⟨26,0,0,0,7,[4]⟩
    (.cut ⟨0,69,8,0,1,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0935.groups TR31.Binary.Leaf0935.valid) (.num 5 12 TR31.Binary.Leaf0587.groups TR31.Binary.Leaf0587.valid)) (.num 5 13 TR31.Binary.Leaf0688.groups TR31.Binary.Leaf0688.valid))))) := by decide +kernel

theorem r_9_18_592 (rules : Rules) : Goal 9 18 592 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_9_18_592

private theorem test_r_9_19_1016 : fastRoot basic 9 19 1016 535 481 0
    ⟨9,18,534,481,0,0,[([33271,33275,33277,33278,65791,65919,65983,66015,66031,66039,66043,66045,66046,131327,131455,131519,131551,131567,131575,131579,131581,131582],1)]⟩ ⟨10,18,480,535,0,0,[([3067,3069,3070,4607,4863,4991,5055,5087,5103,5111,5115,5117,5118,8703,8959,9087,9151,9183,9199,9207,9211,9213,9214,16895,17151,17279,17343,17375,17391,17399,17403,17405,17406,33279,33535,33663,33727,33759,33775,33783,33787,33789,33790,66047,66303,66431,66495,66527,66543,66551,66555,66557,66558,131583,131839,131967,132031,132063,132079,132087,132091,132093,132094],1)]⟩
    (.cut ⟨265,237,0,79,0,[16]⟩
    (.cut ⟨138,269,0,23,0,[15]⟩
    (.cut ⟨64,255,0,0,0,[0]⟩
    (.cut ⟨27,187,0,0,0,[]⟩
    (.cut ⟨24,27,0,3,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0240.groups TR31.Binary.Leaf0240.valid) (.num 5 13 TR31.Binary.Leaf0852.groups TR31.Binary.Leaf0852.valid)) (.cut ⟨27,7,40,1,0,[]⟩
    .bc (.cut ⟨8,3,40,1,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0611.groups TR31.Binary.Leaf0611.valid) (.num 6 12 TR31.Binary.Leaf1011.groups TR31.Binary.Leaf1011.valid)))) (.cut ⟨23,170,53,58,0,[0]⟩
    (.cut ⟨12,108,14,12,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0889.groups TR31.Binary.Leaf0889.valid) (.cut ⟨0,44,43,5,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0634.groups TR31.Binary.Leaf0634.valid) .bc)) (.cut ⟨23,27,0,13,27,[0,5]⟩
    .bc (.cut ⟨16,0,0,0,0,[0,4]⟩
    (.num 6 12 TR31.Binary.Leaf1021.groups TR31.Binary.Leaf1021.valid) (.num 5 12 TR31.Binary.Leaf0565.groups TR31.Binary.Leaf0565.valid))))) (.cut ⟨57,111,117,45,7,[0,6]⟩
    (.cut ⟨25,192,0,21,0,[5]⟩
    (.cut ⟨30,25,3,0,2,[]⟩
    (.num 5 13 TR31.Binary.Leaf0815.groups TR31.Binary.Leaf0815.valid) (.cut ⟨11,25,29,5,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0611.groups TR31.Binary.Leaf0611.valid) (.num 6 12 TR31.Binary.Leaf0987.groups TR31.Binary.Leaf0987.valid))) (.cut ⟨25,0,31,0,16,[5]⟩
    .bc (.cut ⟨20,0,0,0,15,[]⟩
    (.num 6 12 TR31.Binary.Leaf1036.groups TR31.Binary.Leaf1036.valid) (.num 5 12 TR31.Binary.Leaf0521.groups TR31.Binary.Leaf0521.valid)))) .bc)) (.cut ⟨128,16,135,8,67,[6]⟩
    (.cut ⟨57,180,0,87,0,[6]⟩
    (.cut ⟨26,144,68,72,0,[]⟩
    (.cut ⟨27,29,0,14,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0909.groups TR31.Binary.Leaf0909.valid) (.cut ⟨10,0,27,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0621.groups TR31.Binary.Leaf0621.valid) (.num 6 12 TR31.Binary.Leaf1001.groups TR31.Binary.Leaf1001.valid))) (.cut ⟨26,0,0,0,0,[5]⟩
    .bc (.cut ⟨18,2,0,1,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf1013.groups TR31.Binary.Leaf1013.valid) (.num 5 12 TR31.Binary.Leaf0540.groups TR31.Binary.Leaf0540.valid)))) .bc) (.cut ⟨67,2,90,0,86,[5]⟩
    (.cut ⟨38,30,0,15,1,[6]⟩
    (.cut ⟨23,80,0,40,40,[5]⟩
    .bc (.cut ⟨11,0,0,0,0,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0979.groups TR31.Binary.Leaf0979.valid) (.num 5 12 TR31.Binary.Leaf0578.groups TR31.Binary.Leaf0578.valid))) (.cut ⟨26,0,0,0,14,[4]⟩
    (.cut ⟨12,24,0,12,22,[5]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0575.groups TR31.Binary.Leaf0575.valid)) (.num 5 13 TR31.Binary.Leaf0685.groups TR31.Binary.Leaf0685.valid))) (.cut ⟨39,3,0,0,3,[]⟩
    (.cut ⟨28,0,0,0,72,[6]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0657.groups TR31.Binary.Leaf0657.valid)) (.cut ⟨16,0,0,0,1,[]⟩
    (.num 5 13 TR31.Binary.Leaf0731.groups TR31.Binary.Leaf0731.valid) (.num 4 13 TR31.Binary.Leaf0194.groups TR31.Binary.Leaf0194.valid))))))
    (.cut ⟨267,268,0,0,0,[12]⟩
    (.cut ⟨122,314,0,20,0,[12]⟩
    (.cut ⟨43,307,0,47,0,[12]⟩
    (.cut ⟨28,78,0,0,0,[12]⟩
    (.num 4 14 TR31.Binary.Leaf0296.groups TR31.Binary.Leaf0296.valid) (.cut ⟨28,5,4,2,0,[]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0881.groups TR31.Binary.Leaf0881.valid))) (.cut ⟨43,0,36,0,0,[7]⟩
    .bc (.cut ⟨15,47,36,13,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0893.groups TR31.Binary.Leaf0893.valid) (.cut ⟨0,10,64,5,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0627.groups TR31.Binary.Leaf0627.valid) .bc)))) (.cut ⟨59,154,92,55,0,[7]⟩
    (.cut ⟨23,199,0,24,0,[]⟩
    (.cut ⟨24,23,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0240.groups TR31.Binary.Leaf0240.valid) (.num 5 13 TR31.Binary.Leaf0854.groups TR31.Binary.Leaf0854.valid)) (.cut ⟨0,151,20,0,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0844.groups TR31.Binary.Leaf0844.valid) .bc)) (.cut ⟨20,64,103,22,26,[6]⟩
    (.cut ⟨16,75,0,14,0,[4]⟩
    (.num 5 13 TR31.Binary.Leaf0841.groups TR31.Binary.Leaf0841.valid) (.cut ⟨0,47,49,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0623.groups TR31.Binary.Leaf0623.valid) .bc)) .bc))) (.cut ⟨151,0,192,0,11,[]⟩
    .bc (.cut ⟨78,0,154,0,31,[]⟩
    (.cut ⟨59,0,0,0,44,[5]⟩
    .bc (.cut ⟨30,0,22,0,8,[]⟩
    (.cut ⟨11,30,7,7,0,[4]⟩
    (.num 5 12 TR31.Binary.Leaf0597.groups TR31.Binary.Leaf0597.valid) (.num 6 12 TR31.Binary.Leaf0986.groups TR31.Binary.Leaf0986.valid)) (.cut ⟨20,0,0,0,12,[]⟩
    (.num 6 12 TR31.Binary.Leaf1000.groups TR31.Binary.Leaf1000.valid) (.num 5 12 TR31.Binary.Leaf0523.groups TR31.Binary.Leaf0523.valid)))) (.cut ⟨51,0,45,0,0,[]⟩
    (.cut ⟨27,51,0,25,63,[]⟩
    .bc (.cut ⟨14,0,0,0,0,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0972.groups TR31.Binary.Leaf0972.valid) (.num 5 12 TR31.Binary.Leaf0569.groups TR31.Binary.Leaf0569.valid))) (.cut ⟨28,0,0,0,1,[]⟩
    (.cut ⟨20,0,0,0,20,[5]⟩
    (.num 6 12 TR31.Binary.Leaf1042.groups TR31.Binary.Leaf1042.valid) (.num 5 12 TR31.Binary.Leaf0520.groups TR31.Binary.Leaf0520.valid)) (.num 5 13 TR31.Binary.Leaf0661.groups TR31.Binary.Leaf0661.valid)))))) := by decide +kernel

theorem r_9_19_1016 (rules : Rules) : Goal 9 19 1016 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_9_19_1016

end TR31.Forest.High

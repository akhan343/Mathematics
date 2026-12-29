module
public import TR31.High.Case0000
public import TR31.High.Case0004
public import TR31.High.Case0008
public import TR31.High.Case0012
public import TR31.High.Case0016
public import TR31.High.Case0020
public import TR31.High.Case0024
public import TR31.High.Case0028
public import TR31.High.Case0032
public import TR31.High.Case0036
public import TR31.High.Case0040
public import TR31.High.Case0044
public import TR31.High.Case0048
public import TR31.High.Case0052
public import TR31.High.Case0056
public import TR31.High.Case0060
public import TR31.High.Case0064
public import TR31.High.Case0068
public import TR31.High.Case0072
public import TR31.High.Case0076
public import TR31.High.Case0080
public import TR31.High.Case0084
public import TR31.High.Case0088
public import TR31.High.Case0092
public import TR31.High.Case0096
public import TR31.High.Case0100
public import TR31.High.Case0104
public import TR31.High.Case0108
public import TR31.High.Case0112
public import TR31.High.Case0116
public import TR31.High.Case0120
public import TR31.High.Case0124
public import TR31.High.Case0128
public import TR31.High.Case0132
public import TR31.High.Case0136
public import TR31.High.Case0140
public import TR31.High.Case0144
public import TR31.High.Case0148
public import TR31.High.Case0152
public import TR31.High.Case0156
public import TR31.High.Case0160
public import TR31.High.Case0164
public import TR31.High.Case0168
public import TR31.High.Case0172
public import TR31.High.Case0176
public import TR31.High.Case0180
public import TR31.High.Case0184
public import TR31.High.Case0188
public import TR31.High.Case0192
public import TR31.High.Case0196
public import TR31.High.Case0200
public import TR31.High.Case0204
public import TR31.High.Case0208
public import TR31.High.Case0212
public import TR31.High.Case0216
public import TR31.High.Case0220
public import TR31.High.Case0224
public import TR31.High.Case0228
public import TR31.High.Case0232
public import TR31.High.Case0236
public import TR31.High.Case0240
public import TR31.High.Case0244
public import TR31.High.Case0248
public import TR31.High.Case0252
public import TR31.High.Case0256
public import TR31.High.Case0260
public import TR31.High.Case0264
public import TR31.High.Case0268
public import TR31.High.Case0272
public import TR31.High.Case0276
public import TR31.High.Case0280
public import TR31.High.Case0284
public import TR31.High.Case0288
public import TR31.High.Case0292
public import TR31.High.Case0296
public import TR31.High.Case0300
public import TR31.Layered

/- Emitted by code/orbit/high.py. -/
@[expose] public section
namespace TR31.Forest.High
open Layered
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

def small (p n : ℕ) := decide ((p=6 ∧ n≤18) ∨ (p=7 ∨ p=8) ∧ n≤17)

def Outstanding (_r : Rules) (l : List Job) :=
  ∀ j ∈ l, Goal j.1 j.2.1 j.2.2

private theorem cons (r : Rules) {p n s : ℕ} {l : List Job} (h : Goal p n s)
    (t : Outstanding r l) : Outstanding r ((p,n,s)::l) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hx
  · exact h
  · exact t _ hx

private theorem nil (r : Rules) : Outstanding r [] := by simp [Outstanding]

def jobs0 : List Job := [(6, 19, 343), (6, 19, 344), (6, 20, 456), (6, 21, 596), (6, 21, 597), (6, 22, 769), (6, 22, 770), (6, 23, 980), (6, 23, 981), (6, 24, 1234), (6, 24, 1235), (6, 25, 1540), (6, 26, 1902), (6, 26, 1903), (6, 27, 2330)]
private theorem done0 (r : Rules) : Outstanding r jobs0 :=
  cons r (r_6_19_343 r) (
  cons r (r_6_19_344 r) (
  cons r (r_6_20_456 r) (
  cons r (r_6_21_596 r) (
  cons r (r_6_21_597 r) (
  cons r (r_6_22_769 r) (
  cons r (r_6_22_770 r) (
  cons r (r_6_23_980 r) (
  cons r (r_6_23_981 r) (
  cons r (r_6_24_1234 r) (
  cons r (r_6_24_1235 r) (
  cons r (r_6_25_1540 r) (
  cons r (r_6_26_1902 r) (
  cons r (r_6_26_1903 r) (
  cons r (r_6_27_2330 r) (
  nil r)))))))))))))))

def jobs15 : List Job := [(6, 27, 2331), (6, 28, 2832), (6, 28, 2833), (6, 29, 3417), (6, 29, 3418), (6, 30, 4095), (6, 31, 4876), (6, 31, 4877), (6, 32, 5771), (6, 32, 5772), (6, 33, 6794), (6, 33, 6795), (6, 34, 7958), (6, 34, 7959), (6, 35, 9275)]
private theorem done15 (r : Rules) : Outstanding r jobs15 :=
  cons r (r_6_27_2331 r) (
  cons r (r_6_28_2832 r) (
  cons r (r_6_28_2833 r) (
  cons r (r_6_29_3417 r) (
  cons r (r_6_29_3418 r) (
  cons r (r_6_30_4095 r) (
  cons r (r_6_31_4876 r) (
  cons r (r_6_31_4877 r) (
  cons r (r_6_32_5771 r) (
  cons r (r_6_32_5772 r) (
  cons r (r_6_33_6794 r) (
  cons r (r_6_33_6795 r) (
  cons r (r_6_34_7958 r) (
  cons r (r_6_34_7959 r) (
  cons r (r_6_35_9275 r) (
  nil r)))))))))))))))

def jobs30 : List Job := [(6, 35, 9276), (6, 36, 10761), (6, 36, 10762), (6, 37, 12432), (6, 38, 14304), (6, 38, 14305), (6, 39, 16395), (6, 39, 16396), (6, 40, 18723), (6, 40, 18724), (6, 41, 21309), (6, 41, 21310), (6, 42, 24174), (6, 42, 24175), (6, 43, 27338)]
private theorem done30 (r : Rules) : Outstanding r jobs30 :=
  cons r (r_6_35_9276 r) (
  cons r (r_6_36_10761 r) (
  cons r (r_6_36_10762 r) (
  cons r (r_6_37_12432 r) (
  cons r (r_6_38_14304 r) (
  cons r (r_6_38_14305 r) (
  cons r (r_6_39_16395 r) (
  cons r (r_6_39_16396 r) (
  cons r (r_6_40_18723 r) (
  cons r (r_6_40_18724 r) (
  cons r (r_6_41_21309 r) (
  cons r (r_6_41_21310 r) (
  cons r (r_6_42_24174 r) (
  cons r (r_6_42_24175 r) (
  cons r (r_6_43_27338 r) (
  nil r)))))))))))))))

def jobs45 : List Job := [(6, 43, 27339), (6, 44, 30825), (6, 44, 30826), (6, 45, 34659), (6, 45, 34660), (6, 46, 38866), (6, 46, 38867), (6, 47, 43471), (6, 47, 43472), (6, 48, 48504), (6, 49, 53991), (6, 49, 53992), (6, 50, 59964), (6, 50, 59965), (6, 51, 66455)]
private theorem done45 (r : Rules) : Outstanding r jobs45 :=
  cons r (r_6_43_27339 r) (
  cons r (r_6_44_30825 r) (
  cons r (r_6_44_30826 r) (
  cons r (r_6_45_34659 r) (
  cons r (r_6_45_34660 r) (
  cons r (r_6_46_38866 r) (
  cons r (r_6_46_38867 r) (
  cons r (r_6_47_43471 r) (
  cons r (r_6_47_43472 r) (
  cons r (r_6_48_48504 r) (
  cons r (r_6_49_53991 r) (
  cons r (r_6_49_53992 r) (
  cons r (r_6_50_59964 r) (
  cons r (r_6_50_59965 r) (
  cons r (r_6_51_66455 r) (
  nil r)))))))))))))))

def jobs60 : List Job := [(6, 51, 66456), (6, 52, 73496), (6, 52, 73497), (6, 53, 81121), (6, 53, 81122), (6, 54, 89367), (6, 54, 89368), (6, 55, 98270), (6, 55, 98271), (6, 56, 107868), (6, 56, 107869), (6, 57, 118202), (6, 57, 118203), (6, 58, 129314), (6, 58, 129315)]
private theorem done60 (r : Rules) : Outstanding r jobs60 :=
  cons r (r_6_51_66456 r) (
  cons r (r_6_52_73496 r) (
  cons r (r_6_52_73497 r) (
  cons r (r_6_53_81121 r) (
  cons r (r_6_53_81122 r) (
  cons r (r_6_54_89367 r) (
  cons r (r_6_54_89368 r) (
  cons r (r_6_55_98270 r) (
  cons r (r_6_55_98271 r) (
  cons r (r_6_56_107868 r) (
  cons r (r_6_56_107869 r) (
  cons r (r_6_57_118202 r) (
  cons r (r_6_57_118203 r) (
  cons r (r_6_58_129314 r) (
  cons r (r_6_58_129315 r) (
  nil r)))))))))))))))

def jobs75 : List Job := [(6, 59, 141246), (6, 60, 154042), (6, 60, 154043), (6, 61, 167750), (6, 61, 167751), (6, 62, 182416), (6, 62, 182417), (6, 63, 198091), (6, 63, 198092), (6, 64, 214826), (6, 64, 214827), (6, 65, 232672), (6, 65, 232673), (6, 66, 251686), (6, 66, 251687)]
private theorem done75 (r : Rules) : Outstanding r jobs75 :=
  cons r (r_6_59_141246 r) (
  cons r (r_6_60_154042 r) (
  cons r (r_6_60_154043 r) (
  cons r (r_6_61_167750 r) (
  cons r (r_6_61_167751 r) (
  cons r (r_6_62_182416 r) (
  cons r (r_6_62_182417 r) (
  cons r (r_6_63_198091 r) (
  cons r (r_6_63_198092 r) (
  cons r (r_6_64_214826 r) (
  cons r (r_6_64_214827 r) (
  cons r (r_6_65_232672 r) (
  cons r (r_6_65_232673 r) (
  cons r (r_6_66_251686 r) (
  cons r (r_6_66_251687 r) (
  nil r)))))))))))))))

def jobs90 : List Job := [(6, 67, 271922), (6, 67, 271923), (6, 68, 293440), (6, 68, 293441), (6, 69, 316299), (6, 69, 316300), (6, 70, 340561), (6, 71, 366289), (6, 72, 393548), (6, 72, 393549), (6, 73, 422408), (6, 73, 422409), (6, 74, 452935), (6, 74, 452936), (6, 75, 485203)]
private theorem done90 (r : Rules) : Outstanding r jobs90 :=
  cons r (r_6_67_271922 r) (
  cons r (r_6_67_271923 r) (
  cons r (r_6_68_293440 r) (
  cons r (r_6_68_293441 r) (
  cons r (r_6_69_316299 r) (
  cons r (r_6_69_316300 r) (
  cons r (r_6_70_340561 r) (
  cons r (r_6_71_366289 r) (
  cons r (r_6_72_393548 r) (
  cons r (r_6_72_393549 r) (
  cons r (r_6_73_422408 r) (
  cons r (r_6_73_422409 r) (
  cons r (r_6_74_452935 r) (
  cons r (r_6_74_452936 r) (
  cons r (r_6_75_485203 r) (
  nil r)))))))))))))))

def jobs105 : List Job := [(6, 75, 485204), (6, 76, 519284), (6, 76, 519285), (6, 77, 555254), (6, 77, 555255), (6, 78, 593190), (6, 78, 593191), (6, 79, 633172), (6, 79, 633173), (6, 80, 675281), (6, 80, 675282), (6, 81, 719601), (6, 81, 719602), (6, 82, 766218), (6, 82, 766219)]
private theorem done105 (r : Rules) : Outstanding r jobs105 :=
  cons r (r_6_75_485204 r) (
  cons r (r_6_76_519284 r) (
  cons r (r_6_76_519285 r) (
  cons r (r_6_77_555254 r) (
  cons r (r_6_77_555255 r) (
  cons r (r_6_78_593190 r) (
  cons r (r_6_78_593191 r) (
  cons r (r_6_79_633172 r) (
  cons r (r_6_79_633173 r) (
  cons r (r_6_80_675281 r) (
  cons r (r_6_80_675282 r) (
  cons r (r_6_81_719601 r) (
  cons r (r_6_81_719602 r) (
  cons r (r_6_82_766218 r) (
  cons r (r_6_82_766219 r) (
  nil r)))))))))))))))

def jobs120 : List Job := [(6, 83, 815220), (6, 83, 815221), (6, 84, 866698), (6, 84, 866699), (6, 85, 920744), (6, 85, 920745), (6, 86, 977453), (6, 86, 977454), (6, 87, 1036922), (6, 87, 1036923), (6, 88, 1099252), (6, 89, 1164543), (6, 89, 1164544), (6, 90, 1232900), (6, 90, 1232901)]
private theorem done120 (r : Rules) : Outstanding r jobs120 :=
  cons r (r_6_83_815220 r) (
  cons r (r_6_83_815221 r) (
  cons r (r_6_84_866698 r) (
  cons r (r_6_84_866699 r) (
  cons r (r_6_85_920744 r) (
  cons r (r_6_85_920745 r) (
  cons r (r_6_86_977453 r) (
  cons r (r_6_86_977454 r) (
  cons r (r_6_87_1036922 r) (
  cons r (r_6_87_1036923 r) (
  cons r (r_6_88_1099252 r) (
  cons r (r_6_89_1164543 r) (
  cons r (r_6_89_1164544 r) (
  cons r (r_6_90_1232900 r) (
  cons r (r_6_90_1232901 r) (
  nil r)))))))))))))))

def jobs135 : List Job := [(6, 91, 1304430), (6, 91, 1304431), (6, 92, 1379242), (6, 93, 1457448), (6, 94, 1539162), (6, 95, 1624501), (6, 97, 1806531), (6, 98, 1903469), (6, 99, 2004525), (6, 100, 2109827), (6, 101, 2219510), (6, 102, 2333706), (6, 104, 2576199), (6, 105, 2704780), (6, 106, 2838444)]
private theorem done135 (r : Rules) : Outstanding r jobs135 :=
  cons r (r_6_91_1304430 r) (
  cons r (r_6_91_1304431 r) (
  cons r (r_6_92_1379242 r) (
  cons r (r_6_93_1457448 r) (
  cons r (r_6_94_1539162 r) (
  cons r (r_6_95_1624501 r) (
  cons r (r_6_97_1806531 r) (
  cons r (r_6_98_1903469 r) (
  cons r (r_6_99_2004525 r) (
  cons r (r_6_100_2109827 r) (
  cons r (r_6_101_2219510 r) (
  cons r (r_6_102_2333706 r) (
  cons r (r_6_104_2576199 r) (
  cons r (r_6_105_2704780 r) (
  cons r (r_6_106_2838444 r) (
  nil r)))))))))))))))

def jobs150 : List Job := [(6, 107, 2977340), (6, 108, 3121622), (6, 109, 3271443), (6, 110, 3426963), (6, 111, 3588341), (6, 112, 3755742), (6, 113, 3929334), (6, 115, 4295770), (6, 116, 4488964), (6, 118, 4896203), (6, 119, 5110616), (6, 120, 5332475), (6, 121, 5561973), (6, 123, 6044672), (6, 124, 6298273)]
private theorem done150 (r : Rules) : Outstanding r jobs150 :=
  cons r (r_6_107_2977340 r) (
  cons r (r_6_108_3121622 r) (
  cons r (r_6_109_3271443 r) (
  cons r (r_6_110_3426963 r) (
  cons r (r_6_111_3588341 r) (
  cons r (r_6_112_3755742 r) (
  cons r (r_6_113_3929334 r) (
  cons r (r_6_115_4295770 r) (
  cons r (r_6_116_4488964 r) (
  cons r (r_6_118_4896203 r) (
  cons r (r_6_119_5110616 r) (
  cons r (r_6_120_5332475 r) (
  cons r (r_6_121_5561973 r) (
  cons r (r_6_123_6044672 r) (
  cons r (r_6_124_6298273 r) (
  nil r)))))))))))))))

def jobs165 : List Job := [(6, 125, 6560316), (6, 126, 6831008), (6, 128, 7399197), (6, 129, 7697128), (6, 130, 8004580), (6, 131, 8321779), (6, 133, 8986340), (6, 134, 9334174), (6, 135, 9692696), (6, 136, 10062151), (6, 137, 10442786), (6, 139, 11238611), (6, 140, 11654316), (6, 141, 12082232), (6, 142, 12522626)]
private theorem done165 (r : Rules) : Outstanding r jobs165 :=
  cons r (r_6_125_6560316 r) (
  cons r (r_6_126_6831008 r) (
  cons r (r_6_128_7399197 r) (
  cons r (r_6_129_7697128 r) (
  cons r (r_6_130_8004580 r) (
  cons r (r_6_131_8321779 r) (
  cons r (r_6_133_8986340 r) (
  cons r (r_6_134_9334174 r) (
  cons r (r_6_135_9692696 r) (
  cons r (r_6_136_10062151 r) (
  cons r (r_6_137_10442786 r) (
  cons r (r_6_139_11238611 r) (
  cons r (r_6_140_11654316 r) (
  cons r (r_6_141_12082232 r) (
  cons r (r_6_142_12522626 r) (
  nil r)))))))))))))))

def jobs180 : List Job := [(6, 143, 12975768), (6, 144, 13441935), (6, 145, 13921405), (6, 147, 14921386), (6, 148, 15442475), (6, 149, 15978022), (6, 150, 16528324), (6, 152, 17674414), (6, 154, 18883216), (6, 155, 19511925), (6, 156, 20157269), (6, 157, 20819577), (7, 18, 408), (7, 19, 592), (7, 19, 593)]
private theorem done180 (r : Rules) : Outstanding r jobs180 :=
  cons r (r_6_143_12975768 r) (
  cons r (r_6_144_13441935 r) (
  cons r (r_6_145_13921405 r) (
  cons r (r_6_147_14921386 r) (
  cons r (r_6_148_15442475 r) (
  cons r (r_6_149_15978022 r) (
  cons r (r_6_150_16528324 r) (
  cons r (r_6_152_17674414 r) (
  cons r (r_6_154_18883216 r) (
  cons r (r_6_155_19511925 r) (
  cons r (r_6_156_20157269 r) (
  cons r (r_6_157_20819577 r) (
  cons r (r_7_18_408 r) (
  cons r (r_7_19_592 r) (
  cons r (r_7_19_593 r) (
  nil r)))))))))))))))

def jobs195 : List Job := [(7, 20, 842), (7, 20, 843), (7, 21, 1174), (7, 21, 1175), (7, 22, 1608), (7, 22, 1609), (7, 23, 2169), (7, 23, 2170), (7, 24, 2884), (7, 24, 2885), (7, 25, 3785), (7, 25, 3786), (7, 26, 4908), (7, 26, 4909), (7, 27, 6298)]
private theorem done195 (r : Rules) : Outstanding r jobs195 :=
  cons r (r_7_20_842 r) (
  cons r (r_7_20_843 r) (
  cons r (r_7_21_1174 r) (
  cons r (r_7_21_1175 r) (
  cons r (r_7_22_1608 r) (
  cons r (r_7_22_1609 r) (
  cons r (r_7_23_2169 r) (
  cons r (r_7_23_2170 r) (
  cons r (r_7_24_2884 r) (
  cons r (r_7_24_2885 r) (
  cons r (r_7_25_3785 r) (
  cons r (r_7_25_3786 r) (
  cons r (r_7_26_4908 r) (
  cons r (r_7_26_4909 r) (
  cons r (r_7_27_6298 r) (
  nil r)))))))))))))))

def jobs210 : List Job := [(7, 27, 6299), (7, 28, 8000), (7, 28, 8001), (7, 29, 10069), (7, 29, 10070), (7, 30, 12566), (7, 30, 12567), (7, 31, 15559), (7, 31, 15560), (7, 32, 19124), (7, 32, 19125), (7, 33, 23344), (7, 33, 23345), (7, 34, 28313), (7, 34, 28314)]
private theorem done210 (r : Rules) : Outstanding r jobs210 :=
  cons r (r_7_27_6299 r) (
  cons r (r_7_28_8000 r) (
  cons r (r_7_28_8001 r) (
  cons r (r_7_29_10069 r) (
  cons r (r_7_29_10070 r) (
  cons r (r_7_30_12566 r) (
  cons r (r_7_30_12567 r) (
  cons r (r_7_31_15559 r) (
  cons r (r_7_31_15560 r) (
  cons r (r_7_32_19124 r) (
  cons r (r_7_32_19125 r) (
  cons r (r_7_33_23344 r) (
  cons r (r_7_33_23345 r) (
  cons r (r_7_34_28313 r) (
  cons r (r_7_34_28314 r) (
  nil r)))))))))))))))

def jobs225 : List Job := [(7, 35, 34134), (7, 35, 34135), (7, 36, 40920), (7, 37, 48793), (7, 37, 48794), (7, 38, 57891), (7, 38, 57892), (7, 39, 68359), (7, 39, 68360), (7, 40, 80360), (7, 40, 80361), (7, 41, 94067), (7, 43, 127368), (7, 45, 169961), (7, 47, 223813)]
private theorem done225 (r : Rules) : Outstanding r jobs225 :=
  cons r (r_7_35_34134 r) (
  cons r (r_7_35_34135 r) (
  cons r (r_7_36_40920 r) (
  cons r (r_7_37_48793 r) (
  cons r (r_7_37_48794 r) (
  cons r (r_7_38_57891 r) (
  cons r (r_7_38_57892 r) (
  cons r (r_7_39_68359 r) (
  cons r (r_7_39_68360 r) (
  cons r (r_7_40_80360 r) (
  cons r (r_7_40_80361 r) (
  cons r (r_7_41_94067 r) (
  cons r (r_7_43_127368 r) (
  cons r (r_7_45_169961 r) (
  cons r (r_7_47_223813 r) (
  nil r)))))))))))))))

def jobs240 : List Job := [(7, 48, 255657), (7, 51, 374677), (7, 53, 477223), (7, 54, 536669), (7, 56, 674179), (7, 57, 753236), (8, 18, 540), (8, 18, 541), (8, 19, 849), (8, 19, 850), (8, 20, 1298), (8, 20, 1299), (8, 21, 1938), (8, 22, 2829), (8, 22, 2830)]
private theorem done240 (r : Rules) : Outstanding r jobs240 :=
  cons r (r_7_48_255657 r) (
  cons r (r_7_51_374677 r) (
  cons r (r_7_53_477223 r) (
  cons r (r_7_54_536669 r) (
  cons r (r_7_56_674179 r) (
  cons r (r_7_57_753236 r) (
  cons r (r_8_18_540 r) (
  cons r (r_8_18_541 r) (
  cons r (r_8_19_849 r) (
  cons r (r_8_19_850 r) (
  cons r (r_8_20_1298 r) (
  cons r (r_8_20_1299 r) (
  cons r (r_8_21_1938 r) (
  cons r (r_8_22_2829 r) (
  cons r (r_8_22_2830 r) (
  nil r)))))))))))))))

def jobs255 : List Job := [(8, 23, 4052), (8, 23, 4053), (8, 24, 5701), (8, 24, 5702), (8, 25, 7894), (8, 25, 7895), (8, 26, 10774), (8, 26, 10775), (8, 27, 14510), (8, 27, 14511), (8, 28, 19305), (8, 29, 25398), (8, 30, 33067), (8, 31, 42642), (8, 32, 54499)]
private theorem done255 (r : Rules) : Outstanding r jobs255 :=
  cons r (r_8_23_4052 r) (
  cons r (r_8_23_4053 r) (
  cons r (r_8_24_5701 r) (
  cons r (r_8_24_5702 r) (
  cons r (r_8_25_7894 r) (
  cons r (r_8_25_7895 r) (
  cons r (r_8_26_10774 r) (
  cons r (r_8_26_10775 r) (
  cons r (r_8_27_14510 r) (
  cons r (r_8_27_14511 r) (
  cons r (r_8_28_19305 r) (
  cons r (r_8_29_25398 r) (
  cons r (r_8_30_33067 r) (
  cons r (r_8_31_42642 r) (
  cons r (r_8_32_54499 r) (
  nil r)))))))))))))))

def jobs270 : List Job := [(8, 33, 69075), (8, 34, 86872), (8, 35, 108460), (8, 36, 134490), (8, 37, 165699), (9, 18, 592), (9, 18, 593), (9, 19, 1015), (9, 19, 1016), (9, 20, 1679), (9, 20, 1680), (9, 21, 2696), (9, 21, 2697), (9, 22, 4215), (9, 22, 4216)]
private theorem done270 (r : Rules) : Outstanding r jobs270 :=
  cons r (r_8_33_69075 r) (
  cons r (r_8_34_86872 r) (
  cons r (r_8_35_108460 r) (
  cons r (r_8_36_134490 r) (
  cons r (r_8_37_165699 r) (
  cons r (r_9_18_592 r) (
  cons r (r_9_18_593 r) (
  cons r (r_9_19_1015 r) (
  cons r (r_9_19_1016 r) (
  cons r (r_9_20_1679 r) (
  cons r (r_9_20_1680 r) (
  cons r (r_9_21_2696 r) (
  cons r (r_9_21_2697 r) (
  cons r (r_9_22_4215 r) (
  cons r (r_9_22_4216 r) (
  nil r)))))))))))))))

def jobs285 : List Job := [(9, 23, 6434), (9, 23, 6435), (9, 24, 9614), (9, 25, 14090), (9, 29, 55331), (10, 20, 1829), (10, 20, 1830), (10, 21, 3177), (10, 21, 3178), (10, 22, 5344), (10, 22, 5345), (10, 23, 8734), (10, 26, 32992), (11, 22, 5783), (11, 24, 17334)]
private theorem done285 (r : Rules) : Outstanding r jobs285 :=
  cons r (r_9_23_6434 r) (
  cons r (r_9_23_6435 r) (
  cons r (r_9_24_9614 r) (
  cons r (r_9_25_14090 r) (
  cons r (r_9_29_55331 r) (
  cons r (r_10_20_1829 r) (
  cons r (r_10_20_1830 r) (
  cons r (r_10_21_3177 r) (
  cons r (r_10_21_3178 r) (
  cons r (r_10_22_5344 r) (
  cons r (r_10_22_5345 r) (
  cons r (r_10_23_8734 r) (
  cons r (r_10_26_32992 r) (
  cons r (r_11_22_5783 r) (
  cons r (r_11_24_17334 r) (
  nil r)))))))))))))))

def jobs300 : List Job := [(11, 25, 28758), (12, 24, 18649)]
private theorem done300 (r : Rules) : Outstanding r jobs300 :=
  cons r (r_11_25_28758 r) (
  cons r (r_12_24_18649 r) (
  nil r))

private theorem combine (r : Rules) {u v : List Job} (a : Outstanding r u)
    (b : Outstanding r v) : Outstanding r (u++v) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (a j) (b j)

def allJobs := jobs0 ++ jobs15 ++ jobs30 ++ jobs45 ++ jobs60 ++ jobs75 ++ jobs90 ++ jobs105 ++ jobs120 ++ jobs135 ++ jobs150 ++ jobs165 ++ jobs180 ++ jobs195 ++ jobs210 ++ jobs225 ++ jobs240 ++ jobs255 ++ jobs270 ++ jobs285 ++ jobs300

private theorem complete (r : Rules) : Outstanding r allJobs :=
  combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (combine r (done0 r) (done15 r)) (done30 r)) (done45 r)) (done60 r)) (done75 r)) (done90 r)) (done105 r)) (done120 r)) (done135 r)) (done150 r)) (done165 r)) (done180 r)) (done195 r)) (done210 r)) (done225 r)) (done240 r)) (done255 r)) (done270 r)) (done285 r)) (done300 r)

theorem cover (r : Rules) (p N s : ℕ) (hp : 6 ≤ p) (hn : 2*p ≤ N)
    (h : N < Large.cutoff p) (hs : s=criticalLow p N ∨ s=criticalHigh p N)
    (hbig : small p N = false) : Goal p N s := by
  by_cases hm : (p,N,s) ∈ remaining
  · have e : remaining.filter (fun j => !small j.1 j.2.1) = allJobs := by decide +kernel
    exact complete r (p,N,s) (e ▸ List.mem_filter.mpr ⟨hm,by simp [hbig]⟩)
  · exact Layered.cover p N s hp hn h hs hm

#print axioms cover
end TR31.Forest.High

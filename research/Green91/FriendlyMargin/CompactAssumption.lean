import WideGrid
import MeshAssembly
import NumericalRate
import OuterGroup000
import OuterGroup001
import OuterGroup002
import OuterGroup003
import OuterGroup004
import OuterGroup005
import OuterGroup006
import OuterGroup007
import OuterGroup008
import OuterGroup009
import OuterGroup010
import OuterGroup011
import OuterGroup012
import OuterGroup013
import OuterGroup014
import OuterGroup015
import OuterGroup016
import OuterGroup017
import OuterGroup018
import OuterGroup019

/-! # A 100-leaf numerical certificate using central curvature on [.45,.55] -/

namespace FriendlyGaussian
open Real Set
private theorem prefix_128 : CheckedRange (1/1000) (617/128000) :=
  checkedBoxAt 379 3689 (by decide +kernel) (by decide +kernel) Box.leaf_000

private theorem prefix_129 : CheckedRange (617/128000) (553/64000) :=
  checkedBoxAt 853 3747 (by decide +kernel) (by decide +kernel) Box.leaf_001

private theorem prefix_64 : CheckedRange (1/1000) (553/64000) :=
  checkedSplit (m := (617/128000)) (by decide +kernel) prefix_128 prefix_129

private theorem prefix_65 : CheckedRange (553/64000) (521/32000) :=
  checkedBoxAt 903 3771 (by decide +kernel) (by decide +kernel) Box.leaf_002

private theorem prefix_32 : CheckedRange (1/1000) (521/32000) :=
  checkedSplit (m := (553/64000)) (by decide +kernel) prefix_64 prefix_65

private theorem prefix_66 : CheckedRange (521/32000) (1531/64000) :=
  checkedBoxAt 1153 3815 (by decide +kernel) (by decide +kernel) Box.leaf_003

private theorem prefix_67 : CheckedRange (1531/64000) (101/3200) :=
  checkedBoxAt 1317 3847 (by decide +kernel) (by decide +kernel) Box.leaf_004

private theorem prefix_33 : CheckedRange (521/32000) (101/3200) :=
  checkedSplit (m := (1531/64000)) (by decide +kernel) prefix_66 prefix_67

private theorem prefix_16 : CheckedRange (1/1000) (101/3200) :=
  checkedSplit (m := (521/32000)) (by decide +kernel) prefix_32 prefix_33

private theorem prefix_34 : CheckedRange (101/3200) (1499/32000) :=
  checkedBoxAt 1341 3851 (by decide +kernel) (by decide +kernel) Box.leaf_005

private theorem prefix_35 : CheckedRange (1499/32000) (497/8000) :=
  checkedBoxAt 1565 3889 (by decide +kernel) (by decide +kernel) Box.leaf_006

private theorem prefix_17 : CheckedRange (101/3200) (497/8000) :=
  checkedSplit (m := (1499/32000)) (by decide +kernel) prefix_34 prefix_35

private theorem prefix_8 : CheckedRange (1/1000) (497/8000) :=
  checkedSplit (m := (101/3200)) (by decide +kernel) prefix_16 prefix_17

private theorem prefix_36 : CheckedRange (497/8000) (2477/32000) :=
  checkedBoxAt 1741 3915 (by decide +kernel) (by decide +kernel) Box.leaf_007

private theorem prefix_37 : CheckedRange (2477/32000) (1483/16000) :=
  checkedBoxAt 1889 3933 (by decide +kernel) (by decide +kernel) Box.leaf_008

private theorem prefix_18 : CheckedRange (497/8000) (1483/16000) :=
  checkedSplit (m := (2477/32000)) (by decide +kernel) prefix_36 prefix_37

private theorem prefix_38 : CheckedRange (1483/16000) (691/6400) :=
  checkedBoxAt 2019 3947 (by decide +kernel) (by decide +kernel) Box.leaf_009

private theorem prefix_39 : CheckedRange (691/6400) (493/4000) :=
  checkedBoxAt 2135 3957 (by decide +kernel) (by decide +kernel) Box.leaf_010

private theorem prefix_19 : CheckedRange (1483/16000) (493/4000) :=
  checkedSplit (m := (691/6400)) (by decide +kernel) prefix_38 prefix_39

private theorem prefix_9 : CheckedRange (497/8000) (493/4000) :=
  checkedSplit (m := (1483/16000)) (by decide +kernel) prefix_18 prefix_19

private theorem prefix_4 : CheckedRange (1/1000) (493/4000) :=
  checkedSplit (m := (497/8000)) (by decide +kernel) prefix_8 prefix_9

private theorem prefix_40 : CheckedRange (493/4000) (4433/32000) :=
  checkedBoxAt 2241 3963 (by decide +kernel) (by decide +kernel) Box.leaf_011

private theorem prefix_41 : CheckedRange (4433/32000) (2461/16000) :=
  checkedBoxAt 2337 3965 (by decide +kernel) (by decide +kernel) Box.leaf_012

private theorem prefix_20 : CheckedRange (493/4000) (2461/16000) :=
  checkedSplit (m := (4433/32000)) (by decide +kernel) prefix_40 prefix_41

private theorem prefix_42 : CheckedRange (2461/16000) (5411/32000) :=
  checkedBoxAt 2427 3967 (by decide +kernel) (by decide +kernel) Box.leaf_013

private theorem prefix_43 : CheckedRange (5411/32000) (59/320) :=
  checkedBoxAt 2513 3965 (by decide +kernel) (by decide +kernel) Box.leaf_014

private theorem prefix_21 : CheckedRange (2461/16000) (59/320) :=
  checkedSplit (m := (5411/32000)) (by decide +kernel) prefix_42 prefix_43

private theorem prefix_10 : CheckedRange (493/4000) (59/320) :=
  checkedSplit (m := (2461/16000)) (by decide +kernel) prefix_20 prefix_21

private theorem prefix_44 : CheckedRange (59/320) (6389/32000) :=
  checkedBoxAt 2591 3963 (by decide +kernel) (by decide +kernel) Box.leaf_015

private theorem prefix_45 : CheckedRange (6389/32000) (3439/16000) :=
  checkedBoxAt 2667 3957 (by decide +kernel) (by decide +kernel) Box.leaf_016

private theorem prefix_22 : CheckedRange (59/320) (3439/16000) :=
  checkedSplit (m := (6389/32000)) (by decide +kernel) prefix_44 prefix_45

private theorem prefix_46 : CheckedRange (3439/16000) (7367/32000) :=
  checkedBoxAt 2737 3951 (by decide +kernel) (by decide +kernel) Box.leaf_017

private theorem prefix_94 : CheckedRange (7367/32000) (15223/64000) :=
  checkedBoxAt 2833 3967 (by decide +kernel) (by decide +kernel) Box.leaf_018

private theorem prefix_95 : CheckedRange (15223/64000) (491/2000) :=
  checkedBoxAt 2865 3963 (by decide +kernel) (by decide +kernel) Box.leaf_019

private theorem prefix_47 : CheckedRange (7367/32000) (491/2000) :=
  checkedSplit (m := (15223/64000)) (by decide +kernel) prefix_94 prefix_95

private theorem prefix_23 : CheckedRange (3439/16000) (491/2000) :=
  checkedSplit (m := (7367/32000)) (by decide +kernel) prefix_46 prefix_47

private theorem prefix_11 : CheckedRange (59/320) (491/2000) :=
  checkedSplit (m := (3439/16000)) (by decide +kernel) prefix_22 prefix_23

private theorem prefix_5 : CheckedRange (493/4000) (491/2000) :=
  checkedSplit (m := (59/320)) (by decide +kernel) prefix_10 prefix_11

private theorem prefix_2 : CheckedRange (1/1000) (491/2000) :=
  checkedSplit (m := (493/4000)) (by decide +kernel) prefix_4 prefix_5

private theorem prefix_96 : CheckedRange (491/2000) (16201/64000) :=
  checkedBoxAt 2895 3957 (by decide +kernel) (by decide +kernel) Box.leaf_020

private theorem prefix_97 : CheckedRange (16201/64000) (1669/6400) :=
  checkedBoxAt 2925 3953 (by decide +kernel) (by decide +kernel) Box.leaf_021

private theorem prefix_48 : CheckedRange (491/2000) (1669/6400) :=
  checkedSplit (m := (16201/64000)) (by decide +kernel) prefix_96 prefix_97

private theorem prefix_98 : CheckedRange (1669/6400) (17179/64000) :=
  checkedBoxAt 2955 3947 (by decide +kernel) (by decide +kernel) Box.leaf_022

private theorem prefix_99 : CheckedRange (17179/64000) (4417/16000) :=
  checkedBoxAt 2985 3941 (by decide +kernel) (by decide +kernel) Box.leaf_023

private theorem prefix_49 : CheckedRange (1669/6400) (4417/16000) :=
  checkedSplit (m := (17179/64000)) (by decide +kernel) prefix_98 prefix_99

private theorem prefix_24 : CheckedRange (491/2000) (4417/16000) :=
  checkedSplit (m := (1669/6400)) (by decide +kernel) prefix_48 prefix_49

private theorem prefix_100 : CheckedRange (4417/16000) (18157/64000) :=
  checkedBoxAt 3013 3935 (by decide +kernel) (by decide +kernel) Box.leaf_024

private theorem prefix_101 : CheckedRange (18157/64000) (9323/32000) :=
  checkedBoxAt 3041 3927 (by decide +kernel) (by decide +kernel) Box.leaf_025

private theorem prefix_50 : CheckedRange (4417/16000) (9323/32000) :=
  checkedSplit (m := (18157/64000)) (by decide +kernel) prefix_100 prefix_101

private theorem prefix_102 : CheckedRange (9323/32000) (3827/12800) :=
  checkedBoxAt 3067 3921 (by decide +kernel) (by decide +kernel) Box.leaf_026

private theorem prefix_103 : CheckedRange (3827/12800) (2453/8000) :=
  checkedBoxAt 3093 3913 (by decide +kernel) (by decide +kernel) Box.leaf_027

private theorem prefix_51 : CheckedRange (9323/32000) (2453/8000) :=
  checkedSplit (m := (3827/12800)) (by decide +kernel) prefix_102 prefix_103

private theorem prefix_25 : CheckedRange (4417/16000) (2453/8000) :=
  checkedSplit (m := (9323/32000)) (by decide +kernel) prefix_50 prefix_51

private theorem prefix_12 : CheckedRange (491/2000) (2453/8000) :=
  checkedSplit (m := (4417/16000)) (by decide +kernel) prefix_24 prefix_25

private theorem prefix_104 : CheckedRange (2453/8000) (20113/64000) :=
  checkedBoxAt 3119 3907 (by decide +kernel) (by decide +kernel) Box.leaf_028

private theorem prefix_105 : CheckedRange (20113/64000) (10301/32000) :=
  checkedBoxAt 3145 3899 (by decide +kernel) (by decide +kernel) Box.leaf_029

private theorem prefix_52 : CheckedRange (2453/8000) (10301/32000) :=
  checkedSplit (m := (20113/64000)) (by decide +kernel) prefix_104 prefix_105

private theorem prefix_106 : CheckedRange (10301/32000) (21091/64000) :=
  checkedBoxAt 3171 3889 (by decide +kernel) (by decide +kernel) Box.leaf_030

private theorem prefix_214 : CheckedRange (21091/64000) (42671/128000) :=
  checkedBoxAt 3207 3895 (by decide +kernel) (by decide +kernel) Box.leaf_031

private theorem prefix_215 : CheckedRange (42671/128000) (1079/3200) :=
  checkedBoxAt 3219 3891 (by decide +kernel) (by decide +kernel) Box.leaf_032

private theorem prefix_107 : CheckedRange (21091/64000) (1079/3200) :=
  checkedSplit (m := (42671/128000)) (by decide +kernel) prefix_214 prefix_215

private theorem prefix_53 : CheckedRange (10301/32000) (1079/3200) :=
  checkedSplit (m := (21091/64000)) (by decide +kernel) prefix_106 prefix_107

private theorem prefix_26 : CheckedRange (2453/8000) (1079/3200) :=
  checkedSplit (m := (10301/32000)) (by decide +kernel) prefix_52 prefix_53

private theorem prefix_216 : CheckedRange (1079/3200) (43649/128000) :=
  checkedBoxAt 3231 3887 (by decide +kernel) (by decide +kernel) Box.leaf_033

private theorem prefix_217 : CheckedRange (43649/128000) (22069/64000) :=
  checkedBoxAt 3241 3883 (by decide +kernel) (by decide +kernel) Box.leaf_034

private theorem prefix_108 : CheckedRange (1079/3200) (22069/64000) :=
  checkedSplit (m := (43649/128000)) (by decide +kernel) prefix_216 prefix_217

private theorem prefix_218 : CheckedRange (22069/64000) (44627/128000) :=
  checkedBoxAt 3253 3877 (by decide +kernel) (by decide +kernel) Box.leaf_035

private theorem prefix_219 : CheckedRange (44627/128000) (11279/32000) :=
  checkedBoxAt 3265 3873 (by decide +kernel) (by decide +kernel) Box.leaf_036

private theorem prefix_109 : CheckedRange (22069/64000) (11279/32000) :=
  checkedSplit (m := (44627/128000)) (by decide +kernel) prefix_218 prefix_219

private theorem prefix_54 : CheckedRange (1079/3200) (11279/32000) :=
  checkedSplit (m := (22069/64000)) (by decide +kernel) prefix_108 prefix_109

private theorem prefix_220 : CheckedRange (11279/32000) (9121/25600) :=
  checkedBoxAt 3277 3869 (by decide +kernel) (by decide +kernel) Box.leaf_037

private theorem prefix_221 : CheckedRange (9121/25600) (23047/64000) :=
  checkedBoxAt 3287 3863 (by decide +kernel) (by decide +kernel) Box.leaf_038

private theorem prefix_110 : CheckedRange (11279/32000) (23047/64000) :=
  checkedSplit (m := (9121/25600)) (by decide +kernel) prefix_220 prefix_221

private theorem prefix_222 : CheckedRange (23047/64000) (46583/128000) :=
  checkedBoxAt 3299 3859 (by decide +kernel) (by decide +kernel) Box.leaf_039

private theorem prefix_223 : CheckedRange (46583/128000) (1471/4000) :=
  checkedBoxAt 3309 3853 (by decide +kernel) (by decide +kernel) Box.leaf_040

private theorem prefix_111 : CheckedRange (23047/64000) (1471/4000) :=
  checkedSplit (m := (46583/128000)) (by decide +kernel) prefix_222 prefix_223

private theorem prefix_55 : CheckedRange (11279/32000) (1471/4000) :=
  checkedSplit (m := (23047/64000)) (by decide +kernel) prefix_110 prefix_111

private theorem prefix_27 : CheckedRange (1079/3200) (1471/4000) :=
  checkedSplit (m := (11279/32000)) (by decide +kernel) prefix_54 prefix_55

private theorem prefix_13 : CheckedRange (2453/8000) (1471/4000) :=
  checkedSplit (m := (1079/3200)) (by decide +kernel) prefix_26 prefix_27

private theorem prefix_6 : CheckedRange (491/2000) (1471/4000) :=
  checkedSplit (m := (2453/8000)) (by decide +kernel) prefix_12 prefix_13

private theorem prefix_224 : CheckedRange (1471/4000) (47561/128000) :=
  checkedBoxAt 3321 3849 (by decide +kernel) (by decide +kernel) Box.leaf_041

private theorem prefix_225 : CheckedRange (47561/128000) (961/2560) :=
  checkedBoxAt 3331 3843 (by decide +kernel) (by decide +kernel) Box.leaf_042

private theorem prefix_112 : CheckedRange (1471/4000) (961/2560) :=
  checkedSplit (m := (47561/128000)) (by decide +kernel) prefix_224 prefix_225

private theorem prefix_226 : CheckedRange (961/2560) (48539/128000) :=
  checkedBoxAt 3341 3839 (by decide +kernel) (by decide +kernel) Box.leaf_043

private theorem prefix_227 : CheckedRange (48539/128000) (12257/32000) :=
  checkedBoxAt 3353 3833 (by decide +kernel) (by decide +kernel) Box.leaf_044

private theorem prefix_113 : CheckedRange (961/2560) (12257/32000) :=
  checkedSplit (m := (48539/128000)) (by decide +kernel) prefix_226 prefix_227

private theorem prefix_56 : CheckedRange (1471/4000) (12257/32000) :=
  checkedSplit (m := (961/2560)) (by decide +kernel) prefix_112 prefix_113

private theorem prefix_228 : CheckedRange (12257/32000) (49517/128000) :=
  checkedBoxAt 3363 3829 (by decide +kernel) (by decide +kernel) Box.leaf_045

private theorem prefix_458 : CheckedRange (49517/128000) (99523/256000) :=
  checkedBoxAt 3379 3831 (by decide +kernel) (by decide +kernel) Box.leaf_046

private theorem prefix_459 : CheckedRange (99523/256000) (25003/64000) :=
  checkedBoxAt 3383 3827 (by decide +kernel) (by decide +kernel) Box.leaf_047

private theorem prefix_229 : CheckedRange (49517/128000) (25003/64000) :=
  checkedSplit (m := (99523/256000)) (by decide +kernel) prefix_458 prefix_459

private theorem prefix_114 : CheckedRange (12257/32000) (25003/64000) :=
  checkedSplit (m := (49517/128000)) (by decide +kernel) prefix_228 prefix_229

private theorem prefix_460 : CheckedRange (25003/64000) (100501/256000) :=
  checkedBoxAt 3389 3825 (by decide +kernel) (by decide +kernel) Box.leaf_048

private theorem prefix_461 : CheckedRange (100501/256000) (10099/25600) :=
  checkedBoxAt 3393 3823 (by decide +kernel) (by decide +kernel) Box.leaf_049

private theorem prefix_230 : CheckedRange (25003/64000) (10099/25600) :=
  checkedSplit (m := (100501/256000)) (by decide +kernel) prefix_460 prefix_461

private theorem prefix_462 : CheckedRange (10099/25600) (101479/256000) :=
  checkedBoxAt 3399 3819 (by decide +kernel) (by decide +kernel) Box.leaf_050

private theorem prefix_463 : CheckedRange (101479/256000) (6373/16000) :=
  checkedBoxAt 3403 3817 (by decide +kernel) (by decide +kernel) Box.leaf_051

private theorem prefix_231 : CheckedRange (10099/25600) (6373/16000) :=
  checkedSplit (m := (101479/256000)) (by decide +kernel) prefix_462 prefix_463

private theorem prefix_115 : CheckedRange (25003/64000) (6373/16000) :=
  checkedSplit (m := (10099/25600)) (by decide +kernel) prefix_230 prefix_231

private theorem prefix_57 : CheckedRange (12257/32000) (6373/16000) :=
  checkedSplit (m := (25003/64000)) (by decide +kernel) prefix_114 prefix_115

private theorem prefix_28 : CheckedRange (1471/4000) (6373/16000) :=
  checkedSplit (m := (12257/32000)) (by decide +kernel) prefix_56 prefix_57

private theorem prefix_464 : CheckedRange (6373/16000) (102457/256000) :=
  checkedBoxAt 3409 3813 (by decide +kernel) (by decide +kernel) Box.leaf_052

private theorem prefix_465 : CheckedRange (102457/256000) (51473/128000) :=
  checkedBoxAt 3413 3811 (by decide +kernel) (by decide +kernel) Box.leaf_053

private theorem prefix_232 : CheckedRange (6373/16000) (51473/128000) :=
  checkedSplit (m := (102457/256000)) (by decide +kernel) prefix_464 prefix_465

private theorem prefix_466 : CheckedRange (51473/128000) (20687/51200) :=
  checkedBoxAt 3419 3809 (by decide +kernel) (by decide +kernel) Box.leaf_054

private theorem prefix_467 : CheckedRange (20687/51200) (25981/64000) :=
  checkedBoxAt 3423 3805 (by decide +kernel) (by decide +kernel) Box.leaf_055

private theorem prefix_233 : CheckedRange (51473/128000) (25981/64000) :=
  checkedSplit (m := (20687/51200)) (by decide +kernel) prefix_466 prefix_467

private theorem prefix_116 : CheckedRange (6373/16000) (25981/64000) :=
  checkedSplit (m := (51473/128000)) (by decide +kernel) prefix_232 prefix_233

private theorem prefix_468 : CheckedRange (25981/64000) (104413/256000) :=
  checkedBoxAt 3429 3803 (by decide +kernel) (by decide +kernel) Box.leaf_056

private theorem prefix_469 : CheckedRange (104413/256000) (52451/128000) :=
  checkedBoxAt 3433 3799 (by decide +kernel) (by decide +kernel) Box.leaf_057

private theorem prefix_234 : CheckedRange (25981/64000) (52451/128000) :=
  checkedSplit (m := (104413/256000)) (by decide +kernel) prefix_468 prefix_469

private theorem prefix_470 : CheckedRange (52451/128000) (105391/256000) :=
  checkedBoxAt 3439 3797 (by decide +kernel) (by decide +kernel) Box.leaf_058

private theorem prefix_471 : CheckedRange (105391/256000) (2647/6400) :=
  checkedBoxAt 3443 3793 (by decide +kernel) (by decide +kernel) Box.leaf_059

private theorem prefix_235 : CheckedRange (52451/128000) (2647/6400) :=
  checkedSplit (m := (105391/256000)) (by decide +kernel) prefix_470 prefix_471

private theorem prefix_117 : CheckedRange (25981/64000) (2647/6400) :=
  checkedSplit (m := (52451/128000)) (by decide +kernel) prefix_234 prefix_235

private theorem prefix_58 : CheckedRange (6373/16000) (2647/6400) :=
  checkedSplit (m := (25981/64000)) (by decide +kernel) prefix_116 prefix_117

private theorem prefix_472 : CheckedRange (2647/6400) (106369/256000) :=
  checkedBoxAt 3449 3791 (by decide +kernel) (by decide +kernel) Box.leaf_060

private theorem prefix_473 : CheckedRange (106369/256000) (53429/128000) :=
  checkedBoxAt 3453 3787 (by decide +kernel) (by decide +kernel) Box.leaf_061

private theorem prefix_236 : CheckedRange (2647/6400) (53429/128000) :=
  checkedSplit (m := (106369/256000)) (by decide +kernel) prefix_472 prefix_473

private theorem prefix_474 : CheckedRange (53429/128000) (107347/256000) :=
  checkedBoxAt 3457 3785 (by decide +kernel) (by decide +kernel) Box.leaf_062

private theorem prefix_475 : CheckedRange (107347/256000) (26959/64000) :=
  checkedBoxAt 3463 3783 (by decide +kernel) (by decide +kernel) Box.leaf_063

private theorem prefix_237 : CheckedRange (53429/128000) (26959/64000) :=
  checkedSplit (m := (107347/256000)) (by decide +kernel) prefix_474 prefix_475

private theorem prefix_118 : CheckedRange (2647/6400) (26959/64000) :=
  checkedSplit (m := (53429/128000)) (by decide +kernel) prefix_236 prefix_237

private theorem prefix_952 : CheckedRange (26959/64000) (216161/512000) :=
  checkedBoxAt 3469 3783 (by decide +kernel) (by decide +kernel) Box.leaf_064

private theorem prefix_953 : CheckedRange (216161/512000) (4333/10240) :=
  checkedBoxAt 3473 3781 (by decide +kernel) (by decide +kernel) Box.leaf_065

private theorem prefix_476 : CheckedRange (26959/64000) (4333/10240) :=
  checkedSplit (m := (216161/512000)) (by decide +kernel) prefix_952 prefix_953

private theorem prefix_954 : CheckedRange (4333/10240) (217139/512000) :=
  checkedBoxAt 3475 3779 (by decide +kernel) (by decide +kernel) Box.leaf_066

private theorem prefix_955 : CheckedRange (217139/512000) (54407/128000) :=
  checkedBoxAt 3477 3779 (by decide +kernel) (by decide +kernel) Box.leaf_067

private theorem prefix_477 : CheckedRange (4333/10240) (54407/128000) :=
  checkedSplit (m := (217139/512000)) (by decide +kernel) prefix_954 prefix_955

private theorem prefix_238 : CheckedRange (26959/64000) (54407/128000) :=
  checkedSplit (m := (4333/10240)) (by decide +kernel) prefix_476 prefix_477

private theorem prefix_956 : CheckedRange (54407/128000) (218117/512000) :=
  checkedBoxAt 3479 3777 (by decide +kernel) (by decide +kernel) Box.leaf_068

private theorem prefix_957 : CheckedRange (218117/512000) (109303/256000) :=
  checkedBoxAt 3481 3775 (by decide +kernel) (by decide +kernel) Box.leaf_069

private theorem prefix_478 : CheckedRange (54407/128000) (109303/256000) :=
  checkedSplit (m := (218117/512000)) (by decide +kernel) prefix_956 prefix_957

private theorem prefix_958 : CheckedRange (109303/256000) (43819/102400) :=
  checkedBoxAt 3483 3773 (by decide +kernel) (by decide +kernel) Box.leaf_070

private theorem prefix_959 : CheckedRange (43819/102400) (3431/8000) :=
  checkedBoxAt 3487 3773 (by decide +kernel) (by decide +kernel) Box.leaf_071

private theorem prefix_479 : CheckedRange (109303/256000) (3431/8000) :=
  checkedSplit (m := (43819/102400)) (by decide +kernel) prefix_958 prefix_959

private theorem prefix_239 : CheckedRange (54407/128000) (3431/8000) :=
  checkedSplit (m := (109303/256000)) (by decide +kernel) prefix_478 prefix_479

private theorem prefix_119 : CheckedRange (26959/64000) (3431/8000) :=
  checkedSplit (m := (54407/128000)) (by decide +kernel) prefix_238 prefix_239

private theorem prefix_59 : CheckedRange (2647/6400) (3431/8000) :=
  checkedSplit (m := (26959/64000)) (by decide +kernel) prefix_118 prefix_119

private theorem prefix_29 : CheckedRange (6373/16000) (3431/8000) :=
  checkedSplit (m := (2647/6400)) (by decide +kernel) prefix_58 prefix_59

private theorem prefix_14 : CheckedRange (1471/4000) (3431/8000) :=
  checkedSplit (m := (6373/16000)) (by decide +kernel) prefix_28 prefix_29

private theorem prefix_960 : CheckedRange (3431/8000) (220073/512000) :=
  checkedBoxAt 3489 3771 (by decide +kernel) (by decide +kernel) Box.leaf_072

private theorem prefix_961 : CheckedRange (220073/512000) (110281/256000) :=
  checkedBoxAt 3491 3769 (by decide +kernel) (by decide +kernel) Box.leaf_073

private theorem prefix_480 : CheckedRange (3431/8000) (110281/256000) :=
  checkedSplit (m := (220073/512000)) (by decide +kernel) prefix_960 prefix_961

private theorem prefix_962 : CheckedRange (110281/256000) (221051/512000) :=
  checkedBoxAt 3493 3767 (by decide +kernel) (by decide +kernel) Box.leaf_074

private theorem prefix_963 : CheckedRange (221051/512000) (11077/25600) :=
  checkedBoxAt 3495 3767 (by decide +kernel) (by decide +kernel) Box.leaf_075

private theorem prefix_481 : CheckedRange (110281/256000) (11077/25600) :=
  checkedSplit (m := (221051/512000)) (by decide +kernel) prefix_962 prefix_963

private theorem prefix_240 : CheckedRange (3431/8000) (11077/25600) :=
  checkedSplit (m := (110281/256000)) (by decide +kernel) prefix_480 prefix_481

private theorem prefix_964 : CheckedRange (11077/25600) (222029/512000) :=
  checkedBoxAt 3497 3765 (by decide +kernel) (by decide +kernel) Box.leaf_076

private theorem prefix_965 : CheckedRange (222029/512000) (111259/256000) :=
  checkedBoxAt 3499 3763 (by decide +kernel) (by decide +kernel) Box.leaf_077

private theorem prefix_482 : CheckedRange (11077/25600) (111259/256000) :=
  checkedSplit (m := (222029/512000)) (by decide +kernel) prefix_964 prefix_965

private theorem prefix_966 : CheckedRange (111259/256000) (223007/512000) :=
  checkedBoxAt 3503 3761 (by decide +kernel) (by decide +kernel) Box.leaf_078

private theorem prefix_967 : CheckedRange (223007/512000) (27937/64000) :=
  checkedBoxAt 3505 3759 (by decide +kernel) (by decide +kernel) Box.leaf_079

private theorem prefix_483 : CheckedRange (111259/256000) (27937/64000) :=
  checkedSplit (m := (223007/512000)) (by decide +kernel) prefix_966 prefix_967

private theorem prefix_241 : CheckedRange (11077/25600) (27937/64000) :=
  checkedSplit (m := (111259/256000)) (by decide +kernel) prefix_482 prefix_483

private theorem prefix_120 : CheckedRange (3431/8000) (27937/64000) :=
  checkedSplit (m := (11077/25600)) (by decide +kernel) prefix_240 prefix_241

private theorem prefix_968 : CheckedRange (27937/64000) (44797/102400) :=
  checkedBoxAt 3507 3759 (by decide +kernel) (by decide +kernel) Box.leaf_080

private theorem prefix_969 : CheckedRange (44797/102400) (112237/256000) :=
  checkedBoxAt 3509 3757 (by decide +kernel) (by decide +kernel) Box.leaf_081

private theorem prefix_484 : CheckedRange (27937/64000) (112237/256000) :=
  checkedSplit (m := (44797/102400)) (by decide +kernel) prefix_968 prefix_969

private theorem prefix_970 : CheckedRange (112237/256000) (224963/512000) :=
  checkedBoxAt 3511 3755 (by decide +kernel) (by decide +kernel) Box.leaf_082

private theorem prefix_971 : CheckedRange (224963/512000) (56363/128000) :=
  checkedBoxAt 3513 3753 (by decide +kernel) (by decide +kernel) Box.leaf_083

private theorem prefix_485 : CheckedRange (112237/256000) (56363/128000) :=
  checkedSplit (m := (224963/512000)) (by decide +kernel) prefix_970 prefix_971

private theorem prefix_242 : CheckedRange (27937/64000) (56363/128000) :=
  checkedSplit (m := (112237/256000)) (by decide +kernel) prefix_484 prefix_485

private theorem prefix_972 : CheckedRange (56363/128000) (225941/512000) :=
  checkedBoxAt 3515 3751 (by decide +kernel) (by decide +kernel) Box.leaf_084

private theorem prefix_973 : CheckedRange (225941/512000) (22643/51200) :=
  checkedBoxAt 3517 3751 (by decide +kernel) (by decide +kernel) Box.leaf_085

private theorem prefix_486 : CheckedRange (56363/128000) (22643/51200) :=
  checkedSplit (m := (225941/512000)) (by decide +kernel) prefix_972 prefix_973

private theorem prefix_974 : CheckedRange (22643/51200) (226919/512000) :=
  checkedBoxAt 3519 3749 (by decide +kernel) (by decide +kernel) Box.leaf_086

private theorem prefix_975 : CheckedRange (226919/512000) (14213/32000) :=
  checkedBoxAt 3523 3747 (by decide +kernel) (by decide +kernel) Box.leaf_087

private theorem prefix_487 : CheckedRange (22643/51200) (14213/32000) :=
  checkedSplit (m := (226919/512000)) (by decide +kernel) prefix_974 prefix_975

private theorem prefix_243 : CheckedRange (56363/128000) (14213/32000) :=
  checkedSplit (m := (22643/51200)) (by decide +kernel) prefix_486 prefix_487

private theorem prefix_121 : CheckedRange (27937/64000) (14213/32000) :=
  checkedSplit (m := (56363/128000)) (by decide +kernel) prefix_242 prefix_243

private theorem prefix_60 : CheckedRange (3431/8000) (14213/32000) :=
  checkedSplit (m := (27937/64000)) (by decide +kernel) prefix_120 prefix_121

private theorem prefix_976 : CheckedRange (14213/32000) (227897/512000) :=
  checkedBoxAt 3525 3745 (by decide +kernel) (by decide +kernel) Box.leaf_088

private theorem prefix_1954 : CheckedRange (227897/512000) (456283/1024000) :=
  checkedBoxAt 3527 3745 (by decide +kernel) (by decide +kernel) Box.leaf_089

private theorem prefix_1955 : CheckedRange (456283/1024000) (114193/256000) :=
  checkedBoxAt 3529 3745 (by decide +kernel) (by decide +kernel) Box.leaf_090

private theorem prefix_977 : CheckedRange (227897/512000) (114193/256000) :=
  checkedSplit (m := (456283/1024000)) (by decide +kernel) prefix_1954 prefix_1955

private theorem prefix_488 : CheckedRange (14213/32000) (114193/256000) :=
  checkedSplit (m := (227897/512000)) (by decide +kernel) prefix_976 prefix_977

private theorem prefix_1956 : CheckedRange (114193/256000) (457261/1024000) :=
  checkedBoxAt 3531 3745 (by decide +kernel) (by decide +kernel) Box.leaf_091

private theorem prefix_1957 : CheckedRange (457261/1024000) (1831/4096) :=
  checkedBoxAt 3531 3743 (by decide +kernel) (by decide +kernel) Box.leaf_092

private theorem prefix_978 : CheckedRange (114193/256000) (1831/4096) :=
  checkedSplit (m := (457261/1024000)) (by decide +kernel) prefix_1956 prefix_1957

private theorem prefix_1958 : CheckedRange (1831/4096) (458239/1024000) :=
  checkedBoxAt 3533 3743 (by decide +kernel) (by decide +kernel) Box.leaf_093

private theorem prefix_1959 : CheckedRange (458239/1024000) (57341/128000) :=
  checkedBoxAt 3533 3741 (by decide +kernel) (by decide +kernel) Box.leaf_094

private theorem prefix_979 : CheckedRange (1831/4096) (57341/128000) :=
  checkedSplit (m := (458239/1024000)) (by decide +kernel) prefix_1958 prefix_1959

private theorem prefix_489 : CheckedRange (114193/256000) (57341/128000) :=
  checkedSplit (m := (1831/4096)) (by decide +kernel) prefix_978 prefix_979

private theorem prefix_244 : CheckedRange (14213/32000) (57341/128000) :=
  checkedSplit (m := (114193/256000)) (by decide +kernel) prefix_488 prefix_489

private theorem prefix_1960 : CheckedRange (57341/128000) (459217/1024000) :=
  checkedBoxAt 3535 3741 (by decide +kernel) (by decide +kernel) Box.leaf_095

private theorem prefix_1961 : CheckedRange (459217/1024000) (229853/512000) :=
  checkedBoxAt 3535 3741 (by decide +kernel) (by decide +kernel) Box.leaf_096

private theorem prefix_980 : CheckedRange (57341/128000) (229853/512000) :=
  checkedSplit (m := (459217/1024000)) (by decide +kernel) prefix_1960 prefix_1961

private theorem prefix_1962 : CheckedRange (229853/512000) (92039/204800) :=
  checkedBoxAt 3537 3739 (by decide +kernel) (by decide +kernel) Box.leaf_097

private theorem prefix_1963 : CheckedRange (92039/204800) (115171/256000) :=
  checkedBoxAt 3537 3739 (by decide +kernel) (by decide +kernel) Box.leaf_098

private theorem prefix_981 : CheckedRange (229853/512000) (115171/256000) :=
  checkedSplit (m := (92039/204800)) (by decide +kernel) prefix_1962 prefix_1963

private theorem prefix_490 : CheckedRange (57341/128000) (115171/256000) :=
  checkedSplit (m := (229853/512000)) (by decide +kernel) prefix_980 prefix_981

private theorem prefix_1964 : CheckedRange (115171/256000) (461173/1024000) :=
  checkedBoxAt 3539 3737 (by decide +kernel) (by decide +kernel) Box.leaf_099

private theorem range_outer {l u : ℚ} (h : CheckedRange l u) (pos : 0<l) (upper : u≤1/2)
    {γ b : ℝ} (hg : gammaLo≤γ) (hb : b∈Icc (l:ℝ) u) (x y : ℝ) : score γ b x y<cutoff := by
  obtain ⟨mesh,all⟩ := h
  obtain ⟨a,c,v,w,lo,ab,bc,hi,box⟩ := mesh.cover all hb
  exact (certified_box_bound ((show 0<(l:ℝ) by exact_mod_cast pos).trans_le lo) ab bc
    (hi.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr upper)) hg v w x y).trans_lt box

private theorem prefix_outer {γ b : ℝ} (hg : gammaLo≤γ) (hb : b∈Icc (0.001:ℝ) 0.45) (x y : ℝ) :
    score γ b x y<cutoff := by
  by_cases cut0 : b≤(491/2000)
  · apply range_outer prefix_2 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut1 : b≤(1471/4000)
  · apply range_outer prefix_6 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut2 : b≤(3431/8000)
  · apply range_outer prefix_14 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut3 : b≤(14213/32000)
  · apply range_outer prefix_60 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut4 : b≤(57341/128000)
  · apply range_outer prefix_244 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut5 : b≤(115171/256000)
  · apply range_outer prefix_490 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  apply range_outer prefix_1964 (by norm_num) (by norm_num) hg _ x y
  constructor <;> push_cast <;> linarith [hb.1,hb.2]

private theorem compact_variation {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) : ∃ v, VariationalConclusion γ v := by
  have floor := (firstScore_le_peak gammaHi (-0.4451833)).trans (firstPeak_strictAnti.antitone mem.2)
  have low₄ : cutoff<4*firstPeak γ := peak_lower_numeric.trans_le (mul_le_mul_of_nonneg_left floor (by norm_num))
  obtain ⟨v,hv,central⟩ := WideCentral.wide_optimum mem
  obtain ⟨v₀,hv₀,_,hessian⟩ := certified_central_optimum mem
  obtain ⟨v',unique⟩ := firstPeak_unique γ
  have same := unique.2 v hv
  subst v'
  have first (w : ℝ) : firstScore γ w=firstPeak γ ↔ w=v :=
    ⟨unique.2 w,fun e => e ▸ hv⟩
  have middle (b : ℝ) (hb : b∈Icc 0.001 0.999) (x y : ℝ) :
      score γ b x y ≤ 4*firstPeak γ ∧
      (score γ b x y=4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) := by
    by_cases left : b<0.45
    · have lt := (prefix_outer mem.1 ⟨hb.1,left.le⟩ x y).trans low₄
      exact ⟨lt.le,⟨fun e => (lt.ne e).elim,fun e => by linarith [e.1]⟩⟩
    by_cases right : 1-0.45<b
    · have lt := (prefix_outer (b := 1-b) mem.1 ⟨by linarith [hb.2],by linarith⟩ y x).trans low₄
      rw [score_symmetry] at lt
      exact ⟨lt.le,⟨fun e => (lt.ne e).elim,fun e => by linarith [e.1]⟩⟩
    exact central _ ⟨le_of_not_gt left,by linarith⟩ x y
  refine ⟨v,first,certified_endpoint_optimum mem,⟨?_,?_⟩,fun b hb x y => (middle b hb x y).2,?_⟩
  · refine ⟨1/2,by constructor <;> norm_num,v,v,?_⟩
    rw [center_score,hv]; ring
  · rintro _ ⟨b,hb,x,y,rfl⟩; exact (middle b hb x y).1
  · have matchV := first v₀ |>.mp hv₀
    simpa [matchV] using hessian

theorem compact_assumption_1_5 :
    ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v := by
  obtain ⟨c,hc,unique,win⟩ := critical_window critical_low_numeric critical_high_numeric
  exact ⟨c,hc,unique,fun _ h => compact_variation (win h)⟩

theorem compact_numerical_rate : FriendlyGraph.numericalRate :=
  FriendlyGraph.numericalRate_of_variation compact_assumption_1_5

#print axioms compact_assumption_1_5
#print axioms compact_numerical_rate
end FriendlyGaussian

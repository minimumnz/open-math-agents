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

import OuterGroup020

import OuterGroup021

import OuterGroup022

import OuterGroup023

import OuterGroup024

import OuterGroup025

import OuterGroup026

import OuterGroup027

import OuterGroup028

import OuterGroup029

import OuterGroup030

import OuterGroup031

import OuterGroup032

import OuterGroup033

import OuterGroup034

import OuterGroup035

import OuterGroup036

import OuterGroup037

import OuterGroup038

import OuterGroup039

import OuterGroup040

import OuterGroup041

import OuterGroup042

import OuterGroup043

import OuterGroup044

import OuterGroup045

import OuterGroup046

import OuterGroup047

import OuterGroup048

import OuterGroup049

import OuterGroup050

import OuterGroup051

import OuterGroup052

import OuterGroup053

import OuterGroup054

import OuterGroup055

import OuterGroup056

import OuterGroup057

import OuterGroup058

import OuterGroup059

import OuterGroup060

import OuterGroup061

import OuterGroup062

import OuterGroup063

import OuterGroup064

import OuterGroup065

import OuterGroup066

import OuterGroup067

import OuterGroup068

import OuterGroup069

import OuterGroup070

import OuterGroup071

import OuterGroup072

import OuterGroup073

import OuterGroup074

import OuterGroup075

import OuterGroup076

import OuterGroup077

import OuterGroup078

import OuterGroup079

import OuterGroup080

import OuterGroup081

import OuterGroup082

import OuterGroup083

import OuterGroup084

import OuterGroup085

import OuterGroup086

import OuterGroup087

import MeshAssembly

import NumericalRate

namespace FriendlyGaussian

open Real Set

private theorem range_128 : CheckedRange (1/1000) (617/128000) :=
  checkedBoxAt 379 3689 (by decide +kernel) (by decide +kernel) Box.leaf_000

private theorem range_129 : CheckedRange (617/128000) (553/64000) :=
  checkedBoxAt 853 3747 (by decide +kernel) (by decide +kernel) Box.leaf_001

private theorem range_64 : CheckedRange (1/1000) (553/64000) :=
  checkedSplit (m := (617/128000)) (by decide +kernel) range_128 range_129

private theorem range_65 : CheckedRange (553/64000) (521/32000) :=
  checkedBoxAt 903 3771 (by decide +kernel) (by decide +kernel) Box.leaf_002

private theorem range_32 : CheckedRange (1/1000) (521/32000) :=
  checkedSplit (m := (553/64000)) (by decide +kernel) range_64 range_65

private theorem range_66 : CheckedRange (521/32000) (1531/64000) :=
  checkedBoxAt 1153 3815 (by decide +kernel) (by decide +kernel) Box.leaf_003

private theorem range_67 : CheckedRange (1531/64000) (101/3200) :=
  checkedBoxAt 1317 3847 (by decide +kernel) (by decide +kernel) Box.leaf_004

private theorem range_33 : CheckedRange (521/32000) (101/3200) :=
  checkedSplit (m := (1531/64000)) (by decide +kernel) range_66 range_67

private theorem range_16 : CheckedRange (1/1000) (101/3200) :=
  checkedSplit (m := (521/32000)) (by decide +kernel) range_32 range_33

private theorem range_34 : CheckedRange (101/3200) (1499/32000) :=
  checkedBoxAt 1341 3851 (by decide +kernel) (by decide +kernel) Box.leaf_005

private theorem range_35 : CheckedRange (1499/32000) (497/8000) :=
  checkedBoxAt 1565 3889 (by decide +kernel) (by decide +kernel) Box.leaf_006

private theorem range_17 : CheckedRange (101/3200) (497/8000) :=
  checkedSplit (m := (1499/32000)) (by decide +kernel) range_34 range_35

private theorem range_8 : CheckedRange (1/1000) (497/8000) :=
  checkedSplit (m := (101/3200)) (by decide +kernel) range_16 range_17

private theorem range_36 : CheckedRange (497/8000) (2477/32000) :=
  checkedBoxAt 1741 3915 (by decide +kernel) (by decide +kernel) Box.leaf_007

private theorem range_37 : CheckedRange (2477/32000) (1483/16000) :=
  checkedBoxAt 1889 3933 (by decide +kernel) (by decide +kernel) Box.leaf_008

private theorem range_18 : CheckedRange (497/8000) (1483/16000) :=
  checkedSplit (m := (2477/32000)) (by decide +kernel) range_36 range_37

private theorem range_38 : CheckedRange (1483/16000) (691/6400) :=
  checkedBoxAt 2019 3947 (by decide +kernel) (by decide +kernel) Box.leaf_009

private theorem range_39 : CheckedRange (691/6400) (493/4000) :=
  checkedBoxAt 2135 3957 (by decide +kernel) (by decide +kernel) Box.leaf_010

private theorem range_19 : CheckedRange (1483/16000) (493/4000) :=
  checkedSplit (m := (691/6400)) (by decide +kernel) range_38 range_39

private theorem range_9 : CheckedRange (497/8000) (493/4000) :=
  checkedSplit (m := (1483/16000)) (by decide +kernel) range_18 range_19

private theorem range_4 : CheckedRange (1/1000) (493/4000) :=
  checkedSplit (m := (497/8000)) (by decide +kernel) range_8 range_9

private theorem range_40 : CheckedRange (493/4000) (4433/32000) :=
  checkedBoxAt 2241 3963 (by decide +kernel) (by decide +kernel) Box.leaf_011

private theorem range_41 : CheckedRange (4433/32000) (2461/16000) :=
  checkedBoxAt 2337 3965 (by decide +kernel) (by decide +kernel) Box.leaf_012

private theorem range_20 : CheckedRange (493/4000) (2461/16000) :=
  checkedSplit (m := (4433/32000)) (by decide +kernel) range_40 range_41

private theorem range_42 : CheckedRange (2461/16000) (5411/32000) :=
  checkedBoxAt 2427 3967 (by decide +kernel) (by decide +kernel) Box.leaf_013

private theorem range_43 : CheckedRange (5411/32000) (59/320) :=
  checkedBoxAt 2513 3965 (by decide +kernel) (by decide +kernel) Box.leaf_014

private theorem range_21 : CheckedRange (2461/16000) (59/320) :=
  checkedSplit (m := (5411/32000)) (by decide +kernel) range_42 range_43

private theorem range_10 : CheckedRange (493/4000) (59/320) :=
  checkedSplit (m := (2461/16000)) (by decide +kernel) range_20 range_21

private theorem range_44 : CheckedRange (59/320) (6389/32000) :=
  checkedBoxAt 2591 3963 (by decide +kernel) (by decide +kernel) Box.leaf_015

private theorem range_45 : CheckedRange (6389/32000) (3439/16000) :=
  checkedBoxAt 2667 3957 (by decide +kernel) (by decide +kernel) Box.leaf_016

private theorem range_22 : CheckedRange (59/320) (3439/16000) :=
  checkedSplit (m := (6389/32000)) (by decide +kernel) range_44 range_45

private theorem range_46 : CheckedRange (3439/16000) (7367/32000) :=
  checkedBoxAt 2737 3951 (by decide +kernel) (by decide +kernel) Box.leaf_017

private theorem range_94 : CheckedRange (7367/32000) (15223/64000) :=
  checkedBoxAt 2833 3967 (by decide +kernel) (by decide +kernel) Box.leaf_018

private theorem range_95 : CheckedRange (15223/64000) (491/2000) :=
  checkedBoxAt 2865 3963 (by decide +kernel) (by decide +kernel) Box.leaf_019

private theorem range_47 : CheckedRange (7367/32000) (491/2000) :=
  checkedSplit (m := (15223/64000)) (by decide +kernel) range_94 range_95

private theorem range_23 : CheckedRange (3439/16000) (491/2000) :=
  checkedSplit (m := (7367/32000)) (by decide +kernel) range_46 range_47

private theorem range_11 : CheckedRange (59/320) (491/2000) :=
  checkedSplit (m := (3439/16000)) (by decide +kernel) range_22 range_23

private theorem range_5 : CheckedRange (493/4000) (491/2000) :=
  checkedSplit (m := (59/320)) (by decide +kernel) range_10 range_11

private theorem range_2 : CheckedRange (1/1000) (491/2000) :=
  checkedSplit (m := (493/4000)) (by decide +kernel) range_4 range_5

private theorem range_96 : CheckedRange (491/2000) (16201/64000) :=
  checkedBoxAt 2895 3957 (by decide +kernel) (by decide +kernel) Box.leaf_020

private theorem range_97 : CheckedRange (16201/64000) (1669/6400) :=
  checkedBoxAt 2925 3953 (by decide +kernel) (by decide +kernel) Box.leaf_021

private theorem range_48 : CheckedRange (491/2000) (1669/6400) :=
  checkedSplit (m := (16201/64000)) (by decide +kernel) range_96 range_97

private theorem range_98 : CheckedRange (1669/6400) (17179/64000) :=
  checkedBoxAt 2955 3947 (by decide +kernel) (by decide +kernel) Box.leaf_022

private theorem range_99 : CheckedRange (17179/64000) (4417/16000) :=
  checkedBoxAt 2985 3941 (by decide +kernel) (by decide +kernel) Box.leaf_023

private theorem range_49 : CheckedRange (1669/6400) (4417/16000) :=
  checkedSplit (m := (17179/64000)) (by decide +kernel) range_98 range_99

private theorem range_24 : CheckedRange (491/2000) (4417/16000) :=
  checkedSplit (m := (1669/6400)) (by decide +kernel) range_48 range_49

private theorem range_100 : CheckedRange (4417/16000) (18157/64000) :=
  checkedBoxAt 3013 3935 (by decide +kernel) (by decide +kernel) Box.leaf_024

private theorem range_101 : CheckedRange (18157/64000) (9323/32000) :=
  checkedBoxAt 3041 3927 (by decide +kernel) (by decide +kernel) Box.leaf_025

private theorem range_50 : CheckedRange (4417/16000) (9323/32000) :=
  checkedSplit (m := (18157/64000)) (by decide +kernel) range_100 range_101

private theorem range_102 : CheckedRange (9323/32000) (3827/12800) :=
  checkedBoxAt 3067 3921 (by decide +kernel) (by decide +kernel) Box.leaf_026

private theorem range_103 : CheckedRange (3827/12800) (2453/8000) :=
  checkedBoxAt 3093 3913 (by decide +kernel) (by decide +kernel) Box.leaf_027

private theorem range_51 : CheckedRange (9323/32000) (2453/8000) :=
  checkedSplit (m := (3827/12800)) (by decide +kernel) range_102 range_103

private theorem range_25 : CheckedRange (4417/16000) (2453/8000) :=
  checkedSplit (m := (9323/32000)) (by decide +kernel) range_50 range_51

private theorem range_12 : CheckedRange (491/2000) (2453/8000) :=
  checkedSplit (m := (4417/16000)) (by decide +kernel) range_24 range_25

private theorem range_104 : CheckedRange (2453/8000) (20113/64000) :=
  checkedBoxAt 3119 3907 (by decide +kernel) (by decide +kernel) Box.leaf_028

private theorem range_105 : CheckedRange (20113/64000) (10301/32000) :=
  checkedBoxAt 3145 3899 (by decide +kernel) (by decide +kernel) Box.leaf_029

private theorem range_52 : CheckedRange (2453/8000) (10301/32000) :=
  checkedSplit (m := (20113/64000)) (by decide +kernel) range_104 range_105

private theorem range_106 : CheckedRange (10301/32000) (21091/64000) :=
  checkedBoxAt 3171 3889 (by decide +kernel) (by decide +kernel) Box.leaf_030

private theorem range_214 : CheckedRange (21091/64000) (42671/128000) :=
  checkedBoxAt 3207 3895 (by decide +kernel) (by decide +kernel) Box.leaf_031

private theorem range_215 : CheckedRange (42671/128000) (1079/3200) :=
  checkedBoxAt 3219 3891 (by decide +kernel) (by decide +kernel) Box.leaf_032

private theorem range_107 : CheckedRange (21091/64000) (1079/3200) :=
  checkedSplit (m := (42671/128000)) (by decide +kernel) range_214 range_215

private theorem range_53 : CheckedRange (10301/32000) (1079/3200) :=
  checkedSplit (m := (21091/64000)) (by decide +kernel) range_106 range_107

private theorem range_26 : CheckedRange (2453/8000) (1079/3200) :=
  checkedSplit (m := (10301/32000)) (by decide +kernel) range_52 range_53

private theorem range_216 : CheckedRange (1079/3200) (43649/128000) :=
  checkedBoxAt 3231 3887 (by decide +kernel) (by decide +kernel) Box.leaf_033

private theorem range_217 : CheckedRange (43649/128000) (22069/64000) :=
  checkedBoxAt 3241 3883 (by decide +kernel) (by decide +kernel) Box.leaf_034

private theorem range_108 : CheckedRange (1079/3200) (22069/64000) :=
  checkedSplit (m := (43649/128000)) (by decide +kernel) range_216 range_217

private theorem range_218 : CheckedRange (22069/64000) (44627/128000) :=
  checkedBoxAt 3253 3877 (by decide +kernel) (by decide +kernel) Box.leaf_035

private theorem range_219 : CheckedRange (44627/128000) (11279/32000) :=
  checkedBoxAt 3265 3873 (by decide +kernel) (by decide +kernel) Box.leaf_036

private theorem range_109 : CheckedRange (22069/64000) (11279/32000) :=
  checkedSplit (m := (44627/128000)) (by decide +kernel) range_218 range_219

private theorem range_54 : CheckedRange (1079/3200) (11279/32000) :=
  checkedSplit (m := (22069/64000)) (by decide +kernel) range_108 range_109

private theorem range_220 : CheckedRange (11279/32000) (9121/25600) :=
  checkedBoxAt 3277 3869 (by decide +kernel) (by decide +kernel) Box.leaf_037

private theorem range_221 : CheckedRange (9121/25600) (23047/64000) :=
  checkedBoxAt 3287 3863 (by decide +kernel) (by decide +kernel) Box.leaf_038

private theorem range_110 : CheckedRange (11279/32000) (23047/64000) :=
  checkedSplit (m := (9121/25600)) (by decide +kernel) range_220 range_221

private theorem range_222 : CheckedRange (23047/64000) (46583/128000) :=
  checkedBoxAt 3299 3859 (by decide +kernel) (by decide +kernel) Box.leaf_039

private theorem range_223 : CheckedRange (46583/128000) (1471/4000) :=
  checkedBoxAt 3309 3853 (by decide +kernel) (by decide +kernel) Box.leaf_040

private theorem range_111 : CheckedRange (23047/64000) (1471/4000) :=
  checkedSplit (m := (46583/128000)) (by decide +kernel) range_222 range_223

private theorem range_55 : CheckedRange (11279/32000) (1471/4000) :=
  checkedSplit (m := (23047/64000)) (by decide +kernel) range_110 range_111

private theorem range_27 : CheckedRange (1079/3200) (1471/4000) :=
  checkedSplit (m := (11279/32000)) (by decide +kernel) range_54 range_55

private theorem range_13 : CheckedRange (2453/8000) (1471/4000) :=
  checkedSplit (m := (1079/3200)) (by decide +kernel) range_26 range_27

private theorem range_6 : CheckedRange (491/2000) (1471/4000) :=
  checkedSplit (m := (2453/8000)) (by decide +kernel) range_12 range_13

private theorem range_224 : CheckedRange (1471/4000) (47561/128000) :=
  checkedBoxAt 3321 3849 (by decide +kernel) (by decide +kernel) Box.leaf_041

private theorem range_225 : CheckedRange (47561/128000) (961/2560) :=
  checkedBoxAt 3331 3843 (by decide +kernel) (by decide +kernel) Box.leaf_042

private theorem range_112 : CheckedRange (1471/4000) (961/2560) :=
  checkedSplit (m := (47561/128000)) (by decide +kernel) range_224 range_225

private theorem range_226 : CheckedRange (961/2560) (48539/128000) :=
  checkedBoxAt 3341 3839 (by decide +kernel) (by decide +kernel) Box.leaf_043

private theorem range_227 : CheckedRange (48539/128000) (12257/32000) :=
  checkedBoxAt 3353 3833 (by decide +kernel) (by decide +kernel) Box.leaf_044

private theorem range_113 : CheckedRange (961/2560) (12257/32000) :=
  checkedSplit (m := (48539/128000)) (by decide +kernel) range_226 range_227

private theorem range_56 : CheckedRange (1471/4000) (12257/32000) :=
  checkedSplit (m := (961/2560)) (by decide +kernel) range_112 range_113

private theorem range_228 : CheckedRange (12257/32000) (49517/128000) :=
  checkedBoxAt 3363 3829 (by decide +kernel) (by decide +kernel) Box.leaf_045

private theorem range_458 : CheckedRange (49517/128000) (99523/256000) :=
  checkedBoxAt 3379 3831 (by decide +kernel) (by decide +kernel) Box.leaf_046

private theorem range_459 : CheckedRange (99523/256000) (25003/64000) :=
  checkedBoxAt 3383 3827 (by decide +kernel) (by decide +kernel) Box.leaf_047

private theorem range_229 : CheckedRange (49517/128000) (25003/64000) :=
  checkedSplit (m := (99523/256000)) (by decide +kernel) range_458 range_459

private theorem range_114 : CheckedRange (12257/32000) (25003/64000) :=
  checkedSplit (m := (49517/128000)) (by decide +kernel) range_228 range_229

private theorem range_460 : CheckedRange (25003/64000) (100501/256000) :=
  checkedBoxAt 3389 3825 (by decide +kernel) (by decide +kernel) Box.leaf_048

private theorem range_461 : CheckedRange (100501/256000) (10099/25600) :=
  checkedBoxAt 3393 3823 (by decide +kernel) (by decide +kernel) Box.leaf_049

private theorem range_230 : CheckedRange (25003/64000) (10099/25600) :=
  checkedSplit (m := (100501/256000)) (by decide +kernel) range_460 range_461

private theorem range_462 : CheckedRange (10099/25600) (101479/256000) :=
  checkedBoxAt 3399 3819 (by decide +kernel) (by decide +kernel) Box.leaf_050

private theorem range_463 : CheckedRange (101479/256000) (6373/16000) :=
  checkedBoxAt 3403 3817 (by decide +kernel) (by decide +kernel) Box.leaf_051

private theorem range_231 : CheckedRange (10099/25600) (6373/16000) :=
  checkedSplit (m := (101479/256000)) (by decide +kernel) range_462 range_463

private theorem range_115 : CheckedRange (25003/64000) (6373/16000) :=
  checkedSplit (m := (10099/25600)) (by decide +kernel) range_230 range_231

private theorem range_57 : CheckedRange (12257/32000) (6373/16000) :=
  checkedSplit (m := (25003/64000)) (by decide +kernel) range_114 range_115

private theorem range_28 : CheckedRange (1471/4000) (6373/16000) :=
  checkedSplit (m := (12257/32000)) (by decide +kernel) range_56 range_57

private theorem range_464 : CheckedRange (6373/16000) (102457/256000) :=
  checkedBoxAt 3409 3813 (by decide +kernel) (by decide +kernel) Box.leaf_052

private theorem range_465 : CheckedRange (102457/256000) (51473/128000) :=
  checkedBoxAt 3413 3811 (by decide +kernel) (by decide +kernel) Box.leaf_053

private theorem range_232 : CheckedRange (6373/16000) (51473/128000) :=
  checkedSplit (m := (102457/256000)) (by decide +kernel) range_464 range_465

private theorem range_466 : CheckedRange (51473/128000) (20687/51200) :=
  checkedBoxAt 3419 3809 (by decide +kernel) (by decide +kernel) Box.leaf_054

private theorem range_467 : CheckedRange (20687/51200) (25981/64000) :=
  checkedBoxAt 3423 3805 (by decide +kernel) (by decide +kernel) Box.leaf_055

private theorem range_233 : CheckedRange (51473/128000) (25981/64000) :=
  checkedSplit (m := (20687/51200)) (by decide +kernel) range_466 range_467

private theorem range_116 : CheckedRange (6373/16000) (25981/64000) :=
  checkedSplit (m := (51473/128000)) (by decide +kernel) range_232 range_233

private theorem range_468 : CheckedRange (25981/64000) (104413/256000) :=
  checkedBoxAt 3429 3803 (by decide +kernel) (by decide +kernel) Box.leaf_056

private theorem range_469 : CheckedRange (104413/256000) (52451/128000) :=
  checkedBoxAt 3433 3799 (by decide +kernel) (by decide +kernel) Box.leaf_057

private theorem range_234 : CheckedRange (25981/64000) (52451/128000) :=
  checkedSplit (m := (104413/256000)) (by decide +kernel) range_468 range_469

private theorem range_470 : CheckedRange (52451/128000) (105391/256000) :=
  checkedBoxAt 3439 3797 (by decide +kernel) (by decide +kernel) Box.leaf_058

private theorem range_471 : CheckedRange (105391/256000) (2647/6400) :=
  checkedBoxAt 3443 3793 (by decide +kernel) (by decide +kernel) Box.leaf_059

private theorem range_235 : CheckedRange (52451/128000) (2647/6400) :=
  checkedSplit (m := (105391/256000)) (by decide +kernel) range_470 range_471

private theorem range_117 : CheckedRange (25981/64000) (2647/6400) :=
  checkedSplit (m := (52451/128000)) (by decide +kernel) range_234 range_235

private theorem range_58 : CheckedRange (6373/16000) (2647/6400) :=
  checkedSplit (m := (25981/64000)) (by decide +kernel) range_116 range_117

private theorem range_472 : CheckedRange (2647/6400) (106369/256000) :=
  checkedBoxAt 3449 3791 (by decide +kernel) (by decide +kernel) Box.leaf_060

private theorem range_473 : CheckedRange (106369/256000) (53429/128000) :=
  checkedBoxAt 3453 3787 (by decide +kernel) (by decide +kernel) Box.leaf_061

private theorem range_236 : CheckedRange (2647/6400) (53429/128000) :=
  checkedSplit (m := (106369/256000)) (by decide +kernel) range_472 range_473

private theorem range_474 : CheckedRange (53429/128000) (107347/256000) :=
  checkedBoxAt 3457 3785 (by decide +kernel) (by decide +kernel) Box.leaf_062

private theorem range_475 : CheckedRange (107347/256000) (26959/64000) :=
  checkedBoxAt 3463 3783 (by decide +kernel) (by decide +kernel) Box.leaf_063

private theorem range_237 : CheckedRange (53429/128000) (26959/64000) :=
  checkedSplit (m := (107347/256000)) (by decide +kernel) range_474 range_475

private theorem range_118 : CheckedRange (2647/6400) (26959/64000) :=
  checkedSplit (m := (53429/128000)) (by decide +kernel) range_236 range_237

private theorem range_952 : CheckedRange (26959/64000) (216161/512000) :=
  checkedBoxAt 3469 3783 (by decide +kernel) (by decide +kernel) Box.leaf_064

private theorem range_953 : CheckedRange (216161/512000) (4333/10240) :=
  checkedBoxAt 3473 3781 (by decide +kernel) (by decide +kernel) Box.leaf_065

private theorem range_476 : CheckedRange (26959/64000) (4333/10240) :=
  checkedSplit (m := (216161/512000)) (by decide +kernel) range_952 range_953

private theorem range_954 : CheckedRange (4333/10240) (217139/512000) :=
  checkedBoxAt 3475 3779 (by decide +kernel) (by decide +kernel) Box.leaf_066

private theorem range_955 : CheckedRange (217139/512000) (54407/128000) :=
  checkedBoxAt 3477 3779 (by decide +kernel) (by decide +kernel) Box.leaf_067

private theorem range_477 : CheckedRange (4333/10240) (54407/128000) :=
  checkedSplit (m := (217139/512000)) (by decide +kernel) range_954 range_955

private theorem range_238 : CheckedRange (26959/64000) (54407/128000) :=
  checkedSplit (m := (4333/10240)) (by decide +kernel) range_476 range_477

private theorem range_956 : CheckedRange (54407/128000) (218117/512000) :=
  checkedBoxAt 3479 3777 (by decide +kernel) (by decide +kernel) Box.leaf_068

private theorem range_957 : CheckedRange (218117/512000) (109303/256000) :=
  checkedBoxAt 3481 3775 (by decide +kernel) (by decide +kernel) Box.leaf_069

private theorem range_478 : CheckedRange (54407/128000) (109303/256000) :=
  checkedSplit (m := (218117/512000)) (by decide +kernel) range_956 range_957

private theorem range_958 : CheckedRange (109303/256000) (43819/102400) :=
  checkedBoxAt 3483 3773 (by decide +kernel) (by decide +kernel) Box.leaf_070

private theorem range_959 : CheckedRange (43819/102400) (3431/8000) :=
  checkedBoxAt 3487 3773 (by decide +kernel) (by decide +kernel) Box.leaf_071

private theorem range_479 : CheckedRange (109303/256000) (3431/8000) :=
  checkedSplit (m := (43819/102400)) (by decide +kernel) range_958 range_959

private theorem range_239 : CheckedRange (54407/128000) (3431/8000) :=
  checkedSplit (m := (109303/256000)) (by decide +kernel) range_478 range_479

private theorem range_119 : CheckedRange (26959/64000) (3431/8000) :=
  checkedSplit (m := (54407/128000)) (by decide +kernel) range_238 range_239

private theorem range_59 : CheckedRange (2647/6400) (3431/8000) :=
  checkedSplit (m := (26959/64000)) (by decide +kernel) range_118 range_119

private theorem range_29 : CheckedRange (6373/16000) (3431/8000) :=
  checkedSplit (m := (2647/6400)) (by decide +kernel) range_58 range_59

private theorem range_14 : CheckedRange (1471/4000) (3431/8000) :=
  checkedSplit (m := (6373/16000)) (by decide +kernel) range_28 range_29

private theorem range_960 : CheckedRange (3431/8000) (220073/512000) :=
  checkedBoxAt 3489 3771 (by decide +kernel) (by decide +kernel) Box.leaf_072

private theorem range_961 : CheckedRange (220073/512000) (110281/256000) :=
  checkedBoxAt 3491 3769 (by decide +kernel) (by decide +kernel) Box.leaf_073

private theorem range_480 : CheckedRange (3431/8000) (110281/256000) :=
  checkedSplit (m := (220073/512000)) (by decide +kernel) range_960 range_961

private theorem range_962 : CheckedRange (110281/256000) (221051/512000) :=
  checkedBoxAt 3493 3767 (by decide +kernel) (by decide +kernel) Box.leaf_074

private theorem range_963 : CheckedRange (221051/512000) (11077/25600) :=
  checkedBoxAt 3495 3767 (by decide +kernel) (by decide +kernel) Box.leaf_075

private theorem range_481 : CheckedRange (110281/256000) (11077/25600) :=
  checkedSplit (m := (221051/512000)) (by decide +kernel) range_962 range_963

private theorem range_240 : CheckedRange (3431/8000) (11077/25600) :=
  checkedSplit (m := (110281/256000)) (by decide +kernel) range_480 range_481

private theorem range_964 : CheckedRange (11077/25600) (222029/512000) :=
  checkedBoxAt 3497 3765 (by decide +kernel) (by decide +kernel) Box.leaf_076

private theorem range_965 : CheckedRange (222029/512000) (111259/256000) :=
  checkedBoxAt 3499 3763 (by decide +kernel) (by decide +kernel) Box.leaf_077

private theorem range_482 : CheckedRange (11077/25600) (111259/256000) :=
  checkedSplit (m := (222029/512000)) (by decide +kernel) range_964 range_965

private theorem range_966 : CheckedRange (111259/256000) (223007/512000) :=
  checkedBoxAt 3503 3761 (by decide +kernel) (by decide +kernel) Box.leaf_078

private theorem range_967 : CheckedRange (223007/512000) (27937/64000) :=
  checkedBoxAt 3505 3759 (by decide +kernel) (by decide +kernel) Box.leaf_079

private theorem range_483 : CheckedRange (111259/256000) (27937/64000) :=
  checkedSplit (m := (223007/512000)) (by decide +kernel) range_966 range_967

private theorem range_241 : CheckedRange (11077/25600) (27937/64000) :=
  checkedSplit (m := (111259/256000)) (by decide +kernel) range_482 range_483

private theorem range_120 : CheckedRange (3431/8000) (27937/64000) :=
  checkedSplit (m := (11077/25600)) (by decide +kernel) range_240 range_241

private theorem range_968 : CheckedRange (27937/64000) (44797/102400) :=
  checkedBoxAt 3507 3759 (by decide +kernel) (by decide +kernel) Box.leaf_080

private theorem range_969 : CheckedRange (44797/102400) (112237/256000) :=
  checkedBoxAt 3509 3757 (by decide +kernel) (by decide +kernel) Box.leaf_081

private theorem range_484 : CheckedRange (27937/64000) (112237/256000) :=
  checkedSplit (m := (44797/102400)) (by decide +kernel) range_968 range_969

private theorem range_970 : CheckedRange (112237/256000) (224963/512000) :=
  checkedBoxAt 3511 3755 (by decide +kernel) (by decide +kernel) Box.leaf_082

private theorem range_971 : CheckedRange (224963/512000) (56363/128000) :=
  checkedBoxAt 3513 3753 (by decide +kernel) (by decide +kernel) Box.leaf_083

private theorem range_485 : CheckedRange (112237/256000) (56363/128000) :=
  checkedSplit (m := (224963/512000)) (by decide +kernel) range_970 range_971

private theorem range_242 : CheckedRange (27937/64000) (56363/128000) :=
  checkedSplit (m := (112237/256000)) (by decide +kernel) range_484 range_485

private theorem range_972 : CheckedRange (56363/128000) (225941/512000) :=
  checkedBoxAt 3515 3751 (by decide +kernel) (by decide +kernel) Box.leaf_084

private theorem range_973 : CheckedRange (225941/512000) (22643/51200) :=
  checkedBoxAt 3517 3751 (by decide +kernel) (by decide +kernel) Box.leaf_085

private theorem range_486 : CheckedRange (56363/128000) (22643/51200) :=
  checkedSplit (m := (225941/512000)) (by decide +kernel) range_972 range_973

private theorem range_974 : CheckedRange (22643/51200) (226919/512000) :=
  checkedBoxAt 3519 3749 (by decide +kernel) (by decide +kernel) Box.leaf_086

private theorem range_975 : CheckedRange (226919/512000) (14213/32000) :=
  checkedBoxAt 3523 3747 (by decide +kernel) (by decide +kernel) Box.leaf_087

private theorem range_487 : CheckedRange (22643/51200) (14213/32000) :=
  checkedSplit (m := (226919/512000)) (by decide +kernel) range_974 range_975

private theorem range_243 : CheckedRange (56363/128000) (14213/32000) :=
  checkedSplit (m := (22643/51200)) (by decide +kernel) range_486 range_487

private theorem range_121 : CheckedRange (27937/64000) (14213/32000) :=
  checkedSplit (m := (56363/128000)) (by decide +kernel) range_242 range_243

private theorem range_60 : CheckedRange (3431/8000) (14213/32000) :=
  checkedSplit (m := (27937/64000)) (by decide +kernel) range_120 range_121

private theorem range_976 : CheckedRange (14213/32000) (227897/512000) :=
  checkedBoxAt 3525 3745 (by decide +kernel) (by decide +kernel) Box.leaf_088

private theorem range_1954 : CheckedRange (227897/512000) (456283/1024000) :=
  checkedBoxAt 3527 3745 (by decide +kernel) (by decide +kernel) Box.leaf_089

private theorem range_1955 : CheckedRange (456283/1024000) (114193/256000) :=
  checkedBoxAt 3529 3745 (by decide +kernel) (by decide +kernel) Box.leaf_090

private theorem range_977 : CheckedRange (227897/512000) (114193/256000) :=
  checkedSplit (m := (456283/1024000)) (by decide +kernel) range_1954 range_1955

private theorem range_488 : CheckedRange (14213/32000) (114193/256000) :=
  checkedSplit (m := (227897/512000)) (by decide +kernel) range_976 range_977

private theorem range_1956 : CheckedRange (114193/256000) (457261/1024000) :=
  checkedBoxAt 3531 3745 (by decide +kernel) (by decide +kernel) Box.leaf_091

private theorem range_1957 : CheckedRange (457261/1024000) (1831/4096) :=
  checkedBoxAt 3531 3743 (by decide +kernel) (by decide +kernel) Box.leaf_092

private theorem range_978 : CheckedRange (114193/256000) (1831/4096) :=
  checkedSplit (m := (457261/1024000)) (by decide +kernel) range_1956 range_1957

private theorem range_1958 : CheckedRange (1831/4096) (458239/1024000) :=
  checkedBoxAt 3533 3743 (by decide +kernel) (by decide +kernel) Box.leaf_093

private theorem range_1959 : CheckedRange (458239/1024000) (57341/128000) :=
  checkedBoxAt 3533 3741 (by decide +kernel) (by decide +kernel) Box.leaf_094

private theorem range_979 : CheckedRange (1831/4096) (57341/128000) :=
  checkedSplit (m := (458239/1024000)) (by decide +kernel) range_1958 range_1959

private theorem range_489 : CheckedRange (114193/256000) (57341/128000) :=
  checkedSplit (m := (1831/4096)) (by decide +kernel) range_978 range_979

private theorem range_244 : CheckedRange (14213/32000) (57341/128000) :=
  checkedSplit (m := (114193/256000)) (by decide +kernel) range_488 range_489

private theorem range_1960 : CheckedRange (57341/128000) (459217/1024000) :=
  checkedBoxAt 3535 3741 (by decide +kernel) (by decide +kernel) Box.leaf_095

private theorem range_1961 : CheckedRange (459217/1024000) (229853/512000) :=
  checkedBoxAt 3535 3741 (by decide +kernel) (by decide +kernel) Box.leaf_096

private theorem range_980 : CheckedRange (57341/128000) (229853/512000) :=
  checkedSplit (m := (459217/1024000)) (by decide +kernel) range_1960 range_1961

private theorem range_1962 : CheckedRange (229853/512000) (92039/204800) :=
  checkedBoxAt 3537 3739 (by decide +kernel) (by decide +kernel) Box.leaf_097

private theorem range_1963 : CheckedRange (92039/204800) (115171/256000) :=
  checkedBoxAt 3537 3739 (by decide +kernel) (by decide +kernel) Box.leaf_098

private theorem range_981 : CheckedRange (229853/512000) (115171/256000) :=
  checkedSplit (m := (92039/204800)) (by decide +kernel) range_1962 range_1963

private theorem range_490 : CheckedRange (57341/128000) (115171/256000) :=
  checkedSplit (m := (229853/512000)) (by decide +kernel) range_980 range_981

private theorem range_1964 : CheckedRange (115171/256000) (461173/1024000) :=
  checkedBoxAt 3539 3737 (by decide +kernel) (by decide +kernel) Box.leaf_099

private theorem range_1965 : CheckedRange (461173/1024000) (230831/512000) :=
  checkedBoxAt 3539 3737 (by decide +kernel) (by decide +kernel) Box.leaf_100

private theorem range_982 : CheckedRange (115171/256000) (230831/512000) :=
  checkedSplit (m := (461173/1024000)) (by decide +kernel) range_1964 range_1965

private theorem range_1966 : CheckedRange (230831/512000) (462151/1024000) :=
  checkedBoxAt 3541 3737 (by decide +kernel) (by decide +kernel) Box.leaf_101

private theorem range_1967 : CheckedRange (462151/1024000) (5783/12800) :=
  checkedBoxAt 3543 3735 (by decide +kernel) (by decide +kernel) Box.leaf_102

private theorem range_983 : CheckedRange (230831/512000) (5783/12800) :=
  checkedSplit (m := (462151/1024000)) (by decide +kernel) range_1966 range_1967

private theorem range_491 : CheckedRange (115171/256000) (5783/12800) :=
  checkedSplit (m := (230831/512000)) (by decide +kernel) range_982 range_983

private theorem range_245 : CheckedRange (57341/128000) (5783/12800) :=
  checkedSplit (m := (115171/256000)) (by decide +kernel) range_490 range_491

private theorem range_122 : CheckedRange (14213/32000) (5783/12800) :=
  checkedSplit (m := (57341/128000)) (by decide +kernel) range_244 range_245

private theorem range_1968 : CheckedRange (5783/12800) (463129/1024000) :=
  checkedBoxAt 3543 3735 (by decide +kernel) (by decide +kernel) Box.leaf_103

private theorem range_1969 : CheckedRange (463129/1024000) (231809/512000) :=
  checkedBoxAt 3545 3733 (by decide +kernel) (by decide +kernel) Box.leaf_104

private theorem range_984 : CheckedRange (5783/12800) (231809/512000) :=
  checkedSplit (m := (463129/1024000)) (by decide +kernel) range_1968 range_1969

private theorem range_1970 : CheckedRange (231809/512000) (464107/1024000) :=
  checkedBoxAt 3545 3733 (by decide +kernel) (by decide +kernel) Box.leaf_105

private theorem range_1971 : CheckedRange (464107/1024000) (116149/256000) :=
  checkedBoxAt 3547 3731 (by decide +kernel) (by decide +kernel) Box.leaf_106

private theorem range_985 : CheckedRange (231809/512000) (116149/256000) :=
  checkedSplit (m := (464107/1024000)) (by decide +kernel) range_1970 range_1971

private theorem range_492 : CheckedRange (5783/12800) (116149/256000) :=
  checkedSplit (m := (231809/512000)) (by decide +kernel) range_984 range_985

private theorem range_1972 : CheckedRange (116149/256000) (93017/204800) :=
  checkedBoxAt 3547 3731 (by decide +kernel) (by decide +kernel) Box.leaf_107

private theorem range_1973 : CheckedRange (93017/204800) (232787/512000) :=
  checkedBoxAt 3549 3731 (by decide +kernel) (by decide +kernel) Box.leaf_108

private theorem range_986 : CheckedRange (116149/256000) (232787/512000) :=
  checkedSplit (m := (93017/204800)) (by decide +kernel) range_1972 range_1973

private theorem range_1974 : CheckedRange (232787/512000) (466063/1024000) :=
  checkedBoxAt 3549 3729 (by decide +kernel) (by decide +kernel) Box.leaf_109

private theorem range_1975 : CheckedRange (466063/1024000) (58319/128000) :=
  checkedBoxAt 3551 3729 (by decide +kernel) (by decide +kernel) Box.leaf_110

private theorem range_987 : CheckedRange (232787/512000) (58319/128000) :=
  checkedSplit (m := (466063/1024000)) (by decide +kernel) range_1974 range_1975

private theorem range_493 : CheckedRange (116149/256000) (58319/128000) :=
  checkedSplit (m := (232787/512000)) (by decide +kernel) range_986 range_987

private theorem range_246 : CheckedRange (5783/12800) (58319/128000) :=
  checkedSplit (m := (116149/256000)) (by decide +kernel) range_492 range_493

private theorem range_1976 : CheckedRange (58319/128000) (467041/1024000) :=
  checkedBoxAt 3551 3727 (by decide +kernel) (by decide +kernel) Box.leaf_111

private theorem range_1977 : CheckedRange (467041/1024000) (46753/102400) :=
  checkedBoxAt 3553 3727 (by decide +kernel) (by decide +kernel) Box.leaf_112

private theorem range_988 : CheckedRange (58319/128000) (46753/102400) :=
  checkedSplit (m := (467041/1024000)) (by decide +kernel) range_1976 range_1977

private theorem range_1978 : CheckedRange (46753/102400) (468019/1024000) :=
  checkedBoxAt 3553 3727 (by decide +kernel) (by decide +kernel) Box.leaf_113

private theorem range_1979 : CheckedRange (468019/1024000) (117127/256000) :=
  checkedBoxAt 3555 3725 (by decide +kernel) (by decide +kernel) Box.leaf_114

private theorem range_989 : CheckedRange (46753/102400) (117127/256000) :=
  checkedSplit (m := (468019/1024000)) (by decide +kernel) range_1978 range_1979

private theorem range_494 : CheckedRange (58319/128000) (117127/256000) :=
  checkedSplit (m := (46753/102400)) (by decide +kernel) range_988 range_989

private theorem range_1980 : CheckedRange (117127/256000) (468997/1024000) :=
  checkedBoxAt 3557 3725 (by decide +kernel) (by decide +kernel) Box.leaf_115

private theorem range_1981 : CheckedRange (468997/1024000) (234743/512000) :=
  checkedBoxAt 3557 3723 (by decide +kernel) (by decide +kernel) Box.leaf_116

private theorem range_990 : CheckedRange (117127/256000) (234743/512000) :=
  checkedSplit (m := (468997/1024000)) (by decide +kernel) range_1980 range_1981

private theorem range_1982 : CheckedRange (234743/512000) (18799/40960) :=
  checkedBoxAt 3559 3723 (by decide +kernel) (by decide +kernel) Box.leaf_117

private theorem range_1983 : CheckedRange (18799/40960) (7351/16000) :=
  checkedBoxAt 3559 3721 (by decide +kernel) (by decide +kernel) Box.leaf_118

private theorem range_991 : CheckedRange (234743/512000) (7351/16000) :=
  checkedSplit (m := (18799/40960)) (by decide +kernel) range_1982 range_1983

private theorem range_495 : CheckedRange (117127/256000) (7351/16000) :=
  checkedSplit (m := (234743/512000)) (by decide +kernel) range_990 range_991

private theorem range_247 : CheckedRange (58319/128000) (7351/16000) :=
  checkedSplit (m := (117127/256000)) (by decide +kernel) range_494 range_495

private theorem range_123 : CheckedRange (5783/12800) (7351/16000) :=
  checkedSplit (m := (58319/128000)) (by decide +kernel) range_246 range_247

private theorem range_61 : CheckedRange (14213/32000) (7351/16000) :=
  checkedSplit (m := (5783/12800)) (by decide +kernel) range_122 range_123

private theorem range_30 : CheckedRange (3431/8000) (7351/16000) :=
  checkedSplit (m := (14213/32000)) (by decide +kernel) range_60 range_61

private theorem range_1984 : CheckedRange (7351/16000) (470953/1024000) :=
  checkedBoxAt 3561 3721 (by decide +kernel) (by decide +kernel) Box.leaf_119

private theorem range_1985 : CheckedRange (470953/1024000) (235721/512000) :=
  checkedBoxAt 3561 3721 (by decide +kernel) (by decide +kernel) Box.leaf_120

private theorem range_992 : CheckedRange (7351/16000) (235721/512000) :=
  checkedSplit (m := (470953/1024000)) (by decide +kernel) range_1984 range_1985

private theorem range_1986 : CheckedRange (235721/512000) (471931/1024000) :=
  checkedBoxAt 3563 3719 (by decide +kernel) (by decide +kernel) Box.leaf_121

private theorem range_1987 : CheckedRange (471931/1024000) (23621/51200) :=
  checkedBoxAt 3563 3719 (by decide +kernel) (by decide +kernel) Box.leaf_122

private theorem range_993 : CheckedRange (235721/512000) (23621/51200) :=
  checkedSplit (m := (471931/1024000)) (by decide +kernel) range_1986 range_1987

private theorem range_496 : CheckedRange (7351/16000) (23621/51200) :=
  checkedSplit (m := (235721/512000)) (by decide +kernel) range_992 range_993

private theorem range_1988 : CheckedRange (23621/51200) (472909/1024000) :=
  checkedBoxAt 3565 3717 (by decide +kernel) (by decide +kernel) Box.leaf_123

private theorem range_3978 : CheckedRange (472909/1024000) (946307/2048000) :=
  checkedBoxAt 3567 3717 (by decide +kernel) (by decide +kernel) Box.leaf_124

private theorem range_3979 : CheckedRange (946307/2048000) (236699/512000) :=
  checkedBoxAt 3567 3717 (by decide +kernel) (by decide +kernel) Box.leaf_125

private theorem range_1989 : CheckedRange (472909/1024000) (236699/512000) :=
  checkedSplit (m := (946307/2048000)) (by decide +kernel) range_3978 range_3979

private theorem range_994 : CheckedRange (23621/51200) (236699/512000) :=
  checkedSplit (m := (472909/1024000)) (by decide +kernel) range_1988 range_1989

private theorem range_3980 : CheckedRange (236699/512000) (189457/409600) :=
  checkedBoxAt 3567 3717 (by decide +kernel) (by decide +kernel) Box.leaf_126

private theorem range_3981 : CheckedRange (189457/409600) (473887/1024000) :=
  checkedBoxAt 3567 3717 (by decide +kernel) (by decide +kernel) Box.leaf_127

private theorem range_1990 : CheckedRange (236699/512000) (473887/1024000) :=
  checkedSplit (m := (189457/409600)) (by decide +kernel) range_3980 range_3981

private theorem range_3982 : CheckedRange (473887/1024000) (948263/2048000) :=
  checkedBoxAt 3569 3717 (by decide +kernel) (by decide +kernel) Box.leaf_128

private theorem range_3983 : CheckedRange (948263/2048000) (59297/128000) :=
  checkedBoxAt 3569 3715 (by decide +kernel) (by decide +kernel) Box.leaf_129

private theorem range_1991 : CheckedRange (473887/1024000) (59297/128000) :=
  checkedSplit (m := (948263/2048000)) (by decide +kernel) range_3982 range_3983

private theorem range_995 : CheckedRange (236699/512000) (59297/128000) :=
  checkedSplit (m := (473887/1024000)) (by decide +kernel) range_1990 range_1991

private theorem range_497 : CheckedRange (23621/51200) (59297/128000) :=
  checkedSplit (m := (236699/512000)) (by decide +kernel) range_994 range_995

private theorem range_248 : CheckedRange (7351/16000) (59297/128000) :=
  checkedSplit (m := (23621/51200)) (by decide +kernel) range_496 range_497

private theorem range_3984 : CheckedRange (59297/128000) (949241/2048000) :=
  checkedBoxAt 3569 3715 (by decide +kernel) (by decide +kernel) Box.leaf_130

private theorem range_3985 : CheckedRange (949241/2048000) (94973/204800) :=
  checkedBoxAt 3569 3715 (by decide +kernel) (by decide +kernel) Box.leaf_131

private theorem range_1992 : CheckedRange (59297/128000) (94973/204800) :=
  checkedSplit (m := (949241/2048000)) (by decide +kernel) range_3984 range_3985

private theorem range_3986 : CheckedRange (94973/204800) (950219/2048000) :=
  checkedBoxAt 3571 3715 (by decide +kernel) (by decide +kernel) Box.leaf_132

private theorem range_3987 : CheckedRange (950219/2048000) (237677/512000) :=
  checkedBoxAt 3571 3713 (by decide +kernel) (by decide +kernel) Box.leaf_133

private theorem range_1993 : CheckedRange (94973/204800) (237677/512000) :=
  checkedSplit (m := (950219/2048000)) (by decide +kernel) range_3986 range_3987

private theorem range_996 : CheckedRange (59297/128000) (237677/512000) :=
  checkedSplit (m := (94973/204800)) (by decide +kernel) range_1992 range_1993

private theorem range_3988 : CheckedRange (237677/512000) (951197/2048000) :=
  checkedBoxAt 3571 3713 (by decide +kernel) (by decide +kernel) Box.leaf_134

private theorem range_3989 : CheckedRange (951197/2048000) (475843/1024000) :=
  checkedBoxAt 3573 3713 (by decide +kernel) (by decide +kernel) Box.leaf_135

private theorem range_1994 : CheckedRange (237677/512000) (475843/1024000) :=
  checkedSplit (m := (951197/2048000)) (by decide +kernel) range_3988 range_3989

private theorem range_3990 : CheckedRange (475843/1024000) (38087/81920) :=
  checkedBoxAt 3573 3713 (by decide +kernel) (by decide +kernel) Box.leaf_136

private theorem range_3991 : CheckedRange (38087/81920) (119083/256000) :=
  checkedBoxAt 3573 3713 (by decide +kernel) (by decide +kernel) Box.leaf_137

private theorem range_1995 : CheckedRange (475843/1024000) (119083/256000) :=
  checkedSplit (m := (38087/81920)) (by decide +kernel) range_3990 range_3991

private theorem range_997 : CheckedRange (237677/512000) (119083/256000) :=
  checkedSplit (m := (475843/1024000)) (by decide +kernel) range_1994 range_1995

private theorem range_498 : CheckedRange (59297/128000) (119083/256000) :=
  checkedSplit (m := (237677/512000)) (by decide +kernel) range_996 range_997

private theorem range_3992 : CheckedRange (119083/256000) (953153/2048000) :=
  checkedBoxAt 3573 3711 (by decide +kernel) (by decide +kernel) Box.leaf_138

private theorem range_3993 : CheckedRange (953153/2048000) (476821/1024000) :=
  checkedBoxAt 3575 3711 (by decide +kernel) (by decide +kernel) Box.leaf_139

private theorem range_1996 : CheckedRange (119083/256000) (476821/1024000) :=
  checkedSplit (m := (953153/2048000)) (by decide +kernel) range_3992 range_3993

private theorem range_3994 : CheckedRange (476821/1024000) (954131/2048000) :=
  checkedBoxAt 3575 3711 (by decide +kernel) (by decide +kernel) Box.leaf_140

private theorem range_3995 : CheckedRange (954131/2048000) (47731/102400) :=
  checkedBoxAt 3575 3711 (by decide +kernel) (by decide +kernel) Box.leaf_141

private theorem range_1997 : CheckedRange (476821/1024000) (47731/102400) :=
  checkedSplit (m := (954131/2048000)) (by decide +kernel) range_3994 range_3995

private theorem range_998 : CheckedRange (119083/256000) (47731/102400) :=
  checkedSplit (m := (476821/1024000)) (by decide +kernel) range_1996 range_1997

private theorem range_3996 : CheckedRange (47731/102400) (955109/2048000) :=
  checkedBoxAt 3575 3711 (by decide +kernel) (by decide +kernel) Box.leaf_142

private theorem range_3997 : CheckedRange (955109/2048000) (477799/1024000) :=
  checkedBoxAt 3577 3709 (by decide +kernel) (by decide +kernel) Box.leaf_143

private theorem range_1998 : CheckedRange (47731/102400) (477799/1024000) :=
  checkedSplit (m := (955109/2048000)) (by decide +kernel) range_3996 range_3997

private theorem range_3998 : CheckedRange (477799/1024000) (956087/2048000) :=
  checkedBoxAt 3577 3709 (by decide +kernel) (by decide +kernel) Box.leaf_144

private theorem range_3999 : CheckedRange (956087/2048000) (29893/64000) :=
  checkedBoxAt 3577 3709 (by decide +kernel) (by decide +kernel) Box.leaf_145

private theorem range_1999 : CheckedRange (477799/1024000) (29893/64000) :=
  checkedSplit (m := (956087/2048000)) (by decide +kernel) range_3998 range_3999

private theorem range_999 : CheckedRange (47731/102400) (29893/64000) :=
  checkedSplit (m := (477799/1024000)) (by decide +kernel) range_1998 range_1999

private theorem range_499 : CheckedRange (119083/256000) (29893/64000) :=
  checkedSplit (m := (47731/102400)) (by decide +kernel) range_998 range_999

private theorem range_249 : CheckedRange (59297/128000) (29893/64000) :=
  checkedSplit (m := (119083/256000)) (by decide +kernel) range_498 range_499

private theorem range_124 : CheckedRange (7351/16000) (29893/64000) :=
  checkedSplit (m := (59297/128000)) (by decide +kernel) range_248 range_249

private theorem range_4000 : CheckedRange (29893/64000) (191413/409600) :=
  checkedBoxAt 3577 3709 (by decide +kernel) (by decide +kernel) Box.leaf_146

private theorem range_4001 : CheckedRange (191413/409600) (478777/1024000) :=
  checkedBoxAt 3579 3707 (by decide +kernel) (by decide +kernel) Box.leaf_147

private theorem range_2000 : CheckedRange (29893/64000) (478777/1024000) :=
  checkedSplit (m := (191413/409600)) (by decide +kernel) range_4000 range_4001

private theorem range_4002 : CheckedRange (478777/1024000) (958043/2048000) :=
  checkedBoxAt 3579 3707 (by decide +kernel) (by decide +kernel) Box.leaf_148

private theorem range_4003 : CheckedRange (958043/2048000) (239633/512000) :=
  checkedBoxAt 3579 3707 (by decide +kernel) (by decide +kernel) Box.leaf_149

private theorem range_2001 : CheckedRange (478777/1024000) (239633/512000) :=
  checkedSplit (m := (958043/2048000)) (by decide +kernel) range_4002 range_4003

private theorem range_1000 : CheckedRange (29893/64000) (239633/512000) :=
  checkedSplit (m := (478777/1024000)) (by decide +kernel) range_2000 range_2001

private theorem range_4004 : CheckedRange (239633/512000) (959021/2048000) :=
  checkedBoxAt 3579 3707 (by decide +kernel) (by decide +kernel) Box.leaf_150

private theorem range_4005 : CheckedRange (959021/2048000) (95951/204800) :=
  checkedBoxAt 3581 3707 (by decide +kernel) (by decide +kernel) Box.leaf_151

private theorem range_2002 : CheckedRange (239633/512000) (95951/204800) :=
  checkedSplit (m := (959021/2048000)) (by decide +kernel) range_4004 range_4005

private theorem range_4006 : CheckedRange (95951/204800) (959999/2048000) :=
  checkedBoxAt 3581 3705 (by decide +kernel) (by decide +kernel) Box.leaf_152

private theorem range_4007 : CheckedRange (959999/2048000) (120061/256000) :=
  checkedBoxAt 3581 3705 (by decide +kernel) (by decide +kernel) Box.leaf_153

private theorem range_2003 : CheckedRange (95951/204800) (120061/256000) :=
  checkedSplit (m := (959999/2048000)) (by decide +kernel) range_4006 range_4007

private theorem range_1001 : CheckedRange (239633/512000) (120061/256000) :=
  checkedSplit (m := (95951/204800)) (by decide +kernel) range_2002 range_2003

private theorem range_500 : CheckedRange (29893/64000) (120061/256000) :=
  checkedSplit (m := (239633/512000)) (by decide +kernel) range_1000 range_1001

private theorem range_4008 : CheckedRange (120061/256000) (960977/2048000) :=
  checkedBoxAt 3581 3705 (by decide +kernel) (by decide +kernel) Box.leaf_154

private theorem range_4009 : CheckedRange (960977/2048000) (480733/1024000) :=
  checkedBoxAt 3583 3705 (by decide +kernel) (by decide +kernel) Box.leaf_155

private theorem range_2004 : CheckedRange (120061/256000) (480733/1024000) :=
  checkedSplit (m := (960977/2048000)) (by decide +kernel) range_4008 range_4009

private theorem range_4010 : CheckedRange (480733/1024000) (192391/409600) :=
  checkedBoxAt 3583 3705 (by decide +kernel) (by decide +kernel) Box.leaf_156

private theorem range_4011 : CheckedRange (192391/409600) (240611/512000) :=
  checkedBoxAt 3583 3703 (by decide +kernel) (by decide +kernel) Box.leaf_157

private theorem range_2005 : CheckedRange (480733/1024000) (240611/512000) :=
  checkedSplit (m := (192391/409600)) (by decide +kernel) range_4010 range_4011

private theorem range_1002 : CheckedRange (120061/256000) (240611/512000) :=
  checkedSplit (m := (480733/1024000)) (by decide +kernel) range_2004 range_2005

private theorem range_4012 : CheckedRange (240611/512000) (962933/2048000) :=
  checkedBoxAt 3583 3703 (by decide +kernel) (by decide +kernel) Box.leaf_158

private theorem range_4013 : CheckedRange (962933/2048000) (481711/1024000) :=
  checkedBoxAt 3585 3703 (by decide +kernel) (by decide +kernel) Box.leaf_159

private theorem range_2006 : CheckedRange (240611/512000) (481711/1024000) :=
  checkedSplit (m := (962933/2048000)) (by decide +kernel) range_4012 range_4013

private theorem range_4014 : CheckedRange (481711/1024000) (963911/2048000) :=
  checkedBoxAt 3585 3703 (by decide +kernel) (by decide +kernel) Box.leaf_160

private theorem range_4015 : CheckedRange (963911/2048000) (2411/5120) :=
  checkedBoxAt 3585 3701 (by decide +kernel) (by decide +kernel) Box.leaf_161

private theorem range_2007 : CheckedRange (481711/1024000) (2411/5120) :=
  checkedSplit (m := (963911/2048000)) (by decide +kernel) range_4014 range_4015

private theorem range_1003 : CheckedRange (240611/512000) (2411/5120) :=
  checkedSplit (m := (481711/1024000)) (by decide +kernel) range_2006 range_2007

private theorem range_501 : CheckedRange (120061/256000) (2411/5120) :=
  checkedSplit (m := (240611/512000)) (by decide +kernel) range_1002 range_1003

private theorem range_250 : CheckedRange (29893/64000) (2411/5120) :=
  checkedSplit (m := (120061/256000)) (by decide +kernel) range_500 range_501

private theorem range_4016 : CheckedRange (2411/5120) (964889/2048000) :=
  checkedBoxAt 3587 3701 (by decide +kernel) (by decide +kernel) Box.leaf_162

private theorem range_4017 : CheckedRange (964889/2048000) (482689/1024000) :=
  checkedBoxAt 3587 3701 (by decide +kernel) (by decide +kernel) Box.leaf_163

private theorem range_2008 : CheckedRange (2411/5120) (482689/1024000) :=
  checkedSplit (m := (964889/2048000)) (by decide +kernel) range_4016 range_4017

private theorem range_4018 : CheckedRange (482689/1024000) (965867/2048000) :=
  checkedBoxAt 3587 3701 (by decide +kernel) (by decide +kernel) Box.leaf_164

private theorem range_4019 : CheckedRange (965867/2048000) (241589/512000) :=
  checkedBoxAt 3587 3701 (by decide +kernel) (by decide +kernel) Box.leaf_165

private theorem range_2009 : CheckedRange (482689/1024000) (241589/512000) :=
  checkedSplit (m := (965867/2048000)) (by decide +kernel) range_4018 range_4019

private theorem range_1004 : CheckedRange (2411/5120) (241589/512000) :=
  checkedSplit (m := (482689/1024000)) (by decide +kernel) range_2008 range_2009

private theorem range_4020 : CheckedRange (241589/512000) (193369/409600) :=
  checkedBoxAt 3589 3699 (by decide +kernel) (by decide +kernel) Box.leaf_166

private theorem range_4021 : CheckedRange (193369/409600) (483667/1024000) :=
  checkedBoxAt 3589 3699 (by decide +kernel) (by decide +kernel) Box.leaf_167

private theorem range_2010 : CheckedRange (241589/512000) (483667/1024000) :=
  checkedSplit (m := (193369/409600)) (by decide +kernel) range_4020 range_4021

private theorem range_4022 : CheckedRange (483667/1024000) (967823/2048000) :=
  checkedBoxAt 3589 3699 (by decide +kernel) (by decide +kernel) Box.leaf_168

private theorem range_4023 : CheckedRange (967823/2048000) (121039/256000) :=
  checkedBoxAt 3589 3699 (by decide +kernel) (by decide +kernel) Box.leaf_169

private theorem range_2011 : CheckedRange (483667/1024000) (121039/256000) :=
  checkedSplit (m := (967823/2048000)) (by decide +kernel) range_4022 range_4023

private theorem range_1005 : CheckedRange (241589/512000) (121039/256000) :=
  checkedSplit (m := (483667/1024000)) (by decide +kernel) range_2010 range_2011

private theorem range_502 : CheckedRange (2411/5120) (121039/256000) :=
  checkedSplit (m := (241589/512000)) (by decide +kernel) range_1004 range_1005

private theorem range_4024 : CheckedRange (121039/256000) (968801/2048000) :=
  checkedBoxAt 3591 3697 (by decide +kernel) (by decide +kernel) Box.leaf_170

private theorem range_4025 : CheckedRange (968801/2048000) (96929/204800) :=
  checkedBoxAt 3591 3697 (by decide +kernel) (by decide +kernel) Box.leaf_171

private theorem range_2012 : CheckedRange (121039/256000) (96929/204800) :=
  checkedSplit (m := (968801/2048000)) (by decide +kernel) range_4024 range_4025

private theorem range_8052 : CheckedRange (96929/204800) (1939069/4096000) :=
  checkedBoxAt 3591 3697 (by decide +kernel) (by decide +kernel) Box.leaf_172

private theorem range_8053 : CheckedRange (1939069/4096000) (969779/2048000) :=
  checkedBoxAt 3591 3697 (by decide +kernel) (by decide +kernel) Box.leaf_173

private theorem range_4026 : CheckedRange (96929/204800) (969779/2048000) :=
  checkedSplit (m := (1939069/4096000)) (by decide +kernel) range_8052 range_8053

private theorem range_8054 : CheckedRange (969779/2048000) (1940047/4096000) :=
  checkedBoxAt 3593 3697 (by decide +kernel) (by decide +kernel) Box.leaf_174

private theorem range_8055 : CheckedRange (1940047/4096000) (242567/512000) :=
  checkedBoxAt 3593 3697 (by decide +kernel) (by decide +kernel) Box.leaf_175

private theorem range_4027 : CheckedRange (969779/2048000) (242567/512000) :=
  checkedSplit (m := (1940047/4096000)) (by decide +kernel) range_8054 range_8055

private theorem range_2013 : CheckedRange (96929/204800) (242567/512000) :=
  checkedSplit (m := (969779/2048000)) (by decide +kernel) range_4026 range_4027

private theorem range_1006 : CheckedRange (121039/256000) (242567/512000) :=
  checkedSplit (m := (96929/204800)) (by decide +kernel) range_2012 range_2013

private theorem range_8056 : CheckedRange (242567/512000) (77641/163840) :=
  checkedBoxAt 3593 3697 (by decide +kernel) (by decide +kernel) Box.leaf_176

private theorem range_8057 : CheckedRange (77641/163840) (970757/2048000) :=
  checkedBoxAt 3593 3697 (by decide +kernel) (by decide +kernel) Box.leaf_177

private theorem range_4028 : CheckedRange (242567/512000) (970757/2048000) :=
  checkedSplit (m := (77641/163840)) (by decide +kernel) range_8056 range_8057

private theorem range_8058 : CheckedRange (970757/2048000) (1942003/4096000) :=
  checkedBoxAt 3593 3697 (by decide +kernel) (by decide +kernel) Box.leaf_178

private theorem range_8059 : CheckedRange (1942003/4096000) (485623/1024000) :=
  checkedBoxAt 3593 3697 (by decide +kernel) (by decide +kernel) Box.leaf_179

private theorem range_4029 : CheckedRange (970757/2048000) (485623/1024000) :=
  checkedSplit (m := (1942003/4096000)) (by decide +kernel) range_8058 range_8059

private theorem range_2014 : CheckedRange (242567/512000) (485623/1024000) :=
  checkedSplit (m := (970757/2048000)) (by decide +kernel) range_4028 range_4029

private theorem range_8060 : CheckedRange (485623/1024000) (1942981/4096000) :=
  checkedBoxAt 3593 3695 (by decide +kernel) (by decide +kernel) Box.leaf_180

private theorem range_8061 : CheckedRange (1942981/4096000) (194347/409600) :=
  checkedBoxAt 3593 3695 (by decide +kernel) (by decide +kernel) Box.leaf_181

private theorem range_4030 : CheckedRange (485623/1024000) (194347/409600) :=
  checkedSplit (m := (1942981/4096000)) (by decide +kernel) range_8060 range_8061

private theorem range_8062 : CheckedRange (194347/409600) (1943959/4096000) :=
  checkedBoxAt 3595 3695 (by decide +kernel) (by decide +kernel) Box.leaf_182

private theorem range_8063 : CheckedRange (1943959/4096000) (15191/32000) :=
  checkedBoxAt 3595 3695 (by decide +kernel) (by decide +kernel) Box.leaf_183

private theorem range_4031 : CheckedRange (194347/409600) (15191/32000) :=
  checkedSplit (m := (1943959/4096000)) (by decide +kernel) range_8062 range_8063

private theorem range_2015 : CheckedRange (485623/1024000) (15191/32000) :=
  checkedSplit (m := (194347/409600)) (by decide +kernel) range_4030 range_4031

private theorem range_1007 : CheckedRange (242567/512000) (15191/32000) :=
  checkedSplit (m := (485623/1024000)) (by decide +kernel) range_2014 range_2015

private theorem range_503 : CheckedRange (121039/256000) (15191/32000) :=
  checkedSplit (m := (242567/512000)) (by decide +kernel) range_1006 range_1007

private theorem range_251 : CheckedRange (2411/5120) (15191/32000) :=
  checkedSplit (m := (121039/256000)) (by decide +kernel) range_502 range_503

private theorem range_125 : CheckedRange (29893/64000) (15191/32000) :=
  checkedSplit (m := (2411/5120)) (by decide +kernel) range_250 range_251

private theorem range_62 : CheckedRange (7351/16000) (15191/32000) :=
  checkedSplit (m := (29893/64000)) (by decide +kernel) range_124 range_125

private theorem range_8064 : CheckedRange (15191/32000) (1944937/4096000) :=
  checkedBoxAt 3595 3695 (by decide +kernel) (by decide +kernel) Box.leaf_184

private theorem range_8065 : CheckedRange (1944937/4096000) (972713/2048000) :=
  checkedBoxAt 3595 3695 (by decide +kernel) (by decide +kernel) Box.leaf_185

private theorem range_4032 : CheckedRange (15191/32000) (972713/2048000) :=
  checkedSplit (m := (1944937/4096000)) (by decide +kernel) range_8064 range_8065

private theorem range_8066 : CheckedRange (972713/2048000) (389183/819200) :=
  checkedBoxAt 3595 3695 (by decide +kernel) (by decide +kernel) Box.leaf_186

private theorem range_8067 : CheckedRange (389183/819200) (486601/1024000) :=
  checkedBoxAt 3595 3695 (by decide +kernel) (by decide +kernel) Box.leaf_187

private theorem range_4033 : CheckedRange (972713/2048000) (486601/1024000) :=
  checkedSplit (m := (389183/819200)) (by decide +kernel) range_8066 range_8067

private theorem range_2016 : CheckedRange (15191/32000) (486601/1024000) :=
  checkedSplit (m := (972713/2048000)) (by decide +kernel) range_4032 range_4033

private theorem range_8068 : CheckedRange (486601/1024000) (1946893/4096000) :=
  checkedBoxAt 3595 3695 (by decide +kernel) (by decide +kernel) Box.leaf_188

private theorem range_8069 : CheckedRange (1946893/4096000) (973691/2048000) :=
  checkedBoxAt 3595 3693 (by decide +kernel) (by decide +kernel) Box.leaf_189

private theorem range_4034 : CheckedRange (486601/1024000) (973691/2048000) :=
  checkedSplit (m := (1946893/4096000)) (by decide +kernel) range_8068 range_8069

private theorem range_8070 : CheckedRange (973691/2048000) (1947871/4096000) :=
  checkedBoxAt 3597 3693 (by decide +kernel) (by decide +kernel) Box.leaf_190

private theorem range_8071 : CheckedRange (1947871/4096000) (48709/102400) :=
  checkedBoxAt 3597 3693 (by decide +kernel) (by decide +kernel) Box.leaf_191

private theorem range_4035 : CheckedRange (973691/2048000) (48709/102400) :=
  checkedSplit (m := (1947871/4096000)) (by decide +kernel) range_8070 range_8071

private theorem range_2017 : CheckedRange (486601/1024000) (48709/102400) :=
  checkedSplit (m := (973691/2048000)) (by decide +kernel) range_4034 range_4035

private theorem range_1008 : CheckedRange (15191/32000) (48709/102400) :=
  checkedSplit (m := (486601/1024000)) (by decide +kernel) range_2016 range_2017

private theorem range_8072 : CheckedRange (48709/102400) (1948849/4096000) :=
  checkedBoxAt 3597 3693 (by decide +kernel) (by decide +kernel) Box.leaf_192

private theorem range_8073 : CheckedRange (1948849/4096000) (974669/2048000) :=
  checkedBoxAt 3597 3693 (by decide +kernel) (by decide +kernel) Box.leaf_193

private theorem range_4036 : CheckedRange (48709/102400) (974669/2048000) :=
  checkedSplit (m := (1948849/4096000)) (by decide +kernel) range_8072 range_8073

private theorem range_8074 : CheckedRange (974669/2048000) (1949827/4096000) :=
  checkedBoxAt 3597 3693 (by decide +kernel) (by decide +kernel) Box.leaf_194

private theorem range_8075 : CheckedRange (1949827/4096000) (487579/1024000) :=
  checkedBoxAt 3597 3693 (by decide +kernel) (by decide +kernel) Box.leaf_195

private theorem range_4037 : CheckedRange (974669/2048000) (487579/1024000) :=
  checkedSplit (m := (1949827/4096000)) (by decide +kernel) range_8074 range_8075

private theorem range_2018 : CheckedRange (48709/102400) (487579/1024000) :=
  checkedSplit (m := (974669/2048000)) (by decide +kernel) range_4036 range_4037

private theorem range_8076 : CheckedRange (487579/1024000) (390161/819200) :=
  checkedBoxAt 3597 3693 (by decide +kernel) (by decide +kernel) Box.leaf_196

private theorem range_8077 : CheckedRange (390161/819200) (975647/2048000) :=
  checkedBoxAt 3597 3693 (by decide +kernel) (by decide +kernel) Box.leaf_197

private theorem range_4038 : CheckedRange (487579/1024000) (975647/2048000) :=
  checkedSplit (m := (390161/819200)) (by decide +kernel) range_8076 range_8077

private theorem range_8078 : CheckedRange (975647/2048000) (1951783/4096000) :=
  checkedBoxAt 3599 3691 (by decide +kernel) (by decide +kernel) Box.leaf_198

private theorem range_8079 : CheckedRange (1951783/4096000) (122017/256000) :=
  checkedBoxAt 3599 3691 (by decide +kernel) (by decide +kernel) Box.leaf_199

private theorem range_4039 : CheckedRange (975647/2048000) (122017/256000) :=
  checkedSplit (m := (1951783/4096000)) (by decide +kernel) range_8078 range_8079

private theorem range_2019 : CheckedRange (487579/1024000) (122017/256000) :=
  checkedSplit (m := (975647/2048000)) (by decide +kernel) range_4038 range_4039

private theorem range_1009 : CheckedRange (48709/102400) (122017/256000) :=
  checkedSplit (m := (487579/1024000)) (by decide +kernel) range_2018 range_2019

private theorem range_504 : CheckedRange (15191/32000) (122017/256000) :=
  checkedSplit (m := (48709/102400)) (by decide +kernel) range_1008 range_1009

private theorem range_8080 : CheckedRange (122017/256000) (1952761/4096000) :=
  checkedBoxAt 3599 3691 (by decide +kernel) (by decide +kernel) Box.leaf_200

private theorem range_8081 : CheckedRange (1952761/4096000) (7813/16384) :=
  checkedBoxAt 3599 3691 (by decide +kernel) (by decide +kernel) Box.leaf_201

private theorem range_4040 : CheckedRange (122017/256000) (7813/16384) :=
  checkedSplit (m := (1952761/4096000)) (by decide +kernel) range_8080 range_8081

private theorem range_8082 : CheckedRange (7813/16384) (1953739/4096000) :=
  checkedBoxAt 3599 3691 (by decide +kernel) (by decide +kernel) Box.leaf_202

private theorem range_8083 : CheckedRange (1953739/4096000) (488557/1024000) :=
  checkedBoxAt 3599 3691 (by decide +kernel) (by decide +kernel) Box.leaf_203

private theorem range_4041 : CheckedRange (7813/16384) (488557/1024000) :=
  checkedSplit (m := (1953739/4096000)) (by decide +kernel) range_8082 range_8083

private theorem range_2020 : CheckedRange (122017/256000) (488557/1024000) :=
  checkedSplit (m := (7813/16384)) (by decide +kernel) range_4040 range_4041

private theorem range_8084 : CheckedRange (488557/1024000) (1954717/4096000) :=
  checkedBoxAt 3599 3691 (by decide +kernel) (by decide +kernel) Box.leaf_204

private theorem range_8085 : CheckedRange (1954717/4096000) (977603/2048000) :=
  checkedBoxAt 3599 3691 (by decide +kernel) (by decide +kernel) Box.leaf_205

private theorem range_4042 : CheckedRange (488557/1024000) (977603/2048000) :=
  checkedSplit (m := (1954717/4096000)) (by decide +kernel) range_8084 range_8085

private theorem range_8086 : CheckedRange (977603/2048000) (391139/819200) :=
  checkedBoxAt 3601 3691 (by decide +kernel) (by decide +kernel) Box.leaf_206

private theorem range_8087 : CheckedRange (391139/819200) (244523/512000) :=
  checkedBoxAt 3601 3689 (by decide +kernel) (by decide +kernel) Box.leaf_207

private theorem range_4043 : CheckedRange (977603/2048000) (244523/512000) :=
  checkedSplit (m := (391139/819200)) (by decide +kernel) range_8086 range_8087

private theorem range_2021 : CheckedRange (488557/1024000) (244523/512000) :=
  checkedSplit (m := (977603/2048000)) (by decide +kernel) range_4042 range_4043

private theorem range_1010 : CheckedRange (122017/256000) (244523/512000) :=
  checkedSplit (m := (488557/1024000)) (by decide +kernel) range_2020 range_2021

private theorem range_8088 : CheckedRange (244523/512000) (1956673/4096000) :=
  checkedBoxAt 3601 3689 (by decide +kernel) (by decide +kernel) Box.leaf_208

private theorem range_8089 : CheckedRange (1956673/4096000) (978581/2048000) :=
  checkedBoxAt 3601 3689 (by decide +kernel) (by decide +kernel) Box.leaf_209

private theorem range_4044 : CheckedRange (244523/512000) (978581/2048000) :=
  checkedSplit (m := (1956673/4096000)) (by decide +kernel) range_8088 range_8089

private theorem range_8090 : CheckedRange (978581/2048000) (1957651/4096000) :=
  checkedBoxAt 3601 3689 (by decide +kernel) (by decide +kernel) Box.leaf_210

private theorem range_8091 : CheckedRange (1957651/4096000) (97907/204800) :=
  checkedBoxAt 3601 3689 (by decide +kernel) (by decide +kernel) Box.leaf_211

private theorem range_4045 : CheckedRange (978581/2048000) (97907/204800) :=
  checkedSplit (m := (1957651/4096000)) (by decide +kernel) range_8090 range_8091

private theorem range_2022 : CheckedRange (244523/512000) (97907/204800) :=
  checkedSplit (m := (978581/2048000)) (by decide +kernel) range_4044 range_4045

private theorem range_8092 : CheckedRange (97907/204800) (1958629/4096000) :=
  checkedBoxAt 3601 3689 (by decide +kernel) (by decide +kernel) Box.leaf_212

private theorem range_8093 : CheckedRange (1958629/4096000) (979559/2048000) :=
  checkedBoxAt 3601 3689 (by decide +kernel) (by decide +kernel) Box.leaf_213

private theorem range_4046 : CheckedRange (97907/204800) (979559/2048000) :=
  checkedSplit (m := (1958629/4096000)) (by decide +kernel) range_8092 range_8093

private theorem range_8094 : CheckedRange (979559/2048000) (1959607/4096000) :=
  checkedBoxAt 3603 3689 (by decide +kernel) (by decide +kernel) Box.leaf_214

private theorem range_8095 : CheckedRange (1959607/4096000) (61253/128000) :=
  checkedBoxAt 3603 3689 (by decide +kernel) (by decide +kernel) Box.leaf_215

private theorem range_4047 : CheckedRange (979559/2048000) (61253/128000) :=
  checkedSplit (m := (1959607/4096000)) (by decide +kernel) range_8094 range_8095

private theorem range_2023 : CheckedRange (97907/204800) (61253/128000) :=
  checkedSplit (m := (979559/2048000)) (by decide +kernel) range_4046 range_4047

private theorem range_1011 : CheckedRange (244523/512000) (61253/128000) :=
  checkedSplit (m := (97907/204800)) (by decide +kernel) range_2022 range_2023

private theorem range_505 : CheckedRange (122017/256000) (61253/128000) :=
  checkedSplit (m := (244523/512000)) (by decide +kernel) range_1010 range_1011

private theorem range_252 : CheckedRange (15191/32000) (61253/128000) :=
  checkedSplit (m := (122017/256000)) (by decide +kernel) range_504 range_505

private theorem range_8096 : CheckedRange (61253/128000) (392117/819200) :=
  checkedBoxAt 3603 3687 (by decide +kernel) (by decide +kernel) Box.leaf_216

private theorem range_8097 : CheckedRange (392117/819200) (980537/2048000) :=
  checkedBoxAt 3603 3687 (by decide +kernel) (by decide +kernel) Box.leaf_217

private theorem range_4048 : CheckedRange (61253/128000) (980537/2048000) :=
  checkedSplit (m := (392117/819200)) (by decide +kernel) range_8096 range_8097

private theorem range_8098 : CheckedRange (980537/2048000) (1961563/4096000) :=
  checkedBoxAt 3603 3687 (by decide +kernel) (by decide +kernel) Box.leaf_218

private theorem range_8099 : CheckedRange (1961563/4096000) (490513/1024000) :=
  checkedBoxAt 3603 3687 (by decide +kernel) (by decide +kernel) Box.leaf_219

private theorem range_4049 : CheckedRange (980537/2048000) (490513/1024000) :=
  checkedSplit (m := (1961563/4096000)) (by decide +kernel) range_8098 range_8099

private theorem range_2024 : CheckedRange (61253/128000) (490513/1024000) :=
  checkedSplit (m := (980537/2048000)) (by decide +kernel) range_4048 range_4049

private theorem range_8100 : CheckedRange (490513/1024000) (1962541/4096000) :=
  checkedBoxAt 3603 3687 (by decide +kernel) (by decide +kernel) Box.leaf_220

private theorem range_8101 : CheckedRange (1962541/4096000) (196303/409600) :=
  checkedBoxAt 3603 3687 (by decide +kernel) (by decide +kernel) Box.leaf_221

private theorem range_4050 : CheckedRange (490513/1024000) (196303/409600) :=
  checkedSplit (m := (1962541/4096000)) (by decide +kernel) range_8100 range_8101

private theorem range_8102 : CheckedRange (196303/409600) (1963519/4096000) :=
  checkedBoxAt 3605 3687 (by decide +kernel) (by decide +kernel) Box.leaf_222

private theorem range_8103 : CheckedRange (1963519/4096000) (245501/512000) :=
  checkedBoxAt 3605 3687 (by decide +kernel) (by decide +kernel) Box.leaf_223

private theorem range_4051 : CheckedRange (196303/409600) (245501/512000) :=
  checkedSplit (m := (1963519/4096000)) (by decide +kernel) range_8102 range_8103

private theorem range_2025 : CheckedRange (490513/1024000) (245501/512000) :=
  checkedSplit (m := (196303/409600)) (by decide +kernel) range_4050 range_4051

private theorem range_1012 : CheckedRange (61253/128000) (245501/512000) :=
  checkedSplit (m := (490513/1024000)) (by decide +kernel) range_2024 range_2025

private theorem range_8104 : CheckedRange (245501/512000) (1964497/4096000) :=
  checkedBoxAt 3605 3687 (by decide +kernel) (by decide +kernel) Box.leaf_224

private theorem range_8105 : CheckedRange (1964497/4096000) (982493/2048000) :=
  checkedBoxAt 3605 3685 (by decide +kernel) (by decide +kernel) Box.leaf_225

private theorem range_4052 : CheckedRange (245501/512000) (982493/2048000) :=
  checkedSplit (m := (1964497/4096000)) (by decide +kernel) range_8104 range_8105

private theorem range_8106 : CheckedRange (982493/2048000) (78619/163840) :=
  checkedBoxAt 3605 3685 (by decide +kernel) (by decide +kernel) Box.leaf_226

private theorem range_8107 : CheckedRange (78619/163840) (491491/1024000) :=
  checkedBoxAt 3605 3685 (by decide +kernel) (by decide +kernel) Box.leaf_227

private theorem range_4053 : CheckedRange (982493/2048000) (491491/1024000) :=
  checkedSplit (m := (78619/163840)) (by decide +kernel) range_8106 range_8107

private theorem range_2026 : CheckedRange (245501/512000) (491491/1024000) :=
  checkedSplit (m := (982493/2048000)) (by decide +kernel) range_4052 range_4053

private theorem range_8108 : CheckedRange (491491/1024000) (1966453/4096000) :=
  checkedBoxAt 3605 3685 (by decide +kernel) (by decide +kernel) Box.leaf_228

private theorem range_8109 : CheckedRange (1966453/4096000) (983471/2048000) :=
  checkedBoxAt 3605 3685 (by decide +kernel) (by decide +kernel) Box.leaf_229

private theorem range_4054 : CheckedRange (491491/1024000) (983471/2048000) :=
  checkedSplit (m := (1966453/4096000)) (by decide +kernel) range_8108 range_8109

private theorem range_8110 : CheckedRange (983471/2048000) (1967431/4096000) :=
  checkedBoxAt 3607 3685 (by decide +kernel) (by decide +kernel) Box.leaf_230

private theorem range_8111 : CheckedRange (1967431/4096000) (24599/51200) :=
  checkedBoxAt 3607 3685 (by decide +kernel) (by decide +kernel) Box.leaf_231

private theorem range_4055 : CheckedRange (983471/2048000) (24599/51200) :=
  checkedSplit (m := (1967431/4096000)) (by decide +kernel) range_8110 range_8111

private theorem range_2027 : CheckedRange (491491/1024000) (24599/51200) :=
  checkedSplit (m := (983471/2048000)) (by decide +kernel) range_4054 range_4055

private theorem range_1013 : CheckedRange (245501/512000) (24599/51200) :=
  checkedSplit (m := (491491/1024000)) (by decide +kernel) range_2026 range_2027

private theorem range_506 : CheckedRange (61253/128000) (24599/51200) :=
  checkedSplit (m := (245501/512000)) (by decide +kernel) range_1012 range_1013

private theorem range_8112 : CheckedRange (24599/51200) (1968409/4096000) :=
  checkedBoxAt 3607 3685 (by decide +kernel) (by decide +kernel) Box.leaf_232

private theorem range_8113 : CheckedRange (1968409/4096000) (984449/2048000) :=
  checkedBoxAt 3607 3685 (by decide +kernel) (by decide +kernel) Box.leaf_233

private theorem range_4056 : CheckedRange (24599/51200) (984449/2048000) :=
  checkedSplit (m := (1968409/4096000)) (by decide +kernel) range_8112 range_8113

private theorem range_8114 : CheckedRange (984449/2048000) (1969387/4096000) :=
  checkedBoxAt 3607 3683 (by decide +kernel) (by decide +kernel) Box.leaf_234

private theorem range_8115 : CheckedRange (1969387/4096000) (492469/1024000) :=
  checkedBoxAt 3607 3683 (by decide +kernel) (by decide +kernel) Box.leaf_235

private theorem range_4057 : CheckedRange (984449/2048000) (492469/1024000) :=
  checkedSplit (m := (1969387/4096000)) (by decide +kernel) range_8114 range_8115

private theorem range_2028 : CheckedRange (24599/51200) (492469/1024000) :=
  checkedSplit (m := (984449/2048000)) (by decide +kernel) range_4056 range_4057

private theorem range_8116 : CheckedRange (492469/1024000) (394073/819200) :=
  checkedBoxAt 3607 3683 (by decide +kernel) (by decide +kernel) Box.leaf_236

private theorem range_8117 : CheckedRange (394073/819200) (985427/2048000) :=
  checkedBoxAt 3607 3683 (by decide +kernel) (by decide +kernel) Box.leaf_237

private theorem range_4058 : CheckedRange (492469/1024000) (985427/2048000) :=
  checkedSplit (m := (394073/819200)) (by decide +kernel) range_8116 range_8117

private theorem range_16236 : CheckedRange (985427/2048000) (3942197/8192000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_238

private theorem range_16237 : CheckedRange (3942197/8192000) (1971343/4096000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_239

private theorem range_8118 : CheckedRange (985427/2048000) (1971343/4096000) :=
  checkedSplit (m := (3942197/8192000)) (by decide +kernel) range_16236 range_16237

private theorem range_16238 : CheckedRange (1971343/4096000) (157727/327680) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_240

private theorem range_16239 : CheckedRange (157727/327680) (246479/512000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_241

private theorem range_8119 : CheckedRange (1971343/4096000) (246479/512000) :=
  checkedSplit (m := (157727/327680)) (by decide +kernel) range_16238 range_16239

private theorem range_4059 : CheckedRange (985427/2048000) (246479/512000) :=
  checkedSplit (m := (1971343/4096000)) (by decide +kernel) range_8118 range_8119

private theorem range_2029 : CheckedRange (492469/1024000) (246479/512000) :=
  checkedSplit (m := (985427/2048000)) (by decide +kernel) range_4058 range_4059

private theorem range_1014 : CheckedRange (24599/51200) (246479/512000) :=
  checkedSplit (m := (492469/1024000)) (by decide +kernel) range_2028 range_2029

private theorem range_16240 : CheckedRange (246479/512000) (3944153/8192000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_242

private theorem range_16241 : CheckedRange (3944153/8192000) (1972321/4096000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_243

private theorem range_8120 : CheckedRange (246479/512000) (1972321/4096000) :=
  checkedSplit (m := (3944153/8192000)) (by decide +kernel) range_16240 range_16241

private theorem range_16242 : CheckedRange (1972321/4096000) (3945131/8192000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_244

private theorem range_16243 : CheckedRange (3945131/8192000) (197281/409600) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_245

private theorem range_8121 : CheckedRange (1972321/4096000) (197281/409600) :=
  checkedSplit (m := (3945131/8192000)) (by decide +kernel) range_16242 range_16243

private theorem range_4060 : CheckedRange (246479/512000) (197281/409600) :=
  checkedSplit (m := (1972321/4096000)) (by decide +kernel) range_8120 range_8121

private theorem range_16244 : CheckedRange (197281/409600) (3946109/8192000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_246

private theorem range_16245 : CheckedRange (3946109/8192000) (1973299/4096000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_247

private theorem range_8122 : CheckedRange (197281/409600) (1973299/4096000) :=
  checkedSplit (m := (3946109/8192000)) (by decide +kernel) range_16244 range_16245

private theorem range_16246 : CheckedRange (1973299/4096000) (3947087/8192000) :=
  checkedBoxAt 3609 3683 (by decide +kernel) (by decide +kernel) Box.leaf_248

private theorem range_16247 : CheckedRange (3947087/8192000) (493447/1024000) :=
  checkedBoxAt 3609 3681 (by decide +kernel) (by decide +kernel) Box.leaf_249

private theorem range_8123 : CheckedRange (1973299/4096000) (493447/1024000) :=
  checkedSplit (m := (3947087/8192000)) (by decide +kernel) range_16246 range_16247

private theorem range_4061 : CheckedRange (197281/409600) (493447/1024000) :=
  checkedSplit (m := (1973299/4096000)) (by decide +kernel) range_8122 range_8123

private theorem range_2030 : CheckedRange (246479/512000) (493447/1024000) :=
  checkedSplit (m := (197281/409600)) (by decide +kernel) range_4060 range_4061

private theorem range_16248 : CheckedRange (493447/1024000) (789613/1638400) :=
  checkedBoxAt 3609 3681 (by decide +kernel) (by decide +kernel) Box.leaf_250

private theorem range_16249 : CheckedRange (789613/1638400) (1974277/4096000) :=
  checkedBoxAt 3609 3681 (by decide +kernel) (by decide +kernel) Box.leaf_251

private theorem range_8124 : CheckedRange (493447/1024000) (1974277/4096000) :=
  checkedSplit (m := (789613/1638400)) (by decide +kernel) range_16248 range_16249

private theorem range_16250 : CheckedRange (1974277/4096000) (3949043/8192000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_252

private theorem range_16251 : CheckedRange (3949043/8192000) (987383/2048000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_253

private theorem range_8125 : CheckedRange (1974277/4096000) (987383/2048000) :=
  checkedSplit (m := (3949043/8192000)) (by decide +kernel) range_16250 range_16251

private theorem range_4062 : CheckedRange (493447/1024000) (987383/2048000) :=
  checkedSplit (m := (1974277/4096000)) (by decide +kernel) range_8124 range_8125

private theorem range_16252 : CheckedRange (987383/2048000) (3950021/8192000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_254

private theorem range_16253 : CheckedRange (3950021/8192000) (395051/819200) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_255

private theorem range_8126 : CheckedRange (987383/2048000) (395051/819200) :=
  checkedSplit (m := (3950021/8192000)) (by decide +kernel) range_16252 range_16253

private theorem range_16254 : CheckedRange (395051/819200) (3950999/8192000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_256

private theorem range_16255 : CheckedRange (3950999/8192000) (30871/64000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_257

private theorem range_8127 : CheckedRange (395051/819200) (30871/64000) :=
  checkedSplit (m := (3950999/8192000)) (by decide +kernel) range_16254 range_16255

private theorem range_4063 : CheckedRange (987383/2048000) (30871/64000) :=
  checkedSplit (m := (395051/819200)) (by decide +kernel) range_8126 range_8127

private theorem range_2031 : CheckedRange (493447/1024000) (30871/64000) :=
  checkedSplit (m := (987383/2048000)) (by decide +kernel) range_4062 range_4063

private theorem range_1015 : CheckedRange (246479/512000) (30871/64000) :=
  checkedSplit (m := (493447/1024000)) (by decide +kernel) range_2030 range_2031

private theorem range_507 : CheckedRange (24599/51200) (30871/64000) :=
  checkedSplit (m := (246479/512000)) (by decide +kernel) range_1014 range_1015

private theorem range_253 : CheckedRange (61253/128000) (30871/64000) :=
  checkedSplit (m := (24599/51200)) (by decide +kernel) range_506 range_507

private theorem range_126 : CheckedRange (15191/32000) (30871/64000) :=
  checkedSplit (m := (61253/128000)) (by decide +kernel) range_252 range_253

private theorem range_16256 : CheckedRange (30871/64000) (3951977/8192000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_258

private theorem range_16257 : CheckedRange (3951977/8192000) (1976233/4096000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_259

private theorem range_8128 : CheckedRange (30871/64000) (1976233/4096000) :=
  checkedSplit (m := (3951977/8192000)) (by decide +kernel) range_16256 range_16257

private theorem range_16258 : CheckedRange (1976233/4096000) (790591/1638400) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_260

private theorem range_16259 : CheckedRange (790591/1638400) (988361/2048000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_261

private theorem range_8129 : CheckedRange (1976233/4096000) (988361/2048000) :=
  checkedSplit (m := (790591/1638400)) (by decide +kernel) range_16258 range_16259

private theorem range_4064 : CheckedRange (30871/64000) (988361/2048000) :=
  checkedSplit (m := (1976233/4096000)) (by decide +kernel) range_8128 range_8129

private theorem range_16260 : CheckedRange (988361/2048000) (3953933/8192000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_262

private theorem range_16261 : CheckedRange (3953933/8192000) (1977211/4096000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_263

private theorem range_8130 : CheckedRange (988361/2048000) (1977211/4096000) :=
  checkedSplit (m := (3953933/8192000)) (by decide +kernel) range_16260 range_16261

private theorem range_16262 : CheckedRange (1977211/4096000) (3954911/8192000) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_264

private theorem range_16263 : CheckedRange (3954911/8192000) (19777/40960) :=
  checkedBoxAt 3611 3681 (by decide +kernel) (by decide +kernel) Box.leaf_265

private theorem range_8131 : CheckedRange (1977211/4096000) (19777/40960) :=
  checkedSplit (m := (3954911/8192000)) (by decide +kernel) range_16262 range_16263

private theorem range_4065 : CheckedRange (988361/2048000) (19777/40960) :=
  checkedSplit (m := (1977211/4096000)) (by decide +kernel) range_8130 range_8131

private theorem range_2032 : CheckedRange (30871/64000) (19777/40960) :=
  checkedSplit (m := (988361/2048000)) (by decide +kernel) range_4064 range_4065

private theorem range_16264 : CheckedRange (19777/40960) (3955889/8192000) :=
  checkedBoxAt 3611 3679 (by decide +kernel) (by decide +kernel) Box.leaf_266

private theorem range_16265 : CheckedRange (3955889/8192000) (1978189/4096000) :=
  checkedBoxAt 3611 3679 (by decide +kernel) (by decide +kernel) Box.leaf_267

private theorem range_8132 : CheckedRange (19777/40960) (1978189/4096000) :=
  checkedSplit (m := (3955889/8192000)) (by decide +kernel) range_16264 range_16265

private theorem range_16266 : CheckedRange (1978189/4096000) (3956867/8192000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_268

private theorem range_16267 : CheckedRange (3956867/8192000) (989339/2048000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_269

private theorem range_8133 : CheckedRange (1978189/4096000) (989339/2048000) :=
  checkedSplit (m := (3956867/8192000)) (by decide +kernel) range_16266 range_16267

private theorem range_4066 : CheckedRange (19777/40960) (989339/2048000) :=
  checkedSplit (m := (1978189/4096000)) (by decide +kernel) range_8132 range_8133

private theorem range_16268 : CheckedRange (989339/2048000) (791569/1638400) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_270

private theorem range_16269 : CheckedRange (791569/1638400) (1979167/4096000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_271

private theorem range_8134 : CheckedRange (989339/2048000) (1979167/4096000) :=
  checkedSplit (m := (791569/1638400)) (by decide +kernel) range_16268 range_16269

private theorem range_16270 : CheckedRange (1979167/4096000) (3958823/8192000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_272

private theorem range_16271 : CheckedRange (3958823/8192000) (247457/512000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_273

private theorem range_8135 : CheckedRange (1979167/4096000) (247457/512000) :=
  checkedSplit (m := (3958823/8192000)) (by decide +kernel) range_16270 range_16271

private theorem range_4067 : CheckedRange (989339/2048000) (247457/512000) :=
  checkedSplit (m := (1979167/4096000)) (by decide +kernel) range_8134 range_8135

private theorem range_2033 : CheckedRange (19777/40960) (247457/512000) :=
  checkedSplit (m := (989339/2048000)) (by decide +kernel) range_4066 range_4067

private theorem range_1016 : CheckedRange (30871/64000) (247457/512000) :=
  checkedSplit (m := (19777/40960)) (by decide +kernel) range_2032 range_2033

private theorem range_16272 : CheckedRange (247457/512000) (3959801/8192000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_274

private theorem range_16273 : CheckedRange (3959801/8192000) (396029/819200) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_275

private theorem range_8136 : CheckedRange (247457/512000) (396029/819200) :=
  checkedSplit (m := (3959801/8192000)) (by decide +kernel) range_16272 range_16273

private theorem range_16274 : CheckedRange (396029/819200) (3960779/8192000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_276

private theorem range_16275 : CheckedRange (3960779/8192000) (990317/2048000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_277

private theorem range_8137 : CheckedRange (396029/819200) (990317/2048000) :=
  checkedSplit (m := (3960779/8192000)) (by decide +kernel) range_16274 range_16275

private theorem range_4068 : CheckedRange (247457/512000) (990317/2048000) :=
  checkedSplit (m := (396029/819200)) (by decide +kernel) range_8136 range_8137

private theorem range_16276 : CheckedRange (990317/2048000) (3961757/8192000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_278

private theorem range_16277 : CheckedRange (3961757/8192000) (1981123/4096000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_279

private theorem range_8138 : CheckedRange (990317/2048000) (1981123/4096000) :=
  checkedSplit (m := (3961757/8192000)) (by decide +kernel) range_16276 range_16277

private theorem range_16278 : CheckedRange (1981123/4096000) (792547/1638400) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_280

private theorem range_16279 : CheckedRange (792547/1638400) (495403/1024000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_281

private theorem range_8139 : CheckedRange (1981123/4096000) (495403/1024000) :=
  checkedSplit (m := (792547/1638400)) (by decide +kernel) range_16278 range_16279

private theorem range_4069 : CheckedRange (990317/2048000) (495403/1024000) :=
  checkedSplit (m := (1981123/4096000)) (by decide +kernel) range_8138 range_8139

private theorem range_2034 : CheckedRange (247457/512000) (495403/1024000) :=
  checkedSplit (m := (990317/2048000)) (by decide +kernel) range_4068 range_4069

private theorem range_16280 : CheckedRange (495403/1024000) (3963713/8192000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_282

private theorem range_16281 : CheckedRange (3963713/8192000) (1982101/4096000) :=
  checkedBoxAt 3613 3679 (by decide +kernel) (by decide +kernel) Box.leaf_283

private theorem range_8140 : CheckedRange (495403/1024000) (1982101/4096000) :=
  checkedSplit (m := (3963713/8192000)) (by decide +kernel) range_16280 range_16281

private theorem range_16282 : CheckedRange (1982101/4096000) (3964691/8192000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_284

private theorem range_16283 : CheckedRange (3964691/8192000) (198259/409600) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_285

private theorem range_8141 : CheckedRange (1982101/4096000) (198259/409600) :=
  checkedSplit (m := (3964691/8192000)) (by decide +kernel) range_16282 range_16283

private theorem range_4070 : CheckedRange (495403/1024000) (198259/409600) :=
  checkedSplit (m := (1982101/4096000)) (by decide +kernel) range_8140 range_8141

private theorem range_16284 : CheckedRange (198259/409600) (3965669/8192000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_286

private theorem range_16285 : CheckedRange (3965669/8192000) (1983079/4096000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_287

private theorem range_8142 : CheckedRange (198259/409600) (1983079/4096000) :=
  checkedSplit (m := (3965669/8192000)) (by decide +kernel) range_16284 range_16285

private theorem range_16286 : CheckedRange (1983079/4096000) (3966647/8192000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_288

private theorem range_16287 : CheckedRange (3966647/8192000) (123973/256000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_289

private theorem range_8143 : CheckedRange (1983079/4096000) (123973/256000) :=
  checkedSplit (m := (3966647/8192000)) (by decide +kernel) range_16286 range_16287

private theorem range_4071 : CheckedRange (198259/409600) (123973/256000) :=
  checkedSplit (m := (1983079/4096000)) (by decide +kernel) range_8142 range_8143

private theorem range_2035 : CheckedRange (495403/1024000) (123973/256000) :=
  checkedSplit (m := (198259/409600)) (by decide +kernel) range_4070 range_4071

private theorem range_1017 : CheckedRange (247457/512000) (123973/256000) :=
  checkedSplit (m := (495403/1024000)) (by decide +kernel) range_2034 range_2035

private theorem range_508 : CheckedRange (30871/64000) (123973/256000) :=
  checkedSplit (m := (247457/512000)) (by decide +kernel) range_1016 range_1017

private theorem range_16288 : CheckedRange (123973/256000) (31741/65536) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_290

private theorem range_16289 : CheckedRange (31741/65536) (1984057/4096000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_291

private theorem range_8144 : CheckedRange (123973/256000) (1984057/4096000) :=
  checkedSplit (m := (31741/65536)) (by decide +kernel) range_16288 range_16289

private theorem range_16290 : CheckedRange (1984057/4096000) (3968603/8192000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_292

private theorem range_16291 : CheckedRange (3968603/8192000) (992273/2048000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_293

private theorem range_8145 : CheckedRange (1984057/4096000) (992273/2048000) :=
  checkedSplit (m := (3968603/8192000)) (by decide +kernel) range_16290 range_16291

private theorem range_4072 : CheckedRange (123973/256000) (992273/2048000) :=
  checkedSplit (m := (1984057/4096000)) (by decide +kernel) range_8144 range_8145

private theorem range_16292 : CheckedRange (992273/2048000) (3969581/8192000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_294

private theorem range_16293 : CheckedRange (3969581/8192000) (397007/819200) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_295

private theorem range_8146 : CheckedRange (992273/2048000) (397007/819200) :=
  checkedSplit (m := (3969581/8192000)) (by decide +kernel) range_16292 range_16293

private theorem range_16294 : CheckedRange (397007/819200) (3970559/8192000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_296

private theorem range_16295 : CheckedRange (3970559/8192000) (496381/1024000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_297

private theorem range_8147 : CheckedRange (397007/819200) (496381/1024000) :=
  checkedSplit (m := (3970559/8192000)) (by decide +kernel) range_16294 range_16295

private theorem range_4073 : CheckedRange (992273/2048000) (496381/1024000) :=
  checkedSplit (m := (397007/819200)) (by decide +kernel) range_8146 range_8147

private theorem range_2036 : CheckedRange (123973/256000) (496381/1024000) :=
  checkedSplit (m := (992273/2048000)) (by decide +kernel) range_4072 range_4073

private theorem range_16296 : CheckedRange (496381/1024000) (3971537/8192000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_298

private theorem range_16297 : CheckedRange (3971537/8192000) (1986013/4096000) :=
  checkedBoxAt 3615 3677 (by decide +kernel) (by decide +kernel) Box.leaf_299

private theorem range_8148 : CheckedRange (496381/1024000) (1986013/4096000) :=
  checkedSplit (m := (3971537/8192000)) (by decide +kernel) range_16296 range_16297

private theorem range_16298 : CheckedRange (1986013/4096000) (794503/1638400) :=
  checkedBoxAt 3617 3677 (by decide +kernel) (by decide +kernel) Box.leaf_300

private theorem range_16299 : CheckedRange (794503/1638400) (993251/2048000) :=
  checkedBoxAt 3617 3677 (by decide +kernel) (by decide +kernel) Box.leaf_301

private theorem range_8149 : CheckedRange (1986013/4096000) (993251/2048000) :=
  checkedSplit (m := (794503/1638400)) (by decide +kernel) range_16298 range_16299

private theorem range_4074 : CheckedRange (496381/1024000) (993251/2048000) :=
  checkedSplit (m := (1986013/4096000)) (by decide +kernel) range_8148 range_8149

private theorem range_16300 : CheckedRange (993251/2048000) (3973493/8192000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_302

private theorem range_16301 : CheckedRange (3973493/8192000) (1986991/4096000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_303

private theorem range_8150 : CheckedRange (993251/2048000) (1986991/4096000) :=
  checkedSplit (m := (3973493/8192000)) (by decide +kernel) range_16300 range_16301

private theorem range_16302 : CheckedRange (1986991/4096000) (3974471/8192000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_304

private theorem range_16303 : CheckedRange (3974471/8192000) (49687/102400) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_305

private theorem range_8151 : CheckedRange (1986991/4096000) (49687/102400) :=
  checkedSplit (m := (3974471/8192000)) (by decide +kernel) range_16302 range_16303

private theorem range_4075 : CheckedRange (993251/2048000) (49687/102400) :=
  checkedSplit (m := (1986991/4096000)) (by decide +kernel) range_8150 range_8151

private theorem range_2037 : CheckedRange (496381/1024000) (49687/102400) :=
  checkedSplit (m := (993251/2048000)) (by decide +kernel) range_4074 range_4075

private theorem range_1018 : CheckedRange (123973/256000) (49687/102400) :=
  checkedSplit (m := (496381/1024000)) (by decide +kernel) range_2036 range_2037

private theorem range_16304 : CheckedRange (49687/102400) (3975449/8192000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_306

private theorem range_16305 : CheckedRange (3975449/8192000) (1987969/4096000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_307

private theorem range_8152 : CheckedRange (49687/102400) (1987969/4096000) :=
  checkedSplit (m := (3975449/8192000)) (by decide +kernel) range_16304 range_16305

private theorem range_16306 : CheckedRange (1987969/4096000) (3976427/8192000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_308

private theorem range_16307 : CheckedRange (3976427/8192000) (994229/2048000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_309

private theorem range_8153 : CheckedRange (1987969/4096000) (994229/2048000) :=
  checkedSplit (m := (3976427/8192000)) (by decide +kernel) range_16306 range_16307

private theorem range_4076 : CheckedRange (49687/102400) (994229/2048000) :=
  checkedSplit (m := (1987969/4096000)) (by decide +kernel) range_8152 range_8153

private theorem range_16308 : CheckedRange (994229/2048000) (795481/1638400) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_310

private theorem range_16309 : CheckedRange (795481/1638400) (1988947/4096000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_311

private theorem range_8154 : CheckedRange (994229/2048000) (1988947/4096000) :=
  checkedSplit (m := (795481/1638400)) (by decide +kernel) range_16308 range_16309

private theorem range_16310 : CheckedRange (1988947/4096000) (3978383/8192000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_312

private theorem range_16311 : CheckedRange (3978383/8192000) (497359/1024000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_313

private theorem range_8155 : CheckedRange (1988947/4096000) (497359/1024000) :=
  checkedSplit (m := (3978383/8192000)) (by decide +kernel) range_16310 range_16311

private theorem range_4077 : CheckedRange (994229/2048000) (497359/1024000) :=
  checkedSplit (m := (1988947/4096000)) (by decide +kernel) range_8154 range_8155

private theorem range_2038 : CheckedRange (49687/102400) (497359/1024000) :=
  checkedSplit (m := (994229/2048000)) (by decide +kernel) range_4076 range_4077

private theorem range_16312 : CheckedRange (497359/1024000) (3979361/8192000) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_314

private theorem range_16313 : CheckedRange (3979361/8192000) (79597/163840) :=
  checkedBoxAt 3617 3675 (by decide +kernel) (by decide +kernel) Box.leaf_315

private theorem range_8156 : CheckedRange (497359/1024000) (79597/163840) :=
  checkedSplit (m := (3979361/8192000)) (by decide +kernel) range_16312 range_16313

private theorem range_16314 : CheckedRange (79597/163840) (3980339/8192000) :=
  checkedBoxAt 3619 3675 (by decide +kernel) (by decide +kernel) Box.leaf_316

private theorem range_16315 : CheckedRange (3980339/8192000) (995207/2048000) :=
  checkedBoxAt 3619 3675 (by decide +kernel) (by decide +kernel) Box.leaf_317

private theorem range_8157 : CheckedRange (79597/163840) (995207/2048000) :=
  checkedSplit (m := (3980339/8192000)) (by decide +kernel) range_16314 range_16315

private theorem range_4078 : CheckedRange (497359/1024000) (995207/2048000) :=
  checkedSplit (m := (79597/163840)) (by decide +kernel) range_8156 range_8157

private theorem range_16316 : CheckedRange (995207/2048000) (3981317/8192000) :=
  checkedBoxAt 3619 3675 (by decide +kernel) (by decide +kernel) Box.leaf_318

private theorem range_16317 : CheckedRange (3981317/8192000) (1990903/4096000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_319

private theorem range_8158 : CheckedRange (995207/2048000) (1990903/4096000) :=
  checkedSplit (m := (3981317/8192000)) (by decide +kernel) range_16316 range_16317

private theorem range_16318 : CheckedRange (1990903/4096000) (796459/1638400) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_320

private theorem range_16319 : CheckedRange (796459/1638400) (62231/128000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_321

private theorem range_8159 : CheckedRange (1990903/4096000) (62231/128000) :=
  checkedSplit (m := (796459/1638400)) (by decide +kernel) range_16318 range_16319

private theorem range_4079 : CheckedRange (995207/2048000) (62231/128000) :=
  checkedSplit (m := (1990903/4096000)) (by decide +kernel) range_8158 range_8159

private theorem range_2039 : CheckedRange (497359/1024000) (62231/128000) :=
  checkedSplit (m := (995207/2048000)) (by decide +kernel) range_4078 range_4079

private theorem range_1019 : CheckedRange (49687/102400) (62231/128000) :=
  checkedSplit (m := (497359/1024000)) (by decide +kernel) range_2038 range_2039

private theorem range_509 : CheckedRange (123973/256000) (62231/128000) :=
  checkedSplit (m := (49687/102400)) (by decide +kernel) range_1018 range_1019

private theorem range_254 : CheckedRange (30871/64000) (62231/128000) :=
  checkedSplit (m := (123973/256000)) (by decide +kernel) range_508 range_509

private theorem range_16320 : CheckedRange (62231/128000) (3983273/8192000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_322

private theorem range_16321 : CheckedRange (3983273/8192000) (1991881/4096000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_323

private theorem range_8160 : CheckedRange (62231/128000) (1991881/4096000) :=
  checkedSplit (m := (3983273/8192000)) (by decide +kernel) range_16320 range_16321

private theorem range_16322 : CheckedRange (1991881/4096000) (3984251/8192000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_324

private theorem range_16323 : CheckedRange (3984251/8192000) (199237/409600) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_325

private theorem range_8161 : CheckedRange (1991881/4096000) (199237/409600) :=
  checkedSplit (m := (3984251/8192000)) (by decide +kernel) range_16322 range_16323

private theorem range_4080 : CheckedRange (62231/128000) (199237/409600) :=
  checkedSplit (m := (1991881/4096000)) (by decide +kernel) range_8160 range_8161

private theorem range_16324 : CheckedRange (199237/409600) (3985229/8192000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_326

private theorem range_16325 : CheckedRange (3985229/8192000) (1992859/4096000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_327

private theorem range_8162 : CheckedRange (199237/409600) (1992859/4096000) :=
  checkedSplit (m := (3985229/8192000)) (by decide +kernel) range_16324 range_16325

private theorem range_16326 : CheckedRange (1992859/4096000) (3986207/8192000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_328

private theorem range_16327 : CheckedRange (3986207/8192000) (498337/1024000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_329

private theorem range_8163 : CheckedRange (1992859/4096000) (498337/1024000) :=
  checkedSplit (m := (3986207/8192000)) (by decide +kernel) range_16326 range_16327

private theorem range_4081 : CheckedRange (199237/409600) (498337/1024000) :=
  checkedSplit (m := (1992859/4096000)) (by decide +kernel) range_8162 range_8163

private theorem range_2040 : CheckedRange (62231/128000) (498337/1024000) :=
  checkedSplit (m := (199237/409600)) (by decide +kernel) range_4080 range_4081

private theorem range_16328 : CheckedRange (498337/1024000) (797437/1638400) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_330

private theorem range_16329 : CheckedRange (797437/1638400) (1993837/4096000) :=
  checkedBoxAt 3619 3673 (by decide +kernel) (by decide +kernel) Box.leaf_331

private theorem range_8164 : CheckedRange (498337/1024000) (1993837/4096000) :=
  checkedSplit (m := (797437/1638400)) (by decide +kernel) range_16328 range_16329

private theorem range_32660 : CheckedRange (1993837/4096000) (7975837/16384000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_332

private theorem range_32661 : CheckedRange (7975837/16384000) (3988163/8192000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_333

private theorem range_16330 : CheckedRange (1993837/4096000) (3988163/8192000) :=
  checkedSplit (m := (7975837/16384000)) (by decide +kernel) range_32660 range_32661

private theorem range_32662 : CheckedRange (3988163/8192000) (1595363/3276800) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_334

private theorem range_32663 : CheckedRange (1595363/3276800) (997163/2048000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_335

private theorem range_16331 : CheckedRange (3988163/8192000) (997163/2048000) :=
  checkedSplit (m := (1595363/3276800)) (by decide +kernel) range_32662 range_32663

private theorem range_8165 : CheckedRange (1993837/4096000) (997163/2048000) :=
  checkedSplit (m := (3988163/8192000)) (by decide +kernel) range_16330 range_16331

private theorem range_4082 : CheckedRange (498337/1024000) (997163/2048000) :=
  checkedSplit (m := (1993837/4096000)) (by decide +kernel) range_8164 range_8165

private theorem range_32664 : CheckedRange (997163/2048000) (7977793/16384000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_336

private theorem range_32665 : CheckedRange (7977793/16384000) (3989141/8192000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_337

private theorem range_16332 : CheckedRange (997163/2048000) (3989141/8192000) :=
  checkedSplit (m := (7977793/16384000)) (by decide +kernel) range_32664 range_32665

private theorem range_32666 : CheckedRange (3989141/8192000) (7978771/16384000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_338

private theorem range_32667 : CheckedRange (7978771/16384000) (398963/819200) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_339

private theorem range_16333 : CheckedRange (3989141/8192000) (398963/819200) :=
  checkedSplit (m := (7978771/16384000)) (by decide +kernel) range_32666 range_32667

private theorem range_8166 : CheckedRange (997163/2048000) (398963/819200) :=
  checkedSplit (m := (3989141/8192000)) (by decide +kernel) range_16332 range_16333

private theorem range_32668 : CheckedRange (398963/819200) (7979749/16384000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_340

private theorem range_32669 : CheckedRange (7979749/16384000) (3990119/8192000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_341

private theorem range_16334 : CheckedRange (398963/819200) (3990119/8192000) :=
  checkedSplit (m := (7979749/16384000)) (by decide +kernel) range_32668 range_32669

private theorem range_32670 : CheckedRange (3990119/8192000) (7980727/16384000) :=
  checkedBoxAt 3621 3673 (by decide +kernel) (by decide +kernel) Box.leaf_342

private theorem range_32671 : CheckedRange (7980727/16384000) (249413/512000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_343

private theorem range_16335 : CheckedRange (3990119/8192000) (249413/512000) :=
  checkedSplit (m := (7980727/16384000)) (by decide +kernel) range_32670 range_32671

private theorem range_8167 : CheckedRange (398963/819200) (249413/512000) :=
  checkedSplit (m := (3990119/8192000)) (by decide +kernel) range_16334 range_16335

private theorem range_4083 : CheckedRange (997163/2048000) (249413/512000) :=
  checkedSplit (m := (398963/819200)) (by decide +kernel) range_8166 range_8167

private theorem range_2041 : CheckedRange (498337/1024000) (249413/512000) :=
  checkedSplit (m := (997163/2048000)) (by decide +kernel) range_4082 range_4083

private theorem range_1020 : CheckedRange (62231/128000) (249413/512000) :=
  checkedSplit (m := (498337/1024000)) (by decide +kernel) range_2040 range_2041

private theorem range_32672 : CheckedRange (249413/512000) (1596341/3276800) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_344

private theorem range_32673 : CheckedRange (1596341/3276800) (3991097/8192000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_345

private theorem range_16336 : CheckedRange (249413/512000) (3991097/8192000) :=
  checkedSplit (m := (1596341/3276800)) (by decide +kernel) range_32672 range_32673

private theorem range_32674 : CheckedRange (3991097/8192000) (7982683/16384000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_346

private theorem range_32675 : CheckedRange (7982683/16384000) (1995793/4096000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_347

private theorem range_16337 : CheckedRange (3991097/8192000) (1995793/4096000) :=
  checkedSplit (m := (7982683/16384000)) (by decide +kernel) range_32674 range_32675

private theorem range_8168 : CheckedRange (249413/512000) (1995793/4096000) :=
  checkedSplit (m := (3991097/8192000)) (by decide +kernel) range_16336 range_16337

private theorem range_32676 : CheckedRange (1995793/4096000) (7983661/16384000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_348

private theorem range_32677 : CheckedRange (7983661/16384000) (159683/327680) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_349

private theorem range_16338 : CheckedRange (1995793/4096000) (159683/327680) :=
  checkedSplit (m := (7983661/16384000)) (by decide +kernel) range_32676 range_32677

private theorem range_32678 : CheckedRange (159683/327680) (7984639/16384000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_350

private theorem range_32679 : CheckedRange (7984639/16384000) (998141/2048000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_351

private theorem range_16339 : CheckedRange (159683/327680) (998141/2048000) :=
  checkedSplit (m := (7984639/16384000)) (by decide +kernel) range_32678 range_32679

private theorem range_8169 : CheckedRange (1995793/4096000) (998141/2048000) :=
  checkedSplit (m := (159683/327680)) (by decide +kernel) range_16338 range_16339

private theorem range_4084 : CheckedRange (249413/512000) (998141/2048000) :=
  checkedSplit (m := (1995793/4096000)) (by decide +kernel) range_8168 range_8169

private theorem range_32680 : CheckedRange (998141/2048000) (7985617/16384000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_352

private theorem range_32681 : CheckedRange (7985617/16384000) (3993053/8192000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_353

private theorem range_16340 : CheckedRange (998141/2048000) (3993053/8192000) :=
  checkedSplit (m := (7985617/16384000)) (by decide +kernel) range_32680 range_32681

private theorem range_32682 : CheckedRange (3993053/8192000) (1597319/3276800) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_354

private theorem range_32683 : CheckedRange (1597319/3276800) (1996771/4096000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_355

private theorem range_16341 : CheckedRange (3993053/8192000) (1996771/4096000) :=
  checkedSplit (m := (1597319/3276800)) (by decide +kernel) range_32682 range_32683

private theorem range_8170 : CheckedRange (998141/2048000) (1996771/4096000) :=
  checkedSplit (m := (3993053/8192000)) (by decide +kernel) range_16340 range_16341

private theorem range_32684 : CheckedRange (1996771/4096000) (7987573/16384000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_356

private theorem range_32685 : CheckedRange (7987573/16384000) (3994031/8192000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_357

private theorem range_16342 : CheckedRange (1996771/4096000) (3994031/8192000) :=
  checkedSplit (m := (7987573/16384000)) (by decide +kernel) range_32684 range_32685

private theorem range_32686 : CheckedRange (3994031/8192000) (7988551/16384000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_358

private theorem range_32687 : CheckedRange (7988551/16384000) (99863/204800) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_359

private theorem range_16343 : CheckedRange (3994031/8192000) (99863/204800) :=
  checkedSplit (m := (7988551/16384000)) (by decide +kernel) range_32686 range_32687

private theorem range_8171 : CheckedRange (1996771/4096000) (99863/204800) :=
  checkedSplit (m := (3994031/8192000)) (by decide +kernel) range_16342 range_16343

private theorem range_4085 : CheckedRange (998141/2048000) (99863/204800) :=
  checkedSplit (m := (1996771/4096000)) (by decide +kernel) range_8170 range_8171

private theorem range_2042 : CheckedRange (249413/512000) (99863/204800) :=
  checkedSplit (m := (998141/2048000)) (by decide +kernel) range_4084 range_4085

private theorem range_32688 : CheckedRange (99863/204800) (7989529/16384000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_360

private theorem range_32689 : CheckedRange (7989529/16384000) (3995009/8192000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_361

private theorem range_16344 : CheckedRange (99863/204800) (3995009/8192000) :=
  checkedSplit (m := (7989529/16384000)) (by decide +kernel) range_32688 range_32689

private theorem range_32690 : CheckedRange (3995009/8192000) (7990507/16384000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_362

private theorem range_32691 : CheckedRange (7990507/16384000) (1997749/4096000) :=
  checkedBoxAt 3621 3671 (by decide +kernel) (by decide +kernel) Box.leaf_363

private theorem range_16345 : CheckedRange (3995009/8192000) (1997749/4096000) :=
  checkedSplit (m := (7990507/16384000)) (by decide +kernel) range_32690 range_32691

private theorem range_8172 : CheckedRange (99863/204800) (1997749/4096000) :=
  checkedSplit (m := (3995009/8192000)) (by decide +kernel) range_16344 range_16345

private theorem range_32692 : CheckedRange (1997749/4096000) (1598297/3276800) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_364

private theorem range_32693 : CheckedRange (1598297/3276800) (3995987/8192000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_365

private theorem range_16346 : CheckedRange (1997749/4096000) (3995987/8192000) :=
  checkedSplit (m := (1598297/3276800)) (by decide +kernel) range_32692 range_32693

private theorem range_32694 : CheckedRange (3995987/8192000) (7992463/16384000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_366

private theorem range_32695 : CheckedRange (7992463/16384000) (999119/2048000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_367

private theorem range_16347 : CheckedRange (3995987/8192000) (999119/2048000) :=
  checkedSplit (m := (7992463/16384000)) (by decide +kernel) range_32694 range_32695

private theorem range_8173 : CheckedRange (1997749/4096000) (999119/2048000) :=
  checkedSplit (m := (3995987/8192000)) (by decide +kernel) range_16346 range_16347

private theorem range_4086 : CheckedRange (99863/204800) (999119/2048000) :=
  checkedSplit (m := (1997749/4096000)) (by decide +kernel) range_8172 range_8173

private theorem range_32696 : CheckedRange (999119/2048000) (7993441/16384000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_368

private theorem range_32697 : CheckedRange (7993441/16384000) (799393/1638400) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_369

private theorem range_16348 : CheckedRange (999119/2048000) (799393/1638400) :=
  checkedSplit (m := (7993441/16384000)) (by decide +kernel) range_32696 range_32697

private theorem range_32698 : CheckedRange (799393/1638400) (7994419/16384000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_370

private theorem range_32699 : CheckedRange (7994419/16384000) (1998727/4096000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_371

private theorem range_16349 : CheckedRange (799393/1638400) (1998727/4096000) :=
  checkedSplit (m := (7994419/16384000)) (by decide +kernel) range_32698 range_32699

private theorem range_8174 : CheckedRange (999119/2048000) (1998727/4096000) :=
  checkedSplit (m := (799393/1638400)) (by decide +kernel) range_16348 range_16349

private theorem range_32700 : CheckedRange (1998727/4096000) (7995397/16384000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_372

private theorem range_32701 : CheckedRange (7995397/16384000) (3997943/8192000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_373

private theorem range_16350 : CheckedRange (1998727/4096000) (3997943/8192000) :=
  checkedSplit (m := (7995397/16384000)) (by decide +kernel) range_32700 range_32701

private theorem range_32702 : CheckedRange (3997943/8192000) (63971/131072) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_374

private theorem range_32703 : CheckedRange (63971/131072) (124951/256000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_375

private theorem range_16351 : CheckedRange (3997943/8192000) (124951/256000) :=
  checkedSplit (m := (63971/131072)) (by decide +kernel) range_32702 range_32703

private theorem range_8175 : CheckedRange (1998727/4096000) (124951/256000) :=
  checkedSplit (m := (3997943/8192000)) (by decide +kernel) range_16350 range_16351

private theorem range_4087 : CheckedRange (999119/2048000) (124951/256000) :=
  checkedSplit (m := (1998727/4096000)) (by decide +kernel) range_8174 range_8175

private theorem range_2043 : CheckedRange (99863/204800) (124951/256000) :=
  checkedSplit (m := (999119/2048000)) (by decide +kernel) range_4086 range_4087

private theorem range_1021 : CheckedRange (249413/512000) (124951/256000) :=
  checkedSplit (m := (99863/204800)) (by decide +kernel) range_2042 range_2043

private theorem range_510 : CheckedRange (62231/128000) (124951/256000) :=
  checkedSplit (m := (249413/512000)) (by decide +kernel) range_1020 range_1021

private theorem range_32704 : CheckedRange (124951/256000) (7997353/16384000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_376

private theorem range_32705 : CheckedRange (7997353/16384000) (3998921/8192000) :=
  checkedBoxAt 3623 3671 (by decide +kernel) (by decide +kernel) Box.leaf_377

private theorem range_16352 : CheckedRange (124951/256000) (3998921/8192000) :=
  checkedSplit (m := (7997353/16384000)) (by decide +kernel) range_32704 range_32705

private theorem range_32706 : CheckedRange (3998921/8192000) (7998331/16384000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_378

private theorem range_32707 : CheckedRange (7998331/16384000) (399941/819200) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_379

private theorem range_16353 : CheckedRange (3998921/8192000) (399941/819200) :=
  checkedSplit (m := (7998331/16384000)) (by decide +kernel) range_32706 range_32707

private theorem range_8176 : CheckedRange (124951/256000) (399941/819200) :=
  checkedSplit (m := (3998921/8192000)) (by decide +kernel) range_16352 range_16353

private theorem range_32708 : CheckedRange (399941/819200) (7999309/16384000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_380

private theorem range_32709 : CheckedRange (7999309/16384000) (3999899/8192000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_381

private theorem range_16354 : CheckedRange (399941/819200) (3999899/8192000) :=
  checkedSplit (m := (7999309/16384000)) (by decide +kernel) range_32708 range_32709

private theorem range_32710 : CheckedRange (3999899/8192000) (8000287/16384000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_382

private theorem range_32711 : CheckedRange (8000287/16384000) (1000097/2048000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_383

private theorem range_16355 : CheckedRange (3999899/8192000) (1000097/2048000) :=
  checkedSplit (m := (8000287/16384000)) (by decide +kernel) range_32710 range_32711

private theorem range_8177 : CheckedRange (399941/819200) (1000097/2048000) :=
  checkedSplit (m := (3999899/8192000)) (by decide +kernel) range_16354 range_16355

private theorem range_4088 : CheckedRange (124951/256000) (1000097/2048000) :=
  checkedSplit (m := (399941/819200)) (by decide +kernel) range_8176 range_8177

private theorem range_32712 : CheckedRange (1000097/2048000) (1600253/3276800) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_384

private theorem range_32713 : CheckedRange (1600253/3276800) (4000877/8192000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_385

private theorem range_16356 : CheckedRange (1000097/2048000) (4000877/8192000) :=
  checkedSplit (m := (1600253/3276800)) (by decide +kernel) range_32712 range_32713

private theorem range_32714 : CheckedRange (4000877/8192000) (8002243/16384000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_386

private theorem range_32715 : CheckedRange (8002243/16384000) (2000683/4096000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_387

private theorem range_16357 : CheckedRange (4000877/8192000) (2000683/4096000) :=
  checkedSplit (m := (8002243/16384000)) (by decide +kernel) range_32714 range_32715

private theorem range_8178 : CheckedRange (1000097/2048000) (2000683/4096000) :=
  checkedSplit (m := (4000877/8192000)) (by decide +kernel) range_16356 range_16357

private theorem range_32716 : CheckedRange (2000683/4096000) (8003221/16384000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_388

private theorem range_32717 : CheckedRange (8003221/16384000) (800371/1638400) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_389

private theorem range_16358 : CheckedRange (2000683/4096000) (800371/1638400) :=
  checkedSplit (m := (8003221/16384000)) (by decide +kernel) range_32716 range_32717

private theorem range_32718 : CheckedRange (800371/1638400) (8004199/16384000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_390

private theorem range_32719 : CheckedRange (8004199/16384000) (500293/1024000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_391

private theorem range_16359 : CheckedRange (800371/1638400) (500293/1024000) :=
  checkedSplit (m := (8004199/16384000)) (by decide +kernel) range_32718 range_32719

private theorem range_8179 : CheckedRange (2000683/4096000) (500293/1024000) :=
  checkedSplit (m := (800371/1638400)) (by decide +kernel) range_16358 range_16359

private theorem range_4089 : CheckedRange (1000097/2048000) (500293/1024000) :=
  checkedSplit (m := (2000683/4096000)) (by decide +kernel) range_8178 range_8179

private theorem range_2044 : CheckedRange (124951/256000) (500293/1024000) :=
  checkedSplit (m := (1000097/2048000)) (by decide +kernel) range_4088 range_4089

private theorem range_32720 : CheckedRange (500293/1024000) (8005177/16384000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_392

private theorem range_32721 : CheckedRange (8005177/16384000) (4002833/8192000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_393

private theorem range_16360 : CheckedRange (500293/1024000) (4002833/8192000) :=
  checkedSplit (m := (8005177/16384000)) (by decide +kernel) range_32720 range_32721

private theorem range_32722 : CheckedRange (4002833/8192000) (1601231/3276800) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_394

private theorem range_32723 : CheckedRange (1601231/3276800) (2001661/4096000) :=
  checkedBoxAt 3623 3669 (by decide +kernel) (by decide +kernel) Box.leaf_395

private theorem range_16361 : CheckedRange (4002833/8192000) (2001661/4096000) :=
  checkedSplit (m := (1601231/3276800)) (by decide +kernel) range_32722 range_32723

private theorem range_8180 : CheckedRange (500293/1024000) (2001661/4096000) :=
  checkedSplit (m := (4002833/8192000)) (by decide +kernel) range_16360 range_16361

private theorem range_32724 : CheckedRange (2001661/4096000) (8007133/16384000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_396

private theorem range_32725 : CheckedRange (8007133/16384000) (4003811/8192000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_397

private theorem range_16362 : CheckedRange (2001661/4096000) (4003811/8192000) :=
  checkedSplit (m := (8007133/16384000)) (by decide +kernel) range_32724 range_32725

private theorem range_32726 : CheckedRange (4003811/8192000) (8008111/16384000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_398

private theorem range_32727 : CheckedRange (8008111/16384000) (40043/81920) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_399

private theorem range_16363 : CheckedRange (4003811/8192000) (40043/81920) :=
  checkedSplit (m := (8008111/16384000)) (by decide +kernel) range_32726 range_32727

private theorem range_8181 : CheckedRange (2001661/4096000) (40043/81920) :=
  checkedSplit (m := (4003811/8192000)) (by decide +kernel) range_16362 range_16363

private theorem range_4090 : CheckedRange (500293/1024000) (40043/81920) :=
  checkedSplit (m := (2001661/4096000)) (by decide +kernel) range_8180 range_8181

private theorem range_32728 : CheckedRange (40043/81920) (8009089/16384000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_400

private theorem range_32729 : CheckedRange (8009089/16384000) (4004789/8192000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_401

private theorem range_16364 : CheckedRange (40043/81920) (4004789/8192000) :=
  checkedSplit (m := (8009089/16384000)) (by decide +kernel) range_32728 range_32729

private theorem range_32730 : CheckedRange (4004789/8192000) (8010067/16384000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_402

private theorem range_32731 : CheckedRange (8010067/16384000) (2002639/4096000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_403

private theorem range_16365 : CheckedRange (4004789/8192000) (2002639/4096000) :=
  checkedSplit (m := (8010067/16384000)) (by decide +kernel) range_32730 range_32731

private theorem range_8182 : CheckedRange (40043/81920) (2002639/4096000) :=
  checkedSplit (m := (4004789/8192000)) (by decide +kernel) range_16364 range_16365

private theorem range_32732 : CheckedRange (2002639/4096000) (1602209/3276800) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_404

private theorem range_32733 : CheckedRange (1602209/3276800) (4005767/8192000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_405

private theorem range_16366 : CheckedRange (2002639/4096000) (4005767/8192000) :=
  checkedSplit (m := (1602209/3276800)) (by decide +kernel) range_32732 range_32733

private theorem range_32734 : CheckedRange (4005767/8192000) (8012023/16384000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_406

private theorem range_32735 : CheckedRange (8012023/16384000) (250391/512000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_407

private theorem range_16367 : CheckedRange (4005767/8192000) (250391/512000) :=
  checkedSplit (m := (8012023/16384000)) (by decide +kernel) range_32734 range_32735

private theorem range_8183 : CheckedRange (2002639/4096000) (250391/512000) :=
  checkedSplit (m := (4005767/8192000)) (by decide +kernel) range_16366 range_16367

private theorem range_4091 : CheckedRange (40043/81920) (250391/512000) :=
  checkedSplit (m := (2002639/4096000)) (by decide +kernel) range_8182 range_8183

private theorem range_2045 : CheckedRange (500293/1024000) (250391/512000) :=
  checkedSplit (m := (40043/81920)) (by decide +kernel) range_4090 range_4091

private theorem range_1022 : CheckedRange (124951/256000) (250391/512000) :=
  checkedSplit (m := (500293/1024000)) (by decide +kernel) range_2044 range_2045

private theorem range_32736 : CheckedRange (250391/512000) (8013001/16384000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_408

private theorem range_32737 : CheckedRange (8013001/16384000) (801349/1638400) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_409

private theorem range_16368 : CheckedRange (250391/512000) (801349/1638400) :=
  checkedSplit (m := (8013001/16384000)) (by decide +kernel) range_32736 range_32737

private theorem range_32738 : CheckedRange (801349/1638400) (8013979/16384000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_410

private theorem range_32739 : CheckedRange (8013979/16384000) (2003617/4096000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_411

private theorem range_16369 : CheckedRange (801349/1638400) (2003617/4096000) :=
  checkedSplit (m := (8013979/16384000)) (by decide +kernel) range_32738 range_32739

private theorem range_8184 : CheckedRange (250391/512000) (2003617/4096000) :=
  checkedSplit (m := (801349/1638400)) (by decide +kernel) range_16368 range_16369

private theorem range_32740 : CheckedRange (2003617/4096000) (8014957/16384000) :=
  checkedBoxAt 3625 3669 (by decide +kernel) (by decide +kernel) Box.leaf_412

private theorem range_32741 : CheckedRange (8014957/16384000) (4007723/8192000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_413

private theorem range_16370 : CheckedRange (2003617/4096000) (4007723/8192000) :=
  checkedSplit (m := (8014957/16384000)) (by decide +kernel) range_32740 range_32741

private theorem range_32742 : CheckedRange (4007723/8192000) (1603187/3276800) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_414

private theorem range_32743 : CheckedRange (1603187/3276800) (1002053/2048000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_415

private theorem range_16371 : CheckedRange (4007723/8192000) (1002053/2048000) :=
  checkedSplit (m := (1603187/3276800)) (by decide +kernel) range_32742 range_32743

private theorem range_8185 : CheckedRange (2003617/4096000) (1002053/2048000) :=
  checkedSplit (m := (4007723/8192000)) (by decide +kernel) range_16370 range_16371

private theorem range_4092 : CheckedRange (250391/512000) (1002053/2048000) :=
  checkedSplit (m := (2003617/4096000)) (by decide +kernel) range_8184 range_8185

private theorem range_32744 : CheckedRange (1002053/2048000) (8016913/16384000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_416

private theorem range_32745 : CheckedRange (8016913/16384000) (4008701/8192000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_417

private theorem range_16372 : CheckedRange (1002053/2048000) (4008701/8192000) :=
  checkedSplit (m := (8016913/16384000)) (by decide +kernel) range_32744 range_32745

private theorem range_32746 : CheckedRange (4008701/8192000) (8017891/16384000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_418

private theorem range_32747 : CheckedRange (8017891/16384000) (400919/819200) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_419

private theorem range_16373 : CheckedRange (4008701/8192000) (400919/819200) :=
  checkedSplit (m := (8017891/16384000)) (by decide +kernel) range_32746 range_32747

private theorem range_8186 : CheckedRange (1002053/2048000) (400919/819200) :=
  checkedSplit (m := (4008701/8192000)) (by decide +kernel) range_16372 range_16373

private theorem range_32748 : CheckedRange (400919/819200) (8018869/16384000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_420

private theorem range_32749 : CheckedRange (8018869/16384000) (4009679/8192000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_421

private theorem range_16374 : CheckedRange (400919/819200) (4009679/8192000) :=
  checkedSplit (m := (8018869/16384000)) (by decide +kernel) range_32748 range_32749

private theorem range_32750 : CheckedRange (4009679/8192000) (8019847/16384000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_422

private theorem range_32751 : CheckedRange (8019847/16384000) (501271/1024000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_423

private theorem range_16375 : CheckedRange (4009679/8192000) (501271/1024000) :=
  checkedSplit (m := (8019847/16384000)) (by decide +kernel) range_32750 range_32751

private theorem range_8187 : CheckedRange (400919/819200) (501271/1024000) :=
  checkedSplit (m := (4009679/8192000)) (by decide +kernel) range_16374 range_16375

private theorem range_4093 : CheckedRange (1002053/2048000) (501271/1024000) :=
  checkedSplit (m := (400919/819200)) (by decide +kernel) range_8186 range_8187

private theorem range_2046 : CheckedRange (250391/512000) (501271/1024000) :=
  checkedSplit (m := (1002053/2048000)) (by decide +kernel) range_4092 range_4093

private theorem range_32752 : CheckedRange (501271/1024000) (320833/655360) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_424

private theorem range_32753 : CheckedRange (320833/655360) (4010657/8192000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_425

private theorem range_16376 : CheckedRange (501271/1024000) (4010657/8192000) :=
  checkedSplit (m := (320833/655360)) (by decide +kernel) range_32752 range_32753

private theorem range_32754 : CheckedRange (4010657/8192000) (8021803/16384000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_426

private theorem range_32755 : CheckedRange (8021803/16384000) (2005573/4096000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_427

private theorem range_16377 : CheckedRange (4010657/8192000) (2005573/4096000) :=
  checkedSplit (m := (8021803/16384000)) (by decide +kernel) range_32754 range_32755

private theorem range_8188 : CheckedRange (501271/1024000) (2005573/4096000) :=
  checkedSplit (m := (4010657/8192000)) (by decide +kernel) range_16376 range_16377

private theorem range_32756 : CheckedRange (2005573/4096000) (8022781/16384000) :=
  checkedBoxAt 3625 3667 (by decide +kernel) (by decide +kernel) Box.leaf_428

private theorem range_32757 : CheckedRange (8022781/16384000) (802327/1638400) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_429

private theorem range_16378 : CheckedRange (2005573/4096000) (802327/1638400) :=
  checkedSplit (m := (8022781/16384000)) (by decide +kernel) range_32756 range_32757

private theorem range_32758 : CheckedRange (802327/1638400) (8023759/16384000) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_430

private theorem range_32759 : CheckedRange (8023759/16384000) (1003031/2048000) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_431

private theorem range_16379 : CheckedRange (802327/1638400) (1003031/2048000) :=
  checkedSplit (m := (8023759/16384000)) (by decide +kernel) range_32758 range_32759

private theorem range_8189 : CheckedRange (2005573/4096000) (1003031/2048000) :=
  checkedSplit (m := (802327/1638400)) (by decide +kernel) range_16378 range_16379

private theorem range_4094 : CheckedRange (501271/1024000) (1003031/2048000) :=
  checkedSplit (m := (2005573/4096000)) (by decide +kernel) range_8188 range_8189

private theorem range_32760 : CheckedRange (1003031/2048000) (8024737/16384000) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_432

private theorem range_32761 : CheckedRange (8024737/16384000) (4012613/8192000) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_433

private theorem range_16380 : CheckedRange (1003031/2048000) (4012613/8192000) :=
  checkedSplit (m := (8024737/16384000)) (by decide +kernel) range_32760 range_32761

private theorem range_32762 : CheckedRange (4012613/8192000) (1605143/3276800) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_434

private theorem range_32763 : CheckedRange (1605143/3276800) (2006551/4096000) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_435

private theorem range_16381 : CheckedRange (4012613/8192000) (2006551/4096000) :=
  checkedSplit (m := (1605143/3276800)) (by decide +kernel) range_32762 range_32763

private theorem range_8190 : CheckedRange (1003031/2048000) (2006551/4096000) :=
  checkedSplit (m := (4012613/8192000)) (by decide +kernel) range_16380 range_16381

private theorem range_32764 : CheckedRange (2006551/4096000) (8026693/16384000) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_436

private theorem range_32765 : CheckedRange (8026693/16384000) (4013591/8192000) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_437

private theorem range_16382 : CheckedRange (2006551/4096000) (4013591/8192000) :=
  checkedSplit (m := (8026693/16384000)) (by decide +kernel) range_32764 range_32765

private theorem range_32766 : CheckedRange (4013591/8192000) (8027671/16384000) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_438

private theorem range_32767 : CheckedRange (8027671/16384000) (49/100) :=
  checkedBoxAt 3627 3667 (by decide +kernel) (by decide +kernel) Box.leaf_439

private theorem range_16383 : CheckedRange (4013591/8192000) (49/100) :=
  checkedSplit (m := (8027671/16384000)) (by decide +kernel) range_32766 range_32767

private theorem range_8191 : CheckedRange (2006551/4096000) (49/100) :=
  checkedSplit (m := (4013591/8192000)) (by decide +kernel) range_16382 range_16383

private theorem range_4095 : CheckedRange (1003031/2048000) (49/100) :=
  checkedSplit (m := (2006551/4096000)) (by decide +kernel) range_8190 range_8191

private theorem range_2047 : CheckedRange (501271/1024000) (49/100) :=
  checkedSplit (m := (1003031/2048000)) (by decide +kernel) range_4094 range_4095

private theorem range_1023 : CheckedRange (250391/512000) (49/100) :=
  checkedSplit (m := (501271/1024000)) (by decide +kernel) range_2046 range_2047

private theorem range_511 : CheckedRange (124951/256000) (49/100) :=
  checkedSplit (m := (250391/512000)) (by decide +kernel) range_1022 range_1023

private theorem range_255 : CheckedRange (62231/128000) (49/100) :=
  checkedSplit (m := (124951/256000)) (by decide +kernel) range_510 range_511

private theorem range_127 : CheckedRange (30871/64000) (49/100) :=
  checkedSplit (m := (62231/128000)) (by decide +kernel) range_254 range_255

private theorem range_63 : CheckedRange (15191/32000) (49/100) :=
  checkedSplit (m := (30871/64000)) (by decide +kernel) range_126 range_127

private theorem range_31 : CheckedRange (7351/16000) (49/100) :=
  checkedSplit (m := (15191/32000)) (by decide +kernel) range_62 range_63

private theorem range_15 : CheckedRange (3431/8000) (49/100) :=
  checkedSplit (m := (7351/16000)) (by decide +kernel) range_30 range_31

private theorem range_7 : CheckedRange (1471/4000) (49/100) :=
  checkedSplit (m := (3431/8000)) (by decide +kernel) range_14 range_15

private theorem range_3 : CheckedRange (491/2000) (49/100) :=
  checkedSplit (m := (1471/4000)) (by decide +kernel) range_6 range_7

private theorem range_1 : CheckedRange (1/1000) (49/100) :=
  checkedSplit (m := (491/2000)) (by decide +kernel) range_2 range_3

theorem checked_assumption_1_5 :

    ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧

      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v :=

  conclusion_of_checked_range range_1

#print axioms checked_assumption_1_5

theorem checked_numerical_rate : FriendlyGraph.numericalRate :=

  FriendlyGraph.numericalRate_of_variation checked_assumption_1_5

#print axioms checked_numerical_rate

end FriendlyGaussian

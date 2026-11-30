import BSDMomentBlocks

/-! Exact rational tail certificates for the second Mellin moments. -/
namespace BSDRankTwoTailCertificates
open BSDCentralCertificate BSDSecondCertificate BSDMomentBlocks BSDFastGaussianTrace

def stepBound (N : ℕ) : ℚ :=
  (11/(10*(N:ℚ)))*(9*(lowerWeight N)^21+7*(lowerWeight N)^55+9*(lowerWeight N)^149)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def u137 (j : ℕ) : ℚ :=
  ((#[111055, 82966, 52326, 55017, 58101, 50522, 49457, 47730, 50513, 53445, 55935, 60381, 65408, 69246, 75011, 80620, 86146, 93318, 100168, 107795, 116319, 125507, 135956, 146434, 158118, 171039, 185279, 199816, 216451, 234314, 253403, 274276, 296886, 321603, 348378, 377382, 408512, 442272, 478661, 518285, 561435, 608128, 658758, 713410, 772805, 836970] : Array ℕ)[j]!:ℚ)/1000000

private def test137 (j : ℕ) : Prop :=
  block (coeff 137) (upperWeight 137) (j*10) 10 + (upperWeight 137)^10*u137 (j+1) ≤ u137 j
private instance (j : ℕ) : Decidable (test137 j) := by unfold test137; infer_instance

private theorem step137_0 : test137 0 := by decide +kernel
private theorem step137_1 : test137 1 := by decide +kernel
private theorem step137_2 : test137 2 := by decide +kernel
private theorem step137_3 : test137 3 := by decide +kernel
private theorem step137_4 : test137 4 := by decide +kernel
private theorem step137_5 : test137 5 := by decide +kernel
private theorem step137_6 : test137 6 := by decide +kernel
private theorem step137_7 : test137 7 := by decide +kernel
private theorem step137_8 : test137 8 := by decide +kernel
private theorem step137_9 : test137 9 := by decide +kernel
private theorem step137_10 : test137 10 := by decide +kernel
private theorem step137_11 : test137 11 := by decide +kernel
private theorem step137_12 : test137 12 := by decide +kernel
private theorem step137_13 : test137 13 := by decide +kernel
private theorem step137_14 : test137 14 := by decide +kernel
private theorem step137_15 : test137 15 := by decide +kernel
private theorem step137_16 : test137 16 := by decide +kernel
private theorem step137_17 : test137 17 := by decide +kernel
private theorem step137_18 : test137 18 := by decide +kernel
private theorem step137_19 : test137 19 := by decide +kernel
private theorem step137_20 : test137 20 := by decide +kernel
private theorem step137_21 : test137 21 := by decide +kernel
private theorem step137_22 : test137 22 := by decide +kernel
private theorem step137_23 : test137 23 := by decide +kernel
private theorem step137_24 : test137 24 := by decide +kernel
private theorem step137_25 : test137 25 := by decide +kernel
private theorem step137_26 : test137 26 := by decide +kernel
private theorem step137_27 : test137 27 := by decide +kernel
private theorem step137_28 : test137 28 := by decide +kernel
private theorem step137_29 : test137 29 := by decide +kernel
private theorem step137_30 : test137 30 := by decide +kernel
private theorem step137_31 : test137 31 := by decide +kernel
private theorem step137_32 : test137 32 := by decide +kernel
private theorem step137_33 : test137 33 := by decide +kernel
private theorem step137_34 : test137 34 := by decide +kernel
private theorem step137_35 : test137 35 := by decide +kernel
private theorem step137_36 : test137 36 := by decide +kernel
private theorem step137_37 : test137 37 := by decide +kernel
private theorem step137_38 : test137 38 := by decide +kernel
private theorem step137_39 : test137 39 := by decide +kernel
private theorem step137_40 : test137 40 := by decide +kernel
private theorem step137_41 : test137 41 := by decide +kernel
private theorem step137_42 : test137 42 := by decide +kernel
private theorem step137_43 : test137 43 := by decide +kernel
private theorem step137_44 : test137 44 := by decide +kernel

theorem bound137 : majorant (twistCoeff 137) (upperWeight 137) 450 < stepBound 137 := by
  have hs (i : Fin 45) : test137 i.val := by
    obtain ⟨i,hi⟩ := i
    change test137 i
    interval_cases i
    · exact step137_0
    · exact step137_1
    · exact step137_2
    · exact step137_3
    · exact step137_4
    · exact step137_5
    · exact step137_6
    · exact step137_7
    · exact step137_8
    · exact step137_9
    · exact step137_10
    · exact step137_11
    · exact step137_12
    · exact step137_13
    · exact step137_14
    · exact step137_15
    · exact step137_16
    · exact step137_17
    · exact step137_18
    · exact step137_19
    · exact step137_20
    · exact step137_21
    · exact step137_22
    · exact step137_23
    · exact step137_24
    · exact step137_25
    · exact step137_26
    · exact step137_27
    · exact step137_28
    · exact step137_29
    · exact step137_30
    · exact step137_31
    · exact step137_32
    · exact step137_33
    · exact step137_34
    · exact step137_35
    · exact step137_36
    · exact step137_37
    · exact step137_38
    · exact step137_39
    · exact step137_40
    · exact step137_41
    · exact step137_42
    · exact step137_43
    · exact step137_44
  have H := BSDMomentBlocks.bound (coeff 137) (upperWeight 137) 10 45 u137
    (by decide +kernel) hs (by decide +kernel)
  rw [show coeff 137=twistCoeff 137 from funext (coeff_eq 137)] at H
  exact H.trans_lt (by decide +kernel : u137 0 < stepBound 137)

private def u257 (j : ℕ) : ℚ :=
  ((#[78131, 44344, 46278, 34721, 36236, 25680, 21665, 19817, 19521, 20372, 19323, 19658, 18054, 17276, 16842, 15971, 16403, 17118, 16969, 17709, 18042, 18343, 19143, 19403, 19756, 19842, 20707, 21203, 22128, 22805, 23392, 24193, 24975, 26006, 26924, 28016, 28957, 29977, 30857, 32203, 33608, 35074, 36604, 38014, 39672, 41403, 43209, 44908, 46867, 48755, 50797, 53013, 55326, 57657, 59955, 62529, 65133, 67804, 70756, 73735, 76817, 80078, 83479, 87071, 90765, 94599, 98663, 102968, 107356, 111766, 116601, 121667, 126975, 132464, 138140, 144116, 150404, 156945, 163734, 170878, 178236, 185949, 194062, 202452, 211265, 220483, 229958, 239921, 250390, 261248, 272647, 284500, 296914, 309814, 323332, 337400, 352093, 367391, 383422, 400148, 417608, 435830, 454847, 474672, 495365, 516980, 539538, 563023, 587572, 613210, 639918] : Array ℕ)[j]!:ℚ)/1000000

private def test257 (j : ℕ) : Prop :=
  block (coeff 257) (upperWeight 257) (j*10) 10 + (upperWeight 257)^10*u257 (j+1) ≤ u257 j
private instance (j : ℕ) : Decidable (test257 j) := by unfold test257; infer_instance

private theorem step257_0 : test257 0 := by decide +kernel
private theorem step257_1 : test257 1 := by decide +kernel
private theorem step257_2 : test257 2 := by decide +kernel
private theorem step257_3 : test257 3 := by decide +kernel
private theorem step257_4 : test257 4 := by decide +kernel
private theorem step257_5 : test257 5 := by decide +kernel
private theorem step257_6 : test257 6 := by decide +kernel
private theorem step257_7 : test257 7 := by decide +kernel
private theorem step257_8 : test257 8 := by decide +kernel
private theorem step257_9 : test257 9 := by decide +kernel
private theorem step257_10 : test257 10 := by decide +kernel
private theorem step257_11 : test257 11 := by decide +kernel
private theorem step257_12 : test257 12 := by decide +kernel
private theorem step257_13 : test257 13 := by decide +kernel
private theorem step257_14 : test257 14 := by decide +kernel
private theorem step257_15 : test257 15 := by decide +kernel
private theorem step257_16 : test257 16 := by decide +kernel
private theorem step257_17 : test257 17 := by decide +kernel
private theorem step257_18 : test257 18 := by decide +kernel
private theorem step257_19 : test257 19 := by decide +kernel
private theorem step257_20 : test257 20 := by decide +kernel
private theorem step257_21 : test257 21 := by decide +kernel
private theorem step257_22 : test257 22 := by decide +kernel
private theorem step257_23 : test257 23 := by decide +kernel
private theorem step257_24 : test257 24 := by decide +kernel
private theorem step257_25 : test257 25 := by decide +kernel
private theorem step257_26 : test257 26 := by decide +kernel
private theorem step257_27 : test257 27 := by decide +kernel
private theorem step257_28 : test257 28 := by decide +kernel
private theorem step257_29 : test257 29 := by decide +kernel
private theorem step257_30 : test257 30 := by decide +kernel
private theorem step257_31 : test257 31 := by decide +kernel
private theorem step257_32 : test257 32 := by decide +kernel
private theorem step257_33 : test257 33 := by decide +kernel
private theorem step257_34 : test257 34 := by decide +kernel
private theorem step257_35 : test257 35 := by decide +kernel
private theorem step257_36 : test257 36 := by decide +kernel
private theorem step257_37 : test257 37 := by decide +kernel
private theorem step257_38 : test257 38 := by decide +kernel
private theorem step257_39 : test257 39 := by decide +kernel
private theorem step257_40 : test257 40 := by decide +kernel
private theorem step257_41 : test257 41 := by decide +kernel
private theorem step257_42 : test257 42 := by decide +kernel
private theorem step257_43 : test257 43 := by decide +kernel
private theorem step257_44 : test257 44 := by decide +kernel
private theorem step257_45 : test257 45 := by decide +kernel
private theorem step257_46 : test257 46 := by decide +kernel
private theorem step257_47 : test257 47 := by decide +kernel
private theorem step257_48 : test257 48 := by decide +kernel
private theorem step257_49 : test257 49 := by decide +kernel
private theorem step257_50 : test257 50 := by decide +kernel
private theorem step257_51 : test257 51 := by decide +kernel
private theorem step257_52 : test257 52 := by decide +kernel
private theorem step257_53 : test257 53 := by decide +kernel
private theorem step257_54 : test257 54 := by decide +kernel
private theorem step257_55 : test257 55 := by decide +kernel
private theorem step257_56 : test257 56 := by decide +kernel
private theorem step257_57 : test257 57 := by decide +kernel
private theorem step257_58 : test257 58 := by decide +kernel
private theorem step257_59 : test257 59 := by decide +kernel
private theorem step257_60 : test257 60 := by decide +kernel
private theorem step257_61 : test257 61 := by decide +kernel
private theorem step257_62 : test257 62 := by decide +kernel
private theorem step257_63 : test257 63 := by decide +kernel
private theorem step257_64 : test257 64 := by decide +kernel
private theorem step257_65 : test257 65 := by decide +kernel
private theorem step257_66 : test257 66 := by decide +kernel
private theorem step257_67 : test257 67 := by decide +kernel
private theorem step257_68 : test257 68 := by decide +kernel
private theorem step257_69 : test257 69 := by decide +kernel
private theorem step257_70 : test257 70 := by decide +kernel
private theorem step257_71 : test257 71 := by decide +kernel
private theorem step257_72 : test257 72 := by decide +kernel
private theorem step257_73 : test257 73 := by decide +kernel
private theorem step257_74 : test257 74 := by decide +kernel
private theorem step257_75 : test257 75 := by decide +kernel
private theorem step257_76 : test257 76 := by decide +kernel
private theorem step257_77 : test257 77 := by decide +kernel
private theorem step257_78 : test257 78 := by decide +kernel
private theorem step257_79 : test257 79 := by decide +kernel
private theorem step257_80 : test257 80 := by decide +kernel
private theorem step257_81 : test257 81 := by decide +kernel
private theorem step257_82 : test257 82 := by decide +kernel
private theorem step257_83 : test257 83 := by decide +kernel
private theorem step257_84 : test257 84 := by decide +kernel
private theorem step257_85 : test257 85 := by decide +kernel
private theorem step257_86 : test257 86 := by decide +kernel
private theorem step257_87 : test257 87 := by decide +kernel
private theorem step257_88 : test257 88 := by decide +kernel
private theorem step257_89 : test257 89 := by decide +kernel
private theorem step257_90 : test257 90 := by decide +kernel
private theorem step257_91 : test257 91 := by decide +kernel
private theorem step257_92 : test257 92 := by decide +kernel
private theorem step257_93 : test257 93 := by decide +kernel
private theorem step257_94 : test257 94 := by decide +kernel
private theorem step257_95 : test257 95 := by decide +kernel
private theorem step257_96 : test257 96 := by decide +kernel
private theorem step257_97 : test257 97 := by decide +kernel
private theorem step257_98 : test257 98 := by decide +kernel
private theorem step257_99 : test257 99 := by decide +kernel
private theorem step257_100 : test257 100 := by decide +kernel
private theorem step257_101 : test257 101 := by decide +kernel
private theorem step257_102 : test257 102 := by decide +kernel
private theorem step257_103 : test257 103 := by decide +kernel
private theorem step257_104 : test257 104 := by decide +kernel
private theorem step257_105 : test257 105 := by decide +kernel
private theorem step257_106 : test257 106 := by decide +kernel
private theorem step257_107 : test257 107 := by decide +kernel
private theorem step257_108 : test257 108 := by decide +kernel
private theorem step257_109 : test257 109 := by decide +kernel

theorem bound257 : majorant (twistCoeff 257) (upperWeight 257) 1100 < stepBound 257 := by
  have hs (i : Fin 110) : test257 i.val := by
    obtain ⟨i,hi⟩ := i
    change test257 i
    interval_cases i
    · exact step257_0
    · exact step257_1
    · exact step257_2
    · exact step257_3
    · exact step257_4
    · exact step257_5
    · exact step257_6
    · exact step257_7
    · exact step257_8
    · exact step257_9
    · exact step257_10
    · exact step257_11
    · exact step257_12
    · exact step257_13
    · exact step257_14
    · exact step257_15
    · exact step257_16
    · exact step257_17
    · exact step257_18
    · exact step257_19
    · exact step257_20
    · exact step257_21
    · exact step257_22
    · exact step257_23
    · exact step257_24
    · exact step257_25
    · exact step257_26
    · exact step257_27
    · exact step257_28
    · exact step257_29
    · exact step257_30
    · exact step257_31
    · exact step257_32
    · exact step257_33
    · exact step257_34
    · exact step257_35
    · exact step257_36
    · exact step257_37
    · exact step257_38
    · exact step257_39
    · exact step257_40
    · exact step257_41
    · exact step257_42
    · exact step257_43
    · exact step257_44
    · exact step257_45
    · exact step257_46
    · exact step257_47
    · exact step257_48
    · exact step257_49
    · exact step257_50
    · exact step257_51
    · exact step257_52
    · exact step257_53
    · exact step257_54
    · exact step257_55
    · exact step257_56
    · exact step257_57
    · exact step257_58
    · exact step257_59
    · exact step257_60
    · exact step257_61
    · exact step257_62
    · exact step257_63
    · exact step257_64
    · exact step257_65
    · exact step257_66
    · exact step257_67
    · exact step257_68
    · exact step257_69
    · exact step257_70
    · exact step257_71
    · exact step257_72
    · exact step257_73
    · exact step257_74
    · exact step257_75
    · exact step257_76
    · exact step257_77
    · exact step257_78
    · exact step257_79
    · exact step257_80
    · exact step257_81
    · exact step257_82
    · exact step257_83
    · exact step257_84
    · exact step257_85
    · exact step257_86
    · exact step257_87
    · exact step257_88
    · exact step257_89
    · exact step257_90
    · exact step257_91
    · exact step257_92
    · exact step257_93
    · exact step257_94
    · exact step257_95
    · exact step257_96
    · exact step257_97
    · exact step257_98
    · exact step257_99
    · exact step257_100
    · exact step257_101
    · exact step257_102
    · exact step257_103
    · exact step257_104
    · exact step257_105
    · exact step257_106
    · exact step257_107
    · exact step257_108
    · exact step257_109
  have H := BSDMomentBlocks.bound (coeff 257) (upperWeight 257) 10 110 u257
    (by decide +kernel) hs (by decide +kernel)
  rw [show coeff 257=twistCoeff 257 from funext (coeff_eq 257)] at H
  exact H.trans_lt (by decide +kernel : u257 0 < stepBound 257)
end BSDRankTwoTailCertificates

import BSDEvenGaussianCoefficients
import BSDMomentBlocks

/-! Rational upper certificate for the negative coefficients of the rank-three twist. -/
namespace BSDCubicTailCertificate
open BSDSecondCertificate BSDMomentBlocks BSDEvenGaussianCoefficients

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def tailBound (j : ℕ) : ℚ :=
  ((#[15872368, 4518492, 3254783, 2572270, 1552092, 1583426, 1559263, 1345127, 1260568, 1286017,
    1158458, 1094647, 1061042, 1044167, 1040585, 1003594, 971226, 990833, 974277, 937934,
    934894, 953768, 964782, 947417, 956342, 928668, 943798, 961734, 952534, 926453,
    945156, 955977, 973694, 985175, 982285, 989821, 1001702, 1021924, 1029226, 1040831,
    1055862, 1071058, 1081079, 1082701, 1100406, 1116571, 1139112, 1162109, 1178951, 1194137,
    1214768, 1239292, 1264311, 1281313, 1299214, 1325443, 1345638, 1369307, 1396951, 1418578,
    1440276, 1465932, 1488492, 1518542, 1546196, 1575544, 1606435, 1636582, 1669622, 1692866,
    1722920, 1753429, 1788828, 1811493, 1848064, 1885373, 1916220, 1950640, 1988828, 2027020,
    2067942, 2105195, 2144579, 2186587, 2230731, 2272837, 2313005, 2358106, 2405712, 2454279,
    2503827, 2554090, 2605653, 2658257, 2711286, 2766023, 2821865, 2878834, 2934822, 2994071,
    3052864, 3114497, 3171614, 3233298, 3297224, 3363790, 3430414, 3494362, 3564908, 3634957,
    3706569, 3781399, 3851004, 3926573, 4005844, 4086532, 4167413, 4249732, 4329778, 4416219,
    4505376, 4595560, 4686065, 4780670, 4877185, 4974188, 5074508, 5174310, 5278772, 5384525,
    5492046, 5600993, 5712703, 5826677, 5943056, 6063037, 6185441, 6310316, 6436452, 6561636,
    6693459, 6828590, 6965006, 7105619, 7249071, 7395419, 7543136, 7694866, 7848718, 8006422,
    8166756, 8331210, 8499405, 8669323, 8844344, 9021848, 9203986, 9389801, 9578225, 9771153,
    9968104, 10169159, 10372938, 10581837, 10792238, 11010118, 11232396, 11456837, 11687030, 11920565,
    12161142, 12406658, 12655988, 12911494, 13172158, 13436333, 13706320, 13983031, 14264744, 14552729,
    14846528, 15146209, 15451989, 15763942, 16081352, 16404785, 16735974, 17073849, 17417641, 17769278,
    18126051, 18491013, 18864320, 19243977, 19632485, 20027851, 20431956, 20844427, 21265246, 21694561,
    22131700, 22577521, 23031734, 23496712, 23969776, 24453692, 24946927, 25449658, 25962392, 26486428,
    27021151, 27566617, 28123060, 28690825, 29269930, 29860657, 30462066, 31077052, 31703962, 32342733,
    32994563, 33660467, 34339620, 35032103, 35738097, 36458770, 37194821, 37944172, 38709613, 39490340,
    40285345, 41098649, 41926785, 42773228, 43636730, 44517694, 45415899, 46332528, 47267449, 48221712,
    49195240, 50188422, 51200633, 52233883, 53288010, 54363820, 55461349, 56581035, 57722560, 58886484,
    60075000] : Array ℕ)[j]! : ℚ)/100000000

private def test (j : ℕ) : Prop :=
  block coeff (800/801) (j*16) 16 + (800/801:ℚ)^16*tailBound (j+1) ≤ tailBound j
private instance (j : ℕ) : Decidable (test j) := by unfold test; infer_instance

private theorem step0 : test 0 := by decide +kernel
private theorem step1 : test 1 := by decide +kernel
private theorem step2 : test 2 := by decide +kernel
private theorem step3 : test 3 := by decide +kernel
private theorem step4 : test 4 := by decide +kernel
private theorem step5 : test 5 := by decide +kernel
private theorem step6 : test 6 := by decide +kernel
private theorem step7 : test 7 := by decide +kernel
private theorem step8 : test 8 := by decide +kernel
private theorem step9 : test 9 := by decide +kernel
private theorem step10 : test 10 := by decide +kernel
private theorem step11 : test 11 := by decide +kernel
private theorem step12 : test 12 := by decide +kernel
private theorem step13 : test 13 := by decide +kernel
private theorem step14 : test 14 := by decide +kernel
private theorem step15 : test 15 := by decide +kernel
private theorem step16 : test 16 := by decide +kernel
private theorem step17 : test 17 := by decide +kernel
private theorem step18 : test 18 := by decide +kernel
private theorem step19 : test 19 := by decide +kernel
private theorem step20 : test 20 := by decide +kernel
private theorem step21 : test 21 := by decide +kernel
private theorem step22 : test 22 := by decide +kernel
private theorem step23 : test 23 := by decide +kernel
private theorem step24 : test 24 := by decide +kernel
private theorem step25 : test 25 := by decide +kernel
private theorem step26 : test 26 := by decide +kernel
private theorem step27 : test 27 := by decide +kernel
private theorem step28 : test 28 := by decide +kernel
private theorem step29 : test 29 := by decide +kernel
private theorem step30 : test 30 := by decide +kernel
private theorem step31 : test 31 := by decide +kernel
private theorem step32 : test 32 := by decide +kernel
private theorem step33 : test 33 := by decide +kernel
private theorem step34 : test 34 := by decide +kernel
private theorem step35 : test 35 := by decide +kernel
private theorem step36 : test 36 := by decide +kernel
private theorem step37 : test 37 := by decide +kernel
private theorem step38 : test 38 := by decide +kernel
private theorem step39 : test 39 := by decide +kernel
private theorem step40 : test 40 := by decide +kernel
private theorem step41 : test 41 := by decide +kernel
private theorem step42 : test 42 := by decide +kernel
private theorem step43 : test 43 := by decide +kernel
private theorem step44 : test 44 := by decide +kernel
private theorem step45 : test 45 := by decide +kernel
private theorem step46 : test 46 := by decide +kernel
private theorem step47 : test 47 := by decide +kernel
private theorem step48 : test 48 := by decide +kernel
private theorem step49 : test 49 := by decide +kernel
private theorem step50 : test 50 := by decide +kernel
private theorem step51 : test 51 := by decide +kernel
private theorem step52 : test 52 := by decide +kernel
private theorem step53 : test 53 := by decide +kernel
private theorem step54 : test 54 := by decide +kernel
private theorem step55 : test 55 := by decide +kernel
private theorem step56 : test 56 := by decide +kernel
private theorem step57 : test 57 := by decide +kernel
private theorem step58 : test 58 := by decide +kernel
private theorem step59 : test 59 := by decide +kernel
private theorem step60 : test 60 := by decide +kernel
private theorem step61 : test 61 := by decide +kernel
private theorem step62 : test 62 := by decide +kernel
private theorem step63 : test 63 := by decide +kernel
private theorem step64 : test 64 := by decide +kernel
private theorem step65 : test 65 := by decide +kernel
private theorem step66 : test 66 := by decide +kernel
private theorem step67 : test 67 := by decide +kernel
private theorem step68 : test 68 := by decide +kernel
private theorem step69 : test 69 := by decide +kernel
private theorem step70 : test 70 := by decide +kernel
private theorem step71 : test 71 := by decide +kernel
private theorem step72 : test 72 := by decide +kernel
private theorem step73 : test 73 := by decide +kernel
private theorem step74 : test 74 := by decide +kernel
private theorem step75 : test 75 := by decide +kernel
private theorem step76 : test 76 := by decide +kernel
private theorem step77 : test 77 := by decide +kernel
private theorem step78 : test 78 := by decide +kernel
private theorem step79 : test 79 := by decide +kernel
private theorem step80 : test 80 := by decide +kernel
private theorem step81 : test 81 := by decide +kernel
private theorem step82 : test 82 := by decide +kernel
private theorem step83 : test 83 := by decide +kernel
private theorem step84 : test 84 := by decide +kernel
private theorem step85 : test 85 := by decide +kernel
private theorem step86 : test 86 := by decide +kernel
private theorem step87 : test 87 := by decide +kernel
private theorem step88 : test 88 := by decide +kernel
private theorem step89 : test 89 := by decide +kernel
private theorem step90 : test 90 := by decide +kernel
private theorem step91 : test 91 := by decide +kernel
private theorem step92 : test 92 := by decide +kernel
private theorem step93 : test 93 := by decide +kernel
private theorem step94 : test 94 := by decide +kernel
private theorem step95 : test 95 := by decide +kernel
private theorem step96 : test 96 := by decide +kernel
private theorem step97 : test 97 := by decide +kernel
private theorem step98 : test 98 := by decide +kernel
private theorem step99 : test 99 := by decide +kernel
private theorem step100 : test 100 := by decide +kernel
private theorem step101 : test 101 := by decide +kernel
private theorem step102 : test 102 := by decide +kernel
private theorem step103 : test 103 := by decide +kernel
private theorem step104 : test 104 := by decide +kernel
private theorem step105 : test 105 := by decide +kernel
private theorem step106 : test 106 := by decide +kernel
private theorem step107 : test 107 := by decide +kernel
private theorem step108 : test 108 := by decide +kernel
private theorem step109 : test 109 := by decide +kernel
private theorem step110 : test 110 := by decide +kernel
private theorem step111 : test 111 := by decide +kernel
private theorem step112 : test 112 := by decide +kernel
private theorem step113 : test 113 := by decide +kernel
private theorem step114 : test 114 := by decide +kernel
private theorem step115 : test 115 := by decide +kernel
private theorem step116 : test 116 := by decide +kernel
private theorem step117 : test 117 := by decide +kernel
private theorem step118 : test 118 := by decide +kernel
private theorem step119 : test 119 := by decide +kernel
private theorem step120 : test 120 := by decide +kernel
private theorem step121 : test 121 := by decide +kernel
private theorem step122 : test 122 := by decide +kernel
private theorem step123 : test 123 := by decide +kernel
private theorem step124 : test 124 := by decide +kernel
private theorem step125 : test 125 := by decide +kernel
private theorem step126 : test 126 := by decide +kernel
private theorem step127 : test 127 := by decide +kernel
private theorem step128 : test 128 := by decide +kernel
private theorem step129 : test 129 := by decide +kernel
private theorem step130 : test 130 := by decide +kernel
private theorem step131 : test 131 := by decide +kernel
private theorem step132 : test 132 := by decide +kernel
private theorem step133 : test 133 := by decide +kernel
private theorem step134 : test 134 := by decide +kernel
private theorem step135 : test 135 := by decide +kernel
private theorem step136 : test 136 := by decide +kernel
private theorem step137 : test 137 := by decide +kernel
private theorem step138 : test 138 := by decide +kernel
private theorem step139 : test 139 := by decide +kernel
private theorem step140 : test 140 := by decide +kernel
private theorem step141 : test 141 := by decide +kernel
private theorem step142 : test 142 := by decide +kernel
private theorem step143 : test 143 := by decide +kernel
private theorem step144 : test 144 := by decide +kernel
private theorem step145 : test 145 := by decide +kernel
private theorem step146 : test 146 := by decide +kernel
private theorem step147 : test 147 := by decide +kernel
private theorem step148 : test 148 := by decide +kernel
private theorem step149 : test 149 := by decide +kernel
private theorem step150 : test 150 := by decide +kernel
private theorem step151 : test 151 := by decide +kernel
private theorem step152 : test 152 := by decide +kernel
private theorem step153 : test 153 := by decide +kernel
private theorem step154 : test 154 := by decide +kernel
private theorem step155 : test 155 := by decide +kernel
private theorem step156 : test 156 := by decide +kernel
private theorem step157 : test 157 := by decide +kernel
private theorem step158 : test 158 := by decide +kernel
private theorem step159 : test 159 := by decide +kernel
private theorem step160 : test 160 := by decide +kernel
private theorem step161 : test 161 := by decide +kernel
private theorem step162 : test 162 := by decide +kernel
private theorem step163 : test 163 := by decide +kernel
private theorem step164 : test 164 := by decide +kernel
private theorem step165 : test 165 := by decide +kernel
private theorem step166 : test 166 := by decide +kernel
private theorem step167 : test 167 := by decide +kernel
private theorem step168 : test 168 := by decide +kernel
private theorem step169 : test 169 := by decide +kernel
private theorem step170 : test 170 := by decide +kernel
private theorem step171 : test 171 := by decide +kernel
private theorem step172 : test 172 := by decide +kernel
private theorem step173 : test 173 := by decide +kernel
private theorem step174 : test 174 := by decide +kernel
private theorem step175 : test 175 := by decide +kernel
private theorem step176 : test 176 := by decide +kernel
private theorem step177 : test 177 := by decide +kernel
private theorem step178 : test 178 := by decide +kernel
private theorem step179 : test 179 := by decide +kernel
private theorem step180 : test 180 := by decide +kernel
private theorem step181 : test 181 := by decide +kernel
private theorem step182 : test 182 := by decide +kernel
private theorem step183 : test 183 := by decide +kernel
private theorem step184 : test 184 := by decide +kernel
private theorem step185 : test 185 := by decide +kernel
private theorem step186 : test 186 := by decide +kernel
private theorem step187 : test 187 := by decide +kernel
private theorem step188 : test 188 := by decide +kernel
private theorem step189 : test 189 := by decide +kernel
private theorem step190 : test 190 := by decide +kernel
private theorem step191 : test 191 := by decide +kernel
private theorem step192 : test 192 := by decide +kernel
private theorem step193 : test 193 := by decide +kernel
private theorem step194 : test 194 := by decide +kernel
private theorem step195 : test 195 := by decide +kernel
private theorem step196 : test 196 := by decide +kernel
private theorem step197 : test 197 := by decide +kernel
private theorem step198 : test 198 := by decide +kernel
private theorem step199 : test 199 := by decide +kernel
private theorem step200 : test 200 := by decide +kernel
private theorem step201 : test 201 := by decide +kernel
private theorem step202 : test 202 := by decide +kernel
private theorem step203 : test 203 := by decide +kernel
private theorem step204 : test 204 := by decide +kernel
private theorem step205 : test 205 := by decide +kernel
private theorem step206 : test 206 := by decide +kernel
private theorem step207 : test 207 := by decide +kernel
private theorem step208 : test 208 := by decide +kernel
private theorem step209 : test 209 := by decide +kernel
private theorem step210 : test 210 := by decide +kernel
private theorem step211 : test 211 := by decide +kernel
private theorem step212 : test 212 := by decide +kernel
private theorem step213 : test 213 := by decide +kernel
private theorem step214 : test 214 := by decide +kernel
private theorem step215 : test 215 := by decide +kernel
private theorem step216 : test 216 := by decide +kernel
private theorem step217 : test 217 := by decide +kernel
private theorem step218 : test 218 := by decide +kernel
private theorem step219 : test 219 := by decide +kernel
private theorem step220 : test 220 := by decide +kernel
private theorem step221 : test 221 := by decide +kernel
private theorem step222 : test 222 := by decide +kernel
private theorem step223 : test 223 := by decide +kernel
private theorem step224 : test 224 := by decide +kernel
private theorem step225 : test 225 := by decide +kernel
private theorem step226 : test 226 := by decide +kernel
private theorem step227 : test 227 := by decide +kernel
private theorem step228 : test 228 := by decide +kernel
private theorem step229 : test 229 := by decide +kernel
private theorem step230 : test 230 := by decide +kernel
private theorem step231 : test 231 := by decide +kernel
private theorem step232 : test 232 := by decide +kernel
private theorem step233 : test 233 := by decide +kernel
private theorem step234 : test 234 := by decide +kernel
private theorem step235 : test 235 := by decide +kernel
private theorem step236 : test 236 := by decide +kernel
private theorem step237 : test 237 := by decide +kernel
private theorem step238 : test 238 := by decide +kernel
private theorem step239 : test 239 := by decide +kernel
private theorem step240 : test 240 := by decide +kernel
private theorem step241 : test 241 := by decide +kernel
private theorem step242 : test 242 := by decide +kernel
private theorem step243 : test 243 := by decide +kernel
private theorem step244 : test 244 := by decide +kernel
private theorem step245 : test 245 := by decide +kernel
private theorem step246 : test 246 := by decide +kernel
private theorem step247 : test 247 := by decide +kernel
private theorem step248 : test 248 := by decide +kernel
private theorem step249 : test 249 := by decide +kernel

theorem upper : majorant coeff (800/801) 4000<4/25 := by
  have hs (i : Fin 250) : test i.val := by
    obtain ⟨i,hi⟩ := i
    change test i
    interval_cases i
    · exact step0
    · exact step1
    · exact step2
    · exact step3
    · exact step4
    · exact step5
    · exact step6
    · exact step7
    · exact step8
    · exact step9
    · exact step10
    · exact step11
    · exact step12
    · exact step13
    · exact step14
    · exact step15
    · exact step16
    · exact step17
    · exact step18
    · exact step19
    · exact step20
    · exact step21
    · exact step22
    · exact step23
    · exact step24
    · exact step25
    · exact step26
    · exact step27
    · exact step28
    · exact step29
    · exact step30
    · exact step31
    · exact step32
    · exact step33
    · exact step34
    · exact step35
    · exact step36
    · exact step37
    · exact step38
    · exact step39
    · exact step40
    · exact step41
    · exact step42
    · exact step43
    · exact step44
    · exact step45
    · exact step46
    · exact step47
    · exact step48
    · exact step49
    · exact step50
    · exact step51
    · exact step52
    · exact step53
    · exact step54
    · exact step55
    · exact step56
    · exact step57
    · exact step58
    · exact step59
    · exact step60
    · exact step61
    · exact step62
    · exact step63
    · exact step64
    · exact step65
    · exact step66
    · exact step67
    · exact step68
    · exact step69
    · exact step70
    · exact step71
    · exact step72
    · exact step73
    · exact step74
    · exact step75
    · exact step76
    · exact step77
    · exact step78
    · exact step79
    · exact step80
    · exact step81
    · exact step82
    · exact step83
    · exact step84
    · exact step85
    · exact step86
    · exact step87
    · exact step88
    · exact step89
    · exact step90
    · exact step91
    · exact step92
    · exact step93
    · exact step94
    · exact step95
    · exact step96
    · exact step97
    · exact step98
    · exact step99
    · exact step100
    · exact step101
    · exact step102
    · exact step103
    · exact step104
    · exact step105
    · exact step106
    · exact step107
    · exact step108
    · exact step109
    · exact step110
    · exact step111
    · exact step112
    · exact step113
    · exact step114
    · exact step115
    · exact step116
    · exact step117
    · exact step118
    · exact step119
    · exact step120
    · exact step121
    · exact step122
    · exact step123
    · exact step124
    · exact step125
    · exact step126
    · exact step127
    · exact step128
    · exact step129
    · exact step130
    · exact step131
    · exact step132
    · exact step133
    · exact step134
    · exact step135
    · exact step136
    · exact step137
    · exact step138
    · exact step139
    · exact step140
    · exact step141
    · exact step142
    · exact step143
    · exact step144
    · exact step145
    · exact step146
    · exact step147
    · exact step148
    · exact step149
    · exact step150
    · exact step151
    · exact step152
    · exact step153
    · exact step154
    · exact step155
    · exact step156
    · exact step157
    · exact step158
    · exact step159
    · exact step160
    · exact step161
    · exact step162
    · exact step163
    · exact step164
    · exact step165
    · exact step166
    · exact step167
    · exact step168
    · exact step169
    · exact step170
    · exact step171
    · exact step172
    · exact step173
    · exact step174
    · exact step175
    · exact step176
    · exact step177
    · exact step178
    · exact step179
    · exact step180
    · exact step181
    · exact step182
    · exact step183
    · exact step184
    · exact step185
    · exact step186
    · exact step187
    · exact step188
    · exact step189
    · exact step190
    · exact step191
    · exact step192
    · exact step193
    · exact step194
    · exact step195
    · exact step196
    · exact step197
    · exact step198
    · exact step199
    · exact step200
    · exact step201
    · exact step202
    · exact step203
    · exact step204
    · exact step205
    · exact step206
    · exact step207
    · exact step208
    · exact step209
    · exact step210
    · exact step211
    · exact step212
    · exact step213
    · exact step214
    · exact step215
    · exact step216
    · exact step217
    · exact step218
    · exact step219
    · exact step220
    · exact step221
    · exact step222
    · exact step223
    · exact step224
    · exact step225
    · exact step226
    · exact step227
    · exact step228
    · exact step229
    · exact step230
    · exact step231
    · exact step232
    · exact step233
    · exact step234
    · exact step235
    · exact step236
    · exact step237
    · exact step238
    · exact step239
    · exact step240
    · exact step241
    · exact step242
    · exact step243
    · exact step244
    · exact step245
    · exact step246
    · exact step247
    · exact step248
    · exact step249
  have h := BSDMomentBlocks.bound coeff (800/801) 16 250 tailBound (by norm_num) hs (by decide +kernel)
  exact h.trans_lt (by decide +kernel : tailBound 0 < 4/25)

end BSDCubicTailCertificate

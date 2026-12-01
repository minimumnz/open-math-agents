import BSDFermatLucas

/-! Lucas certificates for the three prime divisors of the shifted-pencil example. -/
namespace BSDFermatMovingPrimes
set_option maxRecDepth 10000

theorem parameter1 : Nat.Prime 767551 := by
  refine BSDFermatLucas.check 7 [2, 3, 5, 5, 7, 17, 43] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime23431 : Nat.Prime 23431 := by
  refine BSDFermatLucas.check 3 [2, 3, 5, 11, 71] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime71569 : Nat.Prime 71569 := by
  refine BSDFermatLucas.check 19 [2, 2, 2, 2, 3, 3, 7, 71] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime467543 : Nat.Prime 467543 := by
  refine BSDFermatLucas.check 5 [2, 31, 7541] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime2805259 : Nat.Prime 2805259 := by
  refine BSDFermatLucas.check 2 [2, 3, 467543] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime467543
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime373431421350061 : Nat.Prime 373431421350061 := by
  refine BSDFermatLucas.check 2 [2, 2, 3, 5, 31, 71569, 2805259] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime71569
    · exact prime2805259
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

theorem cubicPrime1 : Nat.Prime 262496149009598378731 := by
  refine BSDFermatLucas.check 10 [2, 3, 5, 23431, 373431421350061] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime23431
    · exact prime373431421350061
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime4514903 : Nat.Prime 4514903 := by
  refine BSDFermatLucas.check 5 [2, 7, 31, 101, 103] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime940421 : Nat.Prime 940421 := by
  refine BSDFermatLucas.check 2 [2, 2, 5, 13, 3617] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime4581431264406677 : Nat.Prime 4581431264406677 := by
  refine BSDFermatLucas.check 2 [2, 2, 419, 983, 2957, 940421] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime940421
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime171161 : Nat.Prime 171161 := by
  refine BSDFermatLucas.check 6 [2, 2, 2, 5, 11, 389] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime1231674557 : Nat.Prime 1231674557 := by
  refine BSDFermatLucas.check 2 [2, 2, 7, 257, 171161] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime171161
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime7924594099739 : Nat.Prime 7924594099739 := by
  refine BSDFermatLucas.check 2 [2, 3217, 1231674557] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime1231674557
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime15849188199479 : Nat.Prime 15849188199479 := by
  refine BSDFermatLucas.check 13 [2, 7924594099739] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl
    · norm_num
    · exact prime7924594099739
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl
    all_goals decide +kernel

private theorem prime12108779784401957 : Nat.Prime 12108779784401957 := by
  refine BSDFermatLucas.check 2 [2, 2, 191, 15849188199479] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime15849188199479
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    all_goals decide +kernel

theorem sexticPrime1 : Nat.Prime 1343503337271408593300319176212573927258189 := by
  refine BSDFermatLucas.check 19 [2, 2, 3, 3, 149, 4514903, 4581431264406677, 12108779784401957] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime4514903
    · exact prime4581431264406677
    · exact prime12108779784401957
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

theorem parameter2 : Nat.Prime 1137781 := by
  refine BSDFermatLucas.check 2 [2, 2, 3, 3, 3, 5, 7, 7, 43] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime4837793 : Nat.Prime 4837793 := by
  refine BSDFermatLucas.check 3 [2, 2, 2, 2, 2, 17, 8893] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime290267581 : Nat.Prime 290267581 := by
  refine BSDFermatLucas.check 2 [2, 2, 3, 5, 4837793] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime4837793
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime4336919 : Nat.Prime 4336919 := by
  refine BSDFermatLucas.check 11 [2, 37, 103, 569] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime8673839 : Nat.Prime 8673839 := by
  refine BSDFermatLucas.check 11 [2, 4336919] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl
    · norm_num
    · exact prime4336919
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl
    all_goals decide +kernel

private theorem prime19637571497 : Nat.Prime 19637571497 := by
  refine BSDFermatLucas.check 3 [2, 2, 2, 283, 8673839] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime8673839
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    all_goals decide +kernel

theorem cubicPrime2 : Nat.Prime 855022556272310813551 := by
  refine BSDFermatLucas.check 3 [2, 3, 5, 5, 290267581, 19637571497] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime290267581
    · exact prime19637571497
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime13003 : Nat.Prime 13003 := by
  refine BSDFermatLucas.check 5 [2, 3, 11, 197] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime364303 : Nat.Prime 364303 := by
  refine BSDFermatLucas.check 3 [2, 3, 3, 37, 547] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime104214701999 : Nat.Prime 104214701999 := by
  refine BSDFermatLucas.check 7 [2, 11, 13003, 364303] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime13003
    · exact prime364303
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime480409 : Nat.Prime 480409 := by
  refine BSDFermatLucas.check 14 [2, 2, 2, 3, 37, 541] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime863693 : Nat.Prime 863693 := by
  refine BSDFermatLucas.check 2 [2, 2, 263, 821] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime1465269781666405237 : Nat.Prime 1465269781666405237 := by
  refine BSDFermatLucas.check 2 [2, 2, 3, 29, 113, 5519, 7817, 863693] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime863693
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

private theorem prime7598824006715491682020252495309 : Nat.Prime 7598824006715491682020252495309 := by
  refine BSDFermatLucas.check 2 [2, 2, 3, 59, 79, 193, 480409, 1465269781666405237] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime480409
    · exact prime1465269781666405237
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

theorem sexticPrime2 : Nat.Prime 14254365229248638527533069841464544447608439 := by
  refine BSDFermatLucas.check 43 [2, 3, 3, 104214701999, 7598824006715491682020252495309] (by decide) ?_ (by decide +kernel) ?_
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · exact prime104214701999
    · exact prime7598824006715491682020252495309
  · intro q hq
    simp at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

end BSDFermatMovingPrimes

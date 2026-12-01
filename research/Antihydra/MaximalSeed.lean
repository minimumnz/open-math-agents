import FirstHit
import SeedEight
namespace Antihydra
open Finset
open scoped Classical

theorem seed_eight_any_cutoff (k : ℕ) :
    (((range (2^k)).filter (fun q => ∃ t, 131072 ≤ t ∧ t ≤ 131072+k ∧
      Even (orbit (8+2^131073*q) t) ∧
      3*Nat.count (fun i => orbit (8+2^131073*q) i%4=3) t <
        Nat.count (fun i => Odd (orbit (8+2^131073*q) i)) t)).card : ℚ) / 2^k ≤
    (3/4:ℚ)^32747 := by
  have eq (q : ℕ) : crosses (8+2^131073*q) 131072 k ↔
      ∃ t, 131072 ≤ t ∧ t ≤ 131072+k ∧ Even (orbit (8+2^131073*q) t) ∧
        3*Nat.count (fun i => orbit (8+2^131073*q) i%4=3) t <
          Nat.count (fun i => Odd (orbit (8+2^131073*q) i)) t := by
    unfold crosses failure switchCredit
    apply exists_congr; intro t
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    omega
  have bound := hit_bound k 131072 8
  rw [div_le_iff₀ (by positivity),card_filter]
  push_cast
  calc _ = hitCount 8 131072 k := by
              unfold hitCount
              apply sum_congr rfl
              intro q _
              exact if_congr (eq q).symm rfl rfl
       _ ≤ _ := bound
       _ ≤ _ := by
              rw [massTerm,seed_credit,mul_comm ((3/4:ℚ)^32747)]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have h : marker (orbit 8 131072) ≤ 1 := by unfold marker; split <;> norm_num
              calc _ ≤ (4/3:ℚ)^(-(32747:ℤ)) * 1 := mul_le_mul_of_nonneg_left h (by positivity)
                   _ = _ := by rw [mul_one,zpow_neg]; change ((4/3:ℚ)^(32747:ℕ))⁻¹ = _
                               rw [←inv_pow,inv_div]

#print axioms seed_eight_any_cutoff
end Antihydra

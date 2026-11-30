import BSDFermatSymbolDivisibility

/-! Exact analytic rank zero and order-at-least-two examples, including composite twists. -/
namespace BSDFermatCentralExamples
open BSDFermatTwistParity BSDFermatTwistCoefficients BSDFermatCentralTest

/-- In even sign, vanishing of the computed norm forces order at least two. -/
theorem order_ge_two_iff {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=1) {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) :
    2 ≤ meromorphicOrderAt L 1 ↔ score D.natAbs=0 := by
  obtain ⟨k,hk,hodd⟩ := order hD hs ha hL
  have he := Nat.not_odd_iff_even.mp (fun h ↦ (by omega : D.natAbs%3≠2) (hodd.mp h))
  have hz := order_zero_iff hD hs ha hL
  rw [hk] at hz ⊢
  have hz' : k=0 ↔ score D.natAbs≠0 := by simpa using hz
  obtain ⟨j,hj⟩ := he
  constructor
  · intro h; by_contra hn; rw [hz'.mpr hn] at h; exact (by decide : ¬ (2:WithTop ℤ)≤(0:ℕ)) h
  · intro h; have hn : k≠0 := fun e ↦ hz'.mp e h
    exact_mod_cast (show 2≤k by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem values : score 7=27 ∧ score 13=81 ∧ score 31=0 ∧ score 85=0 ∧ score 91=27 ∧ score 109=0 := by
  decide +kernel

private theorem away_mul {p q : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hq : q.Prime) (hq5 : 5≤q) : Away (p*q) := by
  intro k hk hd
  rcases hk.dvd_mul.mp hd with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hk hp).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq hk hq).mp h; omega

theorem order_85 {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E 85) L) :
    2 ≤ meromorphicOrderAt L 1 := by
  have sf : Squarefree (5*17:ℕ) := (Nat.squarefree_mul (by decide)).mpr
    ⟨(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 17).squarefree⟩
  exact (order_ge_two_iff (D:=85) (by decide) sf (away_mul (p:=5) (q:=17) (by decide) (by decide) (by decide) (by decide))
    (by decide) hL).mpr values.2.2.2.1

theorem order_neg91 {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E (-91)) L) :
    meromorphicOrderAt L 1=0 := by
  have sf : Squarefree (7*13:ℕ) := (Nat.squarefree_mul (by decide)).mpr
    ⟨(by decide : Nat.Prime 7).squarefree,(by decide : Nat.Prime 13).squarefree⟩
  have ha : (-91:ℤ).natAbs=7*13 := by decide
  apply (order_zero_iff (D:=-91) (by decide) (ha ▸ sf) (ha ▸ away_mul (p:=7) (q:=13) (by decide) (by decide) (by decide) (by decide)) hL).mpr
  change score 91≠0; rw [values.2.2.2.2.1]; decide

theorem order_109 {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E 109) L) :
    2 ≤ meromorphicOrderAt L 1 := by
  have hp : Nat.Prime 109 := by decide
  exact (order_ge_two_iff (D:=109) (by decide) hp.squarefree (BSDMordellPrior.OMAF36.leadF2_prime_factors hp (by decide))
    (by decide) hL).mpr values.2.2.2.2.2

end BSDFermatCentralExamples

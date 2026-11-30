import BSDCuspTwist
import BSDCentralCertificate

/-! Exact finite rational majorants for the negative contributions to the second
Mellin moment, with geometric bounds on the infinite tails. -/

namespace BSDSecondCertificate
open BSDPrimeAbel BSDCentralCertificate OMABL
open scoped Topology

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def coeff65 (m : ℕ) := primeCharacter 5 m * twistCoeff 13 m

theorem coeff65_eq (m : ℕ) : (coeff65 m:ℝ)=leadB_tw 65 m := by
  rw [← BSDCuspTwist.twist_5_13]; unfold BSDCuspTwist.twist coeff65
  rw [primeCharacter_eq (by decide : Nat.Prime 5),twistCoeff_eq (by decide : Nat.Prime 13) (by decide)]
  push_cast; rfl

def majorant (a : ℕ → ℤ) (q : ℚ) (M : ℕ) : ℚ :=
  (∑ m ∈ Finset.range M, (max 0 (-a m):ℚ)*q^m/(m:ℚ)^2) + 3*q^M/(M*(1-q))

def headBound (N : ℕ) := 9*((11/10:ℚ)/N)*(lowerWeight N)^21

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check41 : majorant (twistCoeff 41) (upperWeight 41) 250 < headBound 41 := by decide +kernel
theorem check65 : majorant coeff65 (upperWeight 65) 210 < headBound 65 := by decide +kernel

noncomputable def loss (c : ℕ → ℝ) (q : ℝ) (m : ℕ) := max 0 (-c m)*q^m/(m:ℝ)^2

theorem loss_bound (c : ℕ → ℝ) (hc : ∀ m : ℕ, |c m|≤3*m) {q : ℝ} (hq : 0≤q) (m : ℕ) :
    loss c q m ≤ 3*q^m := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp [loss]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha : max 0 (-c m)≤3*(m:ℝ) := max_le (by positivity) (by have := (abs_le.mp (hc m)).1; linarith)
  unfold loss
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (3*(m:ℝ))*q^m := mul_le_mul_of_nonneg_right ha (pow_nonneg hq _)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hq m) (by positivity : (0:ℝ) ≤ m)) (sub_nonneg.mpr hm1)]

theorem sum_loss_le (a : ℕ → ℤ) (ha : ∀ m : ℕ, |(a m:ℝ)|≤3*m) (q : ℚ)
    (hq0 : 0≤q) (hq1 : q<1) {x : ℝ} (hx : 0≤x) (hxq : x≤q) (M : ℕ) (hM : 0<M) :
    ∑' n, loss (fun m ↦ (a m:ℝ)) x n ≤ (majorant a q M:ℝ) := by
  have hq : 0≤(q:ℝ) := by exact_mod_cast hq0
  have hq' : (q:ℝ)<1 := by exact_mod_cast hq1
  let f := loss (fun m ↦ (a m:ℝ)) x
  have H (m : ℕ) : 0≤f m := by unfold f loss; positivity
  have hmono (m : ℕ) : f m≤loss (fun m ↦ (a m:ℝ)) q m := by
    dsimp [f,loss]; gcongr
  have hf : Summable f := Summable.of_nonneg_of_le H
    (fun m ↦ (hmono m).trans (loss_bound _ ha hq m)) ((summable_geometric_of_lt_one hq hq').mul_left 3)
  have hMt : (0:ℝ)<M := by exact_mod_cast hM
  have hg := (hasSum_geometric_of_lt_one hq hq').mul_left (3*(q:ℝ)^M/M)
  have hu (j : ℕ) : f (j+M)≤(3*(q:ℝ)^M/M)*(q:ℝ)^j := by
    apply (hmono _).trans
    have hj : (0:ℝ)<(j+M:ℕ) := by positivity
    have hh : max 0 (-(a (j+M):ℝ))≤3*(j+M:ℕ) := max_le (by positivity) (by
      have := (abs_le.mp (ha (j+M))).1; linarith)
    unfold loss; rw [pow_add,div_le_iff₀ (sq_pos_of_pos hj)]
    calc
      _ ≤ (3*(j+M:ℕ))*((q:ℝ)^j*(q:ℝ)^M) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ _ := by
        field_simp
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq j) (pow_nonneg hq M)) (by positivity : 0≤(j:ℝ))) (by positivity : 0≤(j:ℝ)+M)]
  have htail := hasSum_le hu ((summable_nat_add_iff M).mpr hf).hasSum hg
  rw [← hf.sum_add_tsum_nat_add M]
  unfold majorant; push_cast
  apply add_le_add (Finset.sum_le_sum (fun m _ ↦ hmono m)) _
  convert htail using 1
  rw [div_eq_mul_inv,mul_inv_rev]; ring

theorem negative_moment_bound {N : ℕ} (hN : N=41 ∨ N=65) :
    ∑' m, loss (leadB_tw N) (Real.exp (-(scale N))) m <
       9*scale N*(Real.exp (-(scale N)))^21 := by
  have hn : 0<N := by rcases hN with rfl|rfl <;> decide
  obtain ⟨hlo,hhi,hu⟩ := bounds_weight hn
  have hl : 0≤(lowerWeight N:ℝ) := by rcases hN with rfl|rfl <;> norm_num [lowerWeight]
  have hscale : (11/10:ℝ)/N ≤ scale N := scale_lower hn
  have hhead : (headBound N:ℝ) ≤ 9*scale N*(Real.exp (-(scale N)))^21 := by
    have hk : 0<scale N := by unfold scale; positivity
    unfold headBound; push_cast; gcongr <;> first | positivity | exact hlo
  apply lt_of_lt_of_le _ hhead
  have hnq : 0≤upperWeight N := by unfold upperWeight; positivity
  have hbound := leadB_tw_bound N
  have hgen (a : ℕ → ℤ) (he : ∀ m, (a m:ℝ)=leadB_tw N m) (M : ℕ) (hm : 0<M)
      (hnum : majorant a (upperWeight N) M < headBound N) :
      (∑' m, loss (leadB_tw N) (Real.exp (-(scale N))) m) < (headBound N:ℝ) := by
    have H := sum_loss_le a (by simpa only [he] using hbound) (upperWeight N) hnq
      (by exact_mod_cast hu) (Real.exp_pos _).le hhi M hm
    simp only [he] at H
    exact H.trans_lt (by exact_mod_cast hnum : (majorant a (upperWeight N) M:ℝ)<(headBound N:ℝ))
  rcases hN with rfl|rfl
  · exact hgen (twistCoeff 41) (fun m ↦ by unfold leadB_tw; exact_mod_cast twistCoeff_eq (by decide : Nat.Prime 41) (by decide) m) 250 (by decide) check41
  · exact hgen coeff65 coeff65_eq 210 (by decide) check65

end BSDSecondCertificate

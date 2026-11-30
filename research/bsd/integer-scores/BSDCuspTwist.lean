import BSDPrimeFamilyExtension
import BSDPrimeAbel

/-! Birch's finite character sum, with an arbitrary Fourier series as input,
and the identification of the normalized cusp value with the actual central L-value. -/

namespace BSDCuspTwist
noncomputable section
open OMABL Complex Filter BSDPrimeGauss BSDPrimeAbel
open scoped Topology

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

def twist (p : ℕ) [Fact p.Prime] (c₀ : ℕ → ℝ) (m : ℕ) : ℝ := (legendreSym p m:ℝ)*c₀ m

theorem birch (p : ℕ) [Fact p.Prime] (hp : p≠2) (c₀ : ℕ → ℝ)
    (hc : ∀ m : ℕ, |c₀ m|≤3*m) {z : ℂ} (hz : 0<z.im) :
    (∑ a : Fin p, (legendreSym p a.val:ℂ)*leadB_F c₀ (z+(a.val:ℂ)/p)) =
      leadB_G p*leadB_F (twist p c₀) z := by
  have ha (a : Fin p) : 0 < (z+(a.val:ℂ)/p).im := by simpa [Complex.div_natCast_im] using hz
  have H := hasSum_sum (s:=Finset.univ) (fun (a : Fin p) _ ↦
    ((leadB_summable_F hc (ha a)).hasSum).mul_left (legendreSym p a.val:ℂ))
  unfold leadB_F
  rw [← H.tsum_eq,← tsum_mul_left]
  apply tsum_congr; intro m
  have hg := leadB_gauss hp m
  rw [← Fin.sum_univ_eq_sum_range] at hg
  calc
    _ = ((c₀ m:ℂ)/m*leadB_e m z)*
        ∑ a : Fin p, (legendreSym p a.val:ℂ)*leadB_e m ((a.val:ℂ)/p) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; rw [leadB_e_add]; ring
    _ = _ := by rw [hg]; unfold twist; push_cast; ring

theorem gauss_eq (p : ℕ) [Fact p.Prime] : leadB_G p=gauss p := by
  unfold leadB_G gauss gaussSum
  rw [← leadB_sum_range_zmod p]
  apply Finset.sum_congr rfl; intro a _
  rw [show (a:ZMod p)=((a:ℤ):ZMod p) by norm_cast,chi_jacobi,ZMod.stdAddChar_coe,
    jacobiSym.legendreSym.to_jacobiSym]
  unfold leadB_e; push_cast; congr 2; ring

theorem gauss_nonzero (p : ℕ) [Fact p.Prime] (hp : p≠2) : leadB_G p≠0 := by
  rw [gauss_eq]; exact gauss_ne_zero p hp

theorem twist_5_13 : twist 5 (leadB_tw 13)=leadB_tw 65 := by
  funext m
  by_cases hm : m%4=1
  · have hp := jacobiSym.quadratic_reciprocity_one_mod_four hm (by decide : Odd 5)
    unfold twist leadB_tw OMATW.twCoeff
    rw [jacobiSym.legendreSym.to_jacobiSym,hp,show ((65:ℕ):ℤ)=((5:ℕ):ℤ)*((13:ℕ):ℤ) by norm_num,jacobiSym.mul_left]
    push_cast; ring
  · have h0 := leadB_c_supp m hm
    have hz := leadB_tw_eq (p:=13) (by decide) m
    rw [h0,mul_zero] at hz
    have hz' := OMARN.leadN_twCoeff_supp 1 (Or.inl rfl) (65:ℤ) hm
    unfold twist; rw [hz,mul_zero]; exact hz'.symm

theorem central_eq_omega {N : ℕ} (hsq : Squarefree N) (ho : Odd N) (hr : N%8=1 ∨ N%8=3) :
    canonical N 1=(leadB_omega (leadB_tw N) (scale N):ℂ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale N := by unfold scale; positivity
  have hb := leadB_tw_bound N
  have h := OMACM8.cm8HE_mellin_theta_one hk hb (even_theta hsq ho hr)
  unfold canonical theta
  simp only [show c N=leadB_tw N from rfl]
  rw [Complex.cpow_one,Complex.Gamma_one,inv_one,mul_one,h]
  unfold leadB_omega; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']

/-- Central vanishing and even functional-equation sign force every continuation
to have an even order of at least two. -/
theorem order_lower {N : ℕ} (hsq : Squarefree N) (ho : Odd N) (hr : N%8=1)
    (h0 : leadB_omega (leadB_tw N) (scale N)=0) :
    canonical N 1=0 ∧ Differentiable ℂ (canonical N) ∧
    HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve N) (canonical N) ∧
    ∀ L, HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve N) L →
      ∃ k : ℕ, 2≤k ∧ Even k ∧ meromorphicOrderAt L 1=k := by
  obtain ⟨hd,hL⟩ := continuation_even hsq ho (.inl hr)
  have hc : canonical N 1=0 := by rw [central_eq_omega hsq ho (.inl hr),h0,ofReal_zero]
  refine ⟨hc,hd,hL,?_⟩
  intro L hM
  have hm := OMARN.leadN_congruentNumber_order_parity N hsq L (by
    simpa [BSDRankSampling.congruentCurve] using hM)
  obtain ⟨k,hk,hpar⟩ := hm
  have hk0 : k≠0 := by
    rintro rfl
    have hz : meromorphicOrderAt (canonical N) 1=0 := by
      rw [meromorphicOrderAt_congr (hL.unique hM 1),hk]; rfl
    exact (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hz hc
  have hno : ¬Odd k := by rw [hpar]; omega
  have hev : Even k := Nat.not_odd_iff_even.mp hno
  exact ⟨k,by obtain ⟨j,hj⟩ := hev; omega,hev,hk⟩

end
end BSDCuspTwist

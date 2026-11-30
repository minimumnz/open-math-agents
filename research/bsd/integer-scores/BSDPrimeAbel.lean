import BSDPrimeGauss

/-! The negative-discriminant Abel boundary value and the actual Hasse–Weil continuation. -/

noncomputable section
open OMATW OMACM8 OMARN MeasureTheory Complex Real Filter Set
open scoped Topology

namespace BSDPrimeAbel
open BSDPrimeGauss

def scale (p : ℕ) : ℝ := π/((p:ℝ)*Real.sqrt 8)
def c (p m : ℕ) : ℝ := (twCoeff 1 (p:ℤ) m:ℤ)
def theta (p : ℕ) (t : ℝ) := ∑' m : ℕ, c p m * Real.exp (-scale p*m*t)
def canonical (p : ℕ) (s : ℂ) :=
  mellin (fun t : ℝ ↦ ((theta p t:ℝ):ℂ)) s * (scale p:ℂ)^s * (Complex.Gamma s)⁻¹

private lemma scale_pos {p : ℕ} (hp : p.Prime) : 0 < scale p := by
  have : (0:ℝ)<p := by exact_mod_cast hp.pos
  unfold scale; positivity

private theorem bound (p m : ℕ) : |c p m|≤3*m := by
  unfold c
  exact_mod_cast leadN_twCoeff_bound 1 (p:ℤ) (fun j ↦ OMACM8.abs_cmTw_le j) m

theorem even_theta {p : ℕ} (hsq : Squarefree p) (ho : Odd p) (hr : p%8=1 ∨ p%8=3)
    (t : ℝ) (ht : 0<t) :
    (∑' m : ℕ, c p m*Real.exp (-scale p*m/t))=t^2*theta p t := by
  simpa [c,theta,scale,hr] using theta_fe_odd p hsq ho ht

private theorem FE {p : ℕ} (hp : p.Prime) (hr : p%8=3) (t : ℝ) (ht : 0<t) :
    (∑' m : ℕ, c p m*Real.exp (-scale p*m/t))=t^2*theta p t :=
  even_theta hp.squarefree (hp.odd_of_ne_two (by omega)) (.inr hr) t ht

theorem continuation_even {p : ℕ} (hsq : Squarefree p) (ho : Odd p) (hr : p%8=1 ∨ p%8=3) :
    Differentiable ℂ (canonical p) ∧
    HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve p) (canonical p) := by
  have hn : 0<(p:ℝ) := by exact_mod_cast ho.pos
  have hκ : 0<scale p := by unfold scale; positivity
  have hκc := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hd : Differentiable ℂ (canonical p) := ((cm8HE_mellin_theta_entire hκ (bound p) (even_theta hsq ho hr)).1.mul
      (differentiable_id.const_cpow (Or.inl hκc))).mul Complex.differentiable_one_div_Gamma
  refine ⟨hd,fun s ↦ (hd.analyticAt s).meromorphicAt,?_⟩
  intro s hs
  obtain ⟨hsum,_⟩ := exists_entire_twCoeff 1 (by decide) (p:ℤ) (by exact_mod_cast ho.pos.ne')
  have hs0 : 0<s.re := by linarith
  have hpow : (scale p:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hκc)
  have hG := Complex.Gamma_ne_zero_of_re_pos hs0
  have H : LSeriesSummable (fun n : ℕ ↦ (c p n:ℂ)) s := by rw [show (fun n ↦ (c p n:ℂ))=fun n ↦ ((twCoeff 1 (p:ℤ) n:ℤ):ℂ) by funext n; simp [c]]; exact hsum s hs
  unfold canonical theta
  rw [cm8HE_mellin_theta_eq hκ (cm8HE_c_zero (bound p)) (bound p) hs0 H,Complex.cpow_neg]
  have eqc : (fun n : ℕ ↦ (c p n:ℂ))=(↑) ∘ (BSDRankSampling.congruentCurve p).LFunction := by
    have eqn : ETw 1 (p:ℤ)=BSDRankSampling.congruentCurve p := by simp [ETw,BSDRankSampling.congruentCurve]
    rw [← eqn]; funext n; simp [c,LFunction_ETw 1 (by decide) (p:ℤ) (Int.squarefree_natCast.mpr hsq) (by exact_mod_cast ho) n]
  rw [eqc]; field_simp; rfl

theorem continuation {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    Differentiable ℂ (canonical p) ∧
    HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve p) (canonical p) :=
  continuation_even hp.squarefree (hp.odd_of_ne_two (by omega)) (.inr hr)

private theorem tail {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 0<x) :
    twisted p (Real.exp (-(scale p*x))) =
      ((scale p*(∫ t in Ioi x, theta p t):ℝ):ℂ) := by
  let k := scale p
  have hk : 0<k := scale_pos hp
  have hh := cm8HE_integral_theta_eq_tsum (mul_pos hk hx) (bound p)
  have sub := integral_comp_mul_left_Ioi' (theta p) 1 hx
  simp only [mul_one,smul_eq_mul] at sub
  have He (t : ℝ) : theta p (x*t)=∑' n : ℕ, c p n * Real.exp (-(k*x)*n*t) := by
    apply tsum_congr; intro n; dsimp only [k]; congr 2; ring
  simp_rw [He] at sub; rw [hh] at sub
  have eqr : scale p*(∫ t in Ioi x, theta p t)=∑' n : ℕ, c p n*Real.exp (-(k*x)*n)/n := by
    change k*_=_
    rw [← sub]; field_simp
  rw [eqr,Complex.ofReal_tsum]; unfold twisted; apply tsum_congr; intro n
  rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
  push_cast; dsimp only [c,k]; push_cast; rw [mul_comm (n:ℂ)]; ring

theorem abel_limit {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    Tendsto (fun y : ℝ ↦ twisted p (Real.exp (-y))) (𝓝[>] 0) (𝓝 (canonical p 1)) := by
  have hk := scale_pos hp
  have hint := (cm8HE_mellin_theta_entire hk (bound p) (FE hp hr)).2 1
  unfold MellinConvergent at hint
  simp only [sub_self,Complex.cpow_zero,one_smul] at hint
  have hintR : IntegrableOn (theta p) (Ioi 0) := by
    unfold theta IntegrableOn; simpa only [RCLike.re_to_complex,Complex.ofReal_re] using hint.re
  have hlim := hintR.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self
  have hq : Tendsto (fun y : ℝ ↦ y/scale p) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((continuous_id.div_const (scale p)).continuousAt : ContinuousAt (fun y : ℝ ↦ y/scale p) 0).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy; exact div_pos hy hk
  have H := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hlim.tendsto.comp hq).const_mul (scale p))
  have eqc : canonical p 1=((scale p*(∫ t in Ioi 0, theta p t):ℝ):ℂ) := by
    simp [canonical,mellin,integral_complex_ofReal,mul_comm]
  rw [eqc]; refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h := tail hp (div_pos hy hk)
  rw [show scale p*(y/scale p)=y by field_simp] at h
  exact h.symm

open BSDAntisymmetricPeriods

/-- The only cusp input: identify the radial limits of the single fixed base curve
with a translated family of level-32 Farey periods. -/
def Matches (P : Periods) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p%8=3 → ∀ a : ZMod p,
    Tendsto (fun y : ℝ ↦ ray p a (Real.exp (-y))) (𝓝[>] 0) (𝓝 (P.cusp a.val p))

theorem central_eq_periods (P : Periods) (hP : Matches P) (p : ℕ) [hp : Fact p.Prime]
    (hr : p%8=3) : signedSum P p=gauss p*canonical p 1 := by
  have ho := hp.out.odd_of_ne_two (by omega)
  have hg := (abel_limit hp.out hr).const_mul (gauss p)
  have H : Tendsto (fun y : ℝ ↦ ∑ a : ZMod p, chi p a * ray p a (Real.exp (-y))) (𝓝[>] 0)
      (𝓝 (∑ a : ZMod p, chi p a*P.cusp a.val p)) :=
    tendsto_finsetSum _ fun a _ ↦ (hP p hr a).const_mul _
  have hlim := hg.congr' (f₂:=fun y : ℝ ↦ ∑ a : ZMod p, chi p a * ray p a (Real.exp (-y))) (by
    filter_upwards [self_mem_nhdsWithin] with y hy
    apply (finite_abel p ho _ ?_).symm
    rw [abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hy)
  rw [← tendsto_nhds_unique H hlim]
  unfold signedSum
  apply Finset.sum_nbij' (fun a : ℕ ↦ (a:ZMod p)) (fun a : ZMod p ↦ a.val)
  · simp
  · intro a _; exact Finset.mem_range.mpr a.val_lt
  · intro a ha; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro a ha; rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)]
    rw [show (a:ZMod p)=((a:ℤ):ZMod p) by norm_cast,chi_jacobi]

theorem canonical_three_ne_zero : canonical 3 1 ≠ 0 := by
  obtain ⟨M,hM,hr⟩ := BSDCongruentDescent.weakBSD_C3_C6.1
  obtain ⟨hd,hL⟩ := continuation (p:=3) (by decide) (by decide)
  apply (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
  rw [meromorphicOrderAt_congr (hL.unique hM 1),hr,BSDCongruentDescent.ranks_C3_C6.1]
  rfl

/-- A single geometric statement about the conductor-32 base form gives the
actual weak BSD theorem for every prime parameter congruent to 3 modulo 8. -/
theorem weakBSD_of_periods (P : Periods) (hP : Matches P)
    (hT : ∀ a n : ℤ, P.cusp (a+n) n=P.cusp a n) {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : signedSum P 3≠0 := by
    rw [central_eq_periods P hP 3 (by decide)]
    exact mul_ne_zero (gauss_ne_zero 3 (by decide)) canonical_three_ne_zero
  have hh := signedSum_ne_zero P hT h3 hp hr
  rw [central_eq_periods P hP p hr] at hh
  have hn : canonical p 1≠0 := fun he ↦ hh (by rw [he,mul_zero])
  obtain ⟨hd,hL⟩ := continuation hp hr
  refine ⟨canonical p,hL,?_⟩
  rw [BSDPrimeDescent.rank_zero_prime_three hp hr]
  exact (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn

end BSDPrimeAbel

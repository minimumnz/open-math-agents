import BSDFermatEisensteinSymbol
import BSDFermatMinus31Order
import BSDCentralMagnitude

/-! Exact central magnitudes and an executable order-zero test for signed squarefree Fermat twists. -/
namespace BSDFermatCentralTest
open BSDFermatEisensteinSymbol BSDFermatThirdPeriods BSDFermatTwistTheta BSDFermatTwistParity
open BSDIteratedBirch BSDFermatTwistCoefficients BSDSignedMellinModel BSDMordellPrior.OMABL
open Filter WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology

def normForm (z : Eis) : ℤ := z.re^2-z.re*z.im+z.im^2

theorem norm_eq (z : Eis) : ‖embed z‖^2=(normForm z:ℝ) := by
  have e : 2*(Real.pi:ℂ)*Complex.I/3=((2*Real.pi/3:ℝ):ℂ)*Complex.I := by push_cast; ring
  have hre : ζ.re= -1/2 := by
    rw [ζ,e,Complex.exp_mul_I]; simp only [←Complex.ofReal_sin,←Complex.ofReal_cos,
      Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]; ring
  have hn : ‖ζ‖=1 := by rw [ζ,e,Complex.norm_exp_ofReal_mul_I]
  have h := Complex.sq_norm ζ
  rw [hn,Complex.normSq_apply,hre] at h
  rw [embed_eq,Complex.sq_norm,Complex.normSq_apply,normForm]; push_cast
  simp only [Complex.add_re,Complex.add_im,Complex.intCast_re,Complex.intCast_im,
    Complex.mul_re,Complex.mul_im,zero_mul,add_zero,zero_add,sub_zero,hre]
  linear_combination -((z.im:ℝ)^2)*h

theorem omega_pos : 0<ω := mul_pos two_pos BSDFermatCubicCentral.positive

/-- The arithmetic norm of a finite cusp sum, with the odd-sign case set to zero. -/
def score (d : ℕ) : ℤ := if d%3=1 then normForm (symbol d 0) else 0

theorem nonneg (d : ℕ) : 0 ≤ score d := by
  unfold score; split_ifs
  · exact_mod_cast (norm_eq (symbol d 0)) ▸ sq_nonneg ‖embed (symbol d 0)‖
  · rfl

private theorem even_identity {d : ℕ} (hs : Squarefree d) (ha : Away d) (h3 : d%3=1) :
    (ω:ℂ)*embed (symbol d 0) = gaussFactor d.primeFactorsList*
      ((leadB_omega (fun n ↦ (c d n:ℝ)) (scale d):ℝ):ℂ) := by
  have ho : Odd d := Nat.odd_iff.mpr (BSDMordellPrior.OMAF36.leadF2_mod ha).1
  have hn : (d:ℝ)≠0 := by exact_mod_cast hs.ne_zero
  have hN : (27*(d:ℝ)^2)*(scale d)^2=4*Real.pi^2 := by
    unfold scale; field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤27)]; ring
  have he (t : ℝ) (ht : 0<t) : (∑' n : ℕ, (c d n:ℝ)*Real.exp (-scale d*n/t))=
      t^2*∑' n : ℕ, (c d n:ℝ)*Real.exp (-scale d*n*t) := by
    simpa [BSDFermatTwistTransform.sign,h3] using inversion hs ha ht
  have H := radial ho 0
  simp only [Rat.cast_zero,add_zero] at H
  exact tendsto_nhds_unique H ((leadB_tendsto_F_axis (BSDMordellPrior.OMACM8.real_bound (BSDFermatTwistParity.bound d))
    (scale_pos hs) hN he).const_mul _)

variable {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
include hD hs ha

private theorem even_central (h3 : D.natAbs%3=1) : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    HasseWeil.HasMeromorphicContinuation (E D) L ∧
    (ω:ℂ)*embed (symbol D.natAbs 0)=gaussFactor D.natAbs.primeFactorsList*L 1 := by
  obtain ⟨M,hm⟩ := BSDFermatMinus31Order.signed_model hD hs ha 0 (by simp [BSDFermatTwistTransform.sign,h3])
  have hr : coefficient (E D)=fun n ↦ (c D.natAbs n:ℝ) := by
    funext n; exact congrArg (Int.cast : ℤ → ℝ) (coeff hD hs ha n)
  have hfe t (ht : 0<t) := inversion hs ha ht
  simp only [BSDFermatTwistTransform.sign,h3,if_true,Int.cast_one,one_mul] at hfe
  have hv : M.canonical 1=(leadB_omega (fun n ↦ (c D.natAbs n:ℝ)) (scale D.natAbs):ℂ) := by
    change (mellin (fun t : ℝ ↦ (series (coefficient (E D)) M.scale t : ℂ)) 1)*
      ((M.scale:ℂ)^(1:ℂ)*(Complex.Gamma 1)⁻¹)=_
    rw [hr,hm]; unfold series
    rw [OMACM8.cm8HE_mellin_theta_one (scale_pos hs) (BSDMordellPrior.OMACM8.real_bound (BSDFermatTwistParity.bound _)) hfe]
    unfold leadB_omega; push_cast; simp; field_simp [Complex.ofReal_ne_zero.mpr (scale_pos hs).ne']
  refine ⟨M.canonical,M.kernel.entire.mul ((differentiable_id.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr M.scale_pos.ne'))).mul Complex.differentiable_one_div_Gamma),M.continuation,?_⟩
  rw [hv]; exact even_identity hs ha h3

theorem exists_magnitude : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (E D) L ∧
    (D.natAbs:ℝ)*‖L 1‖^2=ω^2*(score D.natAbs:ℝ) := by
  rcases (BSDMordellPrior.OMAF36.leadF2_mod ha).2 with he|ho
  · obtain ⟨L,hLd,hL,h⟩ := even_central hD hs ha he
    have hn := congrArg (fun z : ℂ ↦ ‖z‖^2) h.symm
    have hodd := Nat.odd_iff.mpr (BSDMordellPrior.OMAF36.leadF2_mod ha).1
    have hg := BSDCentralMagnitude.factor_norm _ (of_factors hodd)
    rw [Nat.prod_primeFactorsList hs.ne_zero] at hg
    refine ⟨L,hLd,hL,?_⟩
    simpa only [norm_mul,mul_pow,hg,norm_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos omega_pos,score,he,if_true] using hn
  · obtain ⟨L,hLd,hL,hz⟩ := central_zero hD hs ha ho
    exact ⟨L,hLd,hL,by simp [hz,score,ho]⟩

theorem magnitude {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) (hc : ContinuousAt L 1) :
    (D.natAbs:ℝ)*‖L 1‖^2=ω^2*(score D.natAbs:ℝ) := by
  obtain ⟨F,hFd,hF,H⟩ := exists_magnitude hD hs ha
  have eq := tendsto_nhds_unique (hc.continuousWithinAt.tendsto.congr' (hL.unique hF 1))
    (hFd.continuous.continuousAt.continuousWithinAt (s:={1}ᶜ)).tendsto
  rwa [eq]

theorem order_zero_iff {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) :
    meromorphicOrderAt L 1=0 ↔ score D.natAbs≠0 := by
  obtain ⟨F,hFd,hF,H⟩ := exists_magnitude hD hs ha
  rw [meromorphicOrderAt_congr (hL.unique hF 1),(hFd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff]
  have hp : (D.natAbs:ℝ)≠0 := by exact_mod_cast hs.ne_zero
  have h := (congrArg (·≠0) H).to_iff
  have hD0 : D ≠ 0 := by intro e; exact hs.ne_zero (by simp [e])
  simpa [mul_ne_zero_iff,hD0,omega_pos.ne'] using h

/-- On curves of rational rank zero the finite computation decides weak BSD itself. -/
theorem weakBSD_rank_zero_iff (hr : Module.finrank ℤ (E D).Point=0) :
    NumberField.WeakBSD (E D) ↔ score D.natAbs≠0 := by
  constructor
  · rintro ⟨L,hL,ho⟩
    exact (order_zero_iff hD hs ha hL).mp (by simpa only [hr,Nat.cast_zero] using ho)
  · intro h
    obtain ⟨L,_,hL,_⟩ := exists_magnitude hD hs ha
    exact ⟨L,hL,by rw [hr,Nat.cast_zero]; exact (order_zero_iff hD hs ha hL).mpr h⟩

/-- A strict upper bound below one lattice unit certifies exact central vanishing. -/
theorem gap {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) (hc : ContinuousAt L 1) :
    L 1=0 ↔ (D.natAbs:ℝ)*‖L 1‖^2<ω^2 := by
  have H := magnitude hD hs ha hL hc
  have hp : 0<(D.natAbs:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  constructor
  · intro h; simp [h,sq_pos_of_pos omega_pos]
  · intro h; rw [H] at h
    have hs' : (score D.natAbs:ℝ)<1 := by nlinarith [sq_pos_of_pos omega_pos]
    have hi : score D.natAbs<1 := by exact_mod_cast hs'
    have hz : score D.natAbs=0 := by have := nonneg D.natAbs; omega
    rw [hz,Int.cast_zero,mul_zero,mul_eq_zero] at H
    exact norm_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp (H.resolve_left hp.ne'))

end BSDFermatCentralTest

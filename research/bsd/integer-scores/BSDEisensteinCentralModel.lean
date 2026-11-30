import BSDEisensteinDualBounds
import BSDPairedThetaSeries
import BSDPairedMoments

/-! An everywhere-defined normalized L-function and explicit central moments for every rational curve with j = 0. -/
namespace BSDEisensteinCentralModel
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellPrior OMAJ0
open BSDEisensteinRectangular BSDEisensteinPoisson BSDPairedThetaSeries BSDPairedMoments
open Set MeasureTheory
noncomputable section

structure Model (E : Affine ℚ) where
  M : ℕ
  hM : 0<M
  a : Weight
  b : Weight
  ha : OMATW.IsPeriodic2 M a
  hb : OMATW.IsPeriodic2 M b
  coeff (n : ℕ) : E.LFunction n = leadE_latticeCoeff a b n

theorem exists_of_j_zero (E : Affine ℚ) [E.IsElliptic] (hj : E.j=0) : Nonempty (Model E) := by
  obtain ⟨_,_,_,_,m,a,b,hm,ha,hb,hc⟩ := leadE_LFunction_of_j_eq_zero E hj
  exact ⟨⟨m,hm,a,b,ha,hb,hc⟩⟩

namespace Model
variable {E : Affine ℚ} (V : Model E)

def primary (E : Affine ℚ) (n : ℕ) : ℝ := E.LFunction n
def other (n : ℕ) := dual V.M V.a V.b n
def κ := scale (2*V.M)

theorem κ_pos : 0<V.κ := scale_pos (by have := V.hM; omega)
include V in
theorem primary_bound : LinearBound (primary E) := by
  obtain ⟨K,h⟩ := leadE_latticeCoeff_bound V.M V.hM V.a V.b V.ha V.hb
  exact ⟨K,fun n ↦ by simpa only [primary,V.coeff] using h n⟩
theorem other_bound : LinearBound V.other := ⟨_, BSDEisensteinDualBounds.dual_bound V.M V.a V.b⟩

def pair : WeakFEPair ℂ where
  f := theta (primary E) V.κ
  g := theta V.other V.κ
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (regular V.primary_bound V.κ_pos).1.locallyIntegrableOn measurableSet_Ioi
  hg_int := (regular V.other_bound V.κ_pos).1.locallyIntegrableOn measurableSet_Ioi
  hk := two_pos
  hε := one_ne_zero
  h_feq := by
    intro x hx
    have h := inversion V.hM V.ha V.hb hx
    have hc : primary E = fun m ↦ (leadE_latticeCoeff V.a V.b m : ℝ) := by
      funext m; simp only [primary,V.coeff]
    rw [←hc] at h
    have hy : V.other = dual V.M V.a V.b := funext fun _ ↦ rfl
    rw [←hy] at h
    simpa only [theta,primary,V.coeff,κ,other, Real.rpow_two,one_mul,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_pow] using congrArg (fun z : ℝ ↦ (z:ℂ)) h
  hf_top r := by simpa using (regular V.primary_bound V.κ_pos).2 r
  hg_top r := by simpa using (regular V.other_bound V.κ_pos).2 r

theorem strong : IsStrongFEPair V.pair := ⟨rfl,rfl⟩

def unitFactor (s : ℂ) := (V.κ:ℂ)^s*(Complex.Gamma s)⁻¹
def canonical := V.pair.Λ * V.unitFactor

private theorem factor_entire : Differentiable ℂ V.unitFactor :=
  (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr V.κ_pos.ne'))).mul
    Complex.differentiable_one_div_Gamma

theorem entire : Differentiable ℂ V.canonical := V.strong.differentiable_Λ.mul V.factor_entire

theorem continuation : HasseWeil.HasMeromorphicContinuation E V.canonical := by
  refine ⟨fun z ↦ (V.entire.analyticAt z).meromorphicAt,?_⟩
  intro s hs
  have he : (fun n ↦ (primary E n : ℂ)) = (↑) ∘ E.LFunction := by
    funext n; simp [primary]
  have hl : LSeriesSummable (fun n ↦ (primary E n:ℂ)) s := by
    simpa only [primary,V.coeff,Complex.ofReal_intCast] using
      leadE_lseriesSummable_latticeCoeff V.M V.hM V.a V.b V.ha V.hb hs
  have h := mellin_eq V.primary_bound V.κ_pos (by linarith : 0<s.re) hl
  change V.pair.Λ s * ((V.κ:ℂ)^s * (Complex.Gamma s)⁻¹) = LSeries _ _
  rw [V.strong.Λ_eq]
  change mellin (theta (primary E) V.κ) s * _ = _
  rw [h,he,Complex.cpow_neg]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr V.κ_pos.ne')),
    Complex.Gamma_ne_zero_of_re_pos (by linarith : 0<s.re)]

def moment (n : ℕ) := logMoment (theta (primary E) V.κ) n +
  (-1:ℂ)^n*logMoment (theta V.other V.κ) n

theorem derivative (n : ℕ) : iteratedDeriv n V.pair.Λ 1 = V.moment n := by
  simpa [moment,pair] using folded V.strong (show V.pair.k=2 by rfl) n

theorem central_value : V.canonical 1 =
    ((damped (primary E) V.κ + damped V.other V.κ : ℝ):ℂ) := by
  have h := V.derivative 0
  simp only [iteratedDeriv_zero,moment,pow_zero,one_mul,logMoment,one_smul] at h
  rw [tail_integral V.primary_bound V.κ_pos,tail_integral V.other_bound V.κ_pos] at h
  simp only [canonical,Pi.mul_apply,unitFactor,Complex.cpow_one,Complex.Gamma_one,
    inv_one,mul_one,h]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr V.κ_pos.ne']

theorem order_iff {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) (r : ℕ) :
    meromorphicOrderAt L 1 = r ↔ (∀ n<r, V.moment n=0) ∧ V.moment r≠0 := by
  have hf := V.factor_entire.analyticAt 1
  have hn : V.unitFactor 1≠0 := by simpa [unitFactor] using (Complex.ofReal_ne_zero.mpr V.κ_pos.ne')
  rw [meromorphicOrderAt_congr (hL.unique V.continuation 1),canonical,meromorphicOrderAt_mul
    (V.strong.differentiable_Λ.analyticAt 1).meromorphicAt hf.meromorphicAt,
    hf.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn,add_zero,
    (V.strong.differentiable_Λ.analyticAt 1).meromorphicOrderAt_eq]
  change (analyticOrderAt V.pair.Λ 1).map (Nat.cast : ℕ → ℤ) = (r:WithTop ℤ) ↔ _
  rw [show (r:WithTop ℤ) = (r:ℕ∞).map (Nat.cast : ℕ → ℤ) by simp, ENat.map_natCast_inj,
    analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (V.strong.differentiable_Λ.analyticAt 1)]
  simp only [V.derivative]

theorem weakBSD_iff : NumberField.WeakBSD E ↔
    (∀ n<Module.finrank ℤ E.Point, V.moment n=0) ∧ V.moment (Module.finrank ℤ E.Point)≠0 := by
  constructor
  · rintro ⟨L,hL,ho⟩
    apply (V.order_iff hL _).mp
    exact ho
  · intro h
    exact ⟨V.canonical,V.continuation,(V.order_iff V.continuation _).mpr h⟩

end Model
end
end BSDEisensteinCentralModel

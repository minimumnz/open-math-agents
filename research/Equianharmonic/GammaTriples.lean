import OMAReductions.R_Transcendental_transcendental_gamma_one_div_six_R2

/-! # Real half-period inversion on the equianharmonic lattice

Conjugation and rotation symmetries select the real branch of the Weierstrass
function. The differential equation, the pole at zero and the modular
discriminant determine the sign along this branch. Substitution into the
real elliptic integral gives its exact half-period normalization.
See NIST DLMF §§23.5(v), 23.6(iv) for the classical setting.
-/

namespace HexagonalPeriod
open UpperHalfPlane Complex
open scoped ComplexConjugate

noncomputable def hex : PeriodPair where
  ω₁ := (ρ:ℂ)
  ω₂ := 1
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro a b h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp [ρ,Complex.real_smul] at hi hr
    have pos : 0 < Real.sqrt 3 := by positivity
    constructor <;> nlinarith

theorem conj_rho : conj (ρ:ℂ) = -(ρ:ℂ)-1 := by
  apply Complex.ext <;> norm_num [ρ]

theorem conj_mem {z : ℂ} (h : z∈hex.lattice) : conj z∈hex.lattice := by
  obtain ⟨m,n,rfl⟩ := PeriodPair.mem_lattice.mp h
  apply PeriodPair.mem_lattice.mpr
  refine ⟨-m,n-m,?_⟩
  change _ * (ρ:ℂ) + _ * 1 = conj ((m:ℂ)*(ρ:ℂ)+(n:ℂ)*1)
  simp [conj_rho]
  ring

noncomputable def conjugatePoint : hex.lattice ≃ hex.lattice where
  toFun z := ⟨conj z.val,conj_mem z.property⟩
  invFun z := ⟨conj z.val,conj_mem z.property⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

theorem conj_P (z : ℂ) : conj (hex.weierstrassP z)=hex.weierstrassP (conj z) := by
  unfold PeriodPair.weierstrassP
  rw [Complex.conj_tsum]
  let f (l : hex.lattice) : ℂ := 1/(conj z-l.val)^2-1/l.val^2
  calc _ = ∑' l : hex.lattice, f (conjugatePoint l) := by
             apply tsum_congr; intro l; simp [f,conjugatePoint]
       _ = _ := conjugatePoint.tsum_eq f

theorem conj_D (z : ℂ) : conj (hex.derivWeierstrassP z)=hex.derivWeierstrassP (conj z) := by
  unfold PeriodPair.derivWeierstrassP
  rw [map_neg,Complex.conj_tsum]
  congr 1
  let f (l : hex.lattice) : ℂ := 2/(conj z-l.val)^3
  calc _ = ∑' l : hex.lattice, f (conjugatePoint l) := by
             apply tsum_congr; intro l; simp [f,conjugatePoint,map_ofNat]
       _ = _ := conjugatePoint.tsum_eq f

theorem real_mem (x : ℝ) : (x:ℂ) ∈ hex.lattice ↔ ∃ k : ℤ, x=k := by
  constructor
  · intro hx
    obtain ⟨m,n,e⟩ := PeriodPair.mem_lattice.mp hx
    change (m:ℂ)*(ρ:ℂ)+(n:ℂ)*1=(x:ℂ) at e
    have hi := congrArg Complex.im e
    simp [ρ,Complex.mul_im] at hi
    have hm : (m:ℝ)=0 := by
      have hp : 0 < Real.sqrt 3 := by positivity
      rcases hi with h|h <;> norm_num
    have mz : m=0 := by exact_mod_cast hm
    subst m
    exact ⟨n,by exact_mod_cast (by simpa using e.symm : (x:ℂ)=(n:ℂ))⟩
  · rintro ⟨k,rfl⟩
    exact PeriodPair.mem_lattice.mpr ⟨0,k,by simp [hex]⟩

theorem no_pole {x : ℝ} (hx : x∈Set.Ioo 0 1) : (x:ℂ) ∉ hex.lattice := by
  rintro h
  obtain ⟨m,rfl⟩ := (real_mem _).mp h
  have l : (0:ℤ) < m := by exact_mod_cast hx.1
  have u : m < (1:ℤ) := by exact_mod_cast hx.2
  omega

end HexagonalPeriod

namespace HexagonalPeriod
open UpperHalfPlane Complex

theorem rho_cube : (ρ:ℂ)^3 = 1 := by linear_combination ((ρ:ℂ)-1)*ρ_sq

theorem rot_mem {z : ℂ} (h : z∈hex.lattice) : (ρ:ℂ)*z∈hex.lattice := by
  obtain ⟨m,n,h⟩ := PeriodPair.mem_lattice.mp h
  apply PeriodPair.mem_lattice.mpr
  refine ⟨n-m,-m,?_⟩
  rw [←h]
  change _*(ρ:ℂ)+_*1= (ρ:ℂ)*((m:ℂ)*(ρ:ℂ)+(n:ℂ)*1)
  push_cast
  linear_combination -(m:ℂ)*ρ_sq

noncomputable def rotatePoint : hex.lattice ≃ hex.lattice where
  toFun z := ⟨(ρ:ℂ)*z.val,rot_mem z.property⟩
  invFun z := ⟨(ρ:ℂ)*((ρ:ℂ)*z.val),rot_mem (rot_mem z.property)⟩
  left_inv z := Subtype.ext (by change (ρ:ℂ)*(_*(_*_))=_; linear_combination z.val*rho_cube)
  right_inv z := Subtype.ext (by change (ρ:ℂ)*(_*(_*_))=_; linear_combination z.val*rho_cube)

theorem g2_zero : hex.g₂=0 := by
  have rot := rotatePoint.tsum_eq (fun l : hex.lattice => (l.val^4)⁻¹)
  change (∑' l : hex.lattice, (((ρ:ℂ)*l.val)^4)⁻¹)=hex.G 4 at rot
  simp only [mul_pow,mul_inv_rev,tsum_mul_right] at rot
  change hex.G 4 * ((ρ:ℂ)^4)⁻¹=hex.G 4 at rot
  have nr : (ρ:ℂ)≠0 := UpperHalfPlane.ne_zero _
  have h4 : (ρ:ℂ)^4=(ρ:ℂ) := by rw [pow_succ,rho_cube,one_mul]
  rw [h4,←div_eq_mul_inv,div_eq_iff nr] at rot
  have neq : (ρ:ℂ)≠1 := by intro bad; have := congrArg Complex.im bad; norm_num [ρ] at this
  have := mul_eq_zero.mp (show hex.G 4*((ρ:ℂ)-1)=0 by linear_combination -rot)
  simp [PeriodPair.g₂,this.resolve_right (sub_ne_zero.mpr neq)]

end HexagonalPeriod

namespace HexagonalPeriod
open UpperHalfPlane Complex

noncomputable def P (x : ℝ) := (hex.weierstrassP (x:ℂ)).re
noncomputable def D (x : ℝ) := (hex.derivWeierstrassP (x:ℂ)).re

theorem ofReal_P (x : ℝ) : (P x:ℂ)=hex.weierstrassP x :=
  Complex.conj_eq_iff_re.mp (by simp [conj_P])

theorem ofReal_D (x : ℝ) : (D x:ℂ)=hex.derivWeierstrassP x :=
  Complex.conj_eq_iff_re.mp (by simp [conj_D])

theorem P_deriv {x : ℝ} (hx : x∈Set.Ioo 0 1) : HasDerivAt P (D x) x := by
  have h := (hex.analyticOnNhd_weierstrassP (x:ℂ) (no_pole hx)).differentiableAt.hasDerivAt
  rw [hex.deriv_weierstrassP] at h
  exact h.real_of_complex

theorem half_critical : hex.derivWeierstrassP (1/2)=0 := by
  let p : hex.lattice := ⟨1,hex.ω₂_mem_lattice⟩
  have eq := hex.derivWeierstrassP_add_coe (-(1/2)) p
  rw [hex.derivWeierstrassP_neg] at eq
  have pos : -(1/2:ℂ)+p.val=1/2 := by change -(1/2:ℂ)+1=1/2; ring
  rw [pos] at eq
  linear_combination eq/2

theorem energy {x : ℝ} (hx : x∈Set.Ioo 0 1) :
    D x^2 = 4*(P x^3-P (1/2)^3) := by
  have a := hex.derivWeierstrassP_sq (x:ℂ) (no_pole hx)
  have b := hex.derivWeierstrassP_sq (1/2) hex.ω₂_div_two_notMem_lattice
  rw [half_critical,g2_zero] at b
  rw [←ofReal_D,←ofReal_P,g2_zero] at a
  have half : hex.weierstrassP (1/2)=(P (1/2):ℂ) := by simpa using (ofReal_P (1/2)).symm
  rw [half] at b
  apply Complex.ofReal_injective
  push_cast
  linear_combination a-b

theorem P_lower {x : ℝ} (hx : x∈Set.Ioo 0 1) : P (1/2) ≤ P x := by
  have h := energy hx
  have z : P (1/2)^3 ≤ P x^3 := by nlinarith [sq_nonneg (D x)]
  exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp z

end HexagonalPeriod

namespace HexagonalPeriod
open UpperHalfPlane Complex
open scoped ComplexConjugate

theorem rotation_P (z : ℂ) : hex.weierstrassP ((ρ:ℂ)*z) = (ρ:ℂ)*hex.weierstrassP z := by
  let f (l : hex.lattice) := 1/((ρ:ℂ)*z-l.val)^2-1/l.val^2
  have nr : (ρ:ℂ) ≠ 0 := UpperHalfPlane.ne_zero _
  have scale : ((ρ:ℂ)^2)⁻¹=(ρ:ℂ) := by
    field_simp
    linear_combination -rho_cube
  calc hex.weierstrassP ((ρ:ℂ)*z) = ∑' l : hex.lattice, f (rotatePoint l) := (rotatePoint.tsum_eq f).symm
       _ = ∑' l : hex.lattice, (ρ:ℂ)*(1/(z-l.val)^2-1/l.val^2) := by
             apply tsum_congr; intro l
             change 1/((ρ:ℂ)*z-ρ*l.val)^2-1/(ρ*l.val)^2=_
             rw [←mul_sub,mul_pow,mul_pow]
             simp only [one_div,mul_inv_rev,scale]
             ring
       _ = _ := tsum_mul_left

noncomputable def third : ℂ := (1+2*(ρ:ℂ))/3

theorem third_zero : hex.weierstrassP third=0 := by
  let p : hex.lattice := ⟨-(ρ:ℂ)-1, hex.lattice.sub_mem (hex.lattice.neg_mem hex.ω₁_mem_lattice) hex.ω₂_mem_lattice⟩
  have shift : (ρ:ℂ)*third=third+p.val := by
    change (ρ:ℂ)*((1+2*ρ)/3)=(1+2*ρ)/3+(-ρ-1)
    linear_combination (2/3:ℂ)*ρ_sq
  have eq := rotation_P third
  rw [shift,hex.weierstrassP_add_coe] at eq
  have neq : (ρ:ℂ)≠1 := by intro h; have := congrArg Complex.im h; norm_num [ρ] at this
  exact (mul_eq_zero.mp (show ((ρ:ℂ)-1)*hex.weierstrassP third=0 by linear_combination -eq)).resolve_left (sub_ne_zero.mpr neq)

theorem third_not_pole : third ∉ hex.lattice := by
  intro h
  have eq : third=(2/3:ℚ)*(hex.ω₁)+(1/3:ℚ)*hex.ω₂ := by
    change (1+2*(ρ:ℂ))/3= _*(ρ:ℂ)+_*1
    push_cast; ring
  rw [eq] at h
  have := (hex.mul_ω₁_add_mul_ω₂_mem_lattice.mp h).1
  norm_num at this

theorem half_nonneg : 0 ≤ P (1/2) := by
  have t := hex.derivWeierstrassP_sq third third_not_pole
  have h := hex.derivWeierstrassP_sq (1/2) hex.ω₂_div_two_notMem_lattice
  have half : hex.weierstrassP (1/2)=(P (1/2):ℂ) := by simpa using (ofReal_P (1/2)).symm
  rw [third_zero] at t
  rw [half_critical,g2_zero,half] at h
  have pure : conj third = -third := by unfold third; rw [map_div₀,map_add,map_mul,conj_rho]; simp only [map_ofNat,map_one]; ring
  have cd := conj_D third
  rw [pure,hex.derivWeierstrassP_neg] at cd
  have zero := congrArg Complex.re cd
  simp only [Complex.conj_re,Complex.neg_re] at zero
  have eq : ((hex.derivWeierstrassP third)^2 + 4*(P (1/2):ℂ)^3)=0 := by linear_combination t-h
  have re := congrArg Complex.re eq
  simp only [sq,Complex.add_re,Complex.mul_re,Complex.zero_re,←Complex.ofReal_pow,
    ←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.ofReal_re] at re
  by_contra! neg
  have hp : P (1/2)^3 < 0 := by simpa using (Odd.strictMono_pow (by decide : Odd 3)) neg
  have uz : (hex.derivWeierstrassP third).re = 0 := by linarith
  rw [uz] at re
  nlinarith [sq_nonneg (hex.derivWeierstrassP third).im]

end HexagonalPeriod

namespace HexagonalPeriod
open UpperHalfPlane ModularForm EisensteinSeries
open OMA.R_Transcendental_transcendental_gamma_one_div_six_R2

theorem half_positive : 0 < P (1/2) := by
  refine lt_of_le_of_ne half_nonneg ?_
  intro zero
  have root : hex.weierstrassP (hex.ω₂/2)=0^2 := by
    change hex.weierstrassP (1/2) = _
    have h := ofReal_P (1/2)
    rw [←zero] at h
    simpa using h.symm
  have six := modular_period_value hex rfl rfl 0 root fourth_zero
  have nonzero := discriminant_ne_zero ρ
  rw [discriminant_eq_E₄_cube_sub_E₆_sq,fourth_zero,six] at nonzero
  simp at nonzero

end HexagonalPeriod

namespace HexagonalPeriod
open Complex Filter Topology Set

theorem pole_limit : Tendsto P (𝓝[>] 0) atTop := by
  let R (x : ℝ) := (hex.weierstrassPExcept 0 x).re
  have cont : ContinuousAt R 0 := (hex.analyticAt_weierstrassPExcept 0).re_ofReal.continuousAt
  have eq (x : ℝ) : P x=R x+(x⁻¹)^2 := by
    have h := congrArg Complex.re (hex.weierstrassPExcept_add 0 x)
    simpa [P,R,←ofReal_pow,←ofReal_div,one_div,inv_pow] using h.symm
  exact (cont.tendsto.mono_left nhdsWithin_le_nhds |>.add_atTop
    ((tendsto_pow_atTop (by decide : 2≠0)).comp tendsto_inv_nhdsGT_zero)).congr (fun x => (eq x).symm)

theorem derivative_pole : Tendsto (fun x => -D x) (𝓝[>] 0) atTop := by
  let R (x : ℝ) := -(hex.derivWeierstrassPExcept 0 x).re
  have h := (hex.analyticAt_derivWeierstrassPExcept 0).re_ofReal.continuousAt.neg
  have cont : ContinuousAt R 0 := h
  have eq (x : ℝ) : -D x=R x+2*(x⁻¹)^3 := by
    have h := congrArg Complex.re (hex.derivWeierstrassPExcept_sub 0 x)
    have e : D x = -R x - 2*(x⁻¹)^3 := by
      simpa [D,R,←ofReal_pow,←ofReal_div,div_eq_mul_inv,inv_pow,←ofReal_inv,←ofReal_mul] using h.symm
    linarith
  have inf := (tendsto_pow_atTop (by decide : 3≠0)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply (cont.tendsto.mono_left nhdsWithin_le_nhds |>.add_atTop (inf.const_mul_atTop (by norm_num : (0:ℝ)<2))).congr
  exact fun x => (eq x).symm
end HexagonalPeriod

namespace HexagonalPeriod
open Set Filter Topology

theorem analyticP {x : ℝ} (h : x ∈ Ioo 0 1) : AnalyticAt ℝ P x :=
  (hex.analyticOnNhd_weierstrassP (x:ℂ) (no_pole h)).re_ofReal
theorem analyticD {x : ℝ} (h : x ∈ Ioo 0 1) : AnalyticAt ℝ D x :=
  (hex.analyticOnNhd_derivWeierstrassP (x:ℂ) (no_pole h)).re_ofReal

theorem acceleration : EqOn (deriv D) (fun x => 6*P x^2) (Ioo 0 1) := by
  have localEq {x : ℝ} (hx : x∈Ioo 0 1) (hd : D x≠0) : deriv D x=6*P x^2 := by
    have dl := (analyticD hx).differentiableAt.hasDerivAt.pow 2
    have dr := (((P_deriv hx).pow 3).sub_const (P (1/2)^3)).const_mul 4
    have eq : (fun u => D u^2) =ᶠ[𝓝 x] (fun u => 4*(P u^3-P (1/2)^3)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact energy hz
    have h := (dr.congr_of_eventuallyEq eq).unique dl
    have prod : D x * (deriv D x-6*P x^2)=0 := by linear_combination -h/2
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hd)
  have interval : ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨x,hx,hd⟩ := (interval.and (derivative_pole.eventually_gt_atTop 0)).exists
  have nonzero : D x≠0 := by change 0 < -D x at hd; linarith
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun u hu => (analyticD hu).deriv)
    (fun u hu => analyticAt_const.mul ((analyticP hu).pow 2)) isPreconnected_Ioo hx
  filter_upwards [isOpen_Ioo.mem_nhds hx,(analyticD hx).continuousAt.eventually_ne nonzero] with u hu hn
  exact localEq hu hn

theorem D_strict : StrictMonoOn D (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun x hx => (analyticD hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ioo] at hx
  rw [acceleration hx]
  have := half_positive.trans_le (P_lower hx)
  positivity

theorem D_negative {x : ℝ} (hx : x∈Ioo 0 (1/2:ℝ)) : D x<0 := by
  have h := D_strict (show x∈Ioo 0 1 from ⟨hx.1,by linarith [hx.2]⟩) (by norm_num : (1/2:ℝ)∈Ioo 0 1) hx.2
  have zero : D (1/2)=0 := by unfold D; push_cast; rw [half_critical]; rfl
  linarith

end HexagonalPeriod

namespace HexagonalPeriod
open Set Filter Topology MeasureTheory Real

noncomputable def e := P (1/2)
noncomputable def scaled (x : ℝ) := P x/e

theorem epos : 0 < e := half_positive

private theorem strip {x : ℝ} (hx : x∈Ioc 0 (1/2:ℝ)) : x∈Ioo 0 1 :=
  ⟨hx.1,by linarith [hx.2]⟩

theorem scaled_deriv {x : ℝ} (hx : x∈Ioo 0 1) : HasDerivAt scaled (D x/e) x :=
  (P_deriv hx).div_const e

theorem scaled_half : scaled (1/2)=1 := div_self epos.ne'

theorem scaled_anti : StrictAntiOn scaled (Ioc 0 (1/2:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc ..) (fun x hx => (scaled_deriv (strip hx)).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ioc] at hx
  rw [(scaled_deriv (strip ⟨hx.1,hx.2.le⟩)).deriv]
  exact div_neg_of_neg_of_pos (D_negative hx) epos

theorem scaled_gt {x : ℝ} (hx : x∈Ioo 0 (1/2:ℝ)) : 1 < scaled x := by
  rw [←scaled_half]
  exact scaled_anti ⟨hx.1,hx.2.le⟩ (by norm_num) hx.2

theorem scaled_image : scaled '' Ioo 0 (1/2:ℝ)=Ioi 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; exact scaled_gt hx
  · intro hy
    have interval : ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioo 0 (1/2:ℝ) := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨a,ha,hp⟩ := (interval.and (pole_limit.eventually_gt_atTop (y*e))).exists
    have cont : ContinuousOn scaled (Icc a (1/2:ℝ)) := fun x hx =>
      (scaled_deriv (strip ⟨ha.1.trans_le hx.1,hx.2⟩)).continuousAt.continuousWithinAt
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' ha.2.le cont (show y∈Icc _ _ from
      ⟨by rw [scaled_half]; exact le_of_lt hy, (le_div_iff₀ epos).mpr hp.le⟩)
    refine ⟨x,⟨ha.1.trans_le hx.1,?_⟩,eq⟩
    apply lt_of_le_of_ne hx.2
    rintro rfl
    rw [scaled_half] at eq
    exact (ne_of_lt hy) eq

theorem jacobian {x : ℝ} (hx : x∈Ioo 0 (1/2:ℝ)) :
    |D x/e| • (1 / √(scaled x^3-1)) = 2*√e := by
  have g := scaled_gt hx
  have arg : 0 < scaled x^3-1 := by nlinarith [sq_nonneg (scaled x-1),mul_pos (sub_pos.mpr g) (sq_pos_of_pos (by linarith : 0<scaled x))]
  have sqeq : (-D x)^2 = (2*√e*e*√(scaled x^3-1))^2 := by
    rw [neg_sq,energy (strip ⟨hx.1,hx.2.le⟩)]
    simp only [mul_pow,Real.sq_sqrt epos.le,Real.sq_sqrt arg.le]
    change 4*(P x^3-e^3) = 2^2*e*e^2*((P x/e)^3-1)
    field_simp [epos.ne']; ring
  have lhs := D_negative hx
  have rhs : 0 ≤ 2*√e*e*√(scaled x^3-1) := by have := epos; positivity
  have linear : -D x=2*√e*e*√(scaled x^3-1) := by nlinarith
  rw [smul_eq_mul,abs_of_neg (div_neg_of_neg_of_pos lhs epos)]
  field_simp [epos.ne',(Real.sqrt_pos.mpr arg).ne']
  linarith

theorem period_integral :
    (∫ x in Ioi (1:ℝ), 1/√(x^3-1)) = √e := by
  rw [←scaled_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (scaled_deriv (strip ⟨hx.1,hx.2.le⟩)).hasDerivWithinAt)
    (scaled_anti.injOn.mono Ioo_subset_Ioc_self)]
  calc _ = ∫ _x in Ioo 0 (1/2:ℝ), 2*√e := setIntegral_congr_fun measurableSet_Ioo fun x hx => jacobian hx
       _ = _ := by rw [setIntegral_const,Measure.real_def,Real.volume_Ioo]; norm_num; ring

theorem half_period : OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.H2 := by
  refine ⟨hex,rfl,rfl,?_⟩
  rw [period_integral,←Complex.ofReal_pow,Real.sq_sqrt epos.le]
  simpa [e] using (ofReal_P (1/2)).symm

end HexagonalPeriod



/-! The exact CM value and the modular independence input shared by two Gamma values. -/
namespace HexagonalPeriod
open UpperHalfPlane ModularForm EisensteinSeries Real
open OMA.R_Transcendental_transcendental_gamma_one_div_six_R2

theorem cm_value : (512:ℂ)*(π:ℂ)^12*E₆ ρ=27*(Real.Gamma (1/3):ℂ)^18 := by
  obtain ⟨L,h1,h2,hp⟩ := half_period
  apply weight_six_from_period curve_period
  apply modular_period_value L h1 h2 _ _ fourth_zero
  simpa only [h2] using hp

/-- Over the field generated by π the CM value and Γ(1/3) generate algebraic
extensions of each other. In particular, transcendence of either one over that
field is exactly equivalent to transcendence of the other. -/
theorem cm_algebraic_iff {K : IntermediateField ℚ ℂ} (hπ : IsAlgebraic K (π:ℂ)) :
    IsAlgebraic K (E₆ ρ) ↔ IsAlgebraic K (Real.Gamma (1/3):ℂ) := by
  have eq := cm_value
  have den : (512:ℂ)*(π:ℂ)^12 ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have factors : IsAlgebraic K ((512:ℂ)*(π:ℂ)^12) :=
    (isAlgebraic_natCast 512).mul (hπ.pow 12)
  constructor
  · intro h
    apply IsAlgebraic.of_pow (n:=18) (by decide)
    have z : (Real.Gamma (1/3):ℂ)^18 = (512*(π:ℂ)^12*E₆ ρ)/27 := by
      apply (eq_div_iff (by norm_num)).mpr
      linear_combination -eq
    rw [z]
    exact alg_quot (factors.mul h) (isAlgebraic_natCast 27)
  · intro h
    have z : E₆ ρ = 27*(Real.Gamma (1/3):ℂ)^18/(512*(π:ℂ)^12) :=
      (eq_div_iff den).mpr (by linear_combination eq)
    rw [z]
    exact alg_quot ((isAlgebraic_natCast 27).mul (h.pow 18)) factors

theorem gamma_algebraic_iff {K : IntermediateField ℚ ℂ} (hπ : IsAlgebraic K (π:ℂ)) :
    IsAlgebraic K (Real.Gamma (1/3):ℂ) ↔ IsAlgebraic K (Real.Gamma (1/6):ℂ) := by
  let w : ℝ := Real.sqrt 3
  let r := (2:ℝ)^(2/3:ℝ)
  let q := Real.sqrt π
  have hw : IsAlgebraic K (w:ℂ) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [←Complex.ofReal_pow,show w^2=3 from Real.sq_sqrt (by norm_num)]
    exact isAlgebraic_natCast 3
  have hr : IsAlgebraic K (r:ℂ) := by
    apply IsAlgebraic.of_pow (n:=3) (by decide)
    have z : r^3=4 := by
      dsimp [r]; rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]; norm_num
    rw [←Complex.ofReal_pow,z]; exact isAlgebraic_natCast 4
  have hq : IsAlgebraic K (q:ℂ) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [←Complex.ofReal_pow,show q^2=π from Real.sq_sqrt Real.pi_pos.le]
    exact hπ
  have nz : (w:ℂ)*(r:ℂ)≠0 := by
    apply mul_ne_zero <;> apply Complex.ofReal_ne_zero.mpr <;> dsimp [w,r] <;> positivity
  have denom : (2:ℂ)*(q:ℂ)≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have eq := congrArg Complex.ofReal gamma_square
  push_cast at eq
  change (Real.Gamma (1/3):ℂ)^2 = 2*(Real.Gamma (1/6):ℂ)*q/((w:ℂ)*r) at eq
  constructor
  · intro h
    have sol : (Real.Gamma (1/6):ℂ) = (Real.Gamma (1/3):ℂ)^2*((w:ℂ)*r)/(2*q) :=
      (eq_div_iff denom).mpr (by linear_combination -((eq_div_iff nz).mp eq))
    rw [sol]
    exact alg_quot ((h.pow 2).mul (hw.mul hr)) ((isAlgebraic_natCast 2).mul hq)
  · intro h
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [eq]
    exact alg_quot (((isAlgebraic_natCast 2).mul h).mul hq) (hw.mul hr)

theorem pair_from_modular (hn : H1) :
    Transcendental ℚ (Real.Gamma (1/3)) ∧ Transcendental ℚ (Real.Gamma (1/6)) := by
  refine ⟨?_, OMA.R_Transcendental_transcendental_gamma_one_div_six_R2.main hn half_period⟩
  have hind := from_four_values ρ fourth_zero (by simpa only [H1,hexagonal_nome.1] using hn)
  let K := IntermediateField.adjoin ℚ ({E2 ρ} : Set ℂ)
  have e2 : IsAlgebraic K (E2 ρ) :=
    isAlgebraic_algebraMap (⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ : K)
  have radical : IsAlgebraic K (Real.sqrt 3:ℂ) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    exact isAlgebraic_natCast 3
  have hweight := weight_two
  have ne : E2 ρ≠0 := by
    intro zero; rw [zero,zero_mul] at hweight
    exact (mul_ne_zero (by norm_num : (2:ℂ)≠0) (Complex.ofReal_ne_zero.mpr (by positivity))) hweight.symm
  have piAlg : IsAlgebraic K (π:ℂ) := by
    rw [show (π:ℂ) = 2*(Real.sqrt 3:ℂ)/E2 ρ from
      (eq_div_iff ne).mpr (by simpa [mul_comm] using hweight)]
    exact alg_quot ((isAlgebraic_natCast 2).mul radical) e2
  intro ga
  apply hind
  apply (cm_algebraic_iff piAlg).2
  exact (IsAlgebraic.algebraMap (A:=ℂ) ga).extendScalars (algebraMap ℚ K).injective

#print axioms cm_value
#print axioms pair_from_modular
end HexagonalPeriod

/-! Algebraic independence over the nome, retaining all three independent modular coordinates. -/
namespace HexagonalPeriod
open UpperHalfPlane ModularForm EisensteinSeries Real
open OMA.R_Transcendental_transcendental_gamma_one_div_six_R2

noncomputable def nome : ℂ := -Complex.ofReal (Real.exp (-π*Real.sqrt 3))

theorem second_iff_pi {K : IntermediateField ℚ ℂ} :
    IsAlgebraic K (E2 ρ) ↔ IsAlgebraic K (π:ℂ) := by
  have w : IsAlgebraic K (Real.sqrt 3:ℂ) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    exact isAlgebraic_natCast 3
  have h := weight_two
  have nonzero : E2 ρ ≠ 0 := by
    intro e; rw [e,zero_mul] at h
    exact (mul_ne_zero (by norm_num : (2:ℂ)≠0) (Complex.ofReal_ne_zero.mpr (by positivity))) h.symm
  constructor
  · intro alg
    rw [show (π:ℂ)=2*(Real.sqrt 3:ℂ)/E2 ρ from (eq_div_iff nonzero).mpr (by linear_combination h)]
    exact alg_quot ((isAlgebraic_natCast 2).mul w) alg
  · intro alg
    rw [show E2 ρ=2*(Real.sqrt 3:ℂ)/(π:ℂ) from (eq_div_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mpr h]
    exact alg_quot ((isAlgebraic_natCast 2).mul w) alg

theorem modular_tower (hn : H1) :
    Transcendental ℚ nome ∧ Transcendental (IntermediateField.adjoin ℚ ({nome}:Set ℂ)) (E2 ρ) ∧
    Transcendental (IntermediateField.adjoin ℚ ({nome,E2 ρ}:Set ℂ)) (E₆ ρ) := by
  classical
  let f : Fin 4 → ℂ := ![nome,E2 ρ,E₄ ρ,E₆ ρ]
  change ∃ s : Finset (Fin 4), s.card=3 ∧ AlgebraicIndependent ℚ (fun i:s => f i) at hn
  obtain ⟨s,hs,hi⟩ := hn
  have out : (2:Fin 4) ∉ s := by
    intro h
    apply hi.transcendental ⟨2,h⟩
    change IsAlgebraic ℚ (E₄ ρ)
    rw [fourth_zero]; exact isAlgebraic_zero
  have eq : s=Finset.univ.erase (2:Fin 4) := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun i h => Finset.mem_erase.mpr ⟨fun e => out (e ▸ h),Finset.mem_univ i⟩
    · rw [hs]; decide
  let a : s := ⟨0,by rw [eq]; decide⟩
  let b : s := ⟨1,by rw [eq]; decide⟩
  let c : s := ⟨3,by rw [eq]; decide⟩
  refine ⟨hi.transcendental a,?_,?_⟩
  · have ht := hi.transcendental_adjoin (show b∉({a}:Set s) by simp [a,b])
    rw [Set.image_singleton] at ht
    exact IntermediateField.transcendental_adjoin_iff.mpr ht
  · have ht := hi.transcendental_adjoin (show c∉({a,b}:Set s) by simp [a,b,c])
    rw [Set.image_insert_eq,Set.image_singleton] at ht
    exact IntermediateField.transcendental_adjoin_iff.mpr ht

theorem transfer_pair {u v z : ℂ} (K : IntermediateField ℚ ℂ)
    (hu : IsAlgebraic K u) (hv : IsAlgebraic K v) (hz : Transcendental K z) :
    Transcendental (Algebra.adjoin ℚ ({u,v}:Set ℂ)) z := by
  let C := algebraicClosure K ℂ
  have incl : Algebra.adjoin ℚ ({u,v}:Set ℂ) ≤ (C.restrictScalars ℚ).toSubalgebra := by
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with h|h
    · subst x; exact mem_algebraicClosure_iff.mpr hu
    · rw [Set.mem_singleton_iff] at h; subst x; exact mem_algebraicClosure_iff.mpr hv
  intro bad
  have algebraic : IsAlgebraic C z := bad.tower_top_of_subalgebra_le incl
  exact (hz.extendScalars C) algebraic

theorem gamma_nome_tower (hn : H1) :
    Transcendental ℚ nome ∧ Transcendental (Algebra.adjoin ℚ ({nome}:Set ℂ)) (π:ℂ) ∧
    Transcendental (Algebra.adjoin ℚ ({nome,(π:ℂ)}:Set ℂ)) (Real.Gamma (1/3):ℂ) ∧
    Transcendental (Algebra.adjoin ℚ ({nome,(π:ℂ)}:Set ℂ)) (Real.Gamma (1/6):ℂ) := by
  obtain ⟨nt,et,st⟩ := modular_tower hn
  let K := IntermediateField.adjoin ℚ ({nome,E2 ρ}:Set ℂ)
  have na : IsAlgebraic K nome := isAlgebraic_algebraMap
    (⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩ : K)
  have ea : IsAlgebraic K (E2 ρ) := isAlgebraic_algebraMap
    (⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ : K)
  have pa := second_iff_pi.mp ea
  have gt : Transcendental K (Real.Gamma (1/3):ℂ) := fun ha => st ((cm_algebraic_iff pa).mpr ha)
  refine ⟨nt,IntermediateField.transcendental_adjoin_iff.mp (fun ha => et (second_iff_pi.mpr ha)),
    transfer_pair K na pa gt,transfer_pair K na pa ?_⟩
  exact fun ha => gt ((gamma_algebraic_iff pa).mpr ha)

#print axioms gamma_nome_tower
end HexagonalPeriod


/-! The equianharmonic specialization implies two explicit algebraically independent triples. -/
namespace HexagonalPeriod
open UpperHalfPlane Real
open OMA.R_Transcendental_transcendental_gamma_one_div_six_R2

private theorem assemble {a b c : ℂ} (ha : Transcendental ℚ a)
    (hb : Transcendental (Algebra.adjoin ℚ ({a}:Set ℂ)) b)
    (hc : Transcendental (Algebra.adjoin ℚ ({a,b}:Set ℂ)) c) :
    AlgebraicIndependent ℚ (![a,b,c] : Fin 3 → ℂ) := by
  let single (_ : Unit) := a
  have one : AlgebraicIndependent ℚ single := algebraicIndependent_unique_type_iff.mpr ha
  let pair (o : Option Unit) := o.elim b single
  have rangeOne : Set.range single = {a} := Set.range_const
  have two : AlgebraicIndependent ℚ pair := (one.option_iff_transcendental b).mpr (by rwa [rangeOne])
  have rangePair : Set.range pair = {a,b} := by
    ext y
    constructor
    · rintro ⟨o,rfl⟩; cases o <;> simp [pair,single]
    · rintro (rfl|h)
      · exact ⟨some (),rfl⟩
      · have e : y=b := h; subst y; exact ⟨none,rfl⟩
  let triple (o : Option (Option Unit)) := o.elim c pair
  have three : AlgebraicIndependent ℚ triple := (two.option_iff_transcendental c).mpr (by rwa [rangePair])
  let index : Fin 3 → Option (Option Unit) := ![some (some ()),some none,none]
  have inj : Function.Injective index := by decide
  have eq : triple ∘ index = ![a,b,c] := by funext i; fin_cases i <;> rfl
  rw [←eq]; exact three.comp index inj

theorem gamma_triples (h : H1) :
    AlgebraicIndependent ℚ (![nome,(π:ℂ),(Real.Gamma (1/3):ℂ)] : Fin 3 → ℂ) ∧
    AlgebraicIndependent ℚ (![nome,(π:ℂ),(Real.Gamma (1/6):ℂ)] : Fin 3 → ℂ) := by
  obtain ⟨a,b,c,d⟩ := gamma_nome_tower h
  exact ⟨assemble a b c,assemble a b d⟩

private theorem unpack {a b c : ℂ} (h : AlgebraicIndependent ℚ (![a,b,c] : Fin 3 → ℂ)) :
    Transcendental ℚ a ∧ Transcendental (IntermediateField.adjoin ℚ ({a}:Set ℂ)) b ∧
    Transcendental (IntermediateField.adjoin ℚ ({a,b}:Set ℂ)) c := by
  refine ⟨h.transcendental 0,?_,?_⟩
  · have one := h.transcendental_adjoin (show (1:Fin 3)∉({0}:Set (Fin 3)) by decide)
    rw [Set.image_singleton] at one
    exact IntermediateField.transcendental_adjoin_iff.mpr one
  · have two := h.transcendental_adjoin (show (2:Fin 3)∉({0,1}:Set (Fin 3)) by decide)
    rw [Set.image_insert_eq,Set.image_singleton] at two
    exact IntermediateField.transcendental_adjoin_iff.mpr two

open EisensteinSeries ModularForm in
private theorem recover {g : ℂ}
    (equivAlg : ∀ {K : IntermediateField ℚ ℂ}, IsAlgebraic K (π:ℂ) →
      (IsAlgebraic K (E₆ ρ) ↔ IsAlgebraic K g))
    (h : AlgebraicIndependent ℚ (![nome,(π:ℂ),g] : Fin 3 → ℂ)) : H1 := by
  classical
  obtain ⟨nt,pt,gt⟩ := unpack h
  let K := IntermediateField.adjoin ℚ ({nome,(π:ℂ)}:Set ℂ)
  have na : IsAlgebraic K nome := isAlgebraic_algebraMap
    (⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩ : K)
  have pa : IsAlgebraic K (π:ℂ) := isAlgebraic_algebraMap
    (⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ : K)
  have six : Transcendental K (E₆ ρ) := fun bad => gt ((equivAlg pa).mp bad)
  have two : Transcendental (Algebra.adjoin ℚ ({nome}:Set ℂ)) (E2 ρ) :=
    IntermediateField.transcendental_adjoin_iff.mp (fun bad => pt (second_iff_pi.mp bad))
  have full := assemble nt two (transfer_pair K na (second_iff_pi.mpr pa) six)
  let s : Finset (Fin 4) := {0,1,3}
  refine ⟨s,by decide,?_⟩
  let idx (j : s) : Fin 3 := if j.val=0 then 0 else if j.val=1 then 1 else 2
  have inj : Function.Injective idx := by decide
  have eq : (![nome,E2 ρ,E₆ ρ] : Fin 3 → ℂ) ∘ idx =
      (fun j : s => (![nome,E2 ρ,E₄ ρ,E₆ ρ] : Fin 4 → ℂ) j.val) := by
    funext j
    obtain ⟨j,mem⟩ := j
    fin_cases j <;> first | rfl | exact False.elim (by revert mem; decide)
  change AlgebraicIndependent ℚ (fun j : s => (![nome,E2 ρ,E₄ ρ,E₆ ρ] : Fin 4 → ℂ) j.val)
  rw [←eq]
  exact full.comp _ inj

theorem modular_iff_third : H1 ↔
    AlgebraicIndependent ℚ (![nome,(π:ℂ),(Real.Gamma (1/3):ℂ)] : Fin 3 → ℂ) :=
  ⟨fun h => (gamma_triples h).1, recover (fun h => cm_algebraic_iff h)⟩

theorem modular_iff_sixth : H1 ↔
    AlgebraicIndependent ℚ (![nome,(π:ℂ),(Real.Gamma (1/6):ℂ)] : Fin 3 → ℂ) :=
  ⟨fun h => (gamma_triples h).2, recover (fun h => (cm_algebraic_iff h).trans (gamma_algebraic_iff h))⟩

#print axioms modular_iff_third
#print axioms modular_iff_sixth
theorem pi_from_gamma {K : IntermediateField ℚ ℂ}
    (a : IsAlgebraic K (Real.Gamma (1/3):ℂ)) (b : IsAlgebraic K (Real.Gamma (1/6):ℂ)) :
    IsAlgebraic K (π:ℂ) := by
  let r := (2:ℝ)^(2/3:ℝ)
  have h3 : r^3=4 := by
    dsimp [r]; rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]; norm_num
  have hr : IsAlgebraic K (r:ℂ) := by
    apply IsAlgebraic.of_pow (n:=3) (by decide)
    rw [←Complex.ofReal_pow,h3]; exact isAlgebraic_natCast 4
  have hw : IsAlgebraic K (Real.sqrt 3:ℂ) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; exact isAlgebraic_natCast 3
  have e := congrArg Complex.ofReal gamma_square
  push_cast at e
  change (Real.Gamma (1/3):ℂ)^2 = 2*(Real.Gamma (1/6):ℂ)*(Real.sqrt π:ℂ) /
    ((Real.sqrt 3:ℂ)*(r:ℂ)) at e
  have den : (Real.sqrt 3:ℂ)*(r:ℂ) ≠ 0 := by
    apply mul_ne_zero <;> apply Complex.ofReal_ne_zero.mpr <;> dsimp [r] <;> positivity
  have gn : (2:ℂ)*(Real.Gamma (1/6):ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne')
  have sq : (Real.sqrt π:ℂ) = (Real.Gamma (1/3):ℂ)^2*((Real.sqrt 3:ℂ)*r)/(2*(Real.Gamma (1/6):ℂ)) :=
    (eq_div_iff gn).mpr (by linear_combination -((eq_div_iff den).mp e))
  have bound : IsAlgebraic K (Real.sqrt π:ℂ) := sq ▸ alg_quot ((a.pow 2).mul (hw.mul hr)) ((isAlgebraic_natCast 2).mul b)
  simpa [←Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le] using bound.pow 2

private theorem swap_last {a b c : ℂ} (h : AlgebraicIndependent ℚ (![a,b,c] : Fin 3 → ℂ)) :
    AlgebraicIndependent ℚ (![a,c,b] : Fin 3 → ℂ) := by
  let i := Equiv.swap (1:Fin 3) 2
  have e : (![a,b,c] : Fin 3 → ℂ) ∘ i = ![a,c,b] := by funext j; fin_cases j <;> rfl
  rw [←e]; exact h.comp i i.injective

theorem modular_iff_gamma_pair : H1 ↔ AlgebraicIndependent ℚ
    (![nome,(Real.Gamma (1/3):ℂ),(Real.Gamma (1/6):ℂ)] : Fin 3 → ℂ) := by
  let K := IntermediateField.adjoin ℚ ({nome,(Real.Gamma (1/3):ℂ)}:Set ℂ)
  have g : IsAlgebraic K (Real.Gamma (1/3):ℂ) := isAlgebraic_algebraMap
    (⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ : K)
  constructor
  · intro h
    obtain ⟨n,a,b⟩ := unpack (swap_last (modular_iff_third.mp h))
    apply assemble n (IntermediateField.transcendental_adjoin_iff.mp a)
    exact IntermediateField.transcendental_adjoin_iff.mp (fun bad => b (pi_from_gamma g bad))
  · intro h
    obtain ⟨n,a,b⟩ := unpack h
    apply modular_iff_third.mpr
    apply swap_last
    apply assemble n (IntermediateField.transcendental_adjoin_iff.mp a)
    exact IntermediateField.transcendental_adjoin_iff.mp (fun bad => b ((gamma_algebraic_iff bad).mp g))

#print axioms modular_iff_gamma_pair
end HexagonalPeriod

/-! Reflection and duplication give an explicit polynomial relation among three periods. -/
namespace HexagonalPeriod
open Real MvPolynomial
open OMA.R_Transcendental_transcendental_gamma_one_div_six_R2

/-- The radical-free equation given by reflection and duplication. -/
theorem gamma_relation :
    27 * Real.Gamma (1/3)^12 = 4 * Real.Gamma (1/6)^6 * π^3 := by
  let r := (2:ℝ)^(2/3:ℝ)
  have hr : r^3=4 := by
    dsimp [r]; rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]; norm_num
  have hr6 : r^6=16 := by calc
    r^6 = (r^3)^2 := by ring
    _ = 16 := by rw [hr]; norm_num
  have hs (x:ℝ) (hx:0≤x) : (√x)^6=x^3 := by
    rw [show (√x)^6=((√x)^2)^3 by ring, Real.sq_sqrt hx]
  have h := (eq_div_iff (show √3*r≠0 by dsimp [r]; positivity)).mp gamma_square
  have e := congrArg (fun x:ℝ => x^6) h
  simp only [mul_pow, hs 3 (by norm_num), hs π Real.pi_pos.le, hr6] at e
  linear_combination e / 16

theorem gamma_triple_dependent :
    ¬ AlgebraicIndependent ℚ ![(π:ℂ), (Real.Gamma (1/3):ℂ), (Real.Gamma (1/6):ℂ)] := by
  intro h
  let p : MvPolynomial (Fin 3) ℚ := 27 * X 1 ^ 12 - 4 * X 2 ^ 6 * X 0 ^ 3
  have hp := h.eq_zero_of_aeval_eq_zero p (by
    simp [p]
    apply sub_eq_zero.mpr
    simpa using congrArg Complex.ofReal gamma_relation)
  have := congrArg (MvPolynomial.eval (![0,1,0] : Fin 3 → ℚ)) hp
  norm_num [p] at this

#print axioms gamma_triple_dependent
end HexagonalPeriod

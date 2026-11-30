import BSDFermatThirdPeriods
import BSDFermatMinus31Order

/-! Weak BSD at rank two for the Fermat twist by −31 and its rational three-isogenous partner.
The finite cusp paths evaluate the primitive of the actual base Fourier series. -/
namespace BSDFermatMinus31BSD
open BSDFermatThirdPeriods BSDFermatTwistTheta BSDFermatTwistParity BSDMordellScaling
open BSDMordellPrior.OMABL WeierstrassCurve WeierstrassCurve.Affine BSDSignedMellinModel
open BSDMordellCompanions
noncomputable section
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
private def paths : Array (List Move) :=
  #[[],
    [.inv,.minus,.minus,.minus,.inv,.plus,.inv,.plus,.inv,.minus],
    [.inv,.minus,.minus,.inv,.minus,.inv,.plus,.plus,.inv,.plus],
    [.inv,.minus,.inv,.plus,.plus,.inv,.minus,.inv,.plus],
    [.inv,.minus,.inv,.minus,.minus,.inv,.plus,.inv,.plus,.plus],
    [.inv,.minus,.inv,.minus,.inv,.plus,.plus,.plus,.plus,.plus,.inv,.plus],
    [.plus,.inv,.plus,.inv,.plus,.plus,.inv,.plus,.inv,.plus,.plus,.plus],
    [.plus,.inv,.plus,.inv,.minus,.minus,.minus,.minus,.minus,.minus,.minus,.minus,.minus,.minus],
    [.plus,.inv,.plus,.inv,.minus,.inv,.minus,.inv,.plus,.plus,.plus],
    [.plus,.inv,.plus,.plus,.plus,.inv,.plus,.inv,.plus,.plus,.inv,.plus],
    [.plus,.inv,.plus,.plus,.plus,.plus,.plus,.plus,.plus,.plus,.plus,.plus,.inv,.minus],
    [.plus,.inv,.minus,.minus,.minus,.minus,.minus,.inv,.plus,.plus],
    [.plus,.inv,.minus,.minus,.inv,.plus,.plus,.plus,.plus,.plus],
    [.plus,.inv,.minus,.inv,.plus,.inv,.minus,.minus,.inv,.plus],
    [.plus,.inv,.minus,.inv,.minus,.minus,.minus,.minus,.minus,.inv,.plus,.inv,.plus],
    [.plus,.inv,.minus,.inv,.minus,.inv,.plus,.inv,.minus,.inv,.plus,.inv,.plus],
    [.plus,.inv,.minus,.inv,.minus,.inv,.minus,.minus,.inv,.plus,.inv,.minus,.inv,.minus],
    [.plus,.plus,.inv,.plus,.inv,.plus,.plus,.plus,.plus,.plus,.inv,.minus,.inv,.minus],
    [.plus,.plus,.inv,.plus,.inv,.minus,.inv,.plus,.plus,.inv,.minus],
    [.plus,.plus,.inv,.plus,.plus,.inv,.minus,.minus,.minus,.minus,.minus],
    [.plus,.plus,.inv,.plus,.plus,.plus,.plus,.plus,.inv,.minus,.minus],
    [.plus,.plus,.inv,.minus,.minus,.minus,.minus,.minus,.minus,.minus,.minus,.minus,.minus,.inv,.plus],
    [.plus,.plus,.inv,.minus,.minus,.minus,.inv,.minus,.inv,.minus,.minus,.inv,.minus],
    [.plus,.plus,.inv,.minus,.inv,.plus,.inv,.plus,.inv,.minus,.minus,.minus],
    [.plus,.plus,.inv,.minus,.inv,.plus,.plus,.plus,.plus,.plus,.plus,.plus,.plus,.plus,.plus],
    [.plus,.plus,.inv,.minus,.inv,.minus,.minus,.inv,.minus,.inv,.minus,.minus,.minus],
    [.plus,.plus,.inv,.minus,.inv,.minus,.inv,.minus,.minus,.minus,.minus,.minus,.minus,.inv,.minus],
    [.plus,.plus,.plus,.inv,.plus,.inv,.plus,.plus,.inv,.minus,.inv,.minus,.minus],
    [.plus,.plus,.plus,.inv,.plus,.inv,.minus,.minus,.inv,.plus,.inv,.minus],
    [.plus,.plus,.plus,.inv,.plus,.plus,.inv,.plus,.inv,.minus,.minus,.inv,.minus],
    [.plus,.plus,.plus,.inv,.plus,.plus,.plus,.inv,.minus,.inv,.minus,.inv,.plus]]
private def entry (a : ℕ) := run (paths[a]?.getD [])
private theorem points : ∀ a : Fin 31, (entry a.val).point=(a.val:ℚ)/31 := by decide +kernel
private def char (a : Fin 31) := jacobiSym (a.val:ℤ) 31
private theorem totals : (∑ a : Fin 31, char a*(entry a.val).a)=0 ∧
    (∑ a : Fin 31, char a*(entry a.val).b)=0 ∧ (∑ a : Fin 31, char a*(entry a.val).c)=0 := by decide +kernel

theorem period_sum : (∑ a : Fin 31, (legendreSym 31 a.val:ℂ)*(entry a.val).value)=0 := by
  obtain ⟨hA,hB,hC⟩ := totals
  have he (a : Fin 31) : (legendreSym 31 a.val:ℂ)=(char a:ℂ) := by rw [char,jacobiSym.legendreSym.to_jacobiSym]
  simp_rw [he,State.value,mul_add,←mul_assoc,←Int.cast_mul]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,
    ←Int.cast_sum,←Int.cast_sum,←Int.cast_sum,hA,hB,hC]; simp

private abbrev k := scale 31
private abbrev tw (n : ℕ) : ℝ := c 31 n
private theorem prime : Squarefree (31:ℕ) := (by decide : Nat.Prime 31).squarefree
private theorem away : BSDFermatTwistCoefficients.Away 31 := BSDMordellPrior.OMAF36.leadF2_prime_factors (by decide : Nat.Prime 31) (by decide)
private theorem bound31 : ∀ n, |tw n|≤3*n := BSDMordellPrior.OMACM8.real_bound (BSDFermatTwistParity.bound 31)
private theorem even_FE (t : ℝ) (ht : 0<t) : (∑' n : ℕ, tw n*Real.exp (-k*n/t))=
    t^2*∑' n : ℕ, tw n*Real.exp (-k*n*t) := by
  simpa [BSDFermatTwistTransform.sign] using BSDFermatTwistTheta.inversion prime away ht

theorem omega_zero : leadB_omega tw k=0 := by
  have hN : (27*31^2)*k^2=4*Real.pi^2 := by
    unfold k BSDFermatTwistTheta.scale
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤27)
    field_simp; norm_num [hs]
  have h := leadB_birch_limit_gen (p:=31) (by decide) BSDFermatThirdPeriods.bound
    (tw:=tw) (fun n ↦ by simp [tw,c,base,jacobiSym.legendreSym.to_jacobiSym]) bound31
    (scale_pos prime) hN even_FE (ω:=ω) (fun a ↦ (entry a).value) (by
      intro a ha
      have H := run_good (paths[a]?.getD [])
      change leadB_Good base ω ((entry a).point:ℝ) _ at H
      rw [points ⟨a,Finset.mem_range.mp ha⟩] at H
      simpa [entry] using H)
  rw [←Fin.sum_univ_eq_sum_range,period_sum,mul_zero] at h
  have hg : leadB_G 31≠0 := leadB2_G_ne_zero (by decide)
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hg)

private theorem he : E (-31)=curve (-476656:ℚ) := by norm_num [E]

theorem twist : AtRank (-476656) 2 := by
  have ha : (-31:ℤ).natAbs=31 := by decide
  obtain ⟨M,hm⟩ := BSDFermatMinus31Order.signed_model (D:=-31) (by decide) (ha ▸ prime) (ha ▸ away)
    0 (by norm_num [BSDFermatTwistTransform.sign])
  rw [ha] at hm
  have hcoeff : coefficient (E (-31))=tw := by
    funext m; unfold coefficient
    have e : (E (-31)).LFunction m=c (-31:ℤ).natAbs m := BSDFermatTwistCoefficients.coeff (by decide) (ha ▸ prime) (ha ▸ away) m
    rw [e,ha]
  have hval : M.canonical 1=0 := by
    change (mellin (fun t : ℝ ↦ (series (coefficient (E (-31))) M.scale t : ℂ)) 1)*
      ((M.scale:ℂ)^(1:ℂ)*(Complex.Gamma 1)⁻¹)=0
    rw [hcoeff,hm]; unfold series
    rw [OMACM8.cm8HE_mellin_theta_one (scale_pos prime) bound31 even_FE]
    have hz : ∑' n : ℕ, tw n*Real.exp (-k*n)/n=0 := by have h := omega_zero; unfold leadB_omega at h; linarith
    rw [hz]; simp
  have hL : HasseWeil.HasMeromorphicContinuation (curve (-476656:ℚ)) M.canonical :=
    (congrArg (fun A ↦ HasseWeil.HasMeromorphicContinuation A M.canonical) he).mp M.continuation
  have hd : AnalyticAt ℂ M.canonical 1 := (M.kernel.entire.analyticAt 1).mul
    (((differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr M.scale_pos.ne'))).mul
      Complex.differentiable_one_div_Gamma).analyticAt 1)
  have hW := (BSDFermatMinus31Order.weakBSD_iff_central_zero hL hd).mpr hval
  have hr := BSDFermatClassMinus31.rank_two
  refine ⟨hr,hW,?_⟩
  obtain ⟨L,hL',hord⟩ := hW
  intro F hF
  rw [meromorphicOrderAt_congr (hF.unique hL' 1),hord,hr]

theorem partner : AtRank 12869712 2 := by
  convert partner_atRank (b:=(-476656:ℚ)) (by norm_num) twist.2.1 twist.1 using 1 <;> norm_num

end
end BSDFermatMinus31BSD

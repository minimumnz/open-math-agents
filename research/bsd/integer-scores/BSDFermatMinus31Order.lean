import BSDFermatClassMinus31
import BSDFermatMinus31Moment
import BSDFermatMinus31Symbols
import BSDFirstMellinMoment

/-! The analytic order on the Fermat twist by −31 is either zero or two.
The corresponding weak BSD assertion reduces to exact vanishing of a single central value. -/
namespace BSDFermatMinus31Order
open BSDFermatTwistParity BSDFermatTwistCoefficients BSDFermatTwistTheta BSDSignedMellinModel
open BSDFirstMellinMoment BSDFermatMinus31Symbols WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling
noncomputable section

theorem signed_model {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (p : ℕ) (hp : (BSDFermatTwistTransform.sign D.natAbs:ℝ)=(-1)^p) :
    ∃ M : Model (E D) p, M.scale=scale D.natAbs := by
  have he (m : ℕ) : (E D).LFunction m=c D.natAbs m := coeff hD hs ha m
  have hr : coefficient (E D)=fun m ↦ (c D.natAbs m:ℝ) := by funext m; simp [coefficient,he]
  refine ⟨{ scale:=scale D.natAbs,scale_pos:=scale_pos hs,
            bound:=by rw [hr]; exact BSDMordellPrior.OMACM8.real_bound (bound _),
            first:=by rw [hr]; simp [first],inversion:=?_,summable:=?_ },rfl⟩
  · intro t ht; rw [hr]; simpa only [series,mul_one_div,hp] using inversion hs ha ht
  · intro s hz; simpa only [Function.comp_def,he] using summable hD hs ha s hz

private theorem abs31 : (-31:ℤ).natAbs=31 := by decide
private theorem sf : Squarefree (-31:ℤ).natAbs := abs31 ▸ (by decide : Nat.Prime 31).squarefree
private theorem away : Away (-31:ℤ).natAbs := abs31 ▸ BSDMordellPrior.OMAF36.leadF2_prime_factors (by decide : Nat.Prime 31) (by decide)
private theorem he : E (-31)=curve (-476656:ℚ) := by norm_num [E]
private theorem hcoef : coefficient (E (-31)) = fun m ↦ (c 31 m:ℝ) := by
  funext m; unfold coefficient
  have h : (E (-31)).LFunction m=c (-31:ℤ).natAbs m := coeff (by decide) sf away m
  rw [h,abs31]

theorem order_zero_or_two {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve (-476656:ℚ)) L) :
    meromorphicOrderAt L 1=0 ∨ meromorphicOrderAt L 1=2 := by
  rw [←he] at hL
  obtain ⟨M,hm⟩ := signed_model (D:=-31) (by decide) sf away 0 (by norm_num [BSDFermatTwistTransform.sign])
  have hpos : 0 < moment M 1 := by
    change 0 < ∫ t in Set.Ioi (1:ℝ), series (coefficient (E (-31))) M.scale t*(Real.log t)^2
    rw [hcoef,hm,abs31]; exact BSDFermatMinus31Moment.positive
  obtain ⟨k,hk,hp⟩ := order (D:=-31) (by decide) sf away hL
  obtain ⟨i,hi⟩ := Nat.not_odd_iff_even.mp (fun ho ↦ (by decide : ¬ ((-31:ℤ).natAbs%3=2)) (hp.mp ho))
  have hI : meromorphicOrderAt L 1=((0+2*i:ℕ):WithTop ℤ) := by rw [hk]; congr 1; omega
  have hl := (first_nonzero M L hL hI).1
  have hi' : i≤1 := le_of_not_gt (fun h ↦ hpos.ne' (hl 1 h))
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · left; simpa using hI
  · right; simpa using hI

theorem weakBSD_iff_central_zero {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve (-476656:ℚ)) L)
    (ha : AnalyticAt ℂ L 1) : NumberField.WeakBSD (curve (-476656:ℚ)) ↔ L 1=0 := by
  have hzero := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
  constructor
  · rintro ⟨F,hF,ho⟩
    rw [BSDFermatClassMinus31.rank_two] at ho
    have h2 := (meromorphicOrderAt_congr (hL.unique hF 1)).trans ho
    by_contra hn
    rw [hzero.mpr hn] at h2
    norm_num at h2
  · intro hz; refine ⟨L,hL,?_⟩
    rw [BSDFermatClassMinus31.rank_two]
    rcases order_zero_or_two hL with h|h
    · exact ((hzero.mp h) hz).elim
    · simpa using h

/-- A twisted period formula for the central value now suffices on this rank-two curve. -/
theorem weakBSD_of_period_formula {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve (-476656:ℚ)) L)
    (ha : AnalyticAt ℂ L 1) (P : Cusp → ℂ) (hP : Invariant P) (z : ℂ)
    (formula : L 1=z*∑ a : Fin 31, (jacobiSym (a:ℕ) 31:ℂ)*P (cusp (a:ℕ) 31)) :
    NumberField.WeakBSD (curve (-476656:ℚ)) := by
  apply (weakBSD_iff_central_zero hL ha).mpr
  rw [formula,twisted_cusp_sum hP,mul_zero]

end
end BSDFermatMinus31Order

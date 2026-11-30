import BSDFermatCentralExamples
import BSDFermatTwoMoments

/-! Analytic order two for Fermat twists from the central cusp sum and second logarithmic moment. -/
namespace BSDFermatSecondOrderTest
open BSDFermatCentralTest BSDFermatTwistTheta BSDFermatTwistParity BSDFermatTwistCoefficients
open BSDSignedMellinModel BSDFirstMellinMoment WeierstrassCurve WeierstrassCurve.Affine
open Set MeasureTheory

noncomputable def second (d : ℕ) : ℝ :=
  ∫ t in Ioi (1:ℝ), (∑' n : ℕ, (c d n:ℝ)*Real.exp (-scale d*n*t))*(Real.log t)^2

theorem order_two_iff {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=1) {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) :
    meromorphicOrderAt L 1=2 ↔ score D.natAbs=0 ∧ second D.natAbs≠0 := by
  obtain ⟨M,hm⟩ := BSDFermatMinus31Order.signed_model hD hs ha 0 (by simp [BSDFermatTwistTransform.sign,h3])
  have hc : coefficient (E D)=fun n ↦ (c D.natAbs n:ℝ) := by
    funext n; exact congrArg (Int.cast : ℤ → ℝ) (coeff hD hs ha n)
  have he : moment M 1=second D.natAbs := by
    change (∫ t in Ioi (1:ℝ), series (coefficient (E D)) M.scale t*(Real.log t)^2)=_
    rw [hm,hc]; rfl
  have hge := BSDFermatCentralExamples.order_ge_two_iff hD hs ha h3 hL
  constructor
  · intro H
    refine ⟨hge.mp H.ge,?_⟩
    rw [←he]
    exact (first_nonzero M L hL (i:=1) (by simpa using H)).2
  · rintro ⟨hz,hn⟩
    obtain ⟨k,hk,hodd⟩ := order hD hs ha hL
    obtain ⟨i,hi⟩ := Nat.not_odd_iff_even.mp (fun h ↦ (by omega : D.natAbs%3≠2) (hodd.mp h))
    have hI : meromorphicOrderAt L 1=((0+2*i:ℕ):WithTop ℤ) := by rw [hk]; congr 1; omega
    have hl := (first_nonzero M L hL hI).1
    have hi' : i≤1 := le_of_not_gt (fun h ↦ hn (he ▸ hl 1 h))
    have h2 := hge.mpr hz
    rw [hk] at h2
    have h2' : 2≤k := by exact_mod_cast h2
    rw [hk,show k=2 by omega]; norm_num

theorem weakBSD_rank_two_iff {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=1) (hr : Module.finrank ℤ (E D).Point=2) :
    NumberField.WeakBSD (E D) ↔ score D.natAbs=0 ∧ second D.natAbs≠0 := by
  constructor
  · rintro ⟨L,hL,he⟩; apply (order_two_iff hD hs ha h3 hL).mp; simpa only [hr,Nat.cast_ofNat] using he
  · intro h
    obtain ⟨L,_,hL,_⟩ := exists_magnitude hD hs ha
    exact ⟨L,hL,by rw [hr,Nat.cast_ofNat]; exact (order_two_iff hD hs ha h3 hL).mpr h⟩

open BSDEisensteinCentralModel BSDMordellFiniteMoments in
/-- Once the integer central symbol vanishes, a successful finite quadrature test for
the second derivative is necessary and sufficient for order two. -/
theorem order_two_finite_iff {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=1) (V : BSDEisensteinCentralModel.Model (E D)) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (E D) L) :
    meromorphicOrderAt L 1=2 ↔ score D.natAbs=0 ∧ ∃ H j, Separates V 2 H j := by
  have hge := BSDFermatCentralExamples.order_ge_two_iff hD hs ha h3 hL
  have eq := BSDMordellFiniteMoments.order_iff V hL 2
  constructor
  · intro h
    exact ⟨hge.mp h.ge,(eq.mp (by simpa using h)).2⟩
  · rintro ⟨hz,H,j,hw⟩
    obtain ⟨k,hk,_⟩ := order hD hs ha hL
    have lo := hge.mpr hz
    rw [hk] at lo
    have low : 2≤k := by exact_mod_cast lo
    have le : k≤2 := le_of_not_gt (fun h ↦ ((BSDMordellFiniteMoments.order_iff V hL k).mp hk).1 2 h H j hw)
    rw [hk,low.antisymm' le]; norm_num

end BSDFermatSecondOrderTest

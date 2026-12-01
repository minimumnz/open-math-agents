import BSDCubicMellinKernel
import BSDFermatSecondOrderTest

/-! A finite signed-coefficient test for a cubic Fermat-twist Mellin moment
and its implication for the rank-three case of weak BSD. -/
namespace BSDFermatCubicCriterion
open MeasureTheory Set BSDCubicMellinKernel BSDFermatTwistParity BSDFermatTwistTheta
open BSDFermatTwistCoefficients BSDSignedMellinModel BSDSecondCertificate
open WeierstrassCurve.Affine BSDFirstMellinMoment
noncomputable section

def integral (d j : ℕ) : ℝ := ∫ t in Ioi (1:ℝ),
  series (fun n ↦ (c d n:ℝ)) (scale d) t*(Real.log t)^j

def rationalHead (q : ℚ) : ℚ :=
  18*q^21+(74/3)*q^55+(122/3)*q^149+(182/3)*q^405+(254/3)*q^1102

theorem positive_of_check (d N : ℕ) (hN : 0<N) (l u : ℚ) (hl : 0<l) (hu : u≤1)
    (hlo : (l:ℝ)≤ scale d) (hup : scale d≤(u:ℝ))
    (cert : majorant (c d) (1/(1+l)) N < l*rationalHead (1-u)) : 0< integral d 3 := by
  let k := scale d
  let a := c d
  have hl' : (0:ℝ)<l := by exact_mod_cast hl
  have hk : 0<k := hl'.trans_le hlo
  have hq := (Real.exp_pos (-k)).le
  have hlow : 0≤1-(u:ℝ) := by exact_mod_cast sub_nonneg.mpr hu
  have hlow' : 1-(u:ℝ)≤Real.exp (-k) := by dsimp [k]; linarith [Real.add_one_le_exp (-scale d)]
  have hhigh : Real.exp (-k)≤((1/(1+l):ℚ):ℝ) := by
    push_cast; rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [Real.add_one_le_exp k,show (l:ℝ)≤k from hlo]
  have hb := BSDMordellPrior.OMACM8.real_bound (BSDFermatTwistParity.bound d)
  have hn := sum_loss_le a hb _ (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
    hq hhigh N hN
  have hcmp : head (1-(u:ℝ)) ≤ head (Real.exp (-k)) := by unfold head; gcongr
  have hcast : (majorant a (1/(1+l)) N:ℝ)<(l:ℝ)*head (1-(u:ℝ)) := by
    have hc := (Rat.cast_lt (K:=ℝ)).mpr cert
    unfold rationalHead at hc; push_cast at hc; exact hc
  have hh : 0≤head (1-(u:ℝ)) := by unfold head; positivity
  have hpos := BSDWeightedMellinBounds.positive cubic hk (fun n ↦ (a n:ℝ)) hb
    (by simp [a,BSDFermatTwistParity.first]) (head_le hk)
    (hn.trans_lt (hcast.trans_le (mul_le_mul hlo hcmp hh hk.le)))
  have he : (∫ t in Ioi (1:ℝ), (∑' n : ℕ, (a n:ℝ)*Real.exp (-k*n*t))*cubic.val t) =
      (2/3:ℝ)*integral d 3 := by
    unfold integral
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [series,cubic,abs_of_nonneg (Real.log_nonneg ht.le)]
    dsimp only [a,k]
    ring
  rw [he] at hpos
  linarith

private theorem moment_eq {D : ℤ} (h4 : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (M : Model (E D) 1) (hm : M.scale=scale D.natAbs) (j : ℕ) :
    moment M j = integral D.natAbs (1+2*j) := by
  have hc : coefficient (E D)=fun n ↦ (c D.natAbs n:ℝ) := by
    funext n; exact congrArg (Int.cast : ℤ → ℝ) (coeff h4 hs ha n)
  change (∫ t in Ioi (1:ℝ), series (coefficient (E D)) M.scale t*(Real.log t)^(1+2*j)) = _
  rw [hm,hc]; rfl

theorem order_one_or_three {D : ℤ} (h4 : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=2) (hc : integral D.natAbs 3≠0)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) :
    meromorphicOrderAt L 1=1 ∨ meromorphicOrderAt L 1=3 := by
  obtain ⟨M,hm⟩ := BSDFermatMinus31Order.signed_model h4 hs ha 1 (by simp [BSDFermatTwistTransform.sign,h3])
  obtain ⟨k,hk,hp⟩ := order h4 hs ha hL
  obtain ⟨i,hi⟩ := hp.mpr h3
  have hI : meromorphicOrderAt L 1=((1+2*i:ℕ):WithTop ℤ) := by rw [hk]; congr 1; omega
  have hi' : i≤1 := by
    by_contra! h
    exact hc ((moment_eq h4 hs ha M hm 1).symm.trans ((first_nonzero M L hL hI).1 1 h))
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · left; simpa using hI
  · right; simpa using hI

theorem weakBSD_of_rank_one {D : ℤ} (h4 : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=2) (hc : integral D.natAbs 3≠0) (hr : Module.finrank ℤ (E D).Point=3)
    (one : ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E D) L →
      meromorphicOrderAt L 1=1 → Module.finrank ℤ (E D).Point=1) : NumberField.WeakBSD (E D) := by
  obtain ⟨L,_,hL,_⟩ := BSDFermatCentralTest.exists_magnitude h4 hs ha
  refine ⟨L,hL,?_⟩
  rcases order_one_or_three h4 hs ha h3 hc hL with h|h
  · have := one L hL h; omega
  · simpa only [hr,Nat.cast_ofNat] using h

end
end BSDFermatCubicCriterion

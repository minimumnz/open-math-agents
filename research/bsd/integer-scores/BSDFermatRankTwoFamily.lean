import BSDFermatSecondOrderTest
import BSDFermatTwistMomentModel
import BSDFermatClassRank
import BSDFermatTwistCriterion

/-! A family criterion for weak BSD at rank two from ideal classes, two descent witnesses,
an exact cusp sum, and a finite test for the second derivative. -/
namespace BSDFermatRankTwoFamily
open BSDMordellHalfOrder BSDFermatKummerImage BSDFermatTwistRankBound BSDMordellScaling
open BSDCubicIdealClasses BSDFermatTwistCriterion BSDFermatTwistCoefficients
open BSDFermatTwistParity BSDFermatCentralTest BSDFermatSecondOrderTest
open BSDMordellFiniteMoments WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable (k : ℤ) [sf : Fact (Squarefree (D k))] [neone : Fact (D k≠1)]
    [sf' : Fact (Squarefree (D (partner k)))] [neone' : Fact (D (partner k)≠1)]

omit neone neone' in
private theorem data : (D k)%4=1 ∧ Squarefree (D k).natAbs ∧ Away (D k).natAbs := by
  have h4 : (D k)%4=1 := by unfold D; omega
  refine ⟨h4,Int.squarefree_natAbs.mpr sf.out,?_⟩
  intro p hp hd
  have hz : (p:ℤ)∣D k := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have h3 : p≠3 := by
    rintro rfl
    obtain ⟨n,hn⟩ := hz
    have h := sf'.out (3:ℤ) (show (3:ℤ)*3∣D (partner k) by rw [partner_D,hn]; exact ⟨-n,by ring⟩)
    norm_num [Int.isUnit_iff] at h
  have h4' : p≠4 := by rintro rfl; norm_num at hp
  have h2 := hp.two_le
  by_contra! bad
  have : p=2 := by omega
  subst p; omega

/-- Two point witnesses give the lower bound. The ideal-class obstruction supplies the upper bound. -/
theorem rank_eq_two (hc : ¬9∣Nat.card (Torsion (S k))*Nat.card (Torsion (S (partner k))))
    (hP : pointTest (b k)) (hQ : pointTest (-27*b k)) : Module.finrank ℤ (E (D k)).Point=2 := by
  have eq : E (D k)=curve (b k) := by simp [E,b]
  rw [eq]
  have ub : Module.finrank ℤ (curve (b k)).toAffine.Point≤2 := by
    by_contra! hi
    have H := (pow_dvd_pow 3 hi).trans (BSDFermatClassRank.rank_dvd k)
    rw [mul_assoc] at H
    exact hc ((Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)) H)
  obtain ⟨x,y,hp,hw⟩ := hP
  obtain ⟨X,Y,hq,hw'⟩ := hQ
  have he : b (partner k)= -27*b k := by unfold b; rw [partner_D]; push_cast; ring
  exact ub.antisymm (BSDMordellRankWitness.rank_two_lower (nonsquare k) (he ▸ nonsquare (partner k)) hp hq hw hw')

theorem weakBSD_iff (hc : ¬9∣Nat.card (Torsion (S k))*Nat.card (Torsion (S (partner k))))
    (hP : pointTest (b k)) (hQ : pointTest (-27*b k)) (V : BSDEisensteinCentralModel.Model (E (D k))) :
    NumberField.WeakBSD (E (D k)) ↔
      (D k).natAbs%3=1 ∧ score (D k).natAbs=0 ∧ ∃ H j, Separates V 2 H j := by
  obtain ⟨h4,hs,ha⟩ := data k
  have hr := rank_eq_two k hc hP hQ
  constructor
  · rintro ⟨L,hL,ho⟩
    rw [hr,Nat.cast_ofNat] at ho
    obtain ⟨r,hR,hodd⟩ := order h4 hs ha hL
    have hnat : r=2 := by exact_mod_cast hR.symm.trans ho
    have h3 : (D k).natAbs%3=1 := by
      rcases (BSDMordellPrior.OMAF36.leadF2_mod ha).2 with h|h
      · exact h
      · have H := hodd.mpr h; rw [hnat] at H; norm_num at H
    exact ⟨h3,(order_two_finite_iff h4 hs ha h3 V hL).mp ho⟩
  · rintro ⟨h3,hz,H,j,hw⟩
    obtain ⟨L,_,hL,_⟩ := exists_magnitude h4 hs ha
    exact ⟨L,hL,by rw [hr,Nat.cast_ofNat]; exact (order_two_finite_iff h4 hs ha h3 V hL).mpr ⟨hz,H,j,hw⟩⟩

/-- The finite criterion uses a period of 3|D| for either sign of the discriminant. -/
theorem explicit_iff (hc : ¬9∣Nat.card (Torsion (S k))*Nat.card (Torsion (S (partner k))))
    (hP : pointTest (b k)) (hQ : pointTest (-27*b k)) :
    let V := BSDFermatTwistMomentModel.model (data k).1 (data k).2.1 (data k).2.2
    NumberField.WeakBSD (E (D k)) ↔
      (D k).natAbs%3=1 ∧ score (D k).natAbs=0 ∧ ∃ H j, Separates V 2 H j :=
  weakBSD_iff k hc hP hQ _

end
end BSDFermatRankTwoFamily

import BSDFermatRankJump

/-! The first three even half-Mellin moments for a rank-four Fermat twist. -/
namespace BSDFermatFourthOrderTest
open BSDFermatCentralTest BSDFermatTwistTheta BSDFermatTwistParity BSDFermatTwistCoefficients
open BSDSignedMellinModel BSDFirstMellinMoment BSDFermatSecondOrderTest
open WeierstrassCurve WeierstrassCurve.Affine MeasureTheory Set

noncomputable def fourth (d : ℕ) : ℝ :=
  ∫ t in Ioi (1:ℝ), (∑' n : ℕ, (c d n:ℝ)*Real.exp (-scale d*n*t))*(Real.log t)^4

theorem order_four_iff {D : ℤ} (h4 : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=1) {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) :
    meromorphicOrderAt L 1=4 ↔ score D.natAbs=0 ∧ second D.natAbs=0 ∧ fourth D.natAbs≠0 := by
  obtain ⟨M,hm⟩ := BSDFermatMinus31Order.signed_model h4 hs ha 0 (by simp [BSDFermatTwistTransform.sign,h3])
  obtain ⟨k,hk,hodd⟩ := order h4 hs ha hL
  obtain ⟨i,hi⟩ := Nat.not_odd_iff_even.mp (fun h ↦ (by omega : D.natAbs%3≠2) (hodd.mp h))
  have idx : meromorphicOrderAt L 1=((0+2*i:ℕ):WithTop ℤ) := by rw [hk]; congr 1; omega
  have hc : coefficient (E D)=fun n ↦ (c D.natAbs n:ℝ) := by
    funext n; exact congrArg (Int.cast : ℤ → ℝ) (coeff h4 hs ha n)
  have m2 : moment M 1=second D.natAbs := by
    change (∫ t in Ioi (1:ℝ), series (coefficient (E D)) M.scale t*(Real.log t)^2)=_
    rw [hm,hc]; rfl
  have m4 : moment M 2=fourth D.natAbs := by
    change (∫ t in Ioi (1:ℝ), series (coefficient (E D)) M.scale t*(Real.log t)^4)=_
    rw [hm,hc]; rfl
  obtain ⟨low,top⟩ := first_nonzero M L hL idx
  have central := BSDFermatCentralExamples.order_ge_two_iff h4 hs ha h3 hL
  constructor
  · intro he
    have eq : k=4 := by exact_mod_cast hk.symm.trans he
    have e : i=2 := by omega
    subst i
    exact ⟨central.mp (by rw [he]; exact_mod_cast (by decide : (2:ℤ)≤4)),m2 ▸ low 1 (by decide),m4 ▸ top⟩
  · rintro ⟨hz,z,nz⟩
    have lo := central.mpr hz
    rw [hk] at lo
    have lower : 2≤k := by exact_mod_cast lo
    have higher : ¬ (2 < i) := fun gt ↦ nz (m4 ▸ low 2 gt)
    have ne : i≠1 := by rintro rfl; exact top (m2.trans z)
    rw [hk,show k=4 by omega]; norm_num

theorem jump : NumberField.WeakBSD (E (BSDFermatRankJump.d:ℤ)) ↔
    score BSDFermatRankJump.d=0 ∧ second BSDFermatRankJump.d=0 ∧ fourth BSDFermatRankJump.d≠0 := by
  let D : ℤ := BSDFermatRankJump.d
  have sf : Squarefree D.natAbs := by decide +kernel
  have h4 : D%4=1 := by decide
  have h3 : D.natAbs%3=1 := by decide
  have away : Away D.natAbs := by
    intro p hp hd
    have h := hp.two_le
    by_contra! hn
    have np : p≠4 := fun e ↦ (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · exact (by decide : ¬2∣D.natAbs) hd
    · exact (by decide : ¬3∣D.natAbs) hd
  constructor
  · rintro ⟨L,hL,h⟩
    rw [BSDFermatRankJump.rank] at h
    exact (order_four_iff h4 sf away h3 hL).mp h
  · intro h
    obtain ⟨L,_,hL,_⟩ := exists_magnitude h4 sf away
    refine ⟨L,hL,?_⟩
    rw [BSDFermatRankJump.rank]
    exact (order_four_iff h4 sf away h3 hL).mpr h

end BSDFermatFourthOrderTest

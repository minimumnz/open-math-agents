import BSDFermatLocalRankCertificates

/-! A rank lower bound from an arbitrary table of finite rational points
on a Mordell twist. Every pair is separated by one local halving test. -/
namespace BSDFermatSeparatedCoordinates
open BSDRankZeroIsogenyClass BSDShortHalvingTest BSDFermatIdealKummer BSDTwoCosetCertificates
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling

def difference (P Q : ℚ×ℚ) : ℚ×ℚ :=
  let m := (P.2+Q.2)/(P.1-Q.1)
  let x := m^2-P.1-Q.1
  (x,-(m*(x-P.1)+P.2))

def check (P Q : ℚ×ℚ) (q : ℕ) : Bool :=
  let R := difference P Q
  let X : ZMod (q+1) := coeffX 0 R.1 R.2
  let Y : ZMod (q+1) := coeffY 0 R.1 R.2
  decide (P.1≠Q.1 ∧ ∀ t : ZMod (q+1), evaluate 0 X Y t≠0)

private theorem separated {b : ℚ} [(short 0 b).IsElliptic] {P Q : ℚ×ℚ}
    (hP : (short 0 b).Nonsingular P.1 P.2) (hQ : (short 0 b).Nonsingular Q.1 Q.2)
    {q : ℕ} (h : check P Q q=true) :
    ¬∃ T : (short 0 b).Point, 2 • T=Point.some _ _ hP-Point.some _ _ hQ := by
  unfold check at h
  obtain ⟨hx,ht⟩ := of_decide_eq_true h
  rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hx]
  apply obstruct _ (q+1)
  simpa [Affine.slope_of_X_ne hx,Affine.addX,Affine.addY,Affine.negAddY,Affine.negY,
    short, difference, coeffA, multiple] using ht

theorem lower {D : ℤ} (hd : D≠0) {k : ℕ} (P : Fin k → ℚ×ℚ) (q : Fin k → Fin k → ℕ)
    (equations : ∀ i, (P i).2^2=(P i).1^3+16*(D:ℚ)^3)
    (tests : ∀ i j, i<j → check (P i) (P j) (q i j)=true) :
    k ≤ 2^Module.finrank ℤ (model D).Point := by
  let b := 16*(D:ℚ)^3
  let W := short 0 b
  let : W.IsElliptic := elliptic (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by exact_mod_cast hd)))
  let : Fact (Irreducible (BSDShortCubicField.f 0 b)) :=
    ⟨BSDShortCubicField.irreducible (BSDFermatLocalRankOne.no_root hd)⟩
  have ns (i : Fin k) : W.Nonsingular (P i).1 (P i).2 :=
    equation_iff_nonsingular.mp (BSDShortTwoDivision.equation.mpr (by simpa [b] using equations i))
  let pt (i : Fin k) : W.Point := .some _ _ (ns i)
  let G := W.Point ⧸ (two W).range
  let f (i : Fin k) : G := QuotientAddGroup.mk (pt i)
  have neq {i j : Fin k} (h : i<j) : f i≠f j := by
    intro he
    exact separated (ns i) (ns j) (tests i j h) (QuotientAddGroup.eq_iff_sub_mem.mp he)
  have inj : Function.Injective f := by
    intro i j h
    exact le_antisymm (le_of_not_gt (fun gt ↦ neq gt h.symm)) (le_of_not_gt (fun lt ↦ neq lt h))
  have ker : (two W).ker=⊥ := BSDShortCubicRank.double_kernel 0 b
  have rc := torsion_card W; rw [ker] at rc
  have z : (roots W).card=0 := by simpa using rc.symm
  have card : Nat.card G=2^Module.finrank ℤ W.Point := by rw [coset_count W,z]; simp
  let : Finite G := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ (by decide))
  have lim := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin,card] at lim
  exact lim

end BSDFermatSeparatedCoordinates

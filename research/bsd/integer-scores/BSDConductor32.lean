import BSDTwoIsogenyTrace
import BSDTwoIsogenyRank

/-! Weak Birch and Swinnerton-Dyer for the two curves y²=x³−11x±14 of conductor 32. -/

namespace BSDTwoIsogeny

open Finset OMACM8

private theorem source_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (t : F) (ht : t=1 ∨ t = -1) :
    (∑ x : F, quadraticChar F (x^3-x)) = ∑ z : F, quadraticChar F (z^3-11*z-14*t) := by
  let χ := quadraticChar F
  calc
    _ = ∑ x : F, χ ((x+t)^3-(x+t)) :=
      (Equiv.sum_comp (Equiv.addRight t) (fun x ↦ χ (x^3-x))).symm
    _ = ∑ x : F, χ (x*(x^2+(3*t)*x+2)) := by
      apply Finset.sum_congr rfl
      intro x _; apply congrArg χ; rcases ht with rfl | rfl <;> ring
    _ = ∑ z : F, χ (z*(z^2-2*(3*t)*z+((3*t)^2-4*2))) :=
      two_isogeny_sum hF _ _ (Ring.two_ne_zero hF)
    _ = ∑ z : F, χ ((z+(-2*t))^3-11*(z+(-2*t))-14*t) := by
      apply Finset.sum_congr rfl
      intro z _; apply congrArg χ; rcases ht with rfl | rfl <;> ring
    _ = _ := Equiv.sum_comp (Equiv.addRight (-2*t)) (fun z ↦ χ (z^3-11*z-14*t))

private theorem curve_delta (t : ℤ) (ht : t=1 ∨ t = -1) : (curve t).Δ=2^9 := by
  rcases ht with rfl | rfl <;> norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem curve_map {R : Type*} [CommRing R] (t : ℤ) :
    (curve t).map (Int.castRingHom R) = curve (t:R) := by
  ext <;> simp [curve]

private theorem card_curve (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (t : ℤ) (ht : t=1 ∨ t = -1) :
    (Nat.card ((curve t).map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p+1+∑ z : ZMod p, quadraticChar (ZMod p) (z^3-11*z-14*(t:ZMod p)) := by
  let W := (curve t).map (Int.castRingHom (ZMod p))
  let : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    change ((curve t).map _).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ, curve_delta t ht]
    rw [map_pow, map_ofNat]
    exact pow_ne_zero 9 (Ring.two_ne_zero (OMACM2.cm2C_ringChar_ne_two p hp2))
  have heq (z y : ZMod p) : W.toAffine.Nonsingular z y ↔ y^2 = z^3-11*z-14*(t:ZMod p) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [W,curve,sub_eq_add_neg,add_assoc]
  let e : W.toAffine.Point ≃ Option {xy : ZMod p × ZMod p // xy.2^2=xy.1^3-11*xy.1-14*(t:ZMod p)} :=
    W.toAffine.nonsingularPointEquiv.trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy ↦ heq xy.1 xy.2)))
  change (Nat.card W.toAffine.Point : ℤ)=_
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_add, Nat.cast_one, Finset.natCast_card_filter, Fintype.sum_prod_type]
  simp_rw [OMACM2.cm2C_sum_ite_sq_eq (OMACM2.cm2C_ringChar_ne_two p hp2)]
  rw [Finset.sum_add_distrib]; simp [ZMod.card]; ring

private theorem same_LFunction (t : ℤ) (ht : t=1 ∨ t = -1) (n : ℕ) :
    (curve (t:ℚ)).LFunction n = E1.LFunction n := by
  have hd := curve_delta t ht
  let : (curve (t:ℚ)).IsElliptic := by
    rw [← curve_map, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ,
      isUnit_iff_ne_zero, hd]
    norm_num
  rw [LFunction_E1_eq]
  apply LFunction_eq_of _ (curve t) (curve_map t)
    (fun p hp hp2 ↦ not_dvd_two_pow hp hp2 9 (Or.inl hd))
    cmTw cmTw_zero cmTw_one (fun h ↦ cmTw_mul h) cmTw_two_pow
    (fun hp hp2 j ↦ cmTw_prime_pow hp hp2 j)
  · intro j
    rw [← curve_map]
    apply cm8P2b_LFunction_two_pow_of_minimal
    · rw [hd]; norm_num
    · rw [hd]; decide
    · rcases ht with rfl | rfl <;>
        norm_num [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    · left; rw [hd]; decide
  · intro p hp hp2
    have hcard := OMACM2.cm2C_card_point_eq p hp2 1 (by simp)
    have ht' : (t:ZMod p)=1 ∨ (t:ZMod p) = -1 := by rcases ht with rfl | rfl <;> simp
    have hsum := source_sum (OMACM2.cm2C_ringChar_ne_two p hp2) (t:ZMod p) ht'
    have he : (Nat.card ((curve t).map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
        Nat.card (W1.map (Int.castRingHom (ZMod p))).toAffine.Point := by
      rw [card_curve p hp2 t ht, ← hsum]
      simpa [W1] using hcard.symm
    rw [he, card_point_W1 p hp2, trace_W4 p hp2]; rfl

/-- Weak BSD for both 32.a1 (t=1) and 32.a2 (t=−1). -/
theorem weakBSD_conductor32 (t : ℤ) (ht : t=1 ∨ t = -1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (curve (t:ℚ)).toAffine := by
  apply weakBSD_of_LFunction_eq E1 _ (same_LFunction t ht) _ weakBSD_E1
  rw [finrank_point_E1]
  exact rank_zero _ (by rcases ht with rfl | rfl <;> simp)

theorem weakBSD_32a1 : WeierstrassCurve.Affine.NumberField.WeakBSD
    (⟨0,0,0,-11,-14⟩ : WeierstrassCurve.Affine ℚ) := by
  simpa [curve] using weakBSD_conductor32 1 (Or.inl rfl)

theorem weakBSD_32a2 : WeierstrassCurve.Affine.NumberField.WeakBSD
    (⟨0,0,0,-11,14⟩ : WeierstrassCurve.Affine ℚ) := by
  simpa [curve] using weakBSD_conductor32 (-1) (Or.inr rfl)

/-- All four listed rational models in isogeny class 32.a satisfy weak BSD. -/
theorem weakBSD_class32a :
    ∀ E ∈ ([⟨0,0,0,-11,-14⟩,⟨0,0,0,-11,14⟩,⟨0,0,0,-1,0⟩,⟨0,0,0,4,0⟩] :
      List (WeierstrassCurve.Affine ℚ)), WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  intro E h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact weakBSD_32a1
  · exact weakBSD_32a2
  · exact OMACM8.weakBSD_E1
  · exact OMACM8.weakBSD_En4

end BSDTwoIsogeny

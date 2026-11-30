import BSDFermatVirtualUnits

/-! Unconditional three-class-group bounds for signed Fermat twists of odd fundamental discriminant prime to three. -/
namespace BSDFermatClassRank
open BSDMordellHalfOrder BSDFermatKummerImage BSDMordellKummer BSDCubicIdealClasses
open BSDFermatVirtualUnits BSDFermatTwistRankBound BSDMordellScaling
noncomputable section

variable (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]
    [Fact (Squarefree (D (partner k)))] [Fact (D (partner k)≠1)]

private theorem unit_factors : Nat.card (unitMap k).range * Nat.card (unitMap (partner k)).range ∣ 3 := by
  have h0 : k≠0 := by
    intro h; have H := (Fact.out : D k≠1); exact H (by simp [D,h])
  have hm : k≠ -1 := by
    intro h; have H := (Fact.out : Squarefree (D (partner k)))
    rw [h] at H
    have e := H (3:ℤ) (by decide : (3:ℤ)*3 ∣ 9)
    norm_num [Int.isUnit_iff] at e
  rcases lt_or_gt_of_ne h0 with hn|hp
  · rw [imaginary_unit_count k (by omega),one_mul]
    exact real_unit_dvd (partner k) (by unfold D partner; omega)
  · rw [imaginary_unit_count (partner k) (by unfold partner; omega),mul_one]
    exact real_unit_dvd k (by unfold D; omega)

/-- The sharper bound counts only the actual elements killed by three in the two ideal class groups. -/
theorem rank_dvd : 3^Module.finrank ℤ (curve (b k)).toAffine.Point ∣
    3*Nat.card (Torsion (S k))*Nat.card (Torsion (S (partner k))) := by
  have e : b (partner k)= -27*b k := by unfold b; rw [partner_D]; push_cast; ring
  have hB : ¬IsSquare (-27*b k) := e ▸ nonsquare (partner k)
  have H := rank_from_classes (nonsquare k) hB
  have transB (n : ℚ) (he : n=b (partner k)) (hn : ¬IsSquare n) :
      Nat.card (hom hn).range∣Nat.card (unitMap (partner k)).range*Nat.card (Torsion (S (partner k))) := by
    subst n; exact point_count_dvd _ _
  have h := Nat.mul_dvd_mul (point_count_dvd k (nonsquare k)) (transB _ e.symm hB)
  rw [H] at h
  refine h.trans ?_
  obtain ⟨c,hc⟩ := unit_factors k
  use c
  rw [hc]; ring

theorem rank_dvd_class_numbers : 3^Module.finrank ℤ (curve (b k)).toAffine.Point ∣
    3*NumberField.classNumber (BSDMordellHalfOrder.K k)*NumberField.classNumber (BSDMordellHalfOrder.K (partner k)) := by
  apply (rank_dvd k).trans
  have H (j : ℤ) [Fact (Squarefree (D j))] [Fact (D j≠1)] :
      Nat.card (Torsion (S j)) ∣ NumberField.classNumber (BSDMordellHalfOrder.K j) := by
    simpa only [NumberField.classNumber,Nat.card_eq_fintype_card] using (Torsion (S j)).card_subgroup_dvd_card
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 3 (H k)) (H (partner k))

private theorem bound_of_dvd {r h h' : ℕ} (hn : h≠0) (hn' : h'≠0) (d : 3^r ∣ 3*h*h') :
    r≤1+h.factorization 3+h'.factorization 3 := by
  have hh := (Nat.factorization_le_iff_dvd (pow_ne_zero r (by decide : (3:ℕ)≠0)) (by positivity)).mpr d 3
  rw [Nat.factorization_pow_self Nat.prime_three,Nat.factorization_mul (mul_ne_zero (by decide) hn) hn',
    Nat.factorization_mul (by decide) hn] at hh
  simpa [Nat.prime_three.factorization] using hh

theorem rank_bound : Module.finrank ℤ (curve (b k)).toAffine.Point ≤ 1+
    (Nat.card (Torsion (S k))).factorization 3+(Nat.card (Torsion (S (partner k)))).factorization 3 :=
  bound_of_dvd Nat.card_pos.ne' Nat.card_pos.ne' (rank_dvd k)

theorem class_number_bound : Module.finrank ℤ (curve (b k)).toAffine.Point ≤ 1+
    (NumberField.classNumber (BSDMordellHalfOrder.K k)).factorization 3+
    (NumberField.classNumber (BSDMordellHalfOrder.K (partner k))).factorization 3 :=
  bound_of_dvd (NumberField.classNumber_ne_zero _) (NumberField.classNumber_ne_zero _) (rank_dvd_class_numbers k)

end
end BSDFermatClassRank

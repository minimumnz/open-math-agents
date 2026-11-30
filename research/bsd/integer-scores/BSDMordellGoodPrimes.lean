import BSDMordellScaling

/-! The degree-three partner of a Mordell curve has the same point count at
every common good prime. Either cubing permutes the residue field, or the
two reduced curves differ by a sixth-power scaling. -/
namespace BSDMordellGoodPrimes
open BSDMordellScaling WeierstrassCurve WeierstrassCurve.Affine Filter BSDFiniteEuler

private theorem sixth {F : Type*} [Field F] (h : ¬ Function.Injective (fun x : F ↦ x^3)) :
    ∃ d : F, d≠0 ∧ d^6= -27 := by
  classical
  obtain ⟨x,y,he,hxy⟩ : ∃ x y : F, x^3=y^3 ∧ x≠y := by simpa [Function.Injective] using h
  have hy : y≠0 := by rintro rfl; apply hxy; simpa using he
  let z := x/y
  have hz : z^3=1 := by dsimp [z]; rw [div_pow,he,div_self (pow_ne_zero 3 hy)]
  have h1 : z≠1 := by intro e; exact hxy (by simpa using (div_eq_iff hy).mp e)
  have h2 : z^2+z+1=0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination hz)).resolve_left (sub_ne_zero.mpr h1)
  have hz0 : z≠0 := by intro hh; simp [hh] at hz
  have hne : z-z^2≠0 := by
    intro e
    exact h1 (by apply (mul_left_cancel₀ hz0); linear_combination -e)
  have hd : (z-z^2)^2= -3 := by linear_combination (z^2-3*z+3)*h2
  refine ⟨z-z^2,hne,?_⟩
  calc (z-z^2)^6 = ((z-z^2)^2)^3 := by ring
       _ = _ := by rw [hd]; norm_num

private noncomputable def yEquiv {F : Type*} [Field F] {b : F} [(curve b).IsElliptic]
    (e : F ≃ F) (he : ∀ x, e x=x^3) : (curve b).toAffine.Point ≃ Option F := by
  let A := {p : F × F // (curve b).toAffine.Nonsingular p.1 p.2}
  let g : A ≃ F := {
    toFun := fun p ↦ p.1.2
    invFun := fun y ↦ ⟨(e.symm (y^2-b),y),by
      rw [←Affine.equation_iff_nonsingular,equation,←he,e.apply_symm_apply]; ring⟩
    left_inv := by
      rintro ⟨⟨x,y⟩,hp⟩
      apply Subtype.ext
      change (e.symm (y^2-b),y)=(x,y)
      congr 1
      apply e.injective; rw [e.apply_symm_apply,he]
      exact sub_eq_iff_eq_add.mpr (equation.mp hp.1)
    right_inv := fun _ ↦ rfl }
  exact (curve b).toAffine.nonsingularPointEquiv.trans g.optionCongr

theorem good_count {F : Type*} [Field F] [Finite F] [DecidableEq F] (b : F)
    [(curve b).IsElliptic] [(curve (-27*b)).IsElliptic] :
    Nat.card (curve b).toAffine.Point=Nat.card (curve (-27*b)).toAffine.Point := by
  classical
  by_cases hc : Function.Injective (fun x : F ↦ x^3)
  · let e := Equiv.ofBijective (fun x : F ↦ x^3) ⟨hc,Finite.surjective_of_injective hc⟩
    exact Nat.card_congr ((yEquiv (b:=b) e (fun _ ↦ rfl)).trans (yEquiv (b:= -27*b) e (fun _ ↦ rfl)).symm)
  · obtain ⟨d,hd,h6⟩ := sixth hc
    exact Nat.card_congr (scale (b:=b) hd (by rw [h6])).toEquiv

private theorem red {p : Nat.Primes} (W : WeierstrassCurve ℤ) (h : ¬(p.val:ℤ) ∣ W.Δ) :
    (W.map (Int.castRingHom (ZMod p.val))).IsElliptic := by
  let : Fact p.val.Prime := ⟨p.2⟩
  rw [isElliptic_iff,map_Δ,isUnit_iff_ne_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h

theorem cofinite_integer (b : ℤ) (hb : b≠0) :
    ∀ᶠ v in cofinite, localPoly (curve (b:ℚ)) v=localPoly (curve (-27*(b:ℚ))) v := by
  have := elliptic (b:=(b:ℚ)) (by exact_mod_cast hb)
  have := elliptic (b:= -27*(b:ℚ)) (mul_ne_zero (by norm_num) (by exact_mod_cast hb))
  apply BSDGoodTraces.localPoly_eq_of_good_counts _ _ (curve b) (curve (-27*b)) 1 1
    (by simp [map_curve]) (by simp [map_curve]) 0
  intro p _ hW hV
  have : Fact p.val.Prime := ⟨p.2⟩
  have h1 := red _ hW
  have h2 := red _ hV
  simp only [map_curve,Int.coe_castRingHom,Int.cast_mul,Int.cast_neg,Int.cast_ofNat] at h1 h2 ⊢
  exact good_count _

end BSDMordellGoodPrimes

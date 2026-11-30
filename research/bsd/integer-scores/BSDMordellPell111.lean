import BSDMordellOrdinaryDescent
import Mathlib.NumberTheory.Pell

/-! Units of the real quadratic order of discriminant 444, modulo cubes.
The fundamental solution of x² − 111y² = 1 is (295,28). -/
namespace BSDMordellPell111
open QuadraticNumberFields
abbrev A := QuadraticNumberFields.Zsqrtd 111
private def g : Pell.Solution₁ 111 := .mk 295 28 (by decide)

set_option maxRecDepth 8000 in
private theorem fund : Pell.IsFundamental g := by
  refine ⟨by decide,by decide,?_⟩
  intro b hx
  change 295≤b.x
  by_contra! h
  have H := b.prop
  have hab : (b.y.natAbs:ℤ)^2=b.y^2 := by rw [Int.natCast_natAbs,sq_abs]
  have hy : b.y.natAbs<28 := by
    by_contra! hy
    have q : 28≤(b.y.natAbs:ℤ) := by exact_mod_cast hy
    have q2 : (28:ℤ)^2≤(b.y.natAbs:ℤ)^2 := by gcongr
    have r2 : b.x^2≤(294:ℤ)^2 := by gcongr <;> omega
    nlinarith
  have bounded : ∀ a : Fin 295, ∀ c : Fin 28, 1<a.val → (a.val:ℤ)^2-111*(c.val:ℤ)^2≠1 := by decide +kernel
  let a : Fin 295 := ⟨b.x.toNat,by omega⟩
  let c : Fin 28 := ⟨b.y.natAbs,hy⟩
  apply bounded a c (by dsimp [a]; omega)
  dsimp [a,c]; rw [Int.toNat_of_nonneg (by omega),hab]; exact H

private def coord : Pell.Solution₁ 111 →* A where
  toFun z := ⟨z.x,z.y⟩
  map_one' := rfl
  map_mul' z t := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

private def G : A := ⟨295,28⟩
private def G' : A := ⟨295,-28⟩
def UnitClasses (z : A) : Prop := ∃ Y : A, z=Y^3 ∨ z=G*Y^3 ∨ z=G'*Y^3

private theorem classes_pow (n : ℤ) : UnitClasses (coord (g^n)) := by
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with h|h|h
  · refine ⟨coord (g^(n/3)),Or.inl ?_⟩
    rw [←map_pow,←zpow_natCast,←zpow_mul]; congr 2; omega
  · refine ⟨coord (g^(n/3)),Or.inr (Or.inl ?_)⟩
    conv_lhs => rw [show n=1+(n/3)*3 by omega]
    rw [zpow_add,zpow_one,zpow_mul,show ∀ z : Pell.Solution₁ 111, z^(3:ℤ)=z^(3:ℕ) by simp,map_mul,map_pow]
    rfl
  · refine ⟨coord (g^(n/3+1)),Or.inr (Or.inr ?_)⟩
    conv_lhs => rw [show n=(-1)+(n/3+1)*3 by omega]
    rw [zpow_add,zpow_neg_one,zpow_mul,show ∀ z : Pell.Solution₁ 111, z^(3:ℤ)=z^(3:ℕ) by simp,map_mul,map_pow]
    rfl

private theorem classes_neg {z : A} (h : UnitClasses z) : UnitClasses (-z) := by
  obtain ⟨v,h|h|h⟩ := h
  · exact ⟨-v,Or.inl (by rw [h]; ring)⟩
  · exact ⟨-v,Or.inr (Or.inl (by rw [h]; ring))⟩
  · exact ⟨-v,Or.inr (Or.inr (by rw [h]; ring))⟩

theorem units (u : Aˣ) : UnitClasses (u:A) := by
  let z := (u:A)
  have hn : z.re^2-111*z.im^2=1 ∨ z.re^2-111*z.im^2= -1 := by
    have h := Int.units_eq_one_or (QuadraticNumberFields.Zsqrtd.normUnitsHom 111 u)
    rcases h with h|h
    · left
      have he := congrArg Units.val h
      simpa [QuadraticNumberFields.Zsqrtd.normUnitsHom_coe,QuadraticNumberFields.Zsqrtd.norm,QuadraticAlgebra.norm_def,z,pow_two,mul_assoc] using he
    · right
      have he := congrArg Units.val h
      simpa [QuadraticNumberFields.Zsqrtd.normUnitsHom_coe,QuadraticNumberFields.Zsqrtd.norm,QuadraticAlgebra.norm_def,z,pow_two,mul_assoc] using he
  have H : z.re^2-111*z.im^2=1 := hn.resolve_right (fun he ↦ by
    have he' := congrArg (Int.castRingHom (ZMod 3)) he
    have H' : (z.re:ZMod 3)^2= -1 := by simpa [show (111:ZMod 3)=0 by decide] using he'
    exact (by decide : ∀ r : ZMod 3, r^2≠ -1) _ H')
  let p := Pell.Solution₁.mk z.re z.im H
  have hp : coord p=z := rfl
  change UnitClasses z
  obtain ⟨n,hn|hn⟩ := fund.eq_zpow_or_neg_zpow p
  · rw [←hp,hn]; exact classes_pow n
  · rw [←hp,hn,show ∀ x : Pell.Solution₁ 111, coord (-x)= -coord x by intro x; rfl]
    exact classes_neg (classes_pow n)

theorem unit_product (u : Aˣ) (v : A) : UnitClasses ((u:A)*v^3) := by
  obtain ⟨w,h|h|h⟩ := units u
  · exact ⟨w*v,Or.inl (by rw [h,mul_pow])⟩
  · exact ⟨w*v,Or.inr (Or.inl (by rw [h,mul_pow,mul_assoc]))⟩
  · exact ⟨w*v,Or.inr (Or.inr (by rw [h,mul_pow,mul_assoc]))⟩

theorem off_unit {t : ℕ} (ht : 0<t) {n : ℤ} (v : A) :
    (⟨n,111*(t:ℤ)^3⟩ : A)≠G*v^3 ∧ (⟨n,111*(t:ℤ)^3⟩ : A)≠G'*v^3 := by
  have aux (a b : ℤ) (h : BSDMordellCubicObstructions.coeff (111:ℤ) 295 28 a b=111*(t:ℤ)^3) : False := by
    have ht' : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
    apply BSDMordellCubicObstructions.real_111 ((a:ℚ)/t) ((b:ℚ)/t)
    rw [div_eq_inv_mul,div_eq_inv_mul,BSDMordellCubicObstructions.coeff_scale]
    have eq' : BSDMordellCubicObstructions.coeff (111:ℚ) 295 28 (a:ℚ) (b:ℚ)=111*(t:ℚ)^3 := by
      unfold BSDMordellCubicObstructions.coeff at h ⊢; exact_mod_cast h
    rw [eq']; field_simp
  obtain ⟨a,b⟩ := v
  constructor <;> intro he <;> have hh := congrArg QuadraticAlgebra.im he
  · apply aux a b
    unfold BSDMordellCubicObstructions.coeff
    simp [G,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at hh
    linarith only [hh]
  · apply aux (-a) b
    unfold BSDMordellCubicObstructions.coeff
    simp [G',pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at hh
    linarith only [hh]

end BSDMordellPell111

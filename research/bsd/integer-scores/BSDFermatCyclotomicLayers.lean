import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The first cyclotomic layer at 7 and 13. The integer vectors are
independently computed by two cusp algorithms. Any integral series
reducing to the stated layer up to a nonzero scalar has nonzero fourth
coefficient. -/
namespace BSDFermatCyclotomicLayers
open PowerSeries

def seven : Fin 7 → ℤ := ![-4680,-4680,-7020,16020,-8640,16020,-7020]
def thirteen : Fin 13 → ℤ := ![-711,20367,-6408,15867,44136,-57645,-57645,44136,
  15867,-6408,20367,-711,-31212]

def value {p : ℕ} (v : Fin p → ℤ) (k : ℕ) : ZMod p :=
  ∑ j : Fin p, (v j : ZMod p)*(Nat.choose j.val k : ZMod p)

theorem seven_values : (∀ j : Fin 4, value seven j=0) ∧ value seven 4=5 := by decide +kernel
theorem thirteen_values : (∀ j : Fin 4, value thirteen j=0) ∧ value thirteen 4=7 := by decide +kernel

noncomputable def layer {p : ℕ} (v : Fin p → ℤ) : PowerSeries (ZMod p) :=
  ∑ j : Fin p, C (v j : ZMod p)*(1+X)^j.val

theorem coeff_layer {p : ℕ} (v : Fin p → ℤ) (k : ℕ) : coeff k (layer v)=value v k := by
  unfold layer value
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_C_mul]
  congr 1
  have h : (1+(X : PowerSeries (ZMod p)))^j.val =
      (((1 : Polynomial (ZMod p))+Polynomial.X)^j.val).toPowerSeries := by simp
  rw [h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

/-- A finite-layer identification in the cyclotomic group algebra fixes
every coefficient of degree less than p after reduction. -/
theorem lift_coeff {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (ρ : R →+* ZMod p)
    (F : PowerSeries R) (u : ZMod p) (v : Fin p → ℤ)
    (lift : ((1+(X : PowerSeries (ZMod p)))^p-1) ∣ map ρ F-C u*layer v)
    {k : ℕ} (hk : k<p) : ρ (coeff k F)=u*value v k := by
  let _ : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom (f := PowerSeries.C) PowerSeries.C_injective p
  rw [add_pow_char,one_pow,add_comm (1:PowerSeries (ZMod p)),add_sub_cancel_right] at lift
  have H := X_pow_dvd_iff.mp lift k hk
  simpa only [map_sub,coeff_map,coeff_C_mul,coeff_layer,sub_eq_zero] using H

theorem four_bound {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (ρ : R →+* ZMod p)
    (F : PowerSeries R) {u : ZMod p} (hu : u≠0) (v : Fin p → ℤ) (hv : value v 4≠0)
    (hp : 4<p) (lift : ((1+(X : PowerSeries (ZMod p)))^p-1) ∣ map ρ F-C u*layer v) :
    coeff 4 F≠0 ∧ ¬ (X : PowerSeries R)^5 ∣ F := by
  have ne : coeff 4 F≠0 := fun e ↦ (mul_ne_zero hu hv)
    ((lift_coeff ρ F u v lift hp).symm.trans (e ▸ map_zero ρ))
  exact ⟨ne,fun h ↦ ne (X_pow_dvd_iff.mp h 4 (by decide))⟩

/-- Once an arithmetic lower bound gives four exact zeros, a unit fourth
coefficient leaves a unit after removing them. -/
theorem unit_after_four {R : Type*} [CommRing R] {F : PowerSeries R}
    (hf : (X : PowerSeries R)^4 ∣ F) (hu : IsUnit (coeff 4 F)) :
    ∃ G : PowerSeries R, F=X^4*G ∧ IsUnit G := by
  obtain ⟨G,rfl⟩ := hf
  refine ⟨G,rfl,isUnit_iff_constantCoeff.mpr ?_⟩
  have e := coeff_X_pow_mul G 4 0
  simpa only [←coeff_zero_eq_constantCoeff_apply] using (e ▸ hu : IsUnit (coeff 0 G))

end BSDFermatCyclotomicLayers

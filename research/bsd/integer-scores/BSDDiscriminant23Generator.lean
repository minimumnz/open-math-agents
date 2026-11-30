import BSDShortRankWitness

/-! A monic sextic generator for the splitting field of X³−X−1.
With distinct cubic roots t,y, the generator is t²y. All identities are integral. -/
namespace BSDDiscriminant23Generator
open Polynomial
noncomputable section

def sextic {R : Type*} [CommRing R] (z : R) := z^6+(3*z^5+5*z^4+5*z^3+5*z^2+3*z+1)
def cubicRoot {R : Type*} [CommRing R] (z : R) := z^5+2*z^4+3*z^3+2*z^2+2*z
def quadRoot {R : Type*} [CommRing R] (z : R) := 2*z^5+5*z^4+8*z^3+7*z^2+9*z+4

theorem cubic_eq {R : Type*} [CommRing R] (z : R) (h : sextic z=0) :
    (cubicRoot z)^3-cubicRoot z-1=0 := by
  unfold sextic at h; unfold cubicRoot
  linear_combination ((-1)*z^0+(1)*z^1+(5)*z^3+(7)*z^4+(11)*z^5+(9)*z^6+(7)*z^7+(3)*z^8+(1)*z^9)*h

theorem quadratic_eq {R : Type*} [CommRing R] (z : R) (h : sextic z=0) :
    (quadRoot z)^2-quadRoot z+6=0 := by
  unfold sextic at h; unfold quadRoot
  linear_combination ((18)*z^0+(9)*z^1+(13)*z^2+(8)*z^3+(4)*z^4)*h

def poly : ℚ[X] := sextic X

theorem monic : poly.Monic := by
  unfold poly sextic; apply monic_X_pow_add; compute_degree; norm_num

theorem degree : poly.natDegree=6 := by unfold poly sextic; compute_degree!

private def C3 : ℚ[X] := X^3+(-X-1)
private def C2 : ℚ[X] := X^2+(-X+6)

private theorem degree_dvd {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] (z : L)
    (h : sextic z=0) : 6∣Module.finrank ℚ L := by
  have divis {n : ℕ} (f : ℚ[X]) (m : f.Monic) (ir : Irreducible f) (e : f.natDegree=n)
      (x : L) (hx : aeval x f=0) : n∣Module.finrank ℚ L := by
    rw [←e,minpoly.eq_of_irreducible_of_monic ir hx m]
    exact minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x)
  have deg3 : C3.natDegree=3 := by unfold C3; compute_degree!; norm_num [coeff_X]
  have deg2 : C2.natDegree=2 := by unfold C2; compute_degree!; norm_num [coeff_X]
  have d3 := divis C3 (by unfold C3; apply monic_X_pow_add; compute_degree; norm_num)
    (irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc,deg3]; decide) (by
      intro x e
      have no := BSDShortRankWitness.no_root_mod (a:= -1) (b:= -1) 2 (by decide) x
      apply no; simpa [C3,IsRoot,sub_eq_add_neg,add_assoc] using e)) deg3 (cubicRoot z)
    (by simpa [C3,sub_eq_add_neg,add_assoc] using cubic_eq z h)
  have d2 := divis C2 (by unfold C2; apply monic_X_pow_add; compute_degree; norm_num)
    (irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc,deg2]; decide) (by
      intro x e; norm_num [IsRoot,C2,eval_ofNat] at e; nlinarith [sq_nonneg (2*x-1)])) deg2 (quadRoot z)
    (by simpa [C2,sub_eq_add_neg,add_assoc,map_ofNat] using quadratic_eq z h)
  omega

theorem irreducible : Irreducible poly := by
  obtain ⟨g,gm,gi,div⟩ := exists_monic_irreducible_factor poly (fun h ↦ by have := natDegree_eq_zero_of_isUnit h; rw [degree] at this; contradiction)
  let : Fact (Irreducible g) := ⟨gi⟩
  let F := AdjoinRoot g
  let : FiniteDimensional ℚ F := Module.Finite.of_basis (AdjoinRoot.powerBasis gi.ne_zero).basis
  let z := AdjoinRoot.root g
  have vanish := (AdjoinRoot.mk_eq_zero (f:=g) (g:=poly)).mpr div
  have root : sextic z=0 := by
    simpa only [poly,sextic,map_add,map_mul,map_pow,map_ofNat,map_one,AdjoinRoot.mk_X,z] using vanish
  have six := degree_dvd z root
  have rank : Module.finrank ℚ F=g.natDegree :=
    (AdjoinRoot.powerBasis gi.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim gi.ne_zero)
  rw [rank] at six
  have positive := gi.natDegree_pos
  have eq := eq_of_monic_of_dvd_of_natDegree_le gm monic div (by rw [degree]; omega)
  rw [eq]; exact gi

abbrev Field := AdjoinRoot poly
instance : Fact (Irreducible poly) := ⟨irreducible⟩
noncomputable instance : NumberField Field := { to_finiteDimensional := Module.Finite.of_basis (AdjoinRoot.powerBasis irreducible.ne_zero).basis }

theorem field_degree : Module.finrank ℚ Field=6 :=
  (AdjoinRoot.powerBasis irreducible.ne_zero).finrank.trans ((AdjoinRoot.powerBasis_dim irreducible.ne_zero).trans degree)

def generator := AdjoinRoot.root poly

theorem generator_eq : sextic generator=0 := by
  have h := (AdjoinRoot.mk_eq_zero (f:=poly) (g:=poly)).mpr (dvd_refl _)
  change AdjoinRoot.mk poly (sextic X)=0 at h
  simpa only [sextic,map_add,map_mul,map_pow,map_ofNat,map_one,AdjoinRoot.mk_X,generator] using h

end
end BSDDiscriminant23Generator

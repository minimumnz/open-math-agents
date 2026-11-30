import Mathlib

/-! The cubic field of a short Weierstrass equation without a rational point of order two. -/
namespace BSDShortCubicField
open Polynomial
noncomputable section

def f (a b : ℚ) : ℚ[X] := Cubic.toPoly ⟨1,0,a,b⟩

theorem degree (a b : ℚ) : (f a b).natDegree=3 :=
  Cubic.natDegree_of_a_ne_zero' one_ne_zero

theorem irreducible {a b : ℚ} (h : ∀ x : ℚ, x^3+a*x+b≠0) : Irreducible (f a b) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [degree]; decide)
  intro x; simpa [IsRoot,f,Cubic.toPoly] using h x

abbrev K (a b : ℚ) := AdjoinRoot (f a b)
def θ (a b : ℚ) : K a b := AdjoinRoot.root (f a b)

variable (a b : ℚ) [Fact (Irreducible (f a b))]

theorem root_eq : (θ a b)^3+(a:K a b)*θ a b+b=0 := by
  have H := AdjoinRoot.eval₂_root (f a b)
  change eval₂ _ (θ a b) (C 1*X^3+C 0*X^2+C a*X+C b)=0 at H
  have cast (q : ℚ) : AdjoinRoot.of (f a b) q=(q:K a b) := by
    simpa only [Rat.cast_id] using (map_ratCast (AdjoinRoot.of (f a b)) q)
  simpa only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_one,map_zero,one_mul,zero_mul,add_zero,cast] using H

private abbrev pb := AdjoinRoot.powerBasis (Fact.out : Irreducible (f a b)).ne_zero
private theorem dim : (pb a b).dim=3 := by rw [AdjoinRoot.powerBasis_dim,degree]

def basis : Module.Basis (Fin 3) ℚ (K a b) := (pb a b).basis.reindex (finCongr (dim a b))

theorem basis_pow (i : Fin 3) : basis a b i=θ a b^i.val := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,AdjoinRoot.powerBasis_gen]; rfl

theorem independent {r s t : ℚ} (h : (r:K a b)+s*θ a b+t*θ a b^2=0) : r=0 ∧ s=0 ∧ t=0 := by
  have he : r • basis a b 0+s • basis a b 1+t • basis a b 2=0 := by
    simpa [basis_pow,Algebra.smul_def] using h
  have hv (i : Fin 3) := congrArg (fun z ↦ (basis a b).repr z i) he
  exact ⟨by simpa [Module.Basis.repr_self] using hv 0,by simpa [Module.Basis.repr_self] using hv 1,
    by simpa [Module.Basis.repr_self] using hv 2⟩

theorem shifted_independent (x r s t : ℚ) (h :
    (r:K a b)+s*((x:K a b)-θ a b)+t*((x:K a b)-θ a b)^2=0) : r=0 ∧ s=0 ∧ t=0 := by
  obtain ⟨h1,h2,h3⟩ := independent a b (r:=r+s*x+t*x^2) (s:=-s-2*t*x) (t:=t) (by push_cast; linear_combination h)
  rw [h3] at h1 h2
  exact ⟨by simp_all,by simpa using h2,h3⟩

theorem diff_ne_zero (x : ℚ) : (x:K a b)-θ a b≠0 := by
  intro e
  have H := independent a b (r:=x) (s:=-1) (t:=0) (by push_cast; linear_combination e)
  norm_num at H

/-- Cayley-Hamilton in a cubic field supplies a monic annihilating cubic even
when the element lies in the ground field. -/
theorem cubic (v : K a b) : ∃ t u n : ℚ, v^3-t*v^2+u*v-n=0 := by
  let g := minpoly ℚ v
  have hi : IsIntegral ℚ v := Algebra.IsIntegral.isIntegral v
  have hm : g.Monic := minpoly.monic hi
  have hd : g.natDegree≤3 := (minpoly.natDegree_le v).trans (by simpa using (Module.finrank_eq_card_basis (basis a b)).le)
  let P : ℚ[X] := X^(3-g.natDegree)*g
  have hP : P.Monic := (monic_X_pow _).mul hm
  have degP : P.natDegree=3 := by dsimp [P]; rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hm.ne_zero,natDegree_X_pow]; omega
  have H : aeval v P=0 := by simp [P,g,minpoly.aeval]
  have h3 : P.coeff 3=1 := degP ▸ hP.coeff_natDegree
  rw [aeval_eq_sum_range,degP] at H
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,zero_add,pow_one,h3,Algebra.smul_def,mul_one,eq_ratCast] at H
  refine ⟨-P.coeff 2,P.coeff 1,-P.coeff 0,?_⟩
  push_cast; linear_combination H

end
end BSDShortCubicField

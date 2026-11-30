import BSDDiscriminant23Unramified

/-! The sextic field is cyclic of degree three over its discriminant field. -/
namespace BSDDiscriminant23Galois
open BSDDiscriminant23Generator BSDDiscriminant23Quadratic BSDDiscriminant23SexticIntegers BSDDiscriminant23Unramified
open Polynomial IntermediateField
noncomputable section

def f (R : Type*) [CommRing R] : R[X] := X^3+(-X-1)

private theorem deg (R : Type*) [CommRing R] [Nontrivial R] : (f R).natDegree=3 := by
  unfold f; compute_degree!; norm_num [coeff_X]

private theorem fm (R : Type*) [CommRing R] [Nontrivial R] : (f R).Monic := by
  unfold f; apply monic_X_pow_add; compute_degree; norm_num

private theorem cubic_irreducible : Irreducible (f K) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc,deg]; decide)
  intro k hk
  have ir : Irreducible (f ℚ) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc,deg]; decide)
    intro x e
    exact BSDShortRankWitness.no_root_mod (a:= -1) (b:= -1) 2 (by decide) x
      (by simpa [f,IsRoot,sub_eq_add_neg,add_assoc] using e)
  have ev : aeval k (f ℚ)=0 := by simpa [IsRoot,f] using hk
  have eq := minpoly.eq_of_irreducible_of_monic ir ev (fm _)
  have d := minpoly.degree_dvd (K:=ℚ) (L:=K) (Algebra.IsIntegral.isIntegral k)
  rw [←eq,deg,show Module.finrank ℚ K=2 from QuadraticAlgebra.finrank_eq_two ..] at d
  norm_num at d

private def t : L := cubicRoot generator
private def s : L := -generator^5-3*generator^4-5*generator^3-5*generator^2-4*generator-2

private theorem s_eq : s^2+t*s+t^2-1=0 := by
  have h := generator_eq
  unfold sextic at h
  dsimp [s,t,cubicRoot]
  linear_combination ((3)*generator^0+(3)*generator^1+(4)*generator^2+(2)*generator^3+(1)*generator^4)*h

theorem splitting : (f K).IsSplittingField K L := by
  have t_eq := cubic_eq generator generator_eq
  change t^3-t-1=0 at t_eq
  have rt : aeval t (f K)=0 := by simpa [f,sub_eq_add_neg,add_assoc] using t_eq
  constructor
  · have prod : (f K).map (algebraMap K L)=(X-C t)*(X-C s)*(X-C (-t-s)) := by
      simp only [f,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_neg,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,map_sub,map_neg]
      have q := congrArg (C : L →+* L[X]) s_eq
      have r := congrArg (C : L →+* L[X]) t_eq
      simp only [map_add,map_pow,map_sub,map_mul,map_one,map_zero] at q r
      linear_combination (X-C t)*q+r
    rw [prod]; exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  · let F := K⟮t⟯
    have hmin := minpoly.eq_of_irreducible_of_monic cubic_irreducible rt (fm _)
    have dim : Module.finrank K F=3 := by rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral t),←hmin,deg]
    have e := Module.finrank_mul_finrank K F L
    rw [dim,relative_degree] at e
    have top : F=⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp (by omega)
    have le : Algebra.adjoin K ({t}:Set L) ≤ Algebra.adjoin K ((f K).rootSet L : Set L) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (mem_rootSet.mpr ⟨(fm K).ne_zero,rt⟩))
    rw [←adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic t)] at le
    change F.toSubalgebra ≤ _ at le
    rw [top] at le; exact top_le_iff.mp le

theorem abelian : IsAbelianGalois K L := by
  let : (f K).IsSplittingField K L := splitting
  let : Normal K L := Normal.of_isSplittingField (f K)
  let : IsGalois K L := ⟨⟩
  have card : Nat.card (L ≃ₐ[K] L)=3 := (IsGalois.card_aut_eq_finrank K L).trans relative_degree
  let : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card card
  exact ⟨⟩

end
end BSDDiscriminant23Galois

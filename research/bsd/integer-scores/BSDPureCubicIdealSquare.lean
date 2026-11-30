import BSDPureCubicIntegers

/-! A square ideal norm determines a square ideal when its prime factors
have distinct rational prime norms. -/
namespace BSDPureCubicIdealSquare
open BSDPureCubicField UniqueFactorizationMonoid
open scoped NumberField
noncomputable section

theorem square {I : Ideal R} {s : ℕ} (hi : I≠0) (hn : I.absNorm=s^2)
    (primeNorm : ∀ P : Ideal R, Prime P → P∣I → P.absNorm.Prime)
    (distinct : ∀ P Q : Ideal R, Prime P → P∣I → Prime Q → Q∣I →
      P.absNorm=Q.absNorm → P=Q) : ∃ J : Ideal R, J^2=I := by
  classical
  let F := normalizedFactors I
  let S := F.toFinset
  have fac : (∏ P ∈ S, P^(F.count P))=I :=
    (Finset.prod_multiset_count F).symm.trans (associated_iff_eq.mp (prod_normalizedFactors hi))
  have mem {P : Ideal R} (h : P∈S) : Prime P ∧ P∣I :=
    (mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp h)
  have norms : (∏ P ∈ S, P.absNorm^(F.count P))=s^2 := by
    simpa only [map_prod,map_pow] using (congrArg Ideal.absNorm fac).trans hn
  refine ⟨∏ P ∈ S, P^(F.count P/2),?_⟩
  rw [←Finset.prod_pow,←fac]
  apply Finset.prod_congr rfl
  intro P hP
  have hp := primeNorm P (mem hP).1 (mem hP).2
  have H := congrArg (fun n : ℕ ↦ n.factorization P.absNorm) norms
  simp only [Nat.factorization_prod_apply (fun Q hQ ↦ pow_ne_zero _ (primeNorm Q (mem hQ).1 (mem hQ).2).ne_zero),
    Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul] at H
  rw [Finset.sum_eq_single_of_mem P hP (fun Q hQ hne ↦ ?_),hp.factorization_self,mul_one] at H
  · rw [←pow_mul,Nat.div_mul_cancel (by exact ⟨_,H⟩ : 2∣F.count P)]
  · have hq := primeNorm Q (mem hQ).1 (mem hQ).2
    have hd : ¬P.absNorm∣Q.absNorm := fun h ↦ hne
      (distinct Q P (mem hQ).1 (mem hQ).2 (mem hP).1 (mem hP).2 ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)
    simp [Nat.factorization_eq_zero_of_not_dvd hd]

end
end BSDPureCubicIdealSquare

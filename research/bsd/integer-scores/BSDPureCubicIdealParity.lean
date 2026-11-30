import BSDPureCubicResidues

/-! For a primitive linear element, the odd valuations of its principal ideal
are determined by the norm and the residues of the cubic root. -/
namespace BSDPureCubicIdealParity
open BSDPureCubicField BSDPureCubicIntegers BSDPureCubicResidues UniqueFactorizationMonoid
open scoped NumberField
noncomputable section

abbrev linear (m s : ℤ) : Ideal R := Ideal.span {element m s 0}
abbrev Primitive (m s : ℤ) := ∀ p : ℕ, p.Prime → p≠2 → (m:ZMod p)≠0 ∨ (s:ZMod p)≠0

def exponent (I P : Ideal R) : ℕ := (normalizedFactors I).count P

theorem exponent_mul {I J : Ideal R} (hi : I≠0) (hj : J≠0) (P : Ideal R) :
    exponent (I*J) P=exponent I P+exponent J P := by simp [exponent,normalizedFactors_mul hi hj]

theorem exponent_square (J P : Ideal R) : exponent (J^2) P=2*exponent J P := by
  simp [exponent,normalizedFactors_pow]

theorem square_of_even {I : Ideal R} (hi : I≠0) (even : ∀ P : Ideal R, exponent I P%2=0) :
    ∃ J : Ideal R, J^2=I := by
  classical
  let F := normalizedFactors I
  refine ⟨∏ P ∈ F.toFinset, P^(F.count P/2),?_⟩
  rw [←Finset.prod_pow]
  calc
    _ = ∏ P ∈ F.toFinset, P^(F.count P) := by
      apply Finset.prod_congr rfl
      intro P _
      rw [←pow_mul]
      exact congrArg (P^·) (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (even P) : 2∣F.count P))
    _ = F.prod := (Finset.prod_multiset_count F).symm
    _ = I := associated_iff_eq.mp (prod_normalizedFactors hi)

private theorem norm_sum {m s : ℤ} (prim : Primitive m s) (hi : linear m s≠0) (p : ℕ) :
    (linear m s).absNorm.factorization p =
    ∑ P ∈ (normalizedFactors (linear m s)).toFinset,
      exponent (linear m s) P * P.absNorm.factorization p := by
  classical
  let F := normalizedFactors (linear m s)
  have fac : (∏ P ∈ F.toFinset, P^(F.count P))=linear m s :=
    (Finset.prod_multiset_count F).symm.trans (associated_iff_eq.mp (prod_normalizedFactors hi))
  have H := congrArg (fun I : Ideal R ↦ I.absNorm.factorization p) fac
  simp only [map_prod,map_pow] at H
  rw [Nat.factorization_prod_apply] at H
  · simpa [exponent,F,Nat.factorization_pow,Finsupp.smul_apply] using H.symm
  · intro P hP
    obtain ⟨hp,hd⟩ := (mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp hP)
    exact pow_ne_zero _ (describe prim hp hd).1.ne_zero

private theorem equal {m s k t : ℤ} (u : Primitive m s) (v : Primitive k t) {P Q : Ideal R}
    (hp : Prime P) (hd : P∣linear m s) (hq : Prime Q) (he : Q∣linear k t)
    (hn : P.absNorm=Q.absNorm) (hr : residue P.absNorm m s=residue P.absNorm k t) : P=Q := by
  ext z
  obtain ⟨a,b,c,rfl⟩ := coordinates z
  rw [(describe u hp hd).2,(describe v hq he).2,←hn,hr]

theorem norm_exponent {m s : ℤ} (u : Primitive m s) (hi : linear m s≠0) {P : Ideal R}
    (hp : Prime P) (hd : P∣linear m s) :
    (linear m s).absNorm.factorization P.absNorm=exponent (linear m s) P := by
  classical
  have hmem := Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff hi).mpr ⟨hp,hd⟩)
  have pn := (describe u hp hd).1
  rw [norm_sum u hi,Finset.sum_eq_single_of_mem P hmem,pn.factorization_self,mul_one]
  intro Q hQ hne
  obtain ⟨hq,he⟩ := (mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp hQ)
  have qn := (describe u hq he).1
  have nd : ¬P.absNorm∣Q.absNorm := fun H ↦ hne
    (equal u u hq he hp hd ((Nat.prime_dvd_prime_iff_eq pn qn).mp H).symm rfl)
  simp [Nat.factorization_eq_zero_of_not_dvd nd]

theorem above {m s : ℤ} (u : Primitive m s) (hi : linear m s≠0) {p : ℕ}
    (hp : p.Prime) (hv : (linear m s).absNorm.factorization p≠0) :
    ∃ P : Ideal R, Prime P ∧ P∣linear m s ∧ P.absNorm=p := by
  classical
  by_contra! H
  apply hv
  rw [norm_sum u hi]
  apply Finset.sum_eq_zero
  intro Q hQ
  obtain ⟨hq,he⟩ := (mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp hQ)
  have nd : ¬p∣Q.absNorm := fun v ↦ H Q hq he ((Nat.prime_dvd_prime_iff_eq hp (describe u hq he).1).mp v).symm
  simp [Nat.factorization_eq_zero_of_not_dvd nd]

theorem same_parity {m s k t : ℤ} (u : Primitive m s) (v : Primitive k t)
    (hi : linear m s≠0) (hj : linear k t≠0)
    (hn : ∀ p : ℕ, (linear m s).absNorm.factorization p%2=(linear k t).absNorm.factorization p%2)
    (hr : ∀ p : ℕ, p.Prime → (linear m s).absNorm.factorization p%2=1 → residue p m s=residue p k t)
    (P : Ideal R) : exponent (linear m s) P%2=exponent (linear k t) P%2 := by
  classical
  have one {a b c d : ℤ} (v₁ : Primitive a b) (v₂ : Primitive c d)
      (h₁ : linear a b≠0) (h₂ : linear c d≠0)
      (n : ∀ p, (linear a b).absNorm.factorization p%2=(linear c d).absNorm.factorization p%2)
      (r : ∀ p, p.Prime → (linear a b).absNorm.factorization p%2=1 → residue p a b=residue p c d)
      (h : exponent (linear a b) P%2=1) : exponent (linear c d) P%2=1 := by
    have mem : P∈normalizedFactors (linear a b) :=
      Multiset.count_pos.mp (show 0<exponent (linear a b) P by omega)
    obtain ⟨hp,hd⟩ := (mem_normalizedFactors_iff h₁).mp mem
    have eq := norm_exponent v₁ h₁ hp hd
    have prime := (describe v₁ hp hd).1
    have odd : (linear a b).absNorm.factorization P.absNorm%2=1 := eq ▸ h
    have other := (n P.absNorm).symm.trans odd
    obtain ⟨Q,hQ,hQd,hN⟩ := above v₂ h₂ prime (by omega : (linear c d).absNorm.factorization P.absNorm≠0)
    obtain rfl := equal v₁ v₂ hp hd hQ hQd hN.symm (r _ prime odd)
    rwa [←norm_exponent v₂ h₂ hQ hQd]
  have ab := one u v hi hj hn hr
  have ba := one v u hj hi (fun p ↦ (hn p).symm) (fun p hp h ↦ (hr p hp ((hn p).trans h)).symm)
  omega

end
end BSDPureCubicIdealParity

import Mathlib

/-! Away from the index of the power order, a primitive linear expression
in a cubic generator has at most one prime ideal divisor over any rational
prime, and that ideal has residue degree one. -/
namespace BSDCubicGoodPrimes
open NumberField UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (M : ℤ)
abbrev I (m : ℤ) (n : ℕ) : Ideal (𝓞 K) := Ideal.span {(m:𝓞 K)-n*θ}
def Spans := ∀ z : 𝓞 K, ∃ a b c : ℤ, (M:𝓞 K)*z=a+b*θ+c*θ^2
variable {θ M} {m : ℤ} {n : ℕ}

private theorem local_data (span : Spans θ M) (cop : m.natAbs.Coprime n) {p : ℕ} (hp : p.Prime)
    (good : ¬(p:ℤ)∣M) {P : Ideal (𝓞 K)} (hP : P.IsMaximal) (char : (p:𝓞 K)∈P)
    (hz : P∣I θ m n) :
    P.absNorm=p ∧ ∀ z : 𝓞 K, ∀ a b c : ℤ, (M:𝓞 K)*z=a+b*θ+c*θ^2 →
      (z∈P ↔ (a:ZMod p)+b*((m:ZMod p)*(n:ZMod p)⁻¹)+c*((m:ZMod p)*(n:ZMod p)⁻¹)^2=0) := by
  let : Fact p.Prime := ⟨hp⟩
  let := Ideal.Quotient.field P
  let : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero (R:=𝓞 K ⧸ P) hp).mpr
    (by simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr char)
  let j := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)
  let ρ := Ideal.Quotient.mk P θ
  have lin : (m:𝓞 K ⧸ P)=(n:𝓞 K ⧸ P)*ρ := by
    have H := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hz))
    exact sub_eq_zero.mp (by simpa [ρ] using H)
  have hn : (n:ZMod p)≠0 := by
    intro hn
    have hn' : (n:𝓞 K ⧸ P)=0 := by simpa only [map_natCast,map_zero] using congrArg j hn
    have hm : (m:ZMod p)=0 := j.injective (by simpa only [map_intCast,map_zero,hn',zero_mul] using lin)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hm),(ZMod.natCast_eq_zero_iff ..).mp hn⟩) cop
  have hn' : (n:𝓞 K ⧸ P)≠0 := fun h ↦ hn (j.injective (by simpa only [map_natCast,map_zero] using h))
  have hr : ρ=j ((m:ZMod p)*(n:ZMod p)⁻¹) := by
    rw [←div_eq_mul_inv,map_div₀,map_intCast,map_natCast]; apply (eq_div_iff hn').mpr; rw [mul_comm]; exact lin.symm
  have hM : (M:ZMod p)≠0 := fun h ↦ good ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  have hM' : (M:𝓞 K ⧸ P)≠0 := fun h ↦ hM (j.injective (by simpa only [map_intCast,map_zero] using h))
  have eval (z : 𝓞 K) (a b c : ℤ) (e : (M:𝓞 K)*z=a+b*θ+c*θ^2) :
      (M:𝓞 K ⧸ P)*Ideal.Quotient.mk P z=j ((a:ZMod p)+b*((m:ZMod p)*(n:ZMod p)⁻¹)+c*((m:ZMod p)*(n:ZMod p)⁻¹)^2) := by
    have H := congrArg (Ideal.Quotient.mk P) e
    simp only [map_mul,map_intCast,map_add,map_pow] at H
    change _=_+_*ρ+_*ρ^2 at H
    rw [hr] at H; simpa only [map_add,map_mul,map_pow,map_intCast] using H
  have surj : Function.Surjective j := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a,b,c,h⟩ := span z
    refine ⟨((a:ZMod p)+b*((m:ZMod p)*(n:ZMod p)⁻¹)+c*((m:ZMod p)*(n:ZMod p)⁻¹)^2)/M,?_⟩
    rw [map_div₀,map_intCast,←eval z a b c h,mul_div_cancel_left₀ _ hM']
  refine ⟨?_,?_⟩
  · change Nat.card (𝓞 K ⧸ P)=p
    rw [←Nat.card_congr (Equiv.ofBijective j ⟨j.injective,surj⟩),Nat.card_eq_fintype_card,ZMod.card]
  · intro z a b c e
    rw [←Ideal.Quotient.eq_zero_iff_mem,←mul_eq_zero_iff_left hM',eval z a b c e,map_eq_zero]

theorem even_away (span : Spans θ M) (cop : m.natAbs.Coprime n) (hI : I θ m n≠0)
    {s : ℕ} (normsq : (I θ m n).absNorm=s^2) {P : Ideal (𝓞 K)}
    (away : ¬P∣Ideal.span {(M:𝓞 K)}) : Even ((normalizedFactors (I θ m n)).count P) := by
  classical
  let L := I θ m n
  let F := normalizedFactors L
  by_cases mem : P∈F
  · obtain ⟨hP,hd⟩ := (mem_normalizedFactors_iff hI).mp mem
    let := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    obtain ⟨p,e,he,hchar,hp,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have good : ¬(p:ℤ)∣M := by
      rintro ⟨k,rfl⟩
      apply away
      rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,Int.cast_mul,Int.cast_natCast]
      exact P.mul_mem_right _ hchar
    obtain ⟨nP,desc⟩ := local_data span cop hp good inferInstance hchar hd
    have uni {Q : Ideal (𝓞 K)} (hq : Q∈F) (hqnorm : p∣Q.absNorm) : Q=P := by
      obtain ⟨prime,divides⟩ := (mem_normalizedFactors_iff hI).mp hq
      let := (Ideal.isPrime_of_prime prime).isMaximal prime.ne_zero
      obtain ⟨q,v,_,hc,hq',H⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
      have pq : p=q := (Nat.prime_dvd_prime_iff_eq hp hq').mp (hp.dvd_of_dvd_pow (H ▸ hqnorm))
      subst q
      obtain ⟨_,de⟩ := local_data span cop hp good inferInstance hc divides
      ext z; obtain ⟨a,b,c,eq⟩ := span z
      rw [desc z a b c eq,de z a b c eq]
    have fac : (∏ Q ∈ F.toFinset, Q^(F.count Q))=L :=
      (Finset.prod_multiset_count F).symm.trans (associated_iff_eq.mp (prod_normalizedFactors hI))
    have H := congrArg (fun k : ℕ ↦ k.factorization p) ((congrArg Ideal.absNorm fac).trans normsq)
    simp only [map_prod,map_pow,Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul] at H
    rw [Nat.factorization_prod_apply] at H
    · rw [Finset.sum_eq_single_of_mem P (Multiset.mem_toFinset.mpr mem)] at H
      · simp only [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul,nP,hp.factorization_self,mul_one] at H
        change F.count P=2*s.factorization p at H
        exact ⟨s.factorization p,by change F.count P=_; omega⟩
      · intro Q hQ neq
        have nn : ¬p∣Q.absNorm := fun d ↦ neq (uni (Multiset.mem_toFinset.mp hQ) d)
        simp [Nat.factorization_pow,Nat.factorization_eq_zero_of_not_dvd nn]
    · intro Q hQ
      have h := ((mem_normalizedFactors_iff hI).mp (Multiset.mem_toFinset.mp hQ)).1
      exact pow_ne_zero _ (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨Q,mem_nonZeroDivisors_iff_ne_zero.mpr h.ne_zero⟩)
  · change Even (F.count P); rw [Multiset.count_eq_zero.mpr mem]; exact ⟨0,rfl⟩

end
end BSDCubicGoodPrimes

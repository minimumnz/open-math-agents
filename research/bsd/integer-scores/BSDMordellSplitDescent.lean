import BSDMordellConjugateFactors

/-! A pair of exchanged primes above two in a three-isogeny descent.
One correction supported on the pair clears both ideal exponents modulo three. -/
namespace BSDMordellSplitDescent
open UniqueFactorizationMonoid
variable {S : Type*} [CommRing S] [IsDedekindDomain S]
noncomputable def exp (P : Ideal S) (z : S) : ℕ := factorization (Ideal.span {z}) P

theorem exp_mul (P : Ideal S) {a b : S} (ha : a≠0) (hb : b≠0) :
    exp P (a*b)=exp P a+exp P b := by
  unfold exp
  rw [←Ideal.span_singleton_mul_span_singleton,factorization_mul (by simpa using ha) (by simpa using hb)]
  rfl

theorem exp_pow (P : Ideal S) (a : S) (i : ℕ) : exp P (a^i)=i*exp P a := by
  simp only [exp,←Ideal.span_singleton_pow,factorization_pow,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id]

theorem mem_of_pos {P : Ideal S} {z : S} (hz : z≠0) (hp : 0<exp P z) : z∈P := by
  classical
  change 0<factorization (Ideal.span {z}) P at hp
  rw [factorization_eq_count] at hp
  exact ((Ideal.mem_normalizedFactors_iff (show Ideal.span {z}≠0 by simpa using hz)).mp
    (Multiset.count_pos.mp hp)).2 (Ideal.subset_span (Set.mem_singleton z))

private def ideals (f : S ≃+* S) : Ideal S ≃* Ideal S where
  toFun I := I.map f
  invFun I := I.map f.symm
  left_inv _ := Ideal.map_of_equiv f
  right_inv _ := Ideal.map_of_equiv f.symm
  map_mul' := Ideal.map_mul f

theorem exp_map (f : S ≃+* S) {z : S} (hz : z≠0) {P Q : Ideal S}
    (hP : Prime P) (hQ : Prime Q) (he : P.map f=Q) : exp Q (f z)=exp P z := by
  classical
  let p : IsDedekindDomain.HeightOneSpectrum S := ⟨P,Ideal.isPrime_of_prime hP,hP.ne_zero⟩
  let q : IsDedekindDomain.HeightOneSpectrum S := ⟨Q,Ideal.isPrime_of_prime hQ,hQ.ne_zero⟩
  have e := @multiplicity_map_eq _ _ _ _ _ _ _ (ideals f) P (Ideal.span {z})
  have hh : ideals f (Ideal.span {z})=Ideal.span {f z} := by simp [ideals,Ideal.map_span]
  rw [show ideals f P=Q from he,hh] at e
  simp only [exp,factorization_eq_count]
  exact (q.count_normalizedFactors_eq_multiplicity (by simpa using hz)).trans (e.trans
      (p.count_normalizedFactors_eq_multiplicity (by simpa using hz)).symm)

theorem correction (f : S ≃+* S) {z m g : S} {P Q : Ideal S}
    (hz : z≠0) (hg : g≠0) (hn : z*f z=m^3)
    (p : Prime P) (q : Prime Q) (exch : P.map f=Q)
    (gp : exp P g=10) (gq : exp Q g=2)
    (away : ∀ L : Ideal S, Prime L → L≠P → L≠Q → exp L g=0)
    (fixed : ∀ L : Ideal S, L.IsPrime → L≠P → L≠Q → z∈L → f z∈L → L.map f=L) :
    ∃ j : ℕ, j≤2 ∧ ∃ I : Ideal S, I^3=Ideal.span {g^j*z} := by
  classical
  have hfz : f z≠0 := by simpa using hz
  have norm (L : Ideal S) : exp L z+exp L (f z)=3*exp L m := by
    rw [←exp_mul L hz hfz,hn,exp_pow]
  have hPQ := norm Q
  rw [exp_map f hz p q exch] at hPQ
  let j := (3-exp P z%3)%3
  have hj : j≤2 := by dsimp [j]; omega
  refine ⟨j,hj,BSDMordellCubicIdeals.ideal_cube (by simpa using mul_ne_zero (pow_ne_zero j hg) hz) ?_⟩
  intro L hL
  change 3∣(normalizedFactors (Ideal.span {g^j*z})).count L
  rw [←factorization_eq_count]
  change 3∣exp L (g^j*z)
  rw [exp_mul _ (pow_ne_zero j hg) hz,exp_pow]
  by_cases hp : L=P
  · subst L; rw [gp]; dsimp [j]; omega
  by_cases hq : L=Q
  · subst L; rw [gq]; dsimp [j]; omega
  rw [away L hL hp hq,mul_zero,zero_add]
  have h := norm L
  by_cases ha : exp L z=0
  · simp [ha]
  by_cases hb : exp L (f z)=0
  · omega
  have he := fixed L (Ideal.isPrime_of_prime hL) hp hq (mem_of_pos hz (by omega)) (mem_of_pos hfz (by omega))
  rw [exp_map f hz hL hL he] at h
  omega

end BSDMordellSplitDescent

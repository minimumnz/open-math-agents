import BSDMordellCubicIdeals

/-! At the common prime ideals in the ordinary quadratic order, conjugation fixes
the prime. This allows the cube of the norm to be split into ideal cubes. -/
namespace BSDMordellConjugateFactors
open UniqueFactorizationMonoid BSDMordellCubicIdeals

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
private def idealEquiv (f : S ≃+* S) : Ideal S ≃* Ideal S where
  toFun I := I.map f
  invFun I := I.map f.symm
  left_inv _ := Ideal.map_of_equiv f
  right_inv _ := Ideal.map_of_equiv f.symm
  map_mul' := Ideal.map_mul f

/-- A nonzero element with cubical norm generates a cube ideal if conjugation
fixes each prime which contains both it and its conjugate. -/
theorem span_cube_of_fixed (f : S ≃+* S) {z m : S} (hz : z≠0) (norm : z*f z=m^3)
    (fixed : ∀ P : Ideal S, P.IsPrime → z∈P → f z∈P → P.map f=P) :
    ∃ I : Ideal S, I^3=Ideal.span {z} := by
  classical
  let I := Ideal.span {z}
  let J := Ideal.span {f z}
  have hi : I≠0 := by simpa [I] using hz
  have hj : J≠0 := by simpa [J] using hz
  have hIJ : idealEquiv f I=J := by simp [idealEquiv,I,J,Ideal.map_span]
  apply cube_of_conjugate_exponents (K:=Ideal.span {m}) hi hj
  · rw [Ideal.span_singleton_pow,←norm]; exact Ideal.span_singleton_mul_span_singleton _ _
  intro P hp hai haj
  let v : IsDedekindDomain.HeightOneSpectrum S := ⟨P,Ideal.isPrime_of_prime hp,hp.ne_zero⟩
  have mem (L : Ideal S) (hl : L≠0) (hm : 0<(normalizedFactors L).count P) : L≤P :=
    ((Ideal.mem_normalizedFactors_iff hl).mp (Multiset.count_pos.mp hm)).2
  have hP : idealEquiv f P=P := fixed _ v.isPrime
    (mem I hi hai (Ideal.subset_span (Set.mem_singleton z)))
    (mem J hj haj (Ideal.subset_span (Set.mem_singleton (f z))))
  have h := @multiplicity_map_eq _ _ _ _ _ _ _ (idealEquiv f) P I
  rw [hP,hIJ] at h
  exact (v.count_normalizedFactors_eq_multiplicity hi).trans (h.symm.trans
    (v.count_normalizedFactors_eq_multiplicity hj).symm)

/-- The ordinary quadratic order is spanned by 1 and ω. At a prime which
contains both n ± d t³ ω, either 2 or ω lies in the prime. -/
theorem ordinary_span_cube (f : S ≃+* S) {ω : S} {d n t m : ℤ}
    (basis : ∀ s : S, ∃ a b : ℤ, s=(a:S)+b*ω) (sq : ω^2=(d:S)) (conj : f ω= -ω)
    (cop : IsCoprime n t) (z : S) (hz : z≠0) (coord : z=(n:S)+d*(t:S)^3*ω)
    (hnorm : z*f z=(m:S)^3) :
    ∃ I : Ideal S, I^3=Ideal.span {z} := by
  apply span_cube_of_fixed f hz hnorm
  intro P hp ha hb
  have hbar : f z=(n:S)-d*(t:S)^3*ω := by rw [coord]; simp [conj]; ring
  have hdiff : (2:S)*(d:S)*(t:S)^3*ω∈P := by
    rw [show (2:S)*(d:S)*(t:S)^3*ω=z-f z by rw [hbar,coord]; ring]
    exact P.sub_mem ha hb
  have ht : (t:S)∉P := by
    intro ht
    have ht3 : (t:S)^3∈P := Ideal.pow_mem_of_mem _ ht _ (by decide)
    have hn : (n:S)∈P := by
      rw [coord] at ha
      simpa using P.sub_mem ha (P.mul_mem_right ω (P.mul_mem_left (d:S) ht3))
    obtain ⟨a,b,e⟩ := cop
    have h1 : (1:S)∈P := by
      rw [←show (a:S)*n+b*t=1 by simpa using congrArg (Int.castRingHom S) e]
      exact P.add_mem (P.mul_mem_left _ hn) (P.mul_mem_left _ ht)
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  have bad : (2:S)∈P ∨ ω∈P := by
    rcases hp.mem_or_mem hdiff with h|h
    · rcases hp.mem_or_mem h with h|h
      · rcases hp.mem_or_mem h with h|h
        · exact Or.inl h
        · exact Or.inr (hp.mem_of_pow_mem 2 (sq ▸ h))
      · exact (ht (hp.mem_of_pow_mem 3 h)).elim
    · exact Or.inr h
  have same (s : S) : f s-s∈P := by
    obtain ⟨a,b,rfl⟩ := basis s
    rw [map_add,map_intCast,map_mul,map_intCast,conj,
      show (a:S)+b*(-ω)-(a+b*ω)= (-b)*(2:S)*ω by ring]
    rcases bad with h|h
    · exact P.mul_mem_right _ (P.mul_mem_left _ h)
    · exact P.mul_mem_left _ h
  ext s
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨r,hr,rfl⟩; simpa using P.add_mem (same r) hr
  · intro hs
    refine ⟨f.symm s,?_,f.apply_symm_apply _⟩
    have hh := same (f.symm s)
    rw [f.apply_symm_apply] at hh
    simpa using P.sub_mem hs hh

end BSDMordellConjugateFactors

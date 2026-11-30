import BSDMordellCubicObstructions
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.RingTheory.ClassGroup.Basic

/-! The ideal and denominator steps of three-isogeny descent. -/
namespace BSDMordellCubicIdeals
open UniqueFactorizationMonoid

theorem denominators_of_powers {x y : ℚ} (e : y.den^2=x.den^3) :
    ∃ t : ℕ, 0<t ∧ x.den=t^2 ∧ y.den=t^3 ∧ y.num.natAbs.Coprime t := by
  let a : ℚ := (y.den:ℚ)/x.den
  have hx : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den:ℚ)≠0 := by exact_mod_cast y.den_ne_zero
  have ee : (y.den:ℚ)^2=(x.den:ℚ)^3 := by exact_mod_cast e
  have sq : a^2=x.den := by dsimp [a]; field_simp; exact ee
  have cu : a^3=y.den := by rw [pow_succ,sq]; dsimp [a]; field_simp
  have hd := congrArg Rat.den sq
  simp only [Rat.den_pow,Rat.den_natCast] at hd
  have ha : a.den=1 := by nlinarith [a.den_pos]
  have hpos : 0<a := by dsimp [a]; positivity
  have ha' : (a.num:ℚ)=a := by simpa [ha] using (Rat.mul_den_eq_num a).symm
  have hn : 0<a.num := by exact_mod_cast (show 0<(a.num:ℚ) by rwa [ha'])
  let t := a.num.natAbs
  have ht : (t:ℚ)=a := by
    rw [←ha']
    exact_mod_cast (show (t:ℤ)=a.num by simp [t,abs_of_pos hn])
  have h2 : x.den=t^2 := by exact_mod_cast (show (x.den:ℚ)=(t:ℚ)^2 by rw [ht,sq])
  have h3 : y.den=t^3 := by exact_mod_cast (show (y.den:ℚ)=(t:ℚ)^3 by rw [ht,cu])
  have hc := y.reduced
  rw [h3] at hc
  exact ⟨t,by exact_mod_cast (show (0:ℚ)<t by rwa [ht]),h2,h3,hc.of_dvd_right (dvd_pow_self _ (by decide : 3≠0))⟩

/-- The two denominators of a rational Mordell point are a square and cube
of the same positive integer. -/
theorem denominators {x y : ℚ} {b : ℤ} (hp : y^2=x^3+(b:ℚ)) :
    ∃ t : ℕ, 0<t ∧ x.den=t^2 ∧ y.den=t^3 ∧ y.num.natAbs.Coprime t :=
  denominators_of_powers (by simpa only [Rat.den_pow,Rat.add_intCast_den] using congrArg Rat.den hp)

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Reconstruction of an ideal from prime exponents divisible by three. -/
theorem ideal_cube {I : Ideal R} (hi : I≠0)
    (h : ∀ P : Ideal R, Prime P → 3∣(normalizedFactors I).count P) : ∃ J : Ideal R, J^3=I := by
  classical
  let F := normalizedFactors I
  refine ⟨∏ P ∈ F.toFinset, P^(F.count P/3),?_⟩
  rw [← Finset.prod_pow]
  calc
    _ = ∏ P ∈ F.toFinset, P^(F.count P) := by
      apply Finset.prod_congr rfl
      intro P hP
      rw [←pow_mul,Nat.div_mul_cancel (h P (prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)))]
    _ = F.prod := (Finset.prod_multiset_count F).symm
    _ = I := associated_iff_eq.mp (prod_normalizedFactors hi)

/-- For a pair of factors with cubical product, separation of prime factors
or equal exponents at the common primes is sufficient. -/
theorem cube_of_conjugate_exponents {I J K : Ideal R} (hi : I≠0) (hj : J≠0) (e : I*J=K^3)
    (split : ∀ P : Ideal R, Prime P → 0<(normalizedFactors I).count P →
      0<(normalizedFactors J).count P → (normalizedFactors I).count P=(normalizedFactors J).count P) :
    ∃ A : Ideal R, A^3=I := by
  classical
  apply ideal_cube hi
  intro P hp
  have hh := congrArg (fun L : Ideal R ↦ factorization L P) e
  simp only [factorization_mul hi hj,factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
    nsmul_eq_mul,factorization_eq_count] at hh
  by_cases hI : 0<(normalizedFactors I).count P
  · by_cases hJ : 0<(normalizedFactors J).count P
    · have he := split P hp hI hJ; omega
    · omega
  · omega

/-- Trivial three-torsion in the class group turns an ideal cube into a cube
of elements up to a unit. -/
theorem unit_times_cube [Fintype (ClassGroup R)] (hc : Nat.Coprime 3 (Fintype.card (ClassGroup R)))
    {z : R} {I : Ideal R} (hI : I^3=Ideal.span {z}) : ∃ u : Rˣ, ∃ v : R, z=↑u*v^3 := by
  have hp : (I^3).IsPrincipal := hI ▸ ⟨z,rfl⟩
  obtain ⟨v,hv⟩ := (Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hc hp).principal
  rw [hv,Ideal.span_singleton_pow] at hI
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hI
  exact ⟨u,v,by rw [←hu,mul_comm]⟩

end BSDMordellCubicIdeals

import BSDPureCubicIntegers

/-! Odd primes cannot divide both coefficients of the descent element
on a squarefree twist whose prime divisors have no cube root of two. -/
namespace BSDFermatTwoPrimitive

private theorem square_cube {p : ℕ} (hp : p.Prime) {y w : ℤ} (h : y^2=(p:ℤ)^3*w) : (p:ℤ)∣w := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have pn := prime.ne_zero
  have hy : (p:ℤ)∣y^2 := ⟨(p:ℤ)^2*w,by rw [h]; ring⟩
  obtain ⟨a,rfl⟩ := prime.dvd_of_dvd_pow hy
  have e : a^2=p*w := by
    apply mul_left_cancel₀ (pow_ne_zero 2 pn)
    linear_combination h
  have ha : (p:ℤ)∣a^2 := ⟨w,e⟩
  obtain ⟨b,rfl⟩ := prime.dvd_of_dvd_pow ha
  refine ⟨b^2,?_⟩
  apply mul_left_cancel₀ pn
  linear_combination -e

theorem primitive {D m y : ℤ} {n : ℕ} (hs : Squarefree D.natAbs)
    (hc : m.natAbs.Coprime n)
    (noncube : ∀ p∈D.natAbs.primeFactorsList, ∀ x : ZMod p, x^3≠2)
    (eqn : y^2=m^3+2*(2*D*(n:ℤ)^2)^3) (p : ℕ) (hp : p.Prime) (h2 : p≠2) :
    (m:ZMod p)≠0 ∨ ((2*D*(n:ℤ)^2:ℤ):ZMod p)≠0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! h
  obtain ⟨hm,hz⟩ := h
  have hd (a : ℤ) : (a:ZMod p)=0 ↔ (p:ℤ)∣a := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have hn : (n:ZMod p)≠0 := by
    intro H
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Int.natCast_dvd.mp ((hd m).mp hm),(ZMod.natCast_eq_zero_iff ..).mp H⟩) hc
  have h2' : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  push_cast at hz
  have hD : (D:ZMod p)=0 := by
    rcases mul_eq_zero.mp hz with H|H
    · exact (mul_eq_zero.mp H).resolve_left h2'
    · exact (pow_ne_zero _ hn H).elim
  obtain ⟨d,ed⟩ := (hd D).mp hD
  obtain ⟨k,ek⟩ := (hd m).mp hm
  have hd' : (d:ZMod p)≠0 := by
    intro H
    obtain ⟨v,ev⟩ := (hd d).mp H
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((Int.squarefree_natAbs.mp hs) p
      ⟨v,by rw [ed,ev]; ring⟩)
  let s : ℤ := 2*d*n^2
  have hc3 := square_cube hp (y:=y) (w:=k^3+2*s^3) (by rw [eqn,ed,ek]; dsimp [s]; ring)
  have H := (hd _).mpr hc3
  push_cast at H
  have hn' : (s:ZMod p)≠0 := by dsimp [s]; push_cast; exact mul_ne_zero (mul_ne_zero h2' hd') (pow_ne_zero _ hn)
  apply noncube p ((Nat.mem_primeFactorsList hs.ne_zero).mpr ⟨hp,Int.natCast_dvd.mp ((hd D).mp hD)⟩) (-(k:ZMod p)/s)
  field_simp [hn']
  linear_combination -H

end BSDFermatTwoPrimitive

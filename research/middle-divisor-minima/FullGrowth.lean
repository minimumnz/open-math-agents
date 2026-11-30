import Growth
import MillsGap

/-! Unconditional growth and support results for OEIS A354385. The external
prime-gap formalization is @ptc-prover-bot's merged Mills.exists-prime.R1.H1. -/

namespace MiddleDivisorMinima
open OMA.S_oeis_a354385 OMA.R_oeis_a354385_R1

/-- The project's formalized Ingham bound supplies primes between consecutive cubes. -/
theorem eventual_cube_primes : ∃ B, CubePrimesFrom B := by
  obtain ⟨B,_,gap⟩ := OMA.R_Mills_exists_prime_R1.next_prime OMA.solution
  refine ⟨B,fun y hy => ?_⟩
  obtain ⟨p,hp,lo,hi⟩ := gap y hy
  have ne : y^3 ≠ p := by
    rintro rfl
    exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 3)) hp
  exact ⟨p,hp,lt_of_le_of_ne lo ne,by omega⟩

theorem growth_of_minima :
    ∃ N : ℕ, ∀ m ≥ N, let R := Nat.log 2 m+1; let h := Nat.log 2 R / 2
      R ≤ 64*(a m).primeFactors.card ∧ (a m).primeFactors.card ≤ 3001*R ∧
      h*R ≤ 64*Nat.log 2 (a m) ∧ Nat.log 2 (a m) ≤ 3000*h*R := by
  obtain ⟨_,cubes⟩ := eventual_cube_primes
  exact quantitative_growth cubes

theorem eventual_support (r : ℕ) : ∃ N : ℕ, ∀ m ≥ N, r < (a m).primeFactors.card := by
  obtain ⟨N,est⟩ := growth_of_minima
  refine ⟨max N (2^(64*(r+1))),?_⟩
  intro m hm
  have log := Nat.le_log_of_pow_le (by decide : 1 < 2) ((le_max_right _ _).trans hm)
  have inf := (est m ((le_max_left _ _).trans hm)).1
  omega

/-- Every odd candidate of bounded prime support and sufficiently large count
has a strictly smaller odd representative with exactly the same count. -/
theorem sparse_replacement (r : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Odd n → n.primeFactors.card ≤ r → B ≤ midCount n →
      ∃ y < n, Odd y ∧ midCount y=midCount n := by
  obtain ⟨B,grow⟩ := eventual_support r
  refine ⟨max 1 B,?_⟩
  intro n on few high
  have support := grow (midCount n) (by omega)
  obtain ⟨odd,count,_⟩ := least_spec (m:=midCount n) (by omega)
  have le : a (midCount n) ≤ n := Nat.sInf_le (s:={y : ℕ | Odd y ∧ midCount y=midCount n}) ⟨on,rfl⟩
  have ne : a (midCount n) ≠ n := by intro eq;rw [eq] at support;omega
  exact ⟨a (midCount n),lt_of_le_of_ne le ne,odd,count⟩

theorem three_prime_replacement : OMA.R_oeis_a354385_R1.H1 := by
  obtain ⟨B,replace⟩ := sparse_replacement 3
  exact ⟨B,fun n odd three high _ _ => replace n odd three.le high⟩

end MiddleDivisorMinima

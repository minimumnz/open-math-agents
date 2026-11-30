import Finite

/-! A quantitative implication from Legendre's prime-between-squares conjecture
to Hilliard's four-primes-between-cubes conjecture. -/

namespace CubePrimeCounts

/-- The hypothesis here is Legendre's conjecture. -/
theorem sqrt_lower_of_legendre
    (legendre : ∀ m : ℕ, 1 ≤ m → ∃ p ∈ Set.Ioo (m^2) ((m+1)^2), Nat.Prime p)
    {n : ℕ} (hn : 4 ≤ n) :
    n.sqrt ≤ ((Finset.Ioo (n^3) ((n+1)^3)).filter Nat.Prime).card := by
  classical
  let q := (n^3).sqrt
  let r := n.sqrt
  have qq : q*q ≤ n^3 := Nat.sqrt_le _
  have rr : r*r ≤ n := Nat.sqrt_le _
  have low : n^3 < (q+1)^2 := Nat.lt_succ_sqrt' _
  have rn : r ≤ n := Nat.sqrt_le_self _
  have qr : q*r ≤ n^2 := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      q*r*(q*r) = (q*q)*(r*r) := by ring
      _ ≤ n^3*n := Nat.mul_le_mul qq rr
      _ = _ := by ring
  have qn : 2*q ≤ n^2 := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      2*q*(2*q) = 4*(q*q) := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul hn qq
      _ = _ := by ring
  have high : (q+1+r)^2 ≤ (n+1)^3 := by nlinarith only [qq,rr,qr,qn,rn]
  choose f good using fun j : Fin r => legendre (q+1+j) (by omega)
  have maps : Set.MapsTo f (↑(Finset.univ : Finset (Fin r)))
      (↑((Finset.Ioo (n^3) ((n+1)^3)).filter Nat.Prime)) := by
    intro i _
    obtain ⟨⟨a,b⟩,prime⟩ := good i
    have l := Nat.pow_le_pow_left (show q+1 ≤ q+1+i by omega) 2
    have h := Nat.pow_le_pow_left (show q+1+i+1 ≤ q+1+r from by have := i.isLt;omega) 2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,prime⟩
  have strict : StrictMono f := by
    intro i j ij
    have sep := Nat.pow_le_pow_left (show q+1+i+1 ≤ q+1+j from by
      have : (i:ℕ) < j := ij;omega) 2
    exact ((good i).1.2.trans_le sep).trans (good j).1.1
  simpa [r] using Finset.card_le_card_of_injOn f maps strict.injective.injOn

theorem four_of_legendre
    (legendre : ∀ m : ℕ, 1 ≤ m → ∃ p ∈ Set.Ioo (m^2) ((m+1)^2), Nat.Prime p)
    {n : ℕ} (hn : 1 ≤ n) :
    4 ≤ ((Finset.Ioo (n^3) ((n+1)^3)).filter Nat.Prime).card := by
  by_cases h : n < 16
  · exact Finite.four hn (by omega)
  · have sq : 4 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    exact sq.trans (sqrt_lower_of_legendre legendre (by omega))

end CubePrimeCounts
#print axioms CubePrimeCounts.four_of_legendre

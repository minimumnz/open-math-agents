import BSDCentralCertificate

/-! Evaluate the Gaussian trace with a single square root for each real part. -/
namespace BSDFastGaussianTrace
open BSDCentralCertificate

def row (n : ℕ) (a b : ℤ) : ℤ :=
  if a^2+b^2=n ∧ a%4=1 ∧ b%2=0 then a else 0

def shortRow (n : ℕ) (a : ℤ) : ℤ :=
  let r := Int.sqrt ((n:ℤ)-a^2)
  ∑ b ∈ ({r,-r}:Finset ℤ).filter (fun b ↦ -(n.sqrt:ℤ)≤b ∧ b≤n.sqrt), row n a b

def trace (n : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc (-(n.sqrt:ℤ)) (n.sqrt:ℤ), if a%4=1 then shortRow n a else 0

theorem trace_eq (n : ℕ) : trace n=gaussianCoeff n := by
  unfold gaussianCoeff trace
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  change (if a%4=1 then shortRow n a else 0) = ∑ b ∈ _, row n a b
  split_ifs with h
  · unfold shortRow
    dsimp only
    apply Finset.sum_subset
    · intro b hb
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hb).2
    · intro b hb hn
      unfold row
      split_ifs with he
      · exfalso; apply hn
        apply Finset.mem_filter.mpr
        refine ⟨?_,Finset.mem_Icc.mp hb⟩
        have hr : Int.sqrt ((n:ℤ)-a^2)=(b.natAbs:ℤ) := by
          rw [show (n:ℤ)-a^2=b*b by nlinarith [he.1],Int.sqrt_eq]
        simp only [Finset.mem_insert,Finset.mem_singleton,hr]
        omega
      · rfl
  · simp [row,h]

def coeff (p m : ℕ) : ℤ :=
  if m%4=1 then primeCharacter p m * (OMACM8.chi8Z m * trace m) else 0

theorem coeff_eq (p m : ℕ) : coeff p m=twistCoeff p m := by simp [coeff,twistCoeff,trace_eq]
end BSDFastGaussianTrace

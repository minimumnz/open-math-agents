import BSDFermatGenericCover
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Direct finite-field point counts for the degree-nine odd model. Each
fiber counts its square roots and the odd projective model adds one point. -/
namespace BSDFermatCoverCounts
open BSDFermatGenericCover

def count {K : Type*} [Field K] [Fintype K] [DecidableEq K] (g : K → K) : ℕ :=
  1+∑ x, (Finset.univ.filter fun y : K ↦ y^2=g x).card

theorem count_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (g : K → K) (h : ringChar K≠2) :
    (count g:ℤ)=1+Fintype.card K+∑ x, quadraticChar K (g x) := by
  have fiber (a : K) : ((Finset.univ.filter fun y : K ↦ y^2=a).card:ℤ)=quadraticChar K a+1 := by
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts h a
  simp [count, fiber, Finset.sum_add_distrib,add_comm,add_left_comm,add_assoc]

private theorem cubing {K : Type*} [Field K] [Fintype K] (hq : Fintype.card K%3=2) :
    Function.Bijective (fun t : K ↦ t^3) := by
  let k := (2*Fintype.card K-1)/3
  have hn : 3*k=2*(Fintype.card K-1)+1 := by dsimp [k]; omega
  have h (x : K) : (x^3)^k=x := by
    rw [←pow_mul,hn,pow_succ,mul_comm 2,pow_mul]
    by_cases hx : x=0
    · simp [hx]
    · simp [FiniteField.pow_card_sub_one_eq_one x hx]
  refine ⟨(show Function.LeftInverse (fun t : K ↦ t^k) (fun t ↦ t^3) from h).injective,?_⟩
  intro x; use x^k; change (x^k)^3=_; rw [←pow_mul,mul_comm,pow_mul]; exact h x

theorem inert_count {K : Type*} [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K%3=2)
    (h2 : ringChar K≠2) (h3 : (3:K)≠0) (h6 : (6:K)≠0) :
    count (cover (R:=K))=1+Fintype.card K := by
  have bij : Function.Bijective (cover (R:=K)) :=
    by
      change Function.Bijective (fun x : K ↦ 6*((3*x^3+1)^3-2))
      simp only [sub_eq_add_neg]
      exact (mulLeft_bijective₀ (6:K) h6).comp ((Equiv.addRight (-2:K)).bijective.comp
      ((cubing hq).comp ((Equiv.addRight (1:K)).bijective.comp ((mulLeft_bijective₀ (3:K) h3).comp (cubing hq)))))
  let e := Equiv.ofBijective (cover (R:=K)) bij
  have z := Equiv.sum_comp e (quadraticChar K)
  have h := count_eq (cover (R:=K)) h2
  rw [show (∑ x, quadraticChar K (cover x))=0 from z.trans (quadraticChar_sum_zero h2)] at h
  exact_mod_cast (by simpa using h : (count (cover (R:=K)):ℤ)=1+Fintype.card K)

private instance qaFintype {K : Type*} [Fintype K] (a b : K) :
    Fintype (QuadraticAlgebra K a b) := Fintype.ofEquiv (K×K) (QuadraticAlgebra.equivProd a b).symm
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F5 := ZMod 5
abbrev F25 := QuadraticAlgebra F5 2 0
private instance : Fact (∀ x : F5, x^2≠2+0*x) := ⟨by decide +kernel⟩
theorem base : count (cover (R:=F5))=6 ∧ count (fun t : F5 ↦ t^3+16)=6 := by decide +kernel

theorem quadratic : count (cover (R:=F25))=42 := by decide +kernel

end BSDFermatCoverCounts

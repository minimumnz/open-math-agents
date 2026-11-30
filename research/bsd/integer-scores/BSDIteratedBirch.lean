import BSDDoubleBirch
import Mathlib.Data.Nat.Factors

/-! Iterated finite Birch transforms for arbitrary lists of odd primes, including the empty list. -/
namespace BSDIteratedBirch
open OMABL BSDCuspTwist
open scoped BigOperators

def weight (p a : ℕ) : ℤ :=
  if (a:ZMod p)=0 then 0 else if (a:ZMod p)^(p/2)=1 then 1 else -1

theorem weight_eq (p : ℕ) [Fact p.Prime] (a : ℕ) : weight p a=legendreSym p a := by
  unfold weight; split_ifs with h h'
  · exact ((legendreSym.eq_zero_iff p a).mpr (by exact_mod_cast h)).symm
  · exact ((legendreSym.eq_one_iff' p h).mpr ((ZMod.euler_criterion p h).mpr h')).symm
  · exact ((legendreSym.eq_neg_one_iff' p).mpr (fun H ↦ h' ((ZMod.euler_criterion p h).mp H))).symm

def transform {R : Type*} [Ring R] (f : ℚ → R) : List ℕ → ℚ → R
  | [], r => f r
  | p::ps, r => ∑ a : Fin p, (weight p a.val:R)*transform f ps (r+(a.val:ℚ)/p)

def oddPrimes (ps : List ℕ) : Prop := ∀ p ∈ ps, p.Prime ∧ p≠2
noncomputable def gauss (p : ℕ) : ℂ := if hp : p.Prime then @leadB_G p ⟨hp⟩ else 0
noncomputable def gaussFactor (ps : List ℕ) := (ps.map gauss).prod

theorem of_factors {n : ℕ} (ho : Odd n) : oddPrimes n.primeFactorsList := by
  intro p hp; refine ⟨Nat.prime_of_mem_primeFactorsList hp,?_⟩
  rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp)

theorem gauss_ne {ps : List ℕ} (h : oddPrimes ps) : gaussFactor ps≠0 := by
  induction ps with
  | nil => simp [gaussFactor]
  | cons p ps ih =>
    have hp := h p (by simp)
    have : Fact p.Prime := ⟨hp.1⟩
    change gauss p*gaussFactor ps≠0
    rw [gauss,dif_pos hp.1]
    exact mul_ne_zero (gauss_nonzero p hp.2) (ih fun q hq ↦ h q (by simp [hq]))

theorem birch_list (ps : List ℕ) (h : oddPrimes ps) (z : ℂ) (hz : 0<z.im) (r : ℚ) :
    transform (fun t : ℚ ↦ leadB_F leadB_c (z+(t:ℂ))) ps r=
      gaussFactor ps*leadB_F (leadB_tw ps.prod) (z+(r:ℂ)) := by
  induction ps generalizing r with
  | nil =>
    have h1 : leadB_tw 1=leadB_c := by funext m; simp [leadB_tw,leadB_c,OMATW.twCoeff,OMATW.tw4A2_baseCoeff_one]
    simp [transform,gaussFactor,h1]
  | cons p ps ih =>
    have hp := h p (by simp)
    have : Fact p.Prime := ⟨hp.1⟩
    have ht : oddPrimes ps := fun q hq ↦ h q (by simp [hq])
    simp only [transform,ih ht,weight_eq,gaussFactor,List.map_cons,List.prod_cons]
    rw [show gauss p=leadB_G p by simp [gauss,hp.1]]
    have H := birch p hp.2 _ (leadB_tw_bound ps.prod) (z:=z+(r:ℂ)) (by simpa using hz)
    rw [BSDDoubleBirch.twist_tw (hp.1.odd_of_ne_two hp.2)] at H
    rw [show leadB_G p*(List.map gauss ps).prod*leadB_F (leadB_tw (p*ps.prod)) (z+(r:ℂ))=
      (List.map gauss ps).prod*(leadB_G p*leadB_F (leadB_tw (p*ps.prod)) (z+(r:ℂ))) by ring,← H,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    push_cast; rw [← add_assoc]; ring

theorem transform_smul (f : ℚ → ℂ) (ps : List ℕ) (r : ℚ) (c : ℂ) :
    transform (fun t ↦ c*f t) ps r=c*transform f ps r := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [transform,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring

open Filter in
theorem transform_limit {α : Type*} {l : Filter α} (v : ℚ → ℂ) (f : α → ℚ → ℂ)
    (h : ∀ r, Tendsto (fun t ↦ f t r) l (nhds (v r))) (ps : List ℕ) (r : ℚ) :
    Tendsto (fun t ↦ transform (f t) ps r) l (nhds (transform v ps r)) := by
  induction ps generalizing r with
  | nil => exact h r
  | cons p ps ih => exact tendsto_finsetSum _ fun a _ ↦ (ih _).const_mul _
end BSDIteratedBirch

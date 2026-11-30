import OMAReductions.R_oeis_a395056_R1
import Mathlib

namespace GordonEventual
open OMA.S_oeis_a395056 OMA.R_oeis_a395056_R1 Finset Filter

theorem eventual_omissions (balanced : ∀ᶠ m : ℕ in atTop, Odd m →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p+q+r=m ∧ 5*p ≤ 2*m ∧ 5*q ≤ 2*m ∧ 5*r ≤ 2*m) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S,h i=n := by
  obtain ⟨B,large⟩ := eventually_atTop.1 balanced
  have useTriple {n j d : ℕ} (hi : n ≤ ∑ i ∈ range (j+1),h i)
      (dif : d=(∑ i ∈ range (j+1),h i)-n) (bd : B ≤ d) (od : Odd d)
      (cap : 2*d ≤ 5*h j) : ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S,h i=n := by
    obtain ⟨p,q,r,p1,p2,p3,ne1,ne2,ne3,eqn,c1,c2,c3⟩ := large d bd od
    apply omit_deficit (D:={p,q,r}) hi
    · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨Or.inr p1,by omega⟩
      · exact ⟨Or.inr p2,by omega⟩
      · exact ⟨Or.inr p3,by omega⟩
    · simp [ne1,ne2,ne3]
      omega
  apply eventually_atTop.2
  refine ⟨(∑ i ∈ range (2*B+4),h i)+1,?_⟩
  intro n hn
  obtain ⟨j,lo,hi⟩ := first_prefix (show 0<n by omega)
  have lim : 2*B+4 ≤ j := by
    by_contra! hj
    have := prefix_strict.monotone (show j+1 ≤ 2*B+4 by omega)
    omega
  let d := (∑ i ∈ range (j+1),h i)-n
  have hd : d<h j := deficit_lt lo
  let P:=h (j+1)
  let Q:=h (j+2)
  have hp : P.Prime := Nat.prime_nth_prime j
  have hq : Q.Prime := Nat.prime_nth_prime (j+1)
  have jl : j ≤ h j := h_strict.id_le j
  have pbig : h j < P := h_strict (by omega)
  have qbig : P<Q := h_strict (by omega)
  have op : Odd P := hp.odd_of_ne_two (by omega)
  have oq : Odd Q := hq.odd_of_ne_two (by omega)
  have step1 : (∑ i ∈ range (j+2),h i) = (∑ i ∈ range (j+1),h i)+P := prefix_succ _
  have step2 : (∑ i ∈ range (j+3),h i) = (∑ i ∈ range (j+2),h i)+Q := prefix_succ _
  have defs : d=(∑ i ∈ range (j+1),h i)-n := rfl
  have hi1 : n ≤ ∑ i ∈ range ((j+1)+1),h i := step1 ▸ (Nat.le_add_right_of_le hi)
  have hi2 : n ≤ ∑ i ∈ range ((j+2)+1),h i := step2 ▸ (Nat.le_add_right_of_le hi1)
  have dif1 : d+P=(∑ i ∈ range ((j+1)+1),h i)-n := by rw [show j+1+1=j+2 by omega,step1,defs]; omega
  have dif2 : d+P+Q=(∑ i ∈ range ((j+2)+1),h i)-n := by rw [show j+2+1=j+3 by omega,step2,step1,defs]; omega
  rcases Nat.even_or_odd d with even|odd
  · apply useTriple (j:=j+1) (d:=d+P) hi1 dif1 (by omega) (even.add_odd op)
    change 2*(d+P) ≤ 5*P
    omega
  · by_cases b : B ≤ d
    · exact useTriple hi rfl b odd (by omega)
    · apply useTriple (j:=j+2) (d:=d+P+Q) hi2 dif2 (by omega) ((odd.add_odd op).add_odd oq)
      change 2*(d+P+Q) ≤ 5*Q
      omega

#print axioms eventual_omissions
end GordonEventual

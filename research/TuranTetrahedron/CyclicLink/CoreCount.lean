import DeficientCore

namespace CyclicLinkBound.CoreCount
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]
instance (c : V → Fin 3) (t : Finset V) : Decidable (cyclicTriple c t) := by
  unfold cyclicTriple
  infer_instance
def profile (c : V → Fin 3) (t : Finset (V)) (i : Fin 3) := t.filter (fun v => c v=i)
def box (S : Finset V) (c : V → Fin 3) (k : Fin 3 → ℕ) :=
  Fintype.piFinset (fun i => (profile c S i).powersetCard (k i))
def counts (i j : Fin 3) : ℕ := if j=i then 2 else if j=i+1 then 1 else 0
def choices (S : Finset V) (c : V → Fin 3) :=
  box S c (fun _ => 1) ∪ univ.biUnion (fun i => box S c (counts i))

private theorem partition_size (c : V → Fin 3) (t : Finset (V)) :
    ∑ i : Fin 3, (profile c t i).card = t.card :=
  (card_eq_sum_card_fiberwise (f:=c) (t:=univ) (fun _ _ => mem_univ _)).symm

private theorem complete_counts (v : Fin 3 → ℕ) (i : Fin 3) (h : ∑ j, v j = 3)
    (two : v i=2) (one : v (i+1)=1) : ∀ j, v j=counts i j := by
  rw [Fin.sum_univ_three] at h
  intro j
  fin_cases i <;> fin_cases j <;> simp [counts] at * <;> omega

theorem card_profile_bound (S : Finset V) (c : V → Fin 3) :
    let s := fun i => (profile c S i).card
    (S.powersetCard 3 |>.filter (cyclicTriple c)).card ≤ s 0*s 1*s 2 +
      (s 0).choose 2*s 1 + (s 1).choose 2*s 2 + (s 2).choose 2*s 0 := by
  dsimp only
  have inj : Function.Injective (profile c) := by
    intro t u eq; ext x
    have a := congrArg (fun f : Fin 3 → Finset (V) => x ∈ f (c x)) eq
    simpa [profile] using a
  have subset : (S.powersetCard 3 |>.filter (cyclicTriple c)).image (profile c) ⊆ choices S c := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
    obtain ⟨tr,pat⟩ := mem_filter.mp ht
    have inBox {k : Fin 3 → ℕ} (h : ∀ i, (profile c t i).card = k i) : profile c t ∈ box S c k :=
      Fintype.mem_piFinset.mpr (fun i => mem_powersetCard.mpr ⟨filter_subset_filter _ (mem_powersetCard.mp tr).1,h i⟩)
    rcases pat with all | ⟨i,two,one⟩
    · exact mem_union_left _ (inBox all)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,inBox (complete_counts _ i
          ((partition_size c t).trans (mem_powersetCard.mp tr).2) two one)⟩)
  have h := (card_le_card subset).trans (card_union_le ..)
  rw [card_image_of_injective _ inj] at h
  have total := h.trans (Nat.add_le_add_left card_biUnion_le _)
  simpa [box,counts,Fintype.card_piFinset,Fin.prod_univ_three,Fin.sum_univ_three,
    Nat.add_assoc,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using total

theorem double_choose (a : ℕ) : 2*(a.choose 2 : ℤ)=(a:ℤ)*(a-1) := by
  cases a with
  | zero => decide
  | succ a =>
    have h := Nat.choose_succ_right_eq (a+1) 1
    simp only [Nat.choose_one_right,Nat.add_sub_cancel] at h
    have hh : (2:ℤ)*((a+1).choose 2 : ℤ) = ((a+1 : ℕ):ℤ)*(a:ℤ) := by
      exact_mod_cast (by rw [mul_comm]; exact h : 2*(a+1).choose 2 = (a+1)*a)
    push_cast at hh ⊢
    linarith


theorem old_size {k : ℕ} (hk : 2 ≤ k) (c : V → Fin 3)
    (bal : ∀ i, (univ.filter (fun v => c v=i)).card=k) (x : V) :
    2*((oldCore c x).card : ℤ) ≤ (k:ℤ)^2*(5*k-3) - (5*(k:ℤ)^2-3*k) := by
  classical
  let s (i : Fin 3) := (profile c (univ.erase x) i).card
  have bound : (oldCore c x).card ≤ s 0*s 1*s 2 + (s 0).choose 2*s 1 + (s 1).choose 2*s 2 +
    (s 2).choose 2*s 0 := by
    convert! card_profile_bound (univ.erase x) c using 1
    congr! 4
    ext t
    simp [oldCore]
  have count (i : Fin 3) : (s i : ℤ) = if c x=i then (k:ℤ)-1 else k := by
    unfold s profile
    rw [filter_erase]
    by_cases h : c x=i
    · rw [card_erase_of_mem (by simp [h]),bal]
      simp [h, Nat.cast_sub (by omega : 1 ≤ k)]
    · rw [erase_eq_of_notMem (by simp [h]),bal]
      simp [h]
  have scaled : 2*((oldCore c x).card : ℤ) ≤
      2*(s 0:ℤ)*s 1*s 2 + (s 0:ℤ)*(s 0-1)*s 1 +
      (s 1:ℤ)*(s 1-1)*s 2 + (s 2:ℤ)*(s 2-1)*s 0 := by
    have h : ((oldCore c x).card : ℤ) ≤
        (s 0:ℤ)*s 1*s 2 + ((s 0).choose 2:ℤ)*s 1 + ((s 1).choose 2:ℤ)*s 2 +
        ((s 2).choose 2:ℤ)*s 0 := by exact_mod_cast bound
    linarith only [h, congrArg (· * (s 1:ℤ)) (double_choose (s 0)),
      congrArg (· * (s 2:ℤ)) (double_choose (s 1)),
      congrArg (· * (s 0:ℤ)) (double_choose (s 2))]
  simp_rw [count] at scaled
  generalize c x = i at scaled
  fin_cases i <;> simp +decide at scaled <;> linarith

#print axioms old_size
end CyclicLinkBound.CoreCount

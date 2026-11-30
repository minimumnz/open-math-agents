import DiagonalMoment

/-! # Reflection of the exact joint probabilities across half overlap -/

namespace FriendlyGraph
open Finset

theorem joint_reflection {k j : ℕ} (s : Finset (Fin (2*k))) (card : s.card=k)
    {t u : Finset (Fin (2*k))} (ht : t∈overlapFiber s j)
    (hu : u∈overlapFiber s (k-j)) (m : ℝ) :
    graphMass (sideEvent s m ∩ sideEvent t m)=graphMass (sideEvent s m ∩ sideEvent u m) := by
  classical
  obtain ⟨bt,it⟩ := mem_filter.mp ht
  obtain ⟨bu,iu⟩ := mem_filter.mp hu
  have ct : t.card=k := (mem_powersetCard.mp bt).2
  have cu : u.card=k := (mem_powersetCard.mp bu).2
  have sub : tᶜ ∩ s=s \ t := by ext; simp [and_comm]
  have split := card_sdiff_add_card_inter s t
  rw [inter_comm s t,card,it] at split
  rw [←sideEvent_complement t m]
  apply pair_law_from_overlap
  · rw [card_compl,Fintype.card_fin,ct,cu]; omega
  · rw [sub,iu]; omega

/-- A joint-probability bound on overlaps up to half covers both tails of the
full sum. This applies to any reflection-symmetric proposed upper bound. -/
theorem bound_from_half_overlap {k : ℕ} (s : Finset (Fin (2*k))) (card : s.card=k)
    (m : ℝ) (B : ℕ → ℝ) (symm : ∀ j≤k, B (k-j)=B j)
    (half : ∀ j≤k/2, ∀ t∈overlapFiber s j, graphMass (sideEvent s m ∩ sideEvent t m)≤B j)
    (j : ℕ) (hj : j≤k) (t : Finset (Fin (2*k))) (ht : t∈overlapFiber s j) :
    graphMass (sideEvent s m ∩ sideEvent t m)≤B j := by
  by_cases lo : j≤k/2
  · exact half j lo t ht
  obtain ⟨u,hu⟩ := overlap_nonempty s card (Nat.sub_le k j)
  rw [joint_reflection s card ht hu m,←symm j hj]
  exact half (k-j) (by omega) u hu

#print axioms joint_reflection
#print axioms bound_from_half_overlap
end FriendlyGraph

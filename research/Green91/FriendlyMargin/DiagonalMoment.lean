import OverlapMoment

/-! # Endpoint overlap contributions to the second moment -/
namespace FriendlyGraph
open Finset

theorem sideEvent_complement {n : ℕ} (s : Finset (Fin n)) (m : ℝ) :
    sideEvent sᶜ m = sideEvent s m := by
  ext G
  simp only [sideEvent,Set.mem_ofPred_eq,friendliness_compl]

/-- When the two sides agree or are complementary they contribute precisely
twice the first moment. The remaining overlap sum is strictly interior. -/
theorem second_moment_interior {k : ℕ} (pos : 0<k) (m : ℝ)
    (s : Finset (Fin (2*k))) (card : s.card=k) :
    ∃ t : ℕ → Finset (Fin (2*k)), (∀ j≤k, t j∈overlapFiber s j) ∧
      momentTwo k m = 2 * momentOne k m + (k.centralBinom:ℝ) *
        ∑ j∈Ioo 0 k, (k.choose j:ℝ)^2 * graphMass (sideEvent s m ∩ sideEvent (t j) m) := by
  classical
  obtain ⟨t,rep,total⟩ := second_moment_overlap m s card
  refine ⟨t,rep,?_⟩
  have unique {j : ℕ} (size : (overlapFiber s j).card=1) {v w}
      (a : v∈overlapFiber s j) (b : w∈overlapFiber s j) : v=w := by
    obtain ⟨x,h⟩ := card_eq_one.mp size
    simpa [h] using (mem_singleton.mp (h ▸ a)).trans (mem_singleton.mp (h ▸ b)).symm
  have full : t k=s := by
    apply unique (by rw [overlap_card s card k le_rfl]; simp) (rep k le_rfl)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,by simpa using card⟩
  have zero : t 0=sᶜ := by
    apply unique (by rw [overlap_card s card 0 (Nat.zero_le _)]; simp) (rep 0 (Nat.zero_le _))
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by simp [Finset.ext_iff]⟩
    rw [card_compl,Fintype.card_fin,card]; omega
  let f (j : ℕ) := (k.choose j:ℝ)^2 * graphMass (sideEvent s m ∩ sideEvent (t j) m)
  have ends : f 0 = graphMass (sideEvent s m) ∧ f k = graphMass (sideEvent s m) := by
    simp [f,zero,full,sideEvent_complement]
  have interior : ((range (k+1)).erase 0).erase k=Ioo 0 k := by
    ext i; simp only [mem_erase,mem_range,mem_Ioo]; omega
  have sum0 := sum_erase_add (range (k+1)) f (show 0∈range (k+1) by simp)
  have sumK := sum_erase_add ((range (k+1)).erase 0) f (show k∈(range (k+1)).erase 0 by simp [pos.ne'])
  rw [interior,ends.2] at sumK
  rw [ends.1,←sumK] at sum0
  rw [total,fixed_first_moment m s card]
  change (k.centralBinom:ℝ)*(∑ j∈range (k+1), f j) = _
  rw [←sum0]
  change _ = 2*((k.centralBinom:ℝ)*graphMass (sideEvent s m)) + _*(∑ j∈Ioo 0 k, f j)
  ring

#print axioms second_moment_interior
end FriendlyGraph

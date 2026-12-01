import CoverProof

/-! Finite-domain certificates also enumerate nonminimal covers of the prescribed size. -/
namespace Tetrahedron.CoverProof
open Finset
def acceptsOn (good : List (Finset ℕ)) : Tree → ℕ → Finset ℕ → Finset ℕ → List Clause → Bool
  | .leaf, k, pref, pool, cs =>
      decide (∅∈cs ∨ pool.card<k ∨ (k=0 ∧ cs≠[]) ∨
        ∀ s∈pool.powersetCard k, pref∪s∈good)
  | .pack indices, k, _, _, cs =>
      let qs := indices.map (fun i => cs[i]?.getD ∅)
      decide (k < qs.length ∧ (∀ q∈qs, q∈cs) ∧ qs.Pairwise Disjoint)
  | .split x yes no, k, pref, pool, cs =>
      (k == 0 || acceptsOn good yes (k-1) (insert x pref) (pool.erase x) (cs.filter fun q => x∉q)) &&
      acceptsOn good no k pref (pool.erase x) (cs.map fun q => q.erase x)

theorem sound_on (good : List (Finset ℕ)) (t : Tree) (k : ℕ) (pref pool M : Finset ℕ)
    (cs : List Clause) (ok : acceptsOn good t k pref pool cs=true) (size : M.card=k)
    (inside : M⊆pool) (h : Hits M cs) : pref∪M ∈ good := by
  induction t generalizing k pref pool M cs with
  | leaf =>
    simp only [acceptsOn,decide_eq_true_eq] at ok
    rcases ok with empty|few|⟨zero,more⟩|list
    · obtain ⟨x,_,hx⟩ := h ∅ empty; simp at hx
    · have := card_le_card inside; omega
    · obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil more
      obtain ⟨x,hx,_⟩ := h q (by simp); simp [card_eq_zero.mp (size.trans zero)] at hx
    · exact list _ (mem_powersetCard.mpr ⟨inside,size⟩)
  | pack qs =>
    simp only [acceptsOn,decide_eq_true_eq] at ok
    have := pack_bound (fun q hq => h q (ok.2.1 q hq)) ok.2.2
    omega
  | split x yes no pos neg =>
    simp only [acceptsOn,Bool.and_eq_true] at ok
    by_cases hx : x∈M
    · have kp : 0<k := size ▸ card_pos.mpr ⟨x,hx⟩
      have pass := ok.1
      simp [Nat.ne_of_gt kp] at pass
      have result := pos (k-1) (insert x pref) (pool.erase x) (M.erase x) _ pass
        (by rw [card_erase_of_mem hx,size])
        (fun y hy => mem_erase.mpr ⟨ne_of_mem_erase hy,inside (mem_of_mem_erase hy)⟩) (by
          intro q hq
          obtain ⟨hq,avoid⟩ := List.mem_filter.mp hq
          obtain ⟨y,hy,yq⟩ := h q hq
          have ne : y≠x := by rintro rfl; simp [yq] at avoid
          exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,yq⟩)
      have eq : insert x pref ∪ M.erase x = pref∪M := by ext; simp; grind
      rwa [eq] at result
    · apply neg _ _ _ _ _ ok.2 size (fun y hy => mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),inside hy⟩)
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      obtain ⟨y,hy,yr⟩ := h r hr
      exact ⟨y,hy,mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),yr⟩⟩
end Tetrahedron.CoverProof

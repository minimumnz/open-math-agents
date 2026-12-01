import Mathlib

/-! Checked search certificates for enumeration of covers of a prescribed size. -/
namespace Tetrahedron.CoverProof
open Finset
abbrev Clause := Finset ℕ
def Hits (M : Finset ℕ) (cs : List Clause) := ∀ c ∈ cs, ∃ x ∈ M, x ∈ c
inductive Tree
  | leaf
  | pack (indices : List ℕ)
  | split (x : ℕ) (yes no : Tree)
deriving Inhabited

def accepts (good : List (Finset ℕ)) : Tree → ℕ → Finset ℕ → List Clause → Bool
  | .leaf, k, pref, cs => decide (∅ ∈ cs ∨ (k = 0 ∧ (cs ≠ [] ∨ pref ∈ good)))
  | .pack indices, k, _, cs =>
    let qs := indices.map (fun i => cs[i]?.getD ∅)
    decide (k < qs.length ∧ (∀ q ∈ qs, q ∈ cs) ∧ qs.Pairwise Disjoint)
  | .split x yes no, k, pref, cs =>
      (k == 0 || accepts good yes (k-1) (insert x pref) (cs.filter fun q => x ∉ q)) &&
      accepts good no k pref (cs.map fun q => q.erase x)

theorem pack_bound {M : Finset ℕ} {qs : List Clause} (h : Hits M qs) (dis : qs.Pairwise Disjoint) :
    qs.length ≤ M.card := by
  induction qs generalizing M with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨x,hx,xq⟩ := h q (by simp)
    have reduced : Hits (M.erase x) qs := by
      intro r hr
      obtain ⟨y,hy,yr⟩ := h r (by simp [hr])
      have ne : y ≠ x := by
        rintro rfl
        exact disjoint_left.mp ((List.pairwise_cons.mp dis).1 r hr) xq yr
      exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,yr⟩
    have := ih reduced (List.pairwise_cons.mp dis).2
    rw [card_erase_of_mem hx] at this
    simp only [List.length_cons]
    have := card_pos.mpr ⟨x,hx⟩
    omega

theorem sound (good : List (Finset ℕ)) (t : Tree) (k : ℕ) (pref M : Finset ℕ)
    (cs : List Clause) (ok : accepts good t k pref cs = true) (size : M.card=k) (h : Hits M cs) :
    pref ∪ M ∈ good := by
  induction t generalizing k pref M cs with
  | leaf =>
    simp only [accepts,decide_eq_true_eq] at ok
    rcases ok with empty|⟨zero,more|known⟩
    · obtain ⟨x,_,hx⟩ := h ∅ empty; simp at hx
    · have mzero := card_eq_zero.mp (size.trans zero)
      obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil more
      obtain ⟨x,hx,_⟩ := h q (by simp); simp [mzero] at hx
    · simpa [card_eq_zero.mp (size.trans zero)] using known
  | pack qs =>
    simp only [accepts,decide_eq_true_eq] at ok
    have := pack_bound (fun q hq => h q (ok.2.1 q hq)) ok.2.2
    omega
  | split x yes no pos neg =>
    simp only [accepts,Bool.and_eq_true] at ok
    by_cases hx : x∈M
    · have kp : 0<k := size ▸ card_pos.mpr ⟨x,hx⟩
      have pass := ok.1
      simp [Nat.ne_of_gt kp] at pass
      have result :=  pos (k-1) (insert x pref) (M.erase x) _ pass (by rw [card_erase_of_mem hx,size]) (by
        intro q hq
        obtain ⟨hq,avoid⟩ := List.mem_filter.mp hq
        obtain ⟨y,hy,yq⟩ := h q hq
        have ne : y ≠ x := by rintro rfl; simp [yq] at avoid
        exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,yq⟩)
      have eq : insert x pref ∪ M.erase x = pref ∪ M := by ext; simp; grind
      rwa [eq] at result
    · apply neg _ _ _ _ ok.2 size
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      obtain ⟨y,hy,yr⟩ := h r hr
      exact ⟨y,hy,mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),yr⟩⟩
end Tetrahedron.CoverProof

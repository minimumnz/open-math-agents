import Mathlib

/-! A certificate for finite covering problems with a total and a restricted budget. -/
namespace Tetrahedron
open Finset

def possible : ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | 0, _, _::_ => false
  | k+1, b, c::cs => c.any fun x =>
      (!(x < 64) || 0 < b) && possible k (if x < 64 then b-1 else b)
        (cs.filter fun q => !q.contains x)

theorem possible_of_cover (M : Finset ℕ) (k b : ℕ) (cs : List (List ℕ))
    (hk : M.card ≤ k) (hb : (M.filter (· < 64)).card ≤ b)
    (hc : ∀ c ∈ cs, ∃ x ∈ M, x ∈ c) : possible k b cs = true := by
  induction k generalizing M b cs with
  | zero =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨x,hx,_⟩ := hc c (by simp)
      have := card_pos.mpr ⟨x,hx⟩
      omega
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨x,hx,hc'⟩ := hc c (by simp)
      simp only [possible,List.any_eq_true,Bool.and_eq_true]
      refine ⟨x,hc',?_,ih (M.erase x) _ _ ?_ ?_ ?_⟩
      · by_cases lo : x<64
        · have pos : 0 < (M.filter (· < 64)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,lo⟩⟩
          simp [lo,show 0<b by omega]
        · simp [lo]
      · rw [card_erase_of_mem hx]; omega
      · have eq : (M.erase x).filter (· < 64) = (M.filter (· < 64)).erase x := by ext; simp; tauto
        rw [eq]
        split_ifs with lo
        · rw [card_erase_of_mem (mem_filter.mpr ⟨hx,lo⟩)]; omega
        · exact (card_le_card (erase_subset _ _)).trans hb
      · intro q hq
        obtain ⟨hq,skip⟩ := List.mem_filter.mp hq
        obtain ⟨y,hy,hyq⟩ := hc q (by simp [hq])
        refine ⟨y,mem_erase.mpr ⟨?_,hy⟩,hyq⟩
        rintro rfl
        simp [hyq] at skip
end Tetrahedron

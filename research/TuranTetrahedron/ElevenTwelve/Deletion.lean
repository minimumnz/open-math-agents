import Mathlib

/-! Finite tetrahedron bounds by vertex deletion and integer averaging. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
def Valid (S : Finset V) (F : Finset (Finset V)) : Prop :=
  (∀ e ∈ F, e ⊆ S ∧ e.card = 3) ∧
  ∀ K ⊆ S, K.card = 4 → ¬ K.powersetCard 3 ⊆ F

def Bound (V : Type*) [DecidableEq V] (n b : ℕ) : Prop :=
  ∀ (S : Finset V) (F : Finset (Finset V)), S.card = n → Valid S F → F.card ≤ b

theorem four : Bound V 4 3 := by
  intro S F size h
  have hsub : F ⊆ S.powersetCard 3 := fun e he => mem_powersetCard.mpr (h.1 e he)
  have strict : F ⊂ S.powersetCard 3 := ssubset_iff_subset_not_subset.mpr ⟨hsub,h.2 S Subset.rfl size⟩
  have := card_lt_card strict
  rw [card_powersetCard,size] at this
  norm_num [Nat.choose] at this
  omega

theorem delete_bound {n b : ℕ} (h : Bound V n b) (hn : 3 ≤ n) :
    Bound V (n+1) ((n+1)*b/(n-2)) := by
  intro S F size valid
  have count := card_nsmul_le_card_nsmul (s:=F) (t:=S) (fun (e : Finset V) (x : V) => x ∉ e)
    (m:=(n-2 : ℕ)) (n:=(b : ℕ)) (by
      intro e he
      have eq : S.bipartiteAbove (fun (f : Finset V) (x : V) => x ∉ f) e = S \ e := by
        ext; simp
      rw [eq,card_sdiff_of_subset (valid.1 e he).1,size,(valid.1 e he).2]
      simp [show n+1-3 = n-2 by omega]) (by
      intro x hx
      apply h (S.erase x) _ (by rw [card_erase_of_mem hx,size]; omega)
      constructor
      · intro e he
        obtain ⟨hf,absent⟩ := mem_filter.mp he
        exact ⟨fun y hy => mem_erase.mpr ⟨fun eq => absent (eq ▸ hy), (valid.1 e hf).1 hy⟩,(valid.1 e hf).2⟩
      · intro K sub sz full
        exact valid.2 K (sub.trans (erase_subset _ _)) sz (fun e he => (mem_filter.mp (full he)).1))
  rw [Nat.le_div_iff_mul_le (by omega)]
  simpa [size] using count

theorem five : Bound V 5 7 := delete_bound (four (V:=V)) (by decide)
theorem six : Bound V 6 14 := delete_bound (five (V:=V)) (by decide)
#print axioms six
end Tetrahedron

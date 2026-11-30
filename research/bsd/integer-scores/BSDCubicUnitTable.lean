import BSDCubicUnitResidues

/-! The obstruction modulo eight for all coefficient and shift residues when
the norm of k+θ equals one. -/
namespace BSDCubicUnitTable
open BSDCubicUnitResidues

private def passes (A B k : ZMod 8) : Bool := decide (∀ a b c : ZMod 8, c₂ A B k a b c=0 →
    c₁ A B k a b c≠7 ∧ ((c₁ A B k a b c=0 ∨ c₁ A B k a b c=4) → 4*c₀ A B k a b c=0))

private theorem passes_iff (A B k : ZMod 8) : passes A B k=true ↔ Blocks A B k := by
  unfold passes Blocks; rw [decide_eq_true_eq]
  constructor
  · intro h a b c n z y
    obtain ⟨ne,ok⟩ := h a b c z
    have squares : ∀ v : ZMod 8, -v^2=7 ∨ ((-v^2=0 ∨ -v^2=4) ∧ 4*v=0) := by decide
    rcases squares n with h|⟨v,h⟩
    · exact (ne (y.trans h)).elim
    · exact ⟨ok (y ▸ v),h⟩
  · intro h a b c z
    constructor
    · intro h7
      have f := (h a b c 1 z (h7.trans (by decide))).2
      exact (by decide : 4*(1:ZMod 8)≠0) f
    · rintro (h0|h4)
      · exact (h a b c 0 z (h0.trans (by decide))).1
      · exact (h a b c 2 z (h4.trans (by decide))).1

/-- For each residue k, the bits of this mask indicate the passing residues A. -/
def mask (k : ZMod 8) : ℕ := ![236,221,153,102,206,221,153,102] (⟨k.val,k.val_lt⟩ : Fin 8)

private theorem row0 : ∀ a : ZMod 8, passes a (0^3+a*0-1) 0=(mask 0).testBit a.val := by decide +kernel
private theorem row1 : ∀ a : ZMod 8, passes a (1^3+a*1-1) 1=(mask 1).testBit a.val := by decide +kernel
private theorem row2 : ∀ a : ZMod 8, passes a (2^3+a*2-1) 2=(mask 2).testBit a.val := by decide +kernel
private theorem row3 : ∀ a : ZMod 8, passes a (3^3+a*3-1) 3=(mask 3).testBit a.val := by decide +kernel
private theorem row4 : ∀ a : ZMod 8, passes a (4^3+a*4-1) 4=(mask 4).testBit a.val := by decide +kernel
private theorem row5 : ∀ a : ZMod 8, passes a (5^3+a*5-1) 5=(mask 5).testBit a.val := by decide +kernel
private theorem row6 : ∀ a : ZMod 8, passes a (6^3+a*6-1) 6=(mask 6).testBit a.val := by decide +kernel
private theorem row7 : ∀ a : ZMod 8, passes a (7^3+a*7-1) 7=(mask 7).testBit a.val := by decide +kernel

theorem blocks_iff (a k : ZMod 8) :
    Blocks a (k^3+a*k-1) k ↔ (mask k).testBit a.val=true := by
  rw [←passes_iff]
  fin_cases k
  · exact (congrArg (·=true) (row0 a)).to_iff
  · exact (congrArg (·=true) (row1 a)).to_iff
  · exact (congrArg (·=true) (row2 a)).to_iff
  · exact (congrArg (·=true) (row3 a)).to_iff
  · exact (congrArg (·=true) (row4 a)).to_iff
  · exact (congrArg (·=true) (row5 a)).to_iff
  · exact (congrArg (·=true) (row6 a)).to_iff
  · exact (congrArg (·=true) (row7 a)).to_iff

end BSDCubicUnitTable

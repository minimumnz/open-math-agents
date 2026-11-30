import BSDUnaryThetaFourier

/-! Finite gluing indices for the two discriminant −23 binary lattices. -/
namespace BSDTheta23Gluing
noncomputable section
inductive Family | principal | other deriving DecidableEq

def width : Family → ℕ | .principal => 2 | .other => 4
def multiplier : Family → ℕ | .principal => 1 | .other => 9
private def inverseScale : Family → ℕ | .principal => 12 | .other => 16

instance (f : Family) : NeZero (width f) := ⟨by cases f <;> decide⟩
instance (f : Family) : NeZero (23*width f) := ⟨by cases f <;> decide⟩

def raw (f : Family) (j : Fin (width f)) (l : Fin 23) : ℕ :=
  23*j.val+width f*multiplier f*l.val

def index (f : Family) (j : Fin (width f)) (l : Fin 23) : Fin (23*width f) :=
  ⟨raw f j l%(23*width f),Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩

def label (f : Family) (y : Fin (23*width f)) : Fin 23 := ⟨inverseScale f*y.val%23,Nat.mod_lt _ (by decide)⟩

theorem residue (f : Family) (j : Fin (width f)) (l : Fin 23) :
    ((j.val+(index f j l).val:ℕ):ZMod (width f))=0 := by
  revert j l; cases f <;> decide +kernel

theorem label_index (f : Family) (j : Fin (width f)) (l : Fin 23) : label f (index f j l)=l := by
  revert j l; cases f <;> decide +kernel

theorem index_label (f : Family) (j : Fin (width f)) (y : Fin (23*width f))
    (h : ((j.val+y.val:ℕ):ZMod (width f))=0) : index f j (label f y)=y := by
  revert h y j; cases f <;> decide +kernel

theorem phase_index (f : Family) (j : Fin (width f)) (l : Fin 23) :
    ((multiplier f*(index f j l).val:ℕ):ZMod 23)=((2*l.val:ℕ):ZMod 23) := by
  revert j l; cases f <;> decide +kernel

theorem sum_fiber (f : Family) (j : Fin (width f)) (g : Fin (23*width f) → ℂ) :
    (∑ y : Fin (23*width f), if ((j.val+y.val:ℕ):ZMod (width f))=0 then g y else 0) =
    ∑ l : Fin 23, g (index f j l) := by
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij' (fun l _ ↦ index f j l) (fun y _ ↦ label f y)
  · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,residue f j l⟩
  · simp
  · intro l _; exact label_index f j l
  · intro y hy; exact index_label f j y (Finset.mem_filter.mp hy).2
  · simp

def series (f : Family) (l : Fin 23) (z : ℂ) :=
  ∑ j : Fin (width f), BSDUnaryThetaFourier.component (width f) j.val z*
    BSDUnaryThetaFourier.component (23*width f) (raw f j l) z

end
end BSDTheta23Gluing

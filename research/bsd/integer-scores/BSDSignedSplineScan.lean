import BSDSignedSplineMoment

/-! A single traversal checks all the signed interval floors and the endpoint
in the second-moment certificate. -/
namespace BSDSignedSplineScan
open BSDSignedSplineMoment BSDQuadraticSpline

def scan (P A B : ℕ) (a : ℕ → ℤ) : ℕ → Bounds × Bool
  | 0 => (⟨0,0,0,true⟩,true)
  | j+1 =>
    let (r,ok) := scan P A B a j
    (step P j (a j) r, ok && decide ((P:ℤ)*band A B j ≤ intervalFloor P j (a j) r))

theorem correct (P A B : ℕ) (a : ℕ → ℤ) (N : ℕ) :
    (scan P A B a N).1=run P a N ∧ ((scan P A B a N).2=true ↔ Floors P A B N a) := by
  induction N with
  | zero => simp [scan,run,Floors]
  | succ j ih =>
    simp only [scan,run,ih.1,Bool.and_eq_true_iff,decide_eq_true_eq,ih.2]
    refine ⟨trivial,?_⟩
    constructor
    · rintro ⟨old,now⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
      · exact eq ▸ now
      · exact old i lt
    · exact fun all ↦ ⟨fun i hi ↦ all i (by omega),all j (by omega)⟩

theorem congr (P A B : ℕ) {a b : ℕ → ℤ} {N : ℕ} (h : ∀ j<N, a j=b j) :
    scan P A B a N=scan P A B b N := by
  induction N with
  | zero => rfl
  | succ j ih => rw [scan,scan,ih (fun i hi ↦ h i (by omega)),h j (by omega)]

def accepts (P A B N : ℕ) (a : ℕ → ℤ) :=
  let (r,ok) := scan P A B a N
  ok && decide (2*max 0 (-r.linear)+max 0 (-r.mass)≤(P:ℤ))

theorem accepted {P A B N : ℕ} {a : ℕ → ℤ} (h : accepts P A B N a=true) :
    Floors P A B N a ∧ (let r := run P a N; 2*max 0 (-r.linear)+max 0 (-r.mass)≤(P:ℤ)) := by
  obtain ⟨state,floors⟩ := correct P A B a N
  change ((scan P A B a N).2 && _) = true at h
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨floors.mp v,state ▸ of_decide_eq_true w⟩

end BSDSignedSplineScan

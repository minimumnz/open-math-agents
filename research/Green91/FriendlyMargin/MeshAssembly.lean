import ReplayLeaf

namespace FriendlyGaussian
open Real Set

/-- A rational interval with a complete proof on some binary partition. -/
def CheckedRange (l u : ℚ) : Prop := ∃ mesh : Mesh, mesh.All outerTest l u

theorem checkedBox {l u : ℚ} (a b : ℕ)
    (h : Box.leafClaim l u (-(a:ℚ)/8192) (-(b:ℚ)/8192)) : CheckedRange l u := by
  refine ⟨.box a b,?_⟩
  change outerTest _ _ _ _
  unfold Box.leafClaim at h
  unfold outerTest
  simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h

theorem checkedBoxAt {l u v w : ℚ} (a b : ℕ) (hv : -(a:ℚ)/8192=v)
    (hw : -(b:ℚ)/8192=w) (h : Box.leafClaim l u v w) : CheckedRange l u := by
  apply checkedBox a b
  rwa [hv,hw]

theorem checkedSplit {l m u : ℚ} (h : (l+u)/2 = m)
    (left : CheckedRange l m) (right : CheckedRange m u) : CheckedRange l u := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  refine ⟨.split a b,?_⟩
  have mid : ((l:ℝ)+u)/2=(m:ℝ) := by exact_mod_cast h
  change a.All outerTest _ _ ∧ b.All outerTest _ _
  rw [mid]
  exact ⟨ha,hb⟩

theorem conclusion_of_checked_range (h : CheckedRange (1/1000) (49/100)) :
    ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v := by
  obtain ⟨mesh,hm⟩ := h
  have hmesh : mesh.All outerTest 0.001 0.49 := by
    convert hm using 1 <;> norm_num
  obtain ⟨c,hc,unique,win⟩ := critical_window critical_low_numeric critical_high_numeric
  exact ⟨c,hc,unique,fun _ hγ => variational_conclusion_of_mesh hmesh (win hγ)⟩

#print axioms conclusion_of_checked_range
end FriendlyGaussian

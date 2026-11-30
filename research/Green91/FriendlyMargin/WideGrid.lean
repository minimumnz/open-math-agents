import WideCentral
import Assumption

/-! # A finite curvature certificate on overlaps from 0.45 to 0.55 -/

namespace FriendlyGaussian.WideCentral
open Set Real Box

def tile (a d : ℚ) (i : ℕ) : Box := ⟨a+i*d,a+(i+1)*d⟩

theorem tile_cover {a d : ℚ} {x : ℝ} (n : ℕ) (pos : 0<n) (start : (a:ℝ)≤x)
    (finish : x≤(a:ℝ)+n*(d:ℝ)) : ∃ i : Fin n, (tile a d i).Holds x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases left : (a:ℝ)+n*(d:ℝ)≤x
    · refine ⟨⟨n,by omega⟩,?_,?_⟩
      · simpa [tile] using left
      · simpa [tile,Nat.cast_succ] using finish
    · have hn : 0<n := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst n; simp_all
      obtain ⟨i,cell⟩ := ih hn (le_of_not_ge left)
      exact ⟨i.castSucc,cell⟩

private def bTile (i : Nat) := tile 0.45 0.01 i
private def tTile (i : Nat) := tile 0.16 0.008 i

set_option maxHeartbeats 8000000 in
private theorem test_faces : ∀ i : Fin 10, validFaces (bTile i) := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem test_curves : ∀ i j : Fin 10, validCell (bTile i) (tTile j) := by decide +kernel

theorem wide_optimum {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    ∃ v, firstScore γ v=firstPeak γ ∧
      ∀ b∈Icc (0.45:ℝ) (1-0.45), ∀ x y, score γ b x y ≤ 4*firstPeak γ ∧
        (score γ b x y=4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) := by
  apply central_optimum (L := -0.48) (R := -0.41) (by norm_num) (by norm_num)
  · intro b hb
    obtain ⟨i,cell⟩ := tile_cover (a := 0.45) (d := 0.01) 10 (by decide)
      (by exact_mod_cast hb.1) (by push_cast; linarith [hb.2])
    exact faces_cell cell hb mem (test_faces i)
  · intro b hb x hx
    obtain ⟨i,cell⟩ := tile_cover (a := 0.45) (d := 0.01) 10 (by decide)
      (by exact_mod_cast hb.1) (by push_cast; linarith [hb.2])
    have g : γ∈Icc (0.24841950:ℝ) 0.24841960 := mem
    obtain ⟨j,t⟩ := tile_cover (x := -(γ+x)) (a := 0.16) (d := 0.008) 10 (by decide)
      (by push_cast; linarith [g.2,hx.2]) (by push_cast; linarith [g.1,hx.1])
    simpa only [neg_neg] using curvature_cell cell t (by linarith [g.2,hx.2]) hb (test_curves i j)

#print axioms wide_optimum
end FriendlyGaussian.WideCentral

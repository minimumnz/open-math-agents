import BSDThetaProducts
import BSDShortFrickeCriterion

/-! A four-term formula with the signed transformation required by the curve y²=x³−x+1. -/
namespace BSDLevel92Theta
open BSDBinaryTheta BSDThetaProducts BSDHalfMomentFrequency
open BSDShortFrickeCriterion BSDRankZeroIsogenyClass WeierstrassCurve
noncomputable section

def U : Form := ⟨2,1,3⟩
def V : Form := ⟨1,1,6⟩
def W : Form := ⟨4,2,6⟩
def Z : Form := ⟨1,0,23⟩

private def b₁ : Block := ⟨U,U,2,2⟩
private def b₂ : Block := ⟨U,W,2,1⟩
private def b₃ : Block := ⟨U,Z,2,1⟩
private def b₄ : Block := ⟨V,W,2,1⟩

/-- The normalization is four times the predicted elliptic coefficient. -/
def numerator (n : ℕ) := coeff b₁ n + coeff b₂ n - 3*coeff b₃ n - coeff b₄ n
def candidate (t : ℝ) := block 92 b₁ t + block 92 b₂ t - 3*block 92 b₃ t - block 92 b₄ t

private theorem fits : Fits 92 b₁ ∧ Fits 92 b₂ ∧ Fits 92 b₃ ∧ Fits 92 b₄ := by norm_num [Fits,Reduced,disc,b₁,b₂,b₃,b₄,U,V,W,Z]

theorem transform {t : ℝ} (ht : 0<t) : candidate (1/t) = -(t^2*candidate t) := by
  unfold candidate
  obtain ⟨a,b,c,d⟩ := fits
  rw [block_transform (by decide) _ a ht,block_transform (by decide) _ b ht,
    block_transform (by decide) _ c ht,block_transform (by decide) _ d ht]; ring

theorem expansion {t : ℝ} (ht : 0<t) :
    HasSum (fun n : ℕ ↦ (numerator n:ℝ)*Real.exp (-frequency 92*n*t)) (candidate t) := by
  obtain ⟨a,b,c,d⟩ := fits
  have H := (((block_expansion (by decide) _ a ht).add (block_expansion (by decide) _ b ht)).sub
    ((block_expansion (by decide) _ c ht).mul_left 3)).sub (block_expansion (by decide) _ d ht)
  apply H.congr_fun; intro n; unfold numerator; push_cast; ring

theorem weakBSD_of_counts (counts : ∀ n : ℕ, numerator n=4*(short (-1) 1).LFunction n) :
    Affine.NumberField.WeakBSD (short (-1) 1) := by
  apply of_fricke _ true 92 (by decide) BSDUnitSieveExamples.ranks_m1.2 BSDShortHalfMoments.positive_m1.1
  intro t ht
  have eq (u : ℝ) (hu : 0<u) : candidate u=4*∑' n : ℕ, ((short (-1) 1).LFunction n:ℝ)*Real.exp (-frequency 92*n*u) := by
    rw [←(expansion hu).tsum_eq,←tsum_mul_left]; apply tsum_congr; intro n; rw [counts]; push_cast; ring
  have H := transform ht
  rw [eq _ (one_div_pos.mpr ht),eq _ ht] at H
  simp only [ite_true,neg_one_mul]
  simp_rw [div_eq_mul_inv] at *
  simp only [one_mul] at H
  simpa only [one_mul,one_div,mul_one] using (show (∑' n : ℕ, ((short (-1) 1).LFunction n:ℝ)*Real.exp (-frequency 92*n*t⁻¹)) =
    -(t^2* ∑' n : ℕ, ((short (-1) 1).LFunction n:ℝ)*Real.exp (-frequency 92*n*t)) by linarith)

end
end BSDLevel92Theta

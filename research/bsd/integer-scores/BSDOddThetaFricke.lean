import BSDOddThetaCoefficients

/-! The two discriminant-23 theta functions give an integral odd-supported series
with exactly the weight-two negative Fricke transformation at level 92. -/
namespace BSDOddThetaFricke
open BSDBinaryTheta BSDBinaryRepresentations BSDBinaryDissection BSDThetaProducts BSDLevel92Theta
open BSDOddThetaCoefficients BSDHalfMomentFrequency BSDShortFrickeCriterion BSDRankZeroIsogenyClass WeierstrassCurve
open Finset.HasAntidiagonal
noncomputable section

def evaluate (u v u₂ v₂ u₄ v₄ : ℝ) :=
  (u-u₂-v₂+u₄)/2*(2*u₂-3*v₄) + (v-2*u₂+v₄)/2*(-u₂-v₂+3*u₄)

def theta (t : ℝ) := evaluate (series 92 U t) (series 92 V t) (series 92 (twice U) t)
  (series 92 (twice V) t) (series 92 (four U) t) (series 92 (four V) t)

private def Expansion (t : ℝ) (a : ℕ → ℤ) (s : ℝ) :=
  HasSum (fun n : ℕ ↦ (a n:ℝ)*Real.exp (-frequency 92*n*t)) s

private theorem prod_sum {t : ℝ} {a b : ℕ → ℤ} {x y : ℝ} (h : Expansion t a x) (g : Expansion t b y) :
    Expansion t (conv a b) (x*y) := by
  let u := fun n : ℕ ↦ (a n:ℝ)*Real.exp (-frequency 92*n*t)
  let v := fun n : ℕ ↦ (b n:ℝ)*Real.exp (-frequency 92*n*t)
  have sm : Summable (fun p : ℕ × ℕ ↦ u p.1*v p.2) :=
    summable_mul_of_summable_norm h.summable.abs g.summable.abs
  have H : HasSum (fun p : ℕ × ℕ ↦ u p.1*v p.2) (x*y) := h.mul g sm
  refine (H.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1+p.2)).congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun p : ℕ × ℕ ↦ p.1+p.2) ⁻¹' {n}) (fun p ↦ u p.1*v p.2),
    tsum_eq_sum (s:=antidiagonal n) (fun p hp ↦ ?_)]
  · unfold conv; push_cast; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p hp
    have e := mem_antidiagonal.mp hp
    rw [Set.indicator_of_mem (by simp [e] : p∈(fun q : ℕ × ℕ ↦ q.1+q.2) ⁻¹' {n})]
    dsimp [u,v]; rw [←e]; push_cast
    rw [show -frequency 92*((p.1:ℝ)+p.2)*t= -frequency 92*p.1*t+-frequency 92*p.2*t by ring,Real.exp_add]; ring
  · apply Set.indicator_of_notMem; simpa using hp

theorem expansion {t : ℝ} (ht : 0<t) : HasSum (fun n : ℕ ↦ (coefficient n:ℝ)*Real.exp (-frequency 92*n*t)) (theta t) := by
  have hu : Reduced U := by norm_num [Reduced,U]
  have hv : Reduced V := by norm_num [Reduced,V]
  have S {F : Form} (rf : Reduced F) := BSDBinaryRepresentations.expansion F rf (by decide : 0<92) ht
  have U₁ := S hu
  have V₁ := S hv
  have U₂ := S (reduced_dilate (by decide : 0<2) hu)
  have V₂ := S (reduced_dilate (by decide : 0<2) hv)
  have U₄ := S (reduced_dilate (by decide : 0<4) hu)
  have V₄ := S (reduced_dilate (by decide : 0<4) hv)
  have a : Expansion t (oddHalf U) ((series 92 U t-series 92 (twice U) t-series 92 (twice V) t+series 92 (four U) t)/2) := by
    apply ((((U₁.sub U₂).sub V₂).add U₄).div_const 2).congr_fun; intro n
    have e : (2:ℝ)*(oddHalf U n:ℝ) = r U n-r (twice U) n-r (twice V) n+r (four U) n := by exact_mod_cast (dissection n).1
    unfold r twice four at e; push_cast at e
    linear_combination (Real.exp (-frequency 92*n*t))/2 * e
  have b : Expansion t (oddHalf V) ((series 92 V t-2*series 92 (twice U) t+series 92 (four V) t)/2) := by
    apply (((V₁.sub (U₂.mul_left 2)).add V₄).div_const 2).congr_fun; intro n
    have e : (2:ℝ)*(oddHalf V n:ℝ) = r V n-2*r (twice U) n+r (four V) n := by exact_mod_cast (dissection n).2
    unfold r twice four at e; push_cast at e
    linear_combination (Real.exp (-frequency 92*n*t))/2 * e
  have c : Expansion t weightU (2*series 92 (twice U) t-3*series 92 (four V) t) := by
    apply ((U₂.mul_left 2).sub (V₄.mul_left 3)).congr_fun; intro n; unfold weightU r twice four; push_cast; ring
  have d : Expansion t weightV (-series 92 (twice U) t-series 92 (twice V) t+3*series 92 (four U) t) := by
    apply ((U₂.neg.sub V₂).add (U₄.mul_left 3)).congr_fun; intro n; unfold weightV r twice four; push_cast; ring
  apply ((prod_sum a c).add (prod_sum b d)).congr_fun; intro n; unfold coefficient; push_cast; ring

private theorem triple (F : Form) (rf : Reduced F) (disc23 : disc F=23) {t : ℝ} (ht : 0<t) :
    series 92 F (1/t)=2*t*series 92 (four F) t ∧
    series 92 (twice F) (1/t)=t*series 92 (twice F) t ∧
    series 92 (four F) (1/t)=t/2*series 92 F t := by
  have H := fun u (hu : 0<u) ↦ BSDBinaryTheta.transform (by decide : 0<92) F rf.1 (by norm_num : (0:ℝ)<2) (by rw [disc23]; norm_num) hu
  simp only [twice,four,series_dilate,Nat.cast_ofNat]
  constructor
  · convert H _ ht using 1; norm_num
  constructor
  · have e := H _ (by positivity : 0<t/2)
    convert e using 1 <;> norm_num <;> ring_nf
  · have e := H _ (by positivity : 0<t/4)
    convert e using 1 <;> norm_num <;> ring_nf

theorem inversion {t : ℝ} (ht : 0<t) : theta (1/t)= -(t^2*theta t) := by
  obtain ⟨a,b,c⟩ := triple U (by norm_num [U,Reduced]) (by decide) ht
  obtain ⟨d,e,f⟩ := triple V (by norm_num [V,Reduced]) (by decide) ht
  unfold theta; rw [a,b,c,d,e,f]; unfold evaluate; ring

theorem weakBSD_of_odd (counts : ∀ n : ℕ, Odd n → coefficient n=(short (-1) 1).LFunction n) :
    Affine.NumberField.WeakBSD (short (-1) 1) := by
  apply of_fricke _ true 92 (by decide) BSDUnitSieveExamples.ranks_m1.2 BSDShortHalfMoments.positive_m1.1
  have eq (n : ℕ) : coefficient n=(short (-1) 1).LFunction n := by
    rcases Nat.even_or_odd n with hn|hn
    · exact elliptic_even hn.two_dvd
    · exact counts _ hn
  intro t ht
  have H := inversion ht; rw [←(expansion (one_div_pos.mpr ht)).tsum_eq,←(expansion ht).tsum_eq] at H
  simpa only [eq,ite_true,neg_one_mul,div_eq_mul_inv,one_mul] using H

theorem weakBSD_of_remaining (counts : ∀ n : ℕ, 8<n → Odd n → coefficient n=(short (-1) 1).LFunction n) :
    Affine.NumberField.WeakBSD (short (-1) 1) := by
  apply weakBSD_of_odd; intro n hn
  by_cases h : n≤8
  · exact prefix_agrees h
  · exact counts _ (by omega) hn

end
end BSDOddThetaFricke

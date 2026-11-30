import BSDCuspTwist
import BSDCuspWords

/-! Central vanishing and analytic order at least two for the rational twists by 41 and 65. -/

namespace BSDCentralVanishing
noncomputable section
open BSDExplicitCusps BSDCuspTwist BSDPrimeAbel OMABL Complex Filter
open scoped Topology

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem vanish {ι : Type*} [Fintype ι] {N : ℕ} (hsq : Squarefree N) (ho : Odd N)
    (hr : N%8=1) (e : ι → Cusp) (w : ι → ℂ) (G : ℂ) (hG : G≠0)
    (hc : ∀ i, Good (e i)) (hzero : ∑ i, w i*value (e i)=0)
    (hB : ∀ z : ℂ, 0<z.im → (∑ i, w i*leadB_F leadB_c (z+((e i).point:ℂ)))=
      G*leadB_F (leadB_tw N) z) : leadB_omega (leadB_tw N) (scale N)=0 := by
  have hp := leadB_kappa_p_pos ho.pos
  have h2 := (leadB_tendsto_F_axis (leadB_tw_bound N) hp (leadB_kappa_p_sq ho.pos)
    (even_theta hsq ho (.inl hr))).const_mul G
  have h1 : Tendsto (fun t : ℝ ↦ ∑ i, w i*leadB_F leadB_c
      ((((e i).point:ℝ):ℂ)+(t:ℂ)*I)) (𝓝[>] 0) (𝓝 (∑ i, w i*((leadB_omega0:ℂ)*value (e i)))) :=
    tendsto_finsetSum _ fun i _ ↦ (hc i).1.const_mul _
  have he : (∑ i, w i*((leadB_omega0:ℂ)*value (e i)))=(leadB_omega0:ℂ)*(∑ i, w i*value (e i)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [he,hzero,mul_zero] at h1
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, (∑ i, w i*leadB_F leadB_c
      ((((e i).point:ℝ):ℂ)+(t:ℂ)*I)) = G*leadB_F (leadB_tw N) ((t:ℂ)*I) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have H := hB ((t:ℂ)*I) (by simpa using ht)
    simpa only [Complex.ofReal_ratCast,add_comm ((t:ℂ)*I)] using H
  have eqn := tendsto_nhds_unique (h1.congr' heq) h2
  exact ofReal_eq_zero.mp ((mul_eq_zero.mp eqn.symm).resolve_left hG)

private def e41 (a : Fin 41) := entry words41 a.val
private def e65 (x : Fin 5 × Fin 13) := entry words65 (x.1.val*13+x.2.val)

private theorem birch41 (z : ℂ) (hz : 0<z.im) :
    (∑ a : Fin 41, (legendreSym 41 a.val:ℂ)*leadB_F leadB_c (z+((e41 a).point:ℂ)))=
      leadB_G 41*leadB_F (leadB_tw 41) z := by
  simp only [e41,points41,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  have ht : twist 41 leadB_c = leadB_tw 41 := funext fun m ↦ (leadB_tw_eq (p:=41) (by decide) m).symm
  simpa only [Nat.cast_ofNat,ht] using birch 41 (by decide) leadB_c leadB_c_bound hz

private theorem birch65 (z : ℂ) (hz : 0<z.im) :
    (∑ x : Fin 5 × Fin 13, ((legendreSym 5 x.1.val*legendreSym 13 x.2.val:ℤ):ℂ)*
      leadB_F leadB_c (z+((e65 x).point:ℂ))) =
      (leadB_G 13*leadB_G 5)*leadB_F (leadB_tw 65) z := by
  simp only [Fintype.sum_prod_type,e65,points65,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_ofNat,Int.cast_mul,← add_assoc,mul_assoc,← Finset.mul_sum]
  have ht : twist 13 leadB_c = leadB_tw 13 := funext fun m ↦ (leadB_tw_eq (p:=13) (by decide) m).symm
  have hb (a : Fin 5) := birch 13 (by decide) leadB_c leadB_c_bound
    (z:=z+(a.val:ℂ)/5) (by simpa [Complex.div_im] using hz)
  simp only [Nat.cast_ofNat,ht] at hb
  simp_rw [hb]
  calc
    _ = leadB_G 13*(∑ a : Fin 5, (legendreSym 5 a.val:ℂ)*leadB_F (leadB_tw 13) (z+(a.val:ℂ)/5)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    _ = _ := by
      have H := birch 5 (by decide) _ (leadB_tw_bound 13) hz
      simp only [Nat.cast_ofNat,twist_5_13] at H
      rw [H]

theorem omega41 : leadB_omega (leadB_tw 41) (scale 41)=0 :=
  vanish (by decide +kernel) (by decide) (by decide) e41 (fun a ↦ (legendreSym 41 a.val:ℂ))
    _ (gauss_nonzero 41 (by decide)) (fun _ ↦ word_good _) sum41 birch41

theorem omega65 : leadB_omega (leadB_tw 65) (scale 65)=0 :=
  vanish (by decide +kernel) (by decide) (by decide) e65
    (fun x ↦ ((legendreSym 5 x.1.val*legendreSym 13 x.2.val:ℤ):ℂ))
    _ (mul_ne_zero (gauss_nonzero 13 (by decide)) (gauss_nonzero 5 (by decide)))
    (fun _ ↦ word_good _) (by simpa only [e65,Fintype.sum_prod_type] using sum65) birch65

theorem central_vanishing {N : ℕ} (hN : N=41 ∨ N=65) :
    canonical N 1=0 ∧ Differentiable ℂ (canonical N) ∧
    HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve N) (canonical N) ∧
    ∀ L, HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve N) L →
      ∃ k : ℕ, 2≤k ∧ Even k ∧ meromorphicOrderAt L 1=k := by
  rcases hN with rfl|rfl
  · exact order_lower (by decide +kernel) (by decide) (by decide) omega41
  · exact order_lower (by decide +kernel) (by decide) (by decide) omega65

end
end BSDCentralVanishing

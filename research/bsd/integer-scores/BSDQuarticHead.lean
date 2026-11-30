import BSDQuarticMellinKernel

/-! Seven lower steps for the first Fourier coefficient of the quartic moment. -/
namespace BSDQuarticHead
open BSDWeightedMellinBounds BSDQuarticMellinKernel Real
noncomputable section

private theorem threshold (j n : ℕ) (hn : 0<n) (he : (33/20:ℝ)^j≤n) {t : ℝ} (ht : (n:ℝ)<t) :
    (j:ℝ)^4/80≤quartic.val t := by
  have hhalf : Real.exp (1/2)≤33/20 := by
    have h2 : (Real.exp (1/2))^2=Real.exp 1 := by rw [←Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9]
  have hex : Real.exp ((j:ℝ)/2)≤(n:ℝ) := by
    rw [show (j:ℝ)/2=(j:ℝ)*(1/2) by ring,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hhalf j).trans he
  have hlog := ((Real.le_log_iff_exp_le (by exact_mod_cast hn)).mpr hex).trans
    (Real.log_le_log (by exact_mod_cast hn) ht.le)
  have hh := pow_le_pow_left₀ (by positivity : 0≤(j:ℝ)/2) hlog 4
  change _≤(Real.log t)^4/5; linarith

private def cells : Finset (ℕ × ℝ) :=
  {(1109,38416/80),(3019,27120/80),(4980,17985/80),(8217,21455/80),(13558,25345/80),(22371,29679/80),(36912,34481/80)}

private theorem steps_le (t : ℝ) (_ht : 1<t) :
    (∑ e∈cells, if (e.1:ℝ)<t then e.2 else 0)≤quartic.val t := by
  classical
  norm_num [cells,Finset.sum_insert]
  by_cases h21 : 36912<t
  · have h := threshold 21 36912 (by decide) (by norm_num) h21
    norm_num at h
    simp only [if_pos (show (1109:ℝ)<t by linarith), if_pos (show (3019:ℝ)<t by linarith), if_pos (show (4980:ℝ)<t by linarith), if_pos (show (8217:ℝ)<t by linarith), if_pos (show (13558:ℝ)<t by linarith), if_pos (show (22371:ℝ)<t by linarith), if_pos h21]
    linarith
  by_cases h20 : 22371<t
  · have h := threshold 20 22371 (by decide) (by norm_num) h20
    norm_num at h
    simp only [if_pos (show (1109:ℝ)<t by linarith), if_pos (show (3019:ℝ)<t by linarith), if_pos (show (4980:ℝ)<t by linarith), if_pos (show (8217:ℝ)<t by linarith), if_pos (show (13558:ℝ)<t by linarith), if_pos h20, if_neg h21]
    linarith
  by_cases h19 : 13558<t
  · have h := threshold 19 13558 (by decide) (by norm_num) h19
    norm_num at h
    simp only [if_pos (show (1109:ℝ)<t by linarith), if_pos (show (3019:ℝ)<t by linarith), if_pos (show (4980:ℝ)<t by linarith), if_pos (show (8217:ℝ)<t by linarith), if_pos h19, if_neg h20, if_neg h21]
    linarith
  by_cases h18 : 8217<t
  · have h := threshold 18 8217 (by decide) (by norm_num) h18
    norm_num at h
    simp only [if_pos (show (1109:ℝ)<t by linarith), if_pos (show (3019:ℝ)<t by linarith), if_pos (show (4980:ℝ)<t by linarith), if_pos h18, if_neg h19, if_neg h20, if_neg h21]
    linarith
  by_cases h17 : 4980<t
  · have h := threshold 17 4980 (by decide) (by norm_num) h17
    norm_num at h
    simp only [if_pos (show (1109:ℝ)<t by linarith), if_pos (show (3019:ℝ)<t by linarith), if_pos h17, if_neg h18, if_neg h19, if_neg h20, if_neg h21]
    linarith
  by_cases h16 : 3019<t
  · have h := threshold 16 3019 (by decide) (by norm_num) h16
    norm_num at h
    simp only [if_pos (show (1109:ℝ)<t by linarith), if_pos h16, if_neg h17, if_neg h18, if_neg h19, if_neg h20, if_neg h21]
    linarith
  by_cases h14 : 1109<t
  · have h := threshold 14 1109 (by decide) (by norm_num) h14
    norm_num at h
    simp only [if_pos h14, if_neg h16, if_neg h17, if_neg h18, if_neg h19, if_neg h20, if_neg h21]
    linarith
  simp only [if_neg h14, if_neg h16, if_neg h17, if_neg h18, if_neg h19, if_neg h20, if_neg h21, add_zero]
  exact quartic.nonneg t

private theorem exp_lower {a : ℝ} (hu : a≤1/18630) (n : ℕ) (hn : n≤40000) :
    (1-(n:ℝ)/(18630*128))^128≤Real.exp (-a)^n := by
  have hpos : (0:ℝ)≤1-(n:ℝ)/(18630*128) := by
    have : (n:ℝ)≤40000 := by exact_mod_cast hn
    linarith
  have hh : 1-(n:ℝ)/(18630*128)≤Real.exp (-a*n/128) := by
    have h := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)
    linarith [Real.add_one_le_exp (-a*n/128)]
  have H := pow_le_pow_left₀ hpos hh 128
  apply H.trans_eq
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
  congr 1; push_cast; ring

theorem term {a : ℝ} (ha : 0<a) (hu : a≤1/18630) : 1400/a ≤ J quartic a := by
  have h := steps quartic ha cells (by
    intro e he; simp only [cells,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) steps_le
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ ha.le
  norm_num [cells,Finset.sum_insert]
  have cert : (1400:ℚ)≤(38416/80)*(1-1109/(18630*128))^128 +
    (27120/80)*(1-3019/(18630*128))^128 +
    (17985/80)*(1-4980/(18630*128))^128 +
    (21455/80)*(1-8217/(18630*128))^128 +
    (25345/80)*(1-13558/(18630*128))^128 +
    (29679/80)*(1-22371/(18630*128))^128 +
    (34481/80)*(1-36912/(18630*128))^128 := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr cert
  push_cast at hc
  have h14 := exp_lower hu 1109 (by decide)
  have h16 := exp_lower hu 3019 (by decide)
  have h17 := exp_lower hu 4980 (by decide)
  have h18 := exp_lower hu 8217 (by decide)
  have h19 := exp_lower hu 13558 (by decide)
  have h20 := exp_lower hu 22371 (by decide)
  have h21 := exp_lower hu 36912 (by decide)
  linarith only [hc,h14,h16,h17,h18,h19,h20,h21]

end
end BSDQuarticHead

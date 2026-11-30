import BSDReflectedCusps

/-! The Hecke distribution relation for the normalized primitive at any rational cusp. -/
namespace BSDHeckeCusps
noncomputable section
open BSDReflectedCusps OMABL Complex Filter
open scoped Topology

theorem distribution {p : ℕ} [hp : Fact p.Prime] (h3 : p%4=3) (r : ℚ) :
    (∑ a : ZMod p, value (r+(a.val:ℚ)/p))= -value ((p:ℚ)^2*r) := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.out.ne_zero
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.out.pos
  have H₁ := tendsto_finsetSum (Finset.range p) (fun (a:ℕ) _ ↦ (good (r+(a:ℚ)/p)).1)
  have H₂ := ((good ((p:ℚ)^2*r)).1.comp (leadB_tendsto_mul_pos (a:=(p:ℝ)^2) (by positivity))).neg
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∑ a ∈ Finset.range p, leadB_F leadB_c ((((r+(a:ℚ)/p:ℚ):ℝ):ℂ)+(t:ℂ)*I))=
      -leadB_F leadB_c (((((p:ℚ)^2*r:ℚ):ℝ):ℂ)+((((p:ℝ)^2*t):ℝ):ℂ)*I) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0<t := ht
    let z := (p:ℂ)*((r:ℂ)+(t:ℂ)*I)
    have hz : 0<z.im := by simpa [z] using mul_pos hp' hpos
    have H := leadB_hecke hp.out h3 hz
    have l (a : ℕ) : (z+(a:ℂ))/p=((((r+(a:ℚ)/p:ℚ):ℝ):ℂ)+(t:ℂ)*I) := by
      dsimp [z]; push_cast; field_simp; ring
    have rr : (p:ℂ)*z=(((((p:ℚ)^2*r:ℚ):ℝ):ℂ)+((((p:ℝ)^2*t):ℝ):ℂ)*I) := by
      dsimp [z]; push_cast; ring
    simpa only [l,rr] using H
  have heq := tendsto_nhds_unique (H₁.congr' he) H₂
  rw [← Finset.mul_sum,← mul_neg] at heq
  have hh := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr leadB_omega0_pos.ne') heq
  rw [← leadB_sum_range_zmod]
  convert hh using 1
  apply Finset.sum_congr rfl; intro a ha
  simp [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

theorem congr_num {n : ℕ} (hn : n≠0) (a b : ℤ) (h : (a:ZMod n)=b) (r : ℚ) :
    value (r+(a:ℚ)/n)=value (r+(b:ℚ)/n) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp h
  have hb : (b:ℚ)=(a:ℚ)+(n:ℚ)*k := by exact_mod_cast (by linarith : b=a+(n:ℤ)*k)
  rw [hb,show r+((a:ℚ)+n*k)/n=(r+a/n)+(k:ℚ) by field_simp [show (n:ℚ)≠0 by exact_mod_cast hn]; ring,periodic]

end
end BSDHeckeCusps

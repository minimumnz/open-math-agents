import BSDCuspTwist
import BSDReflectedCusps

/-! Relate the double character sum of actual rational cusp values to a central L-value. -/
namespace BSDDoubleBirch
noncomputable section
open OMABL BSDCuspTwist BSDPrimeAbel BSDReflectedCusps Complex Filter
open scoped Topology

theorem twist_tw {p : ℕ} [Fact p.Prime] (hp : Odd p) (q : ℕ) :
    twist p (leadB_tw q)=leadB_tw (p*q) := by
  funext m
  by_cases hm : m%4=1
  · have h := jacobiSym.quadratic_reciprocity_one_mod_four hm hp
    unfold twist leadB_tw OMATW.twCoeff
    rw [jacobiSym.legendreSym.to_jacobiSym,h,Nat.cast_mul,jacobiSym.mul_left]
    push_cast; ring
  · have hz := OMARN.leadN_twCoeff_supp 1 (Or.inl rfl) (q:ℤ) hm
    have hz' := OMARN.leadN_twCoeff_supp 1 (Or.inl rfl) ((p*q:ℕ):ℤ) hm
    unfold twist leadB_tw; rw [hz,mul_zero]; exact hz'.symm

theorem birch_pair {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hp : p≠2) (hq : q≠2)
    (z : ℂ) (hz : 0<z.im) :
    (∑ a : Fin p, ∑ b : Fin q, ((legendreSym p a.val*legendreSym q b.val:ℤ):ℂ)*
      leadB_F leadB_c (z+(((a.val:ℚ)/p+(b.val:ℚ)/q:ℚ):ℂ)))=
    (leadB_G q*leadB_G p)*leadB_F (leadB_tw (p*q)) z := by
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Int.cast_mul,← add_assoc,mul_assoc,← Finset.mul_sum]
  have htw : twist q leadB_c=leadB_tw q := funext fun m ↦ (leadB_tw_eq (p:=q) hq m).symm
  have hb (a : Fin p) := birch q hq leadB_c leadB_c_bound (z:=z+(a.val:ℂ)/p)
    (by simpa [Complex.div_natCast_im] using hz)
  simp only [htw] at hb
  simp_rw [hb]
  calc
    _ = leadB_G q*(∑ a : Fin p, (legendreSym p a.val:ℂ)*leadB_F (leadB_tw q) (z+(a.val:ℂ)/p)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    _ = _ := by rw [birch p hp _ (leadB_tw_bound q) hz,twist_tw (ip.out.odd_of_ne_two hp)]

theorem nonvanishing_of_sum {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime]
    (hp : p≠2) (hq : q≠2) (hsq : Squarefree (p*q)) (h8 : (p*q)%8=1)
    (hnz : (∑ a : Fin p, ∑ b : Fin q, (legendreSym p a.val*legendreSym q b.val)*
      reInt ((a.val:ℚ)/p+(b.val:ℚ)/q))≠0) : canonical (p*q) 1≠0 := by
  have ho := (ip.out.odd_of_ne_two hp).mul (iq.out.odd_of_ne_two hq)
  rw [central_eq_omega hsq ho (.inl h8)]
  intro homega
  let φ (a : Fin p) (b : Fin q) := (a.val:ℚ)/p+(b.val:ℚ)/q
  let w (a : Fin p) (b : Fin q) := legendreSym p a.val*legendreSym q b.val
  have h₁ := tendsto_finsetSum Finset.univ fun (a:Fin p) _ ↦ tendsto_finsetSum Finset.univ
    fun (b:Fin q) _ ↦ (good (φ a b)).1.const_mul (w a b:ℂ)
  have h₂ := (leadB_tendsto_F_axis (leadB_tw_bound (p*q)) (leadB_kappa_p_pos ho.pos)
    (leadB_kappa_p_sq ho.pos) (even_theta hsq ho (.inl h8))).const_mul (leadB_G q*leadB_G p)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∑ a, ∑ b, (w a b:ℂ)*leadB_F leadB_c ((((φ a b:ℚ):ℝ):ℂ)+(t:ℂ)*I))=
        (leadB_G q*leadB_G p)*leadB_F (leadB_tw (p*q)) ((t:ℂ)*I) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [w,φ,Complex.ofReal_ratCast,add_comm ((t:ℂ)*I)] using
      birch_pair hp hq ((t:ℂ)*I) (by simpa using ht)
  have H := tendsto_nhds_unique (h₁.congr' he) h₂
  rw [show ((leadB_omega (leadB_tw (p*q)) (Real.pi / ((p*q:ℕ)*Real.sqrt 8)):ℝ):ℂ)=0 by exact homega,mul_zero] at H
  have heq : (∑ a, ∑ b, (w a b:ℂ)*((leadB_omega0:ℂ)*value (φ a b)))=
      (leadB_omega0:ℂ)*(∑ a, ∑ b, (w a b:ℂ)*value (φ a b)) := by
    simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; ring
  rw [heq] at H
  have Hz := (mul_eq_zero.mp H).resolve_left (Complex.ofReal_ne_zero.mpr leadB_omega0_pos.ne')
  have Hr := congrArg Complex.re Hz
  simp only [re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,re_value,zero_re] at Hr
  apply hnz
  exact_mod_cast Hr
end
end BSDDoubleBirch

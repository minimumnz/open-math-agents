import BSDHeckeCusps

/-! The Hecke distribution for all odd primes, including primes split in the CM field. -/
namespace BSDSplitHecke
open OMABL OMACM8 Complex Filter BSDReflectedCusps
open scoped Topology

private theorem coeff_sq {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (k : ℕ) :
    cmTw (p*(p*k))=cmTw p*cmTw (p*k)-(p:ℤ)*cmTw k := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp [cmTw_zero]
  obtain ⟨e,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
  have hc (i : ℕ) := Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr hn)
  rw [show p*(p^e*n)=p^(e+1)*n by ring,show p*(p^(e+1)*n)=p^(e+2)*n by ring,
    cmTw_mul (hc _),cmTw_mul (hc _),cmTw_mul (hc _),cmTw_prime_pow hp hp2]; ring

theorem hecke {p : ℕ} (hp : p.Prime) (hp2 : p≠2) {z : ℂ} (hz : 0<z.im) :
    ∑ a ∈ Finset.range p, leadB_F leadB_c ((z+(a:ℂ))/p) =
      (cmTw p:ℂ)*leadB_F leadB_c z-leadB_F leadB_c ((p:ℂ)*z) := by
  have hn : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  have hpz : 0<((p:ℂ)*z).im := by simpa using mul_pos (show (0:ℝ)<p by exact_mod_cast hp.pos) hz
  let term (w : ℂ) (j : ℕ) := (leadB_c j:ℂ)/(j:ℂ)*leadB_e j w
  let prev (j : ℕ) := if p∣j then term ((p:ℂ)*z) (j/p) else 0
  have inj : Function.Injective (fun j : ℕ ↦ p*j) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
  have P : HasSum prev (leadB_F leadB_c ((p:ℂ)*z)) := by
    apply (inj.hasSum_iff ?_).mp
    · simpa [Function.comp_def,prev,Nat.mul_div_cancel_left _ hp.pos,term,leadB_F] using
        (leadB_summable_F leadB_c_bound hpz).hasSum
    · intro j h; change (if p∣j then _ else _) = 0
      rw [if_neg (fun ⟨k,hk⟩ ↦ h ⟨k,hk.symm⟩)]
  have S := (((leadB_summable_F leadB_c_bound hz).hasSum).mul_left (cmTw p:ℂ)).sub P
  change HasSum (fun j ↦ (cmTw p:ℂ)*term z j-prev j)
    ((cmTw p:ℂ)*leadB_F leadB_c z-leadB_F leadB_c ((p:ℂ)*z)) at S
  rw [← S.tsum_eq]
  unfold leadB_F
  rw [← Summable.tsum_finsetSum (fun a _ ↦ leadB_summable_F leadB_c_bound (leadB_im_div_nat hp.pos hz a))]
  have filter (m : ℕ) : (∑ a ∈ Finset.range p,
      (leadB_c m:ℂ)/m*leadB_e m ((z+(a:ℂ))/p)) =
      (leadB_c m:ℂ)/m*leadB_e m (z/p)*(if p∣m then (p:ℂ) else 0) := by
    rw [← leadB_sum_e hp.pos m,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; rw [add_div,leadB_e_add]; ring
  simp only [filter]
  rw [← inj.tsum_eq (f:=fun m : ℕ ↦ (leadB_c m:ℂ)/m*leadB_e m (z/p)*(if p∣m then (p:ℂ) else 0))
    (by intro j hj; by_contra hh; exact hj (by dsimp only; rw [if_neg (fun ⟨k,hk⟩ ↦ hh ⟨k,hk.symm⟩),mul_zero]))]
  apply tsum_congr; intro j
  simp only [dvd_mul_right,if_true,Nat.cast_mul]
  have he : leadB_e (p*j) (z/p)=leadB_e j z := by unfold leadB_e; congr 1; push_cast; field_simp
  rw [he]
  by_cases hd : p∣j
  · obtain ⟨k,rfl⟩ := hd
    simp only [prev,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos]
    rcases Nat.eq_zero_or_pos k with rfl|hpos
    · simp [term]
    have hk : (k:ℂ)≠0 := by exact_mod_cast hpos.ne'
    have ee : leadB_e (p*k) z=leadB_e k ((p:ℂ)*z) := by unfold leadB_e; push_cast; ring_nf
    dsimp only [term,leadB_c]
    rw [coeff_sq hp hp2,ee]
    push_cast; field_simp
  · simp only [prev,if_neg hd,sub_zero]
    dsimp only [term,leadB_c]
    rw [cmTw_mul (hp.coprime_iff_not_dvd.mpr hd)]
    push_cast; field_simp

theorem distribution {p : ℕ} [ip : Fact p.Prime] (hp2 : p≠2) (r : ℚ) :
    (∑ a : ZMod p, value (r+(a.val:ℚ)/p)) =
      (cmTw p:ℂ)*value ((p:ℚ)*r)-value ((p:ℚ)^2*r) := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast ip.out.ne_zero
  have hp' : (0:ℝ)<p := by exact_mod_cast ip.out.pos
  have H₁ := tendsto_finsetSum (Finset.range p) (fun (a:ℕ) _ ↦ (good (r+(a:ℚ)/p)).1)
  have H₂ := (((good ((p:ℚ)*r)).1.comp (leadB_tendsto_mul_pos (a:=(p:ℝ)) hp')).const_mul
    (cmTw p:ℂ)).sub ((good ((p:ℚ)^2*r)).1.comp (leadB_tendsto_mul_pos (a:=(p:ℝ)^2) (by positivity)))
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∑ a ∈ Finset.range p, leadB_F leadB_c ((((r+(a:ℚ)/p:ℚ):ℝ):ℂ)+(t:ℂ)*I)) =
        (cmTw p:ℂ)*leadB_F leadB_c (((((p:ℚ)*r:ℚ):ℝ):ℂ)+(((p:ℝ)*t):ℝ)*I)-
          leadB_F leadB_c (((((p:ℚ)^2*r:ℚ):ℝ):ℂ)+((((p:ℝ)^2*t):ℝ):ℂ)*I) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0<t := ht
    let z := (p:ℂ)*((r:ℂ)+(t:ℂ)*I)
    have hz : 0<z.im := by simpa [z] using mul_pos hp' hpos
    have l (a : ℕ) : (z+(a:ℂ))/p=((((r+(a:ℚ)/p:ℚ):ℝ):ℂ)+(t:ℂ)*I) := by
      dsimp [z]; push_cast; field_simp; ring
    have hm : z=(((((p:ℚ)*r:ℚ):ℝ):ℂ)+(((p:ℝ)*t):ℝ)*I) := by dsimp [z]; push_cast; ring
    have rr : (p:ℂ)*z=(((((p:ℚ)^2*r:ℚ):ℝ):ℂ)+((((p:ℝ)^2*t):ℝ):ℂ)*I) := by dsimp [z]; push_cast; ring
    have H := hecke ip.out hp2 hz
    simp only [l,rr] at H
    rwa [hm] at H
  have heq := tendsto_nhds_unique (H₁.congr' he) H₂
  rw [← Finset.mul_sum,show (cmTw p:ℂ)*(leadB_omega0*value ((p:ℚ)*r))-
    leadB_omega0*value ((p:ℚ)^2*r)=(leadB_omega0:ℂ)*((cmTw p:ℂ)*value ((p:ℚ)*r)-value ((p:ℚ)^2*r)) by ring] at heq
  have hh := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr leadB_omega0_pos.ne') heq
  rw [← leadB_sum_range_zmod]
  convert hh using 1
  apply Finset.sum_congr rfl; intro a ha
  simp [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

end BSDSplitHecke

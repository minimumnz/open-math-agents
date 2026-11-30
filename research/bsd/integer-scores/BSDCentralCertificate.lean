import BSDPrimeDescent

/-! An integer certificate for nonvanishing of the central L-value of prime CM twists. -/

namespace BSDCentralCertificate

open BSDRankSampling

/-- Restrict the Gaussian sum to the box of side 2√n+1. -/
def gaussianCoeff (n : ℕ) : ℤ :=
  let B := Finset.Icc (-(n.sqrt:ℤ)) (n.sqrt:ℤ)
  ∑ v ∈ (B ×ˢ B).filter (fun v : ℤ × ℤ ↦
    v.1^2+v.2^2=n ∧ v.1%4=1 ∧ v.2%2=0), v.1

theorem gaussianCoeff_eq (n : ℕ) : gaussianCoeff n=OMACM.cmCoeff n := by
  rw [show OMACM.cmCoeff n = ∑ v ∈ OMACM2.cm2Ib_fiber n, v.1 by rfl]
  unfold gaussianCoeff
  dsimp only
  apply Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext v
  rw [OMACM2.cm2Ib_mem_fiber]
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have bound (a : ℤ) (ha : a^2 ≤ n) : -(n.sqrt:ℤ) ≤ a ∧ a ≤ n.sqrt := by
      have hn : a.natAbs^2 ≤ n := by exact_mod_cast (show (a.natAbs:ℤ)^2 ≤ (n:ℤ) by simpa using ha)
      have := Nat.le_sqrt.mpr (by simpa [pow_two] using hn)
      omega
    exact ⟨⟨bound _ (by nlinarith [sq_nonneg v.2,h.1]),bound _ (by nlinarith [sq_nonneg v.1,h.1])⟩,h⟩

/-- Euler's criterion evaluates the prime character without factoring the coefficient index. -/
def primeCharacter (p n : ℕ) : ℤ :=
  if n%p=0 then 0 else if n^(p/2)%p=1 then 1 else -1

theorem primeCharacter_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    letI : Fact p.Prime := ⟨hp⟩
    primeCharacter p n = legendreSym p n := by
  have : Fact p.Prime := ⟨hp⟩
  unfold primeCharacter
  by_cases hz : n%p=0
  · rw [if_pos hz]; symm; apply (legendreSym.eq_zero_iff p _).mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
  rw [if_neg hz]
  have h0 : (n : ZMod p) ≠ 0 := fun h ↦ hz (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have he : (n:ZMod p)^(p/2)=1 ↔ n^(p/2)%p=1 := by
    rw [← Nat.cast_pow]
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hp.one_lt] using (ZMod.natCast_eq_natCast_iff' (n^(p/2)) 1 p)
  by_cases h : n^(p/2)%p=1
  · rw [if_pos h]; symm; exact (legendreSym.eq_one_iff' p h0).mpr ((ZMod.euler_criterion p h0).mpr (he.mpr h))
  · rw [if_neg h]; symm; exact (legendreSym.eq_neg_one_iff' p).mpr
      (fun hs ↦ h (he.mp ((ZMod.euler_criterion p h0).mp hs)))

def twistCoeff (p n : ℕ) : ℤ :=
  if n%4=1 then primeCharacter p n * (OMACM8.chi8Z n * gaussianCoeff n) else 0

theorem twistCoeff_eq {p : ℕ} (hp : p.Prime) (ho : Odd p) (n : ℕ) :
    twistCoeff p n=OMATW.twCoeff 1 p n := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hn : n%4=1
  · simp only [twistCoeff,if_pos hn,primeCharacter_eq hp,gaussianCoeff_eq,OMATW.twCoeff]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hn,← jacobiSym.legendreSym.to_jacobiSym]
    congr 1
  · rw [twistCoeff,if_neg hn]
    exact_mod_cast (OMARN.leadN_twCoeff_supp 1 (Or.inl rfl) (p:ℤ) hn).symm

/-- Interval Horner evaluation. Each step rounds down. The terminal value
bounds the whole infinite tail after removal of its common power. -/
def lowerHorner (c : ℕ → ℤ) (S : ℕ) (lo hi : ℚ) (n : ℕ) : ℕ → ℤ
  | 0 => ⌊-(3*(S:ℚ))/(1-hi)⌋
  | k+1 =>
    let b := lowerHorner c S lo hi (n+1) k
    ⌊(S:ℚ)*c n/n + min (lo*b) (hi*b)⌋

theorem lowerHorner_sound {c : ℕ → ℤ} (hc : ∀ n : ℕ, |c n| ≤ 3*n)
    (S : ℕ) (lo hi : ℚ) {x : ℝ} (hx0 : 0 ≤ x) (hl : (lo:ℝ) ≤ x) (hu : x ≤ (hi:ℝ))
    (hhi : (hi:ℝ) < 1) (n k : ℕ) :
    (lowerHorner c S lo hi n k:ℝ) ≤
      S*∑' j : ℕ, ((c (n+j):ℝ)/(n+j:ℕ))*x^j := by
  let a (m : ℕ) : ℝ := (c m:ℝ)/m
  have hbound (m : ℕ) : |a m| ≤ 3 := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [a]
    · have hm' : (0:ℝ) < m := by exact_mod_cast hm
      dsimp only [a]
      rw [abs_div,abs_of_pos hm',div_le_iff₀ hm']
      exact_mod_cast hc m
  have hs (n : ℕ) : Summable (fun j : ℕ ↦ a (n+j)*x^j) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hx0 (hu.trans_lt hhi)).mul_left 3)
      (fun j ↦ by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx0 _)]; gcongr; exact hbound _)
  have hfloor (q : ℚ) : (⌊q⌋:ℝ) ≤ (q:ℝ) := by exact_mod_cast Int.floor_le q
  change _ ≤ S*∑' j : ℕ, a (n+j)*x^j
  induction k generalizing n with
  | zero =>
    have hb : -(3*(1-x)⁻¹) ≤ ∑' j : ℕ, a (n+j)*x^j := by
      apply hasSum_le _ (((hasSum_geometric_of_lt_one hx0 (hu.trans_lt hhi)).mul_left 3).neg) (hs n).hasSum
      intro j
      have hh := (abs_le.mp (hbound (n+j))).1
      nlinarith [mul_nonneg (by linarith : 0 ≤ a (n+j)+3) (pow_nonneg hx0 j)]
    apply (hfloor _).trans
    push_cast
    have hS : (0:ℝ) ≤ S := by positivity
    have hi1 : 0 < 1-(hi:ℝ) := by linarith
    have hx1 : 0 < 1-x := by linarith
    have hine : (1-x)⁻¹ ≤ (1-(hi:ℝ))⁻¹ := by gcongr
    rw [div_eq_mul_inv]
    nlinarith [mul_nonneg hS (sub_nonneg.mpr hb),mul_nonneg hS (sub_nonneg.mpr hine)]
  | succ k ih =>
    let b := lowerHorner c S lo hi (n+1) k
    have hb : min ((lo:ℝ)*b) ((hi:ℝ)*b) ≤ x*b := by
      by_cases h : 0 ≤ (b:ℝ)
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl h)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu (le_of_not_ge h))
    have he : (∑' j : ℕ, a (n+j)*x^j) = a n+x*(∑' j : ℕ, a ((n+1)+j)*x^j) := by
      rw [(hs n).tsum_eq_zero_add,← tsum_mul_left]
      simp only [Nat.add_zero,pow_zero,mul_one]
      congr 1; apply tsum_congr; intro j
      rw [show n+(j+1)=n+1+j by omega,pow_succ]; ring
    rw [he]
    apply (hfloor ((S:ℚ)*c n/n + min (lo*b) (hi*b))).trans
    push_cast
    dsimp only [a] at *
    have hh := mul_le_mul_of_nonneg_left (ih (n+1)) hx0
    dsimp only [b] at hb ⊢
    calc
      _ ≤ (S:ℝ)*c n/n + x*((S:ℝ)*∑' j : ℕ, (c (n+1+j):ℝ)/(n+1+j:ℕ)*x^j) :=
        add_le_add_right (hb.trans hh) _
      _ = _ := by ring

def lowerWeight (p : ℕ) : ℚ := 1-9/(8*(p:ℚ))

def upperWeight (p : ℕ) : ℚ := 10*p/(10*(p:ℚ)+11)

theorem scale_lower {p : ℕ} (hp : 0<p) : (11/10:ℝ)/p ≤ Real.pi/(p*Real.sqrt 8) := by
  have hpos : (0:ℝ)<p := by exact_mod_cast hp
  rw [div_le_div_iff₀ hpos (by positivity)]
  have hh : (11/10:ℝ)*Real.sqrt 8 ≤ Real.pi := by linarith [OMARN.leadN_sqrt8_lt,Real.pi_gt_d2]
  nlinarith [mul_le_mul_of_nonneg_right hh hpos.le]

theorem bounds_weight {p : ℕ} (hp : 0<p) :
    (lowerWeight p:ℝ) ≤ Real.exp (-(Real.pi/(p*Real.sqrt 8))) ∧
    Real.exp (-(Real.pi/(p*Real.sqrt 8))) ≤ (upperWeight p:ℝ) ∧ (upperWeight p:ℝ)<1 := by
  have hpos : (0:ℝ)<p := by exact_mod_cast hp
  have hl := scale_lower hp
  have hu : Real.pi/(p*Real.sqrt 8) ≤ (9/8:ℝ)/p := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    have hh : Real.pi ≤ (9/8:ℝ)*Real.sqrt 8 := by linarith [OMARN.leadN_sqrt8_gt,Real.pi_lt_d2]
    nlinarith [mul_le_mul_of_nonneg_right hh hpos.le]
  have hlo : (lowerWeight p:ℝ)=1-(9/8:ℝ)/p := by unfold lowerWeight; push_cast; ring
  have hhi : (upperWeight p:ℝ)=(1+(11/10:ℝ)/p)⁻¹ := by
    unfold upperWeight; push_cast; field_simp
  rw [hlo,hhi]
  constructor
  · linarith [Real.add_one_le_exp (-(Real.pi/(p*Real.sqrt 8)))]
  constructor
  · rw [Real.exp_neg]
    apply inv_anti₀ (by positivity)
    linarith [Real.add_one_le_exp (Real.pi/(p*Real.sqrt 8))]
  · apply inv_lt_one_of_one_lt₀
    have h : 0 < (11/10:ℝ)/p := by positivity
    linarith

/-- A finite integer calculation implies weak BSD on every prime twist
p = 3 modulo 8 for which its lower bound is strictly positive. -/
theorem weakBSD_of_certificate {p : ℕ} (hp : p.Prime) (hr : p%8=3) (S M : ℕ)
    (hnum : 0 < lowerHorner (twistCoeff p) S (lowerWeight p) (upperWeight p) 0 M) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve p) := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  let κ := Real.pi / ((p:ℝ)*Real.sqrt 8)
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hk : 0<κ := by dsimp [κ]; positivity
  let x := Real.exp (-κ)
  have hbase : ∀ m : ℕ, |OMATW.baseCoeff 1 m| ≤ 3*m := by
    intro m; change |OMACM8.cmTw m| ≤ 3*m; exact OMACM8.abs_cmTw_le m
  have hc (n : ℕ) : |twistCoeff p n| ≤ 3*n := by
    rw [twistCoeff_eq hp ho]
    exact_mod_cast OMARN.leadN_twCoeff_bound 1 (p:ℤ) hbase n
  obtain ⟨hl,hu,h1⟩ := bounds_weight hp.pos
  have H := lowerHorner_sound hc S (lowerWeight p) (upperWeight p) (x:=x)
    (Real.exp_pos _).le hl hu h1 0 M
  have hpos : 0 < ∑' j : ℕ, (twistCoeff p j:ℝ)/j*x^j := by
    simp only [zero_add] at H
    have hmul := lt_of_lt_of_le (show (0:ℝ) < (lowerHorner (twistCoeff p) S (lowerWeight p) (upperWeight p) 0 M:ℝ) by exact_mod_cast hnum) H
    exact (pos_of_mul_pos_right hmul (by positivity : (0:ℝ) ≤ S))
  have han := OMARN.leadN_twist_order_zero 1 (by decide) (p:ℤ) (Int.squarefree_natCast.mpr hp.squarefree)
    (by exact_mod_cast ho) hbase κ hk (fun t ht ↦ by
      rw [OMARN.theta_fe_odd p hp.squarefree ho ht,if_pos (Or.inr hr),one_mul]) (by
        apply hpos.trans_eq
        apply tsum_congr
        intro j
        rw [twistCoeff_eq hp ho]
        dsimp only [x]
        rw [← Real.exp_nat_mul]
        rw [show (j:ℝ)*(-κ) = -κ*j by ring]; ring)
  obtain ⟨L,_,hL,horder⟩ := han
  have hcurve : OMATW.ETw 1 (p:ℤ)=congruentCurve p := by simp [OMATW.ETw,congruentCurve]
  rw [hcurve] at hL
  exact ⟨L,hL,by rw [horder,BSDPrimeDescent.rank_zero_prime_three hp hr]; rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every prime parameter up to 100 in the residue class 3 modulo 8. -/
theorem weakBSD_prime_three_le_100 {p : ℕ} (hp : p.Prime) (hr : p%8=3) (h100 : p ≤ 100) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve p) := by
  have cover : ∀ q : Fin 101, (q:ℕ).Prime → (q:ℕ)%8=3 →
      (q:ℕ)=3 ∨ (q:ℕ)=11 ∨ (q:ℕ)=19 ∨ (q:ℕ)=43 ∨ (q:ℕ)=59 ∨ (q:ℕ)=67 ∨ (q:ℕ)=83 := by decide +kernel
  have hm := cover ⟨p,by omega⟩ hp hr
  change p=3 ∨ p=11 ∨ p=19 ∨ p=43 ∨ p=59 ∨ p=67 ∨ p=83 at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact weakBSD_of_certificate hp hr 1000000 11 (by decide +kernel)
  · exact weakBSD_of_certificate hp hr 1000000 51 (by decide +kernel)
  · exact weakBSD_of_certificate hp hr 1000000 96 (by decide +kernel)
  · exact weakBSD_of_certificate hp hr 1000000 171 (by decide +kernel)
  · exact weakBSD_of_certificate hp hr 1000000 376 (by decide +kernel)
  · exact weakBSD_of_certificate hp hr 1000000 441 (by decide +kernel)
  · exact weakBSD_of_certificate hp hr 1000000 566 (by decide +kernel)

end BSDCentralCertificate

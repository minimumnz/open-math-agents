import BSDCongruentSampling
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Finite Euler data and rational rank on congruent-number curves. -/

namespace BSDLocalPrefixes

open BSDRankSampling WeierstrassCurve.Affine

theorem score_congr_prefix {a b : ℕ → ℤ} {m : ℕ}
    (h : ∀ n, 0 < n → n ≤ 16^m → a n = b n) (c : ℕ) :
    score a m c = score b m c := by
  unfold score
  apply Finset.sum_congr rfl
  intro j hj
  rw [h (j+1) (by omega) (Finset.mem_range.mp hj)]

/-- Infinitely many prime parameters 7 mod 8 reproduce any prescribed prefix of
the actual Hasse-Weil coefficients of y²=x³−x. -/
theorem prime_twists_same_prefix (B H : ℕ) :
    ∃ p > H, p.Prime ∧ p % 8 = 7 ∧ ∀ n, 0 < n → n ≤ B →
      (congruentCurve p).LFunction n = OMACM8.E1.LFunction n := by
  let M := 8*B.factorial
  have hM : M ≠ 0 := by dsimp [M]; positivity
  obtain ⟨p,hp,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq H (a := -1) hM ⟨-1,0,by ring⟩
  have hneg : -(p:ℤ) ≡ 1 [ZMOD (M:ℤ)] := by simpa using hmod.neg
  have h8 : (p:ℤ) ≡ -1 [ZMOD 8] := Int.ModEq.of_dvd (by dsimp [M]; exact dvd_mul_right _ _) hmod
  have hp8 : p%8=7 := by change (p:ℤ)%8=(-1:ℤ)%8 at h8; omega
  have hsq : Squarefree (-(p:ℤ)) := fun z hz ↦ (Int.squarefree_natCast.mpr hprime.squarefree) z (dvd_neg.mp hz)
  have ho : Odd (-(p:ℤ)) := by grind
  refine ⟨p,hp,hprime,hp8,?_⟩
  intro n hn hnB
  have hW : congruentCurve p = OMATW.ETw 1 (-(p:ℤ)) := by simp [congruentCurve,OMATW.ETw]
  rw [hW,OMATW.LFunction_ETw 1 (by decide) _ hsq ho,OMACM8.LFunction_E1_eq]
  have hd : (n:ℤ) ∣ (M:ℤ) := by
    exact_mod_cast dvd_mul_of_dvd_right (Nat.dvd_factorial hn hnB) 8
  have hj := jacobiSym.mod_left' (Int.ModEq.of_dvd hd hneg)
  simp [OMATW.twCoeff,OMATW.baseCoeff,hj,jacobiSym.one_left]

private theorem norm_sq (q : ℚ) : padicNorm 2 (q^2) = (padicNorm 2 q)^2 := by
  simp [pow_two]

/-- A rational affine point with even denominator in its x-coordinate gives positive rank. -/
theorem positive_rank_of_large_x (d : ℤ) (hd : d ≠ 0) (x y : ℚ)
    (he : (OMATW.ETw 1 d).Equation x y) (hx : 1 < padicNorm 2 x) :
    0 < Module.finrank ℤ (OMATW.ETw 1 d).Point := by
  classical
  let W := OMATW.ETw 1 d
  let : W.IsElliptic := OMATW.tw4A2_isElliptic _ (by simp [hd])
  by_contra! hr
  let : Module.Finite ℤ W.Point :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  let : Finite W.Point := Module.finite_of_fg_torsion _
    (Module.finrank_eq_zero_iff_isTorsion.mp (Nat.eq_zero_of_le_zero hr))
  obtain ⟨Q,hQ⟩ := Finite.exists_max (fun P : W.Point ↦ padicNorm 2 (P.xRep 0))
  have hi : 1 < padicNorm 2 (Q.xRep 0) := hx.trans_le (hQ (Point.mk he))
  cases Q with
  | zero => norm_num [Point.xRep] at hi
  | some a b h =>
    change 1 < padicNorm 2 a at hi
    have hdN : padicNorm 2 (d:ℚ) ≤ 1 := padicNorm.of_int _
    have hdpos := padicNorm.nonneg (p:=2) (d:ℚ)
    have ha : padicNorm 2 ((d:ℚ)^2) < padicNorm 2 (a^2) := by
      rw [norm_sq,norm_sq]
      nlinarith [sq_nonneg (padicNorm 2 a-1), mul_nonneg hdpos (sub_nonneg.mpr hdN)]
    have hp : padicNorm 2 (a^2+(d:ℚ)^2) = (padicNorm 2 a)^2 := by
      rw [padicNorm.add_eq_max_of_ne ha.ne',max_eq_left ha.le,norm_sq]
    have hm : padicNorm 2 (a^2-(d:ℚ)^2) = (padicNorm 2 a)^2 := by
      rw [sub_eq_add_neg,padicNorm.add_eq_max_of_ne (by simpa using ha.ne'),
        padicNorm.neg,max_eq_left ha.le,norm_sq]
    have hb : b ≠ W.negY a b := by
      intro hneg
      have hb0 : b=0 := by
        have : b = -b := by simpa [W,OMATW.ETw,WeierstrassCurve.Affine.negY] using hneg
        linarith
      have heq := (W.equation_iff a b).mp h.1
      have hp0 : a*(a^2-(d:ℚ)^2)=0 := by
        simp [W,hb0] at heq
        linear_combination -heq
      rcases mul_eq_zero.mp hp0 with hh | hh
      · norm_num [hh] at hi
      · rw [hh,padicNorm.zero] at hm; nlinarith [sq_nonneg (padicNorm 2 a-1)]
    have hf : ((Point.some a b h + Point.some a b h).xRep 0) =
        (a^2+(d:ℚ)^2)^2/(4*a*(a^2-(d:ℚ)^2)) := by
      rw [Point.xRep_add_self_of_Y_ne h hb]
      dsimp [W,OMATW.ETw,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      push_cast
      congr 1 <;> ring
    have h4 : padicNorm 2 (4:ℚ)=1/4 := by
      rw [show (4:ℚ)=2^2 by norm_num,norm_sq]
      have htwo : padicNorm 2 (2:ℚ) = (2:ℚ)⁻¹ := padicNorm.padicNorm_p (by decide : 1 < 2)
      rw [htwo]; norm_num
    have hmax := hQ (Point.some a b h + Point.some a b h)
    change padicNorm 2 _ ≤ padicNorm 2 a at hmax
    rw [hf,padicNorm.div,norm_sq,hp,padicNorm.mul,padicNorm.mul,h4,hm] at hmax
    have hn : padicNorm 2 a ≠ 0 := by linarith
    field_simp [hn] at hmax; nlinarith [padicNorm.nonneg (p:=2) a,
      pow_pos (by linarith : 0 < padicNorm 2 a) 3]

/-- For **every** cutoff a positive-rank squarefree congruent-number curve has
the same coefficients as the rank-zero curve through that cutoff. Its parameter
can be taken arbitrarily large. The point here is given by a formula. -/
theorem positive_rank_seven_same_prefix (B H : ℕ) :
    ∃ N > H, Squarefree N ∧ N % 8 = 7 ∧ 0 < Module.finrank ℤ (congruentCurve N).Point ∧
      ∀ n, 0 < n → n ≤ B → (congruentCurve N).LFunction n = OMACM8.E1.LFunction n := by
  let u := 2*(max B H).factorial
  have hu : 2 ≤ u := by dsimp [u]; have := Nat.factorial_pos (max B H); omega
  have hu4 : 1 < u^4 := one_lt_pow₀ (by omega) (by decide)
  obtain ⟨N,k,hN,hk,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (n := u^4-1) (by omega)
  let d := -(N:ℤ)
  have hd : d ≠ 0 := by dsimp [d]; omega
  have hed : (k:ℤ)^2*d = 1-(u:ℤ)^4 := by
    have hnat : k^2*N+1=u^4 := by omega
    have hi : (k:ℤ)^2*N+1=(u:ℤ)^4 := by exact_mod_cast hnat
    dsimp [d]; linarith
  have hu2 : 2 ∣ u := dvd_mul_right _ _
  have hdo : Odd d := by
    have : Odd ((k:ℤ)^2*d) := by
      rw [hed]
      apply Odd.sub_even odd_one
      exact ((even_iff_two_dvd.mpr (show (2:ℤ) ∣ (u:ℤ) by exact_mod_cast hu2))).pow_of_ne_zero (by decide)
    exact (Int.odd_mul.mp this).2
  have hW : congruentCurve N = OMATW.ETw 1 d := by simp [congruentCurve,OMATW.ETw,d]
  have hr : 0 < Module.finrank ℤ (congruentCurve N).Point := by
    rw [hW]
    let x := (d:ℚ)/(u:ℚ)^2
    let y := (d:ℚ)^2*k/(u:ℚ)^3
    have hu0 : (u:ℚ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
    have heq : (OMATW.ETw 1 d).Equation x y := by
      have hh : (k:ℚ)^2*(d:ℚ) = 1-(u:ℚ)^4 := by exact_mod_cast hed
      simp [WeierstrassCurve.Affine.equation_iff,OMATW.ETw,x,y]
      field_simp [hu0]
      linear_combination hh
    apply positive_rank_of_large_x d hd x y heq
    have hud := (padicNorm.nat_lt_one_iff (p:=2) u).mpr hu2
    have hdu := (padicNorm.int_eq_one_iff (p:=2) d).mpr (by simpa [← even_iff_two_dvd] using Int.not_even_iff_odd.mpr hdo)
    have huN := (padicNorm.nonzero (p:=2) hu0)
    have hpos : 0 < padicNorm 2 (u:ℚ) := (padicNorm.nonneg _).lt_of_ne' huN
    dsimp [x]
    rw [padicNorm.div,norm_sq,hdu,lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hpos (sub_pos.mpr hud)]
  have hN1 : N ≠ 1 := by
    rintro rfl
    have hbase : congruentCurve 1 = OMACM8.E1 := by norm_num [congruentCurve,OMACM8.E1]
    rw [hbase,OMACM8.finrank_point_E1] at hr
    omega
  have hdvu (n : ℕ) (hn : 0<n) (h : n ≤ max B H) : n ∣ u :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hn h) 2
  have hlarge : N > H := by
    by_contra! h
    have hn : N ∣ u := hdvu N hN (h.trans (le_max_right _ _))
    have hpow : N ∣ u^4 := hn.trans (dvd_pow_self _ (by decide : 4 ≠ 0))
    have hdvd : N ∣ u^4-1 := he ▸ dvd_mul_left _ _
    have h1 : N ∣ 1 := by
      have := Nat.dvd_sub hpow hdvd
      rwa [show u^4-(u^4-1)=1 by omega] at this
    exact hN1 (Nat.eq_one_of_dvd_one h1)
  have hres : (k : ZMod 8)^2 * (N : ZMod 8) + 1 = 0 := by
    have hnat : k^2*N+1=u^4 := by omega
    have hcast := congrArg (fun t : ℕ ↦ (t : ZMod 8)) hnat
    push_cast at hcast
    rw [hcast]
    dsimp [u]
    push_cast
    rw [mul_pow, show (2 : ZMod 8)^4 = 0 by decide, zero_mul]
  have hseven : N % 8 = 7 := by
    have aux : ∀ a b : ZMod 8, a^2*b+1=0 → b=7 := by decide +kernel
    exact (ZMod.natCast_eq_natCast_iff N 7 8).mp (aux _ _ hres)
  refine ⟨N,hlarge,hs,hseven,hr,?_⟩
  intro n hn hnB
  have hn0 : (n:ℤ) ∣ (u:ℤ) := by exact_mod_cast hdvu n hn (hnB.trans (le_max_left _ _))
  have mm : (k:ℤ)^2*d ≡ 1 [ZMOD n] := by
    rw [hed,Int.modEq_iff_dvd]
    rw [show (1:ℤ)-(1-(u:ℤ)^4)=(u:ℤ)^4 by ring]
    exact hn0.trans (dvd_pow_self (u:ℤ) (by decide : 4 ≠ 0))
  have hj := jacobiSym.mod_left' mm
  rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.one_left] at hj
  have hsym : jacobiSym d n = 1 := by
    rcases jacobiSym.trichotomy (k:ℤ) n with h|h|h <;> simp_all
  have hsD : Squarefree d := fun z hz ↦ (Int.squarefree_natCast.mpr hs) z (dvd_neg.mp hz)
  rw [hW,OMATW.LFunction_ETw 1 (by decide) d hsD hdo,OMACM8.LFunction_E1_eq]
  simp [OMATW.twCoeff,OMATW.baseCoeff,hsym]

theorem positive_rank_same_prefix (B H : ℕ) :
    ∃ N > H, Squarefree N ∧ 0 < Module.finrank ℤ (congruentCurve N).Point ∧
      ∀ n, 0 < n → n ≤ B → (congruentCurve N).LFunction n = OMACM8.E1.LFunction n := by
  obtain ⟨N,hN,hs,_,hr,he⟩ := positive_rank_seven_same_prefix B H
  exact ⟨N,hN,hs,hr,he⟩

/-- These same finite-prefix copies have a rational point of infinite order and
a zero at the center of their entire L-function. -/
theorem positive_rank_central_zero_same_prefix (B H : ℕ) :
    ∃ N > H, Squarefree N ∧ 0 < Module.finrank ℤ (congruentCurve N).Point ∧
      (∀ n, 0 < n → n ≤ B → (congruentCurve N).LFunction n = OMACM8.E1.LFunction n) ∧
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        HasseWeil.HasMeromorphicContinuation (congruentCurve N) L ∧ L 1 = 0 := by
  obtain ⟨N,hN,hs,hseven,hr,he⟩ := positive_rank_seven_same_prefix B H
  exact ⟨N,hN,hs,hr,he,OMARN.congruentNumber_L_one_eq_zero N hs (Or.inr (Or.inr hseven))⟩

open OMACM8 in
/-- A nonzero central value for the base curve using the team's CM theta series. -/
theorem base_central_nonzero :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation E1 L ∧ L 1 ≠ 0 := by
  obtain ⟨L,hd,he,hn⟩ := exists_entire_of_theta_fe_even (fun n : ℕ ↦ ((cmTw n : ℤ) : ℝ))
    (Real.pi / Real.sqrt 8) (by positivity) (real_bound abs_cmTw_le)
    (fun t ht ↦ thetaTw_functional_equation ht) tsum_cmTw_pos
    (real_summable fun s hs ↦ lseriesSummable_cmTw hs)
  refine ⟨L,hd,⟨fun s ↦ (hd.analyticAt s).meromorphicAt,fun s hs ↦ ?_⟩,hn⟩
  rw [he s hs]
  change LSeries _ s = LSeries ((↑) ∘ E1.LFunction) s
  congr 1
  funext n
  simp [LFunction_E1_eq]

/-- Arbitrarily long finite coefficient data at E1 fail to certify even
nonvanishing of the central value uniformly among squarefree twists. -/
theorem no_central_nonvanishing_certificate_at_E1 :
    ¬ ∃ B : ℕ, ∀ N : ℕ, Squarefree N →
      (∀ n, 0<n → n≤B → (congruentCurve N).LFunction n = OMACM8.E1.LFunction n) →
      ∀ L : ℂ → ℂ, Differentiable ℂ L → HasseWeil.HasMeromorphicContinuation (congruentCurve N) L →
        L 1 ≠ 0 := by
  rintro ⟨B,h⟩
  obtain ⟨N,_,hs,_,he,L,hd,hL,hz⟩ := positive_rank_central_zero_same_prefix B 0
  exact h N hs he L hd hL hz

private theorem positive_rank_from_fraction (N : ℕ) (hN : N ≠ 0)
    (a : ℤ) (b : ℕ) (ha : ¬(2 : ℤ) ∣ a) (hb : 2 ∣ b) (hb0 : b ≠ 0) (y : ℚ)
    (hP : (congruentCurve N).Equation ((a : ℚ)/b) y) :
    0 < Module.finrank ℤ (congruentCurve N).Point := by
  have hW : congruentCurve N = OMATW.ETw 1 (N : ℤ) := by simp [congruentCurve,OMATW.ETw]
  rw [hW] at hP ⊢
  apply positive_rank_of_large_x _ (by exact_mod_cast hN) _ _ hP
  have hpos : 0 < padicNorm 2 (b : ℚ) :=
    (padicNorm.nonneg _).lt_of_ne' (padicNorm.nonzero (p:=2) (by exact_mod_cast hb0))
  rw [padicNorm.div,(padicNorm.int_eq_one_iff (p:=2) a).mpr ha,lt_div_iff₀ hpos,one_mul]
  exact (padicNorm.nat_lt_one_iff (p:=2) b).mpr hb

/-- The lower rank bounds for the team's three simple-zero examples. -/
theorem positive_rank_C5_C6_C7 :
    0 < Module.finrank ℤ (congruentCurve 5).Point ∧
    0 < Module.finrank ℤ (congruentCurve 6).Point ∧
    0 < Module.finrank ℤ (congruentCurve 7).Point := by
  refine ⟨positive_rank_from_fraction 5 (by decide) 25 4 (by decide) (by decide) (by decide) (75/8) ?_,
    positive_rank_from_fraction 6 (by decide) 25 4 (by decide) (by decide) (by decide) (35/8) ?_,
    positive_rank_from_fraction 7 (by decide) (-63) 16 (by decide) (by decide) (by decide) (735/64) ?_⟩ <;>
    norm_num [congruentCurve,WeierstrassCurve.Affine.equation_iff]

/-- Even when all the scores in a finite block are known exactly, both the
rank-zero base and an arbitrarily large positive-rank parameter reproduce them. -/
theorem positive_rank_same_scores (K H : ℕ) :
    ∃ N > H, Squarefree N ∧ 0 < Module.finrank ℤ (congruentCurve N).Point ∧
      ∀ m ≤ K, ∀ c : ℕ, score (congruentCurve N).LFunction m c = score OMACM8.E1.LFunction m c := by
  obtain ⟨N,hN,hs,hr,he⟩ := positive_rank_same_prefix (16^K) H
  refine ⟨N,hN,hs,hr,fun m hm c ↦ score_congr_prefix (fun n hn h ↦ ?_) c⟩
  exact he n hn (h.trans (Nat.pow_le_pow_right (by decide) hm))

/-- No finite prefix identifies the rank of y²=x³−x uniformly among the
squarefree congruent-number curves. -/
theorem no_rank_certificate_at_E1 :
    ¬ ∃ B : ℕ, ∀ N : ℕ, Squarefree N →
      (∀ n, 0<n → n≤B → (congruentCurve N).LFunction n = OMACM8.E1.LFunction n) →
      Module.finrank ℤ (congruentCurve N).Point = Module.finrank ℤ OMACM8.E1.Point := by
  rintro ⟨B,h⟩
  obtain ⟨N,_,hs,hr,he⟩ := positive_rank_same_prefix B 0
  rw [h N hs he,OMACM8.finrank_point_E1] at hr
  omega

end BSDLocalPrefixes

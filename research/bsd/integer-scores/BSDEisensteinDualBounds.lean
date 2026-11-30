import BSDEisensteinPoisson

/-! Linear coefficient bounds for the dual theta series, with a constant obtained from the finite weight table. -/
namespace BSDEisensteinDualBounds
open BSDMordellPrior OMAF36 BSDEisensteinRectangular BSDEisensteinPoisson
noncomputable section

def mass (N : ℕ) (ψ : Weight) : ℝ :=
  ∑ r ∈ Finset.Ico (0:ℤ) N, ∑ s ∈ Finset.Ico (0:ℤ) N, |(ψ r s:ℝ)|

theorem transform_bound (N : ℕ) (ψ : Weight) (k l : ℤ) :
    |OMARN.leadN_T N ψ k l| ≤ mass N ψ := by
  unfold OMARN.leadN_T mass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro r _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro s _
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (Real.abs_sin_le_one _)
    (abs_nonneg _) (Real.abs_cos_le_one _))

private theorem shell_card (m : ℕ) : (leadF_Q m).card ≤ 2*(2*Nat.sqrt m+1) := by
  have h := Finset.card_le_card_of_injOn (s := leadF_Q m)
    (t := Finset.Icc (-(Nat.sqrt m:ℤ)) (Nat.sqrt m) ×ˢ Finset.range 2)
    (fun w : Pair ↦ (w.1, if 0 ≤ w.2 then 0 else 1))
    (by
      intro w hw
      have hn := leadF_mem_Q.mp hw
      have hb := leadF_natAbs_le (a:=w.1) (m:=m) (by nlinarith [sq_nonneg w.2])
      simp only [Finset.coe_product,Set.mem_prod,Finset.mem_coe,Finset.mem_Icc,Finset.mem_range]
      exact ⟨by omega,by split_ifs <;> decide⟩)
    (by
      intro u hu v hv he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      have hU := leadF_mem_Q.mp hu
      have hV := leadF_mem_Q.mp hv
      rw [h1] at hU
      have hs : u.2^2=v.2^2 := by linarith
      refine Prod.ext h1 ?_
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
      · exact hh
      · split_ifs at h2 <;> omega)
  rw [Finset.card_product,Int.card_Icc,Finset.card_range] at h
  omega

private theorem shell_bound (m : ℕ) (W : ℝ) (hW : 0≤W) (F : Pair → ℝ)
    (hF : ∀ w ∈ leadF_Q m, |F w|≤W*(Nat.sqrt m:ℝ)) :
    |∑ w ∈ leadF_Q m, F w| ≤ (6*W)*m := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hterm := Finset.sum_le_sum hF
  have hc := Nat.mul_le_mul_right (Nat.sqrt m) (shell_card m)
  have hcm : (leadF_Q m).card * Nat.sqrt m ≤ 6*m := by
    nlinarith only [hc,Nat.sqrt_le m,Nat.sqrt_le_self m]
  have hz : ((leadF_Q m).card:ℝ) * (Nat.sqrt m:ℝ) ≤ 6*(m:ℝ) := by exact_mod_cast hcm
  rw [Finset.sum_const,nsmul_eq_mul] at hterm
  exact hterm.trans (by nlinarith [mul_le_mul_of_nonneg_left hz hW])

theorem raw_bound (N : ℕ) (ψ : Weight) (m : ℕ) :
    |rawDual N ψ m| ≤ (6*mass N ψ)*m := by
  have hm : 0 ≤ mass N ψ := by unfold mass; positivity
  apply shell_bound m _ hm
  intro w hw
  have h := leadF_mem_Q.mp hw
  have hc := leadF_natAbs_le (a:=w.2) (m:=m) (by nlinarith [sq_nonneg w.1,sq_nonneg w.2])
  have hv : |(w.2:ℝ)|≤(Nat.sqrt m:ℝ) := by
    rw [←Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast hc
  rw [abs_mul]; exact mul_le_mul (transform_bound ..) hv (abs_nonneg _) hm

theorem primal_bound {M : ℕ} {a b : Weight} (hM : 0<M) (ha : OMATW.IsPeriodic2 M a)
    (hb : OMATW.IsPeriodic2 M b) (m : ℕ) :
    |(OMAJ0.leadE_latticeCoeff a b m : ℝ)| ≤ (8*mass (2*M) (rectangular a b))*m := by
  let N := 2*M
  let ψ := rectangular a b
  have hn : 0<N := by dsimp [N]; omega
  have hm : 0≤ mass N ψ := by unfold mass; positivity
  have hp := periodic ha hb
  have hw (x y : ℤ) : |(ψ x y:ℝ)|≤ mass N ψ := by
    have hxy := OMATW.tw4TG1_periodic_emod hp x y
    change ψ (x%N) (y%N) = ψ x y at hxy
    rw [←hxy]
    exact (Finset.single_le_sum (fun k _ ↦ abs_nonneg ((ψ (x%N) k):ℝ))
      (OMATW.tw4TG1_emod_mem hn y)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg (fun k _ ↦ abs_nonneg ((ψ i k):ℝ)))
        (OMATW.tw4TG1_emod_mem hn x))
  have h := shell_bound (4*m) (mass N ψ) hm (fun w ↦ (ψ w.1 w.2:ℝ)*w.1) (by
    intro w hw'
    have he := leadF_mem_Q.mp hw'
    have hc := leadF_natAbs_le (a:=w.1) (m:=4*m) (by nlinarith [sq_nonneg w.2])
    have hv : |(w.1:ℝ)|≤(Nat.sqrt (4*m):ℝ) := by
      rw [←Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast hc
    rw [abs_mul]; exact mul_le_mul (hw ..) hv (abs_nonneg _) hm)
  have hf := congrArg (Int.cast : ℤ → ℝ) (rectangular_four a b m)
  unfold leadF_lat at hf
  push_cast at hf h
  change (∑ w ∈ leadF_Q (4*m), (ψ w.1 w.2:ℝ)*w.1) = _ at hf
  rw [hf,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)] at h
  change _ ≤ (8*mass N ψ)*m
  linarith

theorem dual_bound (M : ℕ) (a b : Weight) (m : ℕ) : |dual M a b m| ≤
    (multiplier (2*M)*6*mass (2*M) (rectangular a b))*m := by
  have hp : 0 ≤ multiplier (2*M) := by unfold multiplier; positivity
  rw [dual,abs_mul,abs_of_nonneg hp]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left (raw_bound (2*M) (rectangular a b) m) hp
       _ = _ := by ring

end
end BSDEisensteinDualBounds

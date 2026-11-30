import BSDLogKernelLower
import BSDHasseCoefficients

/-! Finite positivity certificates for central half-Mellin sums of rational curves. -/
namespace BSDHalfMomentCertificate
open BSDWeightedMellinBounds BSDFermatFirstMomentBound WeierstrassCurve
noncomputable section

/-- Central-value and logarithmic kernels, scaled by a positive power of the frequency. -/
def kernel (logarithmic : Bool) (c : ℝ) (n : ℕ) : ℝ :=
  if logarithmic then c^2 * J W (c*n) else Real.exp (-c)^n/n

def moment (E : WeierstrassCurve ℚ) (logarithmic : Bool) (c : ℝ) :=
  ∑' n : ℕ, (E.LFunction n : ℝ) * kernel logarithmic c n

private theorem kernel_bounds (j : Bool) {c : ℝ} (hc : 0<c) {n : ℕ} (hn : 0<n) :
    (if j then c*Real.exp (-c)^n/(n*(c*n+1)) else Real.exp (-c)^n/n) ≤ kernel j c n ∧
    kernel j c n ≤ (if j then Real.exp (-c)^n/(n:ℝ)^2 else Real.exp (-c)^n/n) := by
  cases j with
  | false => simp [kernel]
  | true =>
    simp only [if_true,kernel]
    have hnr : 0<(n:ℝ) := by exact_mod_cast hn
    have hpos := mul_pos hc hnr
    have eq : Real.exp (-(c*n)) = Real.exp (-c)^n := by rw [←Real.exp_nat_mul]; congr 1; ring
    have lo := mul_le_mul_of_nonneg_left (BSDLogKernelLower.lower hpos) (sq_nonneg c)
    have hi := mul_le_mul_of_nonneg_left (upper W hpos) (sq_nonneg c)
    rw [eq] at lo hi
    constructor
    · calc
        _ = c^2 * (Real.exp (-c)^n / (c*n*(c*n+1))) := by field_simp
        _ ≤ _ := lo
    · calc
        _ ≤ _ := hi
        _ = _ := by field_simp

def term {S : Type*} [Field S] [LinearOrder S] [IsStrictOrderedRing S]
    (j : Bool) (lo hi ql qu : S) (a : ℤ) (n : ℕ) : S :=
  if 0≤a then (a:S)*(if j then lo*ql^n/(n*(hi*n+1)) else ql^n/n)
  else (a:S)*(if j then qu^n/(n:S)^2 else qu^n/n)

private theorem term_lower (j : Bool) {lo hi ql qu c : ℝ} (hl : 0<lo) (hlc : lo≤c) (hch : c≤hi)
    (hq : 0≤ql) (hql : ql≤Real.exp (-c)) (hqu : Real.exp (-c)≤qu)
    (a : ℤ) {n : ℕ} (hn : 0<n) : term j lo hi ql qu a n ≤ a * kernel j c n := by
  have hc := hl.trans_le hlc
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨left,right⟩ := kernel_bounds j hc hn
  unfold term
  by_cases h : 0≤a
  · rw [if_pos h]
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast h)
    apply le_trans _ left
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> gcongr
  · rw [if_neg h]
    apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast (by omega : a≤0))
    apply le_trans right _
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> gcongr

private def tailFactor (j : Bool) : ℚ := if j then 2/9 else 2

private theorem tail (E : WeierstrassCurve ℚ) (j : Bool) {c u : ℝ}
    (hc : 0<c) (hq : Real.exp (-c) ≤ u) (n : ℕ) :
    |(E.LFunction (n+9):ℝ)*kernel j c (n+9)| ≤ (tailFactor j:ℝ)*u^9*u^n := by
  let m := n+9
  have hm : 0 < m := by dsimp [m]; omega
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hm9 : (9:ℝ) ≤ m := by dsimp [m]; push_cast; linarith
  obtain ⟨low,hi⟩ := kernel_bounds j hc hm
  have kn : 0≤kernel j c m := by apply le_trans _ low; cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> positivity
  have mag : |(E.LFunction m:ℝ)| ≤ 2*m := by exact_mod_cast BSDHasseCoefficients.linear E m
  have hu : 0≤u := (Real.exp_pos _).le.trans hq
  change |(E.LFunction m:ℝ)*kernel j c m| ≤ _
  rw [abs_mul,abs_of_nonneg kn]
  calc
    _ ≤ (2*(m:ℝ))*(if j then u^m/(m:ℝ)^2 else u^m/m) := by
      apply mul_le_mul mag _ kn (by positivity)
      apply le_trans hi _
      cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> gcongr
    _ ≤ _ := by
      have eq : u^m=u^9*u^n := by dsimp [m]; rw [pow_add,mul_comm]
      cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true,tailFactor,Rat.cast_ofNat,Rat.cast_div,eq]
      · field_simp; ring_nf; rfl
      · field_simp
        nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg hu 9) (pow_nonneg hu n)) (sub_nonneg.mpr hm9)]

def margin (j : Bool) (lo hi ql qu : ℚ) (v : Fin 8 → ℤ) :=
  (∑ i : Fin 8, term j lo hi ql qu (v i) (i.val+1)) - tailFactor j*qu^9/(1-qu)

theorem positive (E : WeierstrassCurve ℚ) (j : Bool) {c : ℝ} (lo hi ql qu : ℚ) (v : Fin 8 → ℤ)
    (hl : 0<lo) (hlc : (lo:ℝ)≤c) (hch : c≤(hi:ℝ)) (hq : 0≤ql)
    (hql : (ql:ℝ)≤Real.exp (-c)) (hqu : Real.exp (-c)≤(qu:ℝ)) (hu : qu<1)
    (prefix_eq : ∀ i : Fin 8, E.LFunction (i.val+1) = v i)
    (test : 0 < margin j lo hi ql qu v) : 0 < moment E j c := by
  let f := fun n : ℕ ↦ (E.LFunction n:ℝ) * kernel j c n
  have hlr : 0<(lo:ℝ) := by exact_mod_cast hl
  have hc := hlr.trans_le hlc
  have hqr : (0:ℝ) ≤ ql := by exact_mod_cast hq
  have hu0 := (Real.exp_pos (-c)).le.trans hqu
  have hu1 : (qu:ℝ)<1 := by exact_mod_cast hu
  let b : ℝ := (tailFactor j:ℝ)*(qu:ℝ)^9
  have geom := (hasSum_geometric_of_lt_one hu0 hu1).mul_left b
  have bound (n : ℕ) := tail E j hc hqu n
  have ht : Summable (fun n : ℕ ↦ f (n+9)) := by
    apply Summable.of_norm_bounded geom.summable
    simpa only [f,b,Real.norm_eq_abs] using bound
  have hs := (summable_nat_add_iff 9).mp ht
  have lower := hasSum_le (fun n ↦ (neg_le_of_abs_le (bound n))) geom.neg ht.hasSum
  have heads := Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin 8) _ ↦
    term_lower j hlr hlc hch hqr hql hqu (v i) (n:=i.val+1) (by omega)
  have cast_term (i : Fin 8) : ((term j lo hi ql qu (v i) (i.val+1):ℚ):ℝ) =
      term j (lo:ℝ) (hi:ℝ) (ql:ℝ) (qu:ℝ) (v i) (i.val+1) := by
    unfold term; split_ifs <;> push_cast <;> rfl
  have test' := (Rat.cast_lt (K:=ℝ)).mpr test
  simp only [margin,Rat.cast_sub,Rat.cast_sum,cast_term,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_one,Rat.cast_zero] at test'
  unfold moment
  change 0 < ∑' n, f n
  rw [←hs.sum_add_tsum_nat_add 9,Finset.sum_range_succ',show f 0=0 by simp [f],add_zero,←Fin.sum_univ_eq_sum_range]
  simp only [f,prefix_eq] at lower ⊢
  dsimp only [b] at lower
  rw [←div_eq_mul_inv] at lower
  linarith

end
end BSDHalfMomentCertificate

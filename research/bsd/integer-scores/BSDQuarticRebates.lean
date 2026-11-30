import BSDQuarticHead
import BSDQuarticCoefficients

/-! Lower bounds for seven corrected Fourier terms of the rank-four curve. -/
namespace BSDQuarticRebates
open BSDWeightedMellinBounds BSDQuarticMellinKernel BSDQuarticCoefficients BSDSecondCertificate
open MeasureTheory Set
noncomputable section

def credit (k : ℝ) (m : ℕ) : ℝ :=
  k^2*((coeff m:ℝ)*J quartic (k*m))+loss (fun n ↦ (coeff n:ℝ)) (Real.exp (-k)) m

private theorem rebate {m : ℕ} (hm : 0 < m) {k v c : ℝ} (hk : 0 < k) (hu : k≤1/18630)
    (hv : 0 < v) (hc : 0≤c) (hmval : (coeff m:ℝ)= -c)
    (hcap : 8*((m:ℝ)/18630)/v+8*v≤1) :
    c*((1-(m:ℝ)/18630)*(1-(8*((m:ℝ)/18630)/v+8*v)))/(m:ℝ)^2 ≤ credit k m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  let d := 8*(k*m)/v+8*v
  let D := 8*((m:ℝ)/18630)/v+8*v
  have hkm : k*m≤(m:ℝ)/18630 := by linarith [mul_le_mul_of_nonneg_right hu hp.le]
  have hd : d≤D := by dsimp [d,D]; gcongr
  let q := Real.exp (-k)^m
  have hqexp : Real.exp (-(k*m))=q := by dsimp [q]; rw [←Real.exp_nat_mul]; congr 1; ring
  have hq : 1-(m:ℝ)/18630≤q := by linarith [Real.add_one_le_exp (-(k*m)),hqexp]
  have hn : 0≤1-D := sub_nonneg.mpr hcap
  have hdiff := mul_le_mul hq (sub_le_sub_left hd 1) hn (by positivity : 0≤q)
  have hj := (le_div_iff₀ (sq_pos_of_pos (mul_pos hk hp))).mp (integral_cap hv (mul_pos hk hp))
  rw [hqexp] at hj
  change J quartic (k*m)*(k*m)^2 ≤ d*q at hj
  unfold credit loss
  simp only [hmval,neg_neg,max_eq_right hc]
  change c*((1-(m:ℝ)/18630)*(1-D))/(m:ℝ)^2 ≤ k^2*(-c*J quartic (k*m))+c*q/(m:ℝ)^2
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  rw [add_mul,div_mul_cancel₀ _ (sq_pos_of_pos hp).ne']
  nlinarith only [mul_le_mul_of_nonneg_left hdiff hc,mul_le_mul_of_nonneg_left hj hc]

private def indices : Finset ℕ := {1,5,13,25,29,37,53}

theorem finite_credit {k : ℝ} (hl : 1/18640≤k) (hu : k≤1/18630) :
    (4/25:ℝ) < ∑ m∈indices, credit k m := by
  have hk : 0 < k := by linarith
  have h1 : 1400*k≤credit k 1 := by
    have hj := (div_le_iff₀ hk).mp (BSDQuarticHead.term hk hu)
    have hs : (coeff 1:ℝ)=1 := by exact_mod_cast (show coeff 1=1 by decide +kernel)
    simp only [credit,loss,Nat.cast_one,hs,mul_one,one_mul]
    rw [max_eq_left (by norm_num : -(1:ℝ)≤0)]
    simp only [zero_mul,zero_div,add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hj hk.le]
  have h5 : (59014/1000000:ℝ)≤credit k 5 := by
    apply le_trans _ (rebate (m:=5) (c:=2) (v:=41/2500) (by decide) hk hu (by norm_num) (by norm_num)
      (by exact_mod_cast (show coeff 5= -2 by decide +kernel)) (by norm_num))
    norm_num
  have h13 : (20483/1000000:ℝ)≤credit k 13 := by
    apply le_trans _ (rebate (m:=13) (c:=6) (v:=33/1250) (by decide) hk hu (by norm_num) (by norm_num)
      (by exact_mod_cast (show coeff 13= -6 by decide +kernel)) (by norm_num))
    norm_num
  have h25 : (661/1000000:ℝ)≤credit k 25 := by
    apply le_trans _ (rebate (m:=25) (c:=1) (v:=183/5000) (by decide) hk hu (by norm_num) (by norm_num)
      (by exact_mod_cast (show coeff 25= -1 by decide +kernel)) (by norm_num))
    norm_num
  have h29 : (4377/1000000:ℝ)≤credit k 29 := by
    apply le_trans _ (rebate (m:=29) (c:=10) (v:=79/2000) (by decide) hk hu (by norm_num) (by norm_num)
      (by exact_mod_cast (show coeff 29= -10 by decide +kernel)) (by norm_num))
    norm_num
  have h37 : (418/1000000:ℝ)≤credit k 37 := by
    apply le_trans _ (rebate (m:=37) (c:=2) (v:=223/5000) (by decide) hk hu (by norm_num) (by norm_num)
      (by exact_mod_cast (show coeff 37= -2 by decide +kernel)) (by norm_num))
    norm_num
  have h53 : (728/1000000:ℝ)≤credit k 53 := by
    apply le_trans _ (rebate (m:=53) (c:=14) (v:=533/10000) (by decide) hk hu (by norm_num) (by norm_num)
      (by exact_mod_cast (show coeff 53= -14 by decide +kernel)) (by norm_num))
    norm_num
  norm_num [indices,Finset.sum_insert]
  linarith only [hl,h1,h5,h13,h25,h29,h37,h53]

theorem positive {k : ℝ} (hl : 1/18640≤k) (hu : k≤1/18630)
    (hb : ∀ m : ℕ, |(coeff m:ℝ)|≤3*m)
    (hneg : (∑' m, loss (fun n ↦ (coeff n:ℝ)) (Real.exp (-k)) m)<4/25) :
    0 < ∫ t in Ioi (1:ℝ), (∑' m : ℕ, (coeff m:ℝ)*Real.exp (-k*m*t))*quartic.val t := by
  have hk : 0 < k := by linarith
  have h := finite_lower quartic hk (fun n ↦ (coeff n:ℝ)) hb indices
  have hsum := (finite_credit hl hu).trans_le h
  exact pos_of_mul_pos_right (by linarith : 0 < k^2*(∫ t in Ioi (1:ℝ),
    (∑' m : ℕ, (coeff m:ℝ)*Real.exp (-k*m*t))*quartic.val t)) (sq_nonneg _)

end
end BSDQuarticRebates

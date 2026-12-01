import BSDLogSplineMoment

/-! A geometric error bound for passing from a certified prefix to the full
second logarithmic moment. -/
namespace BSDLogSplineTail
open BSDSecondIntegral MeasureTheory Set

private theorem tail {a : ℕ → ℤ} (hb : ∀ n, |(a n:ℝ)|≤3*n) {k l q : ℝ} (hl : 0< l)
    (hlk : l≤ k) (hq : Real.exp (-k)≤ q) (hq1 : q<1) {M : ℕ} (hm : 0< M) :
    -(3*q^M/(l^2*M*(1-q))) ≤ ∑' j : ℕ, (a (j+M):ℝ)*J (k*((j+M:ℕ):ℝ)) := by
  have hk := hl.trans_le hlk
  have q0 := (Real.exp_pos (-k)).le.trans hq
  have mpos : (0:ℝ)< M := by exact_mod_cast hm
  let C := 3*q^M/(l^2*M)
  have geom := (hasSum_geometric_of_lt_one q0 hq1).mul_left (-C)
  have le (j : ℕ) : -C*q^j ≤ (a (j+M):ℝ)*J (k*((j+M:ℕ):ℝ)) := by
    let n := j+M
    have npos : (0:ℝ)< n := by dsimp [n]; positivity
    have mno : (M:ℝ)≤ n := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have b := (abs_le.mp (hb n)).1
    have exp_eq : Real.exp (-(k*(n:ℝ)))=(Real.exp (-k))^n := by rw [←Real.exp_nat_mul]; congr 1; ring
    have one : -(a n:ℝ)*J (k*n) ≤ C*q^j := by
      calc
        _ ≤ (3*(n:ℝ))*J (k*n) := mul_le_mul_of_nonneg_right (by linarith) (BSDSecondIntegral.nonneg _)
        _ ≤ (3*(n:ℝ))*(Real.exp (-(k*n))/(k*n)^2) :=
          mul_le_mul_of_nonneg_left (upper (mul_pos hk npos)) (by positivity)
        _ = 3*(Real.exp (-k))^n/(k^2*n) := by rw [exp_eq]; field_simp
        _ ≤ 3*q^n/(l^2*M) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ hl.le hlk _) mno mpos.le (sq_nonneg _)
        _ = C*q^j := by dsimp [C,n]; rw [pow_add]; ring
    change -C*q^j≤(a n:ℝ)*J (k*n)
    linarith
  have series := (BSDSecondIntegral.series hk hb).1
  have sum := hasSum_le le geom ((summable_nat_add_iff M).mpr series).hasSum
  apply le_trans (le_of_eq _) sum
  dsimp [C]; rw [div_mul_eq_div_div,div_eq_mul_inv (3*q^M/(l^2*M))]; ring

/-- Lower bound with a finite prefix and an explicitly controlled endpoint error. -/
theorem moment_lower {a : ℕ → ℤ} (hb : ∀ n, |(a n:ℝ)|≤3*n) {k : ℝ} {l u : ℚ}
    (hl : 0< l) (hlk : (l:ℝ)≤ k) (hku : k≤(u:ℝ)) (hu : u≤1) (N L : ℕ)
    (hhead : J k - L*(Real.exp (-(k*(N+1)))/((N+1)*k^2)) ≤
      8*∑ j ∈ Finset.range N, (a (j+1):ℝ)*J (k*(j+1:ℝ))) :
    ((9*(1-u)^21/(8*u) - (3/(1-1/(1+l))+(L:ℚ)/8)*(1/(1+l))^(N+1)/(l^2*(N+1:ℚ)):ℚ):ℝ) ≤
      ∫ t in Ioi (1:ℝ), (∑' n : ℕ, (a n:ℝ)*Real.exp (-k*n*t))*(Real.log t)^2 := by
  have l0 : (0:ℝ)< l := by exact_mod_cast hl
  have hk := l0.trans_le hlk
  have u0 := hk.trans_le hku
  have u1 : (u:ℝ)≤1 := by exact_mod_cast hu
  let q : ℝ := 1/(1+l)
  have q1 : q<1 := (div_lt_one (by linarith : (0:ℝ)<1+l)).mpr (by linarith)
  have qhigh : Real.exp (-k)≤ q := by
    rw [Real.exp_neg,←one_div]; apply one_div_le_one_div_of_le (by linarith); linarith [Real.add_one_le_exp k]
  have qlow : (1:ℝ)-u≤ Real.exp (-k) := by linarith [Real.add_one_le_exp (-k)]
  have low : 9*(1-(u:ℝ))^21/(8*u) ≤ J k/8 := by
    apply le_trans _ (div_le_div_of_nonneg_right (lower hk) (by norm_num : (0:ℝ)≤8))
    rw [div_div, mul_comm (k:ℝ) 8]
    apply div_le_div₀ (by positivity : (0:ℝ)≤9*Real.exp (-k)^21) _ (by positivity) (by gcongr)
    gcongr
  have enz : Real.exp (-(k*((N:ℝ)+1))) = (Real.exp (-k))^(N+1) := by
    rw [←Real.exp_nat_mul]; push_cast; congr 1; ring
  have endpoint : Real.exp (-(k*((N:ℝ)+1)))/(((N:ℝ)+1)*k^2) ≤ q^(N+1)/((l:ℝ)^2*(N+1)) := by
    rw [enz,mul_comm _ (k^2)]
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le qhigh _) (by positivity)
    gcongr
  have err := mul_le_mul_of_nonneg_left endpoint (Nat.cast_nonneg (α:=ℝ) L)
  have t := tail hb l0 hlk qhigh q1 (M:=N+1) (by omega)
  obtain ⟨summ,eq⟩ := BSDSecondIntegral.series hk hb
  rw [eq,←summ.sum_add_tsum_nat_add (N+1),Finset.sum_range_succ']
  have hz := (abs_le.mp (hb 0))
  have a0 : (a 0:ℝ)=0 := by norm_num at hz; exact_mod_cast le_antisymm hz.2 hz.1
  simp only [Nat.cast_add,Nat.cast_one,a0,zero_mul,add_zero] at t ⊢
  push_cast
  change 9*(1-(u:ℝ))^21/(8*u)-(3/(1-q)+(L:ℝ)/8)*q^(N+1)/((l:ℝ)^2*(N+1)) ≤ _
  have decomp : (3/(1-q)+(L:ℝ)/8)*q^(N+1)/((l:ℝ)^2*(N+1)) =
      3*q^(N+1)/((l:ℝ)^2*(N+1)*(1-q))+(L:ℝ)*(q^(N+1)/((l:ℝ)^2*(N+1)))/8 := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [decomp]
  linarith only [t,err,hhead,low]

theorem positive {a : ℕ → ℤ} (hb : ∀ n, |(a n:ℝ)|≤3*n) {k : ℝ} {l u : ℚ}
    (hl : 0< l) (hlk : (l:ℝ)≤ k) (hku : k≤(u:ℝ)) (hu : u≤1) (N : ℕ)
    (hhead : J k ≤ 8*∑ j ∈ Finset.range N, (a (j+1):ℝ)*J (k*(j+1:ℝ)))
    (test : 3*(1/(1+l))^(N+1)/(l^2*(N+1:ℚ)*(1-1/(1+l))) < 9*(1-u)^21/(8*u)) :
    0 < ∫ t in Ioi (1:ℝ), (∑' n : ℕ, (a n:ℝ)*Real.exp (-k*n*t))*(Real.log t)^2 := by
  have h := moment_lower hb hl hlk hku hu N 0 (by simpa using hhead)
  apply lt_of_lt_of_le _ h
  apply Rat.cast_pos.mpr
  simp only [Nat.cast_zero,zero_div,add_zero]
  apply sub_pos.mpr
  convert test using 1; simp only [div_eq_mul_inv,mul_inv_rev]; ring

end BSDLogSplineTail

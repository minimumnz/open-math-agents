import BSDJacobiPeriods

/-! Reciprocity for the translated level-32 cusp that occurs for even twists.
The action of a determinant-one matrix relates both endpoints to infinity. -/
namespace BSDEighthReciprocity
open BSDPeriodMatrices BSDCuspAction BSDPeriodResidues BSDReflectedCusps BSDCuspEvaluator
open Complex
open scoped ComplexConjugate

def cusp (n a : ℤ) : ℚ := 1/8+(a:ℚ)/n

private theorem determinant_lift {n a b : ℤ} (ho : Odd n) (h : n ∣ 64*a*b-1) :
    ∃ k : ℤ, (n+8*a)*(n+8*b)-8*k*n=1 := by
  have hc : IsCoprime 8 n := by
    simpa using (Int.isCoprime_two_left.mpr ho).pow_left (m:=3)
  obtain ⟨u,hu⟩ := Int.eight_dvd_sq_sub_one_of_odd ho
  obtain ⟨v,hv⟩ := h
  have h₈ : 8 ∣ (n+8*a)*(n+8*b)-1 :=
    ⟨u+n*(a+b)+8*a*b,by linear_combination hu⟩
  have hn : n ∣ (n+8*a)*(n+8*b)-1 :=
    ⟨n+8*(a+b)+v,by linear_combination hv⟩
  obtain ⟨k,hk⟩ := hc.mul_dvd h₈ hn
  exact ⟨k,by linear_combination hk⟩

private theorem endpoint {n a : ℤ} (hn : n≠0) :
    At (n+8*a) (2*n) (value (cusp n a)) := by
  simp only [At,mul_ne_zero (by decide : (2:ℤ)≠0) hn,if_false]
  have he : ((n+8*a:ℤ):ℝ)/(2*n:ℤ)/4 = ((cusp n a:ℚ):ℝ) := by
    unfold cusp; push_cast; field_simp [show (n:ℝ)≠0 by exact_mod_cast hn]; ring
  rw [he]; exact good _

private theorem negative_endpoint {n a : ℤ} (hn : n≠0) :
    At (-(n+8*a)) (2*n) (conj (value (cusp n a))) := by
  rw [← reflected]
  simp only [At,mul_ne_zero (by decide : (2:ℤ)≠0) hn,if_false]
  have he : ((-(n+8*a):ℤ):ℝ)/(2*n:ℤ)/4 = ((-cusp n a:ℚ):ℝ) := by
    unfold cusp; push_cast; field_simp [show (n:ℝ)≠0 by exact_mod_cast hn]; ring
  rw [he]; exact good _

private theorem phases {n a b k : ℤ} {w : List BSDPeriodMatrices.Op}
    (hw : matrix w=⟨n+8*a,4*k,n,n+8*b⟩) : (affine w).k=3 := by
  have H := regular_phase (.ui::w) (by rw [matrix,hw]; dsimp [mul,Op.mat]; omega)
    (by rw [matrix,hw]; dsimp [mul,Op.mat]; omega)
  change (affine w).k+1=0 at H
  exact (eq_sub_of_add_eq H).trans (by decide)

private theorem endpoints {n a b : ℤ} (ho : Odd n) (h : n∣64*a*b-1) :
    ∃ w : List BSDPeriodMatrices.Op, (affine w).k=3 ∧ value (cusp n a)=shift (affine w) ∧
      value (cusp n a)=I*conj (value (cusp n b)) ∧
      (n%8=1 → (affine w).r%4=1) ∧ (n%8=5 → (affine w).r%4=3) := by
  have hn : n≠0 := by rintro rfl; simp at ho
  obtain ⟨k,hk⟩ := determinant_lift ho h
  let m : Mat := ⟨n+8*a,4*k,n,n+8*b⟩
  obtain ⟨w,hw⟩ := exists_word m (by dsimp [m,det]; linear_combination hk)
  have hp := phases hw
  have hInf := at_matrix w (x:=1) (y:=0) (z:=0) (by decide) (by simp [At])
  have e₁ : value (cusp n a) = act w 0 := at_unique (endpoint hn) (by simpa [hw,m] using hInf)
  have hz := at_matrix w (Or.inr (mul_ne_zero (by decide : (2:ℤ)≠0) hn)) (negative_endpoint (a:=b) hn)
  rw [hw] at hz
  have hnum : (n+8*a)*(-(n+8*b))+(4*k)*(2*n) = -1 := by linear_combination -hk
  have hden : 2*n*(-(n+8*b))+(n+8*b)*(2*n) = 0 := by ring
  change At ((n+8*a)*(-(n+8*b))+(4*k)*(2*n)) (2*n*(-(n+8*b))+(n+8*b)*(2*n)) _ at hz
  rw [hnum,hden] at hz
  change act w (conj (value (cusp n b)))=0 at hz
  have hi : phase 3 = -I := by
    simp [phase,show realUnit 3=0 by decide,show imagUnit 3=(-1) by decide]
  rw [affine_action,hp,hi] at e₁ hz
  simp only [mul_zero,zero_add] at e₁
  refine ⟨w,hp,e₁,by linear_combination e₁+hz,?_,?_⟩
  swap
  · intro h5
    have H := translated w (by rw [hw]; dsimp [m]; omega) (by rw [hw]; dsimp [m]; omega)
      (by rw [hw]; dsimp [m]; omega)
    have hd : (matrix w).d%8=5 := by rw [hw]; dsimp [m]; omega
    simpa [hd] using H.1
  intro h8
  have H := ordinary w (by rw [hw]; dsimp [m]; omega) (by rw [hw]; dsimp [m]; omega)
  simpa [hp,show realUnit 3=0 by decide] using H

/-- Reciprocal unit residues have their real and imaginary coordinates interchanged. -/
theorem inverse {n a b : ℤ} (ho : Odd n) (h : n ∣ 64*a*b-1) :
    evaluate (cusp n a) = J*star (evaluate (cusp n b)) := by
  obtain ⟨_,_,_,he,_⟩ := endpoints ho h
  apply GaussianInt.toComplex_injective
  simpa only [GaussianInt.toComplex_mul,GaussianInt.toComplex_star,correct,coe_J] using he

theorem swaps {n a b : ℤ} (ho : Odd n) (h : n ∣ 64*a*b-1) :
    (evaluate (cusp n a)).re = (evaluate (cusp n b)).im ∧
    (evaluate (cusp n a)).im = (evaluate (cusp n b)).re := by
  rw [inverse ho h]; simp [J]

theorem translated_coords {n a : ℤ} (ho : Odd n) (hc : IsCoprime a n) :
    let t : ℤ := if n%8=1 ∨ n%8=7 then 1 else 3
    (evaluate (cusp n a)).re%4=t ∧ (evaluate (cusp n a)).im%4=t := by
  have hc' : IsCoprime (64*a) n :=
    (show IsCoprime 64 n by simpa using (Int.isCoprime_two_left.mpr ho).pow_left (m:=6)).mul_left hc
  obtain ⟨b,k,hk⟩ := hc'
  obtain ⟨v,hv⟩ := determinant_lift (a:=a) (b:=b) ho ⟨-k,by linear_combination hk⟩
  let m : Mat := ⟨n+8*a,4*v,n,n+8*b⟩
  obtain ⟨w,hw⟩ := exists_word m (by dsimp [m,det]; linear_combination hv)
  have hInf := at_matrix w (x:=1) (y:=0) (z:=0) (by decide) (by simp [At])
  have h := (correct _).trans (at_unique (endpoint (a:=a) (n:=n) (by have := Int.odd_iff.mp ho; omega)) (by simpa [hw,m] using hInf))
  rw [affine_action,mul_zero,zero_add] at h
  have hR := congrArg Complex.re h
  have hI := congrArg Complex.im h
  simp [shift] at hR hI
  rw [← GaussianInt.intCast_re] at hR
  rw [← GaussianInt.intCast_im] at hI
  have H := translated w (by rw [hw]; dsimp [m]; omega) (by rw [hw]; dsimp [m]; omega)
    (by rw [hw]; dsimp [m]; have := Int.odd_iff.mp ho; omega)
  have hd : (matrix w).d%8=n%8 := by rw [hw]; dsimp [m]; omega
  rw [hd] at H
  simpa only [show (evaluate (cusp n a)).re=(affine w).r by exact_mod_cast hR,
    show (evaluate (cusp n a)).im=(affine w).i by exact_mod_cast hI] using H

theorem real_mod_four {n a : ℤ} (h8 : n%8=1) (hc : IsCoprime a n) :
    (evaluate (cusp n a)).re%4=1 := by
  have ho : Odd n := Int.odd_iff.mpr (by omega)
  have hc' : IsCoprime (64*a) n :=
    (show IsCoprime 64 n by simpa using (Int.isCoprime_two_left.mpr ho).pow_left (m:=6)).mul_left hc
  obtain ⟨b,k,hk⟩ := hc'
  obtain ⟨w,_,he,_,hr⟩ := endpoints (a:=a) (b:=b) ho ⟨-k,by linear_combination hk⟩
  have H := congrArg Complex.re ((correct _).trans he)
  rw [← GaussianInt.intCast_re,re_shift] at H
  rw [show (evaluate (cusp n a)).re=(affine w).r by exact_mod_cast H]
  exact hr.1 h8

theorem real_mod_four_five {n a : ℤ} (h8 : n%8=5) (hc : IsCoprime a n) :
    (evaluate (cusp n a)).re%4=3 := by
  have ho : Odd n := Int.odd_iff.mpr (by omega)
  have hc' : IsCoprime (64*a) n :=
    (show IsCoprime 64 n by simpa using (Int.isCoprime_two_left.mpr ho).pow_left (m:=6)).mul_left hc
  obtain ⟨b,k,hk⟩ := hc'
  obtain ⟨w,_,he,_,_,hr⟩ := endpoints (a:=a) (b:=b) ho ⟨-k,by linear_combination hk⟩
  have H := congrArg Complex.re ((correct _).trans he)
  rw [← GaussianInt.intCast_re,re_shift] at H
  rw [show (evaluate (cusp n a)).re=(affine w).r by exact_mod_cast H]
  exact hr h8

theorem signed_swap {n : ℕ} {a b : ℤ} (ho : Odd n) (h : (n:ℤ) ∣ 64*a*b-1) :
    jacobiSym a n * ((evaluate (cusp n a)).re+(evaluate (cusp n a)).im) =
    jacobiSym b n * ((evaluate (cusp n b)).re+(evaluate (cusp n b)).im) := by
  have hJ := jacobiSym.mod_left' (b:=n) (Int.modEq_iff_dvd.mpr h).symm
  have h8 : IsCoprime 8 (n:ℤ) := by
    simpa using (Int.isCoprime_two_left.mpr (show Odd (n:ℤ) by exact_mod_cast ho)).pow_left (m:=3)
  have h64 : jacobiSym 64 n=1 := by
    change jacobiSym ((8:ℤ)^2) n=1
    exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp h8)
  rw [jacobiSym.mul_left,jacobiSym.mul_left,h64,one_mul,jacobiSym.one_left] at hJ
  obtain ⟨hr,hi⟩ := swaps (by exact_mod_cast ho) h
  rw [hr,hi,add_comm (evaluate (cusp n b)).im]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hJ with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]

end BSDEighthReciprocity

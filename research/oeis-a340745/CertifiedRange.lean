import IntegerCertificate
import Sparse

open Real Filter Set OMA.S_oeis_a340745
open scoped Topology

namespace AddSquare.Certificate

private theorem scpos : 0 < scale := by decide

private theorem quot_upper (a : ℕ) : a < (a/scale+1)*scale :=
  (Nat.div_lt_iff_lt_mul scpos).mp (Nat.lt_succ_self _)

private theorem lower_div (a : ℕ) : ((a/scale:ℕ):ℝ)*scale ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a scale

private theorem upper_div (a : ℕ) : (a:ℝ) ≤ (((a+scale-1)/scale:ℕ):ℝ)*scale := by
  have h : a+scale-1 < ((a+scale-1)/scale+1)*scale :=
    quot_upper (a+scale-1)
  rw [Nat.add_mul, one_mul] at h
  exact_mod_cast (show a ≤ (a+scale-1)/scale*scale by have := scpos; omega)

private theorem sound (k l u : ℕ) (ok : check k l u = true)
    (eLo : (eLower:ℝ) ≤ exp 1*scale) (eHi : exp 1*scale ≤ eLower+1)
    {z : ℝ} (zl : (l:ℝ) ≤ z*scale) (zu : z*scale ≤ u)
    (h n : ℕ) (hn : 2 ≤ n) (nmax : n ≤ 10^200)
    (unitL : (n:ℝ) < z*exp (h:ℝ)) (unitU : z*exp (h:ℝ) < n+1) :
    z*exp (h:ℝ) < (n:ℝ)+1/2-1/(3*n) ∨ (n:ℝ)+1/2+1/(4*n-2) ≤ z*exp (h:ℝ) := by
  have sp : (0:ℝ) < scale := by exact_mod_cast scpos
  have zp : 0 ≤ z := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg l).trans zl) sp
  induction k generalizing l u z h with
  | zero =>
    have hk : (10^200+1)*scale < l := of_decide_eq_true ok
    have hr : ((10:ℝ)^200+1)*scale < l := by exact_mod_cast hk
    have hz : (10:ℝ)^200+1 < z := (mul_lt_mul_iff_left₀ sp).mp (hr.trans_le zl)
    have ex : 1 ≤ exp (h:ℝ) := Real.one_le_exp (by positivity)
    have le : z ≤ z*exp (h:ℝ) := le_mul_of_one_le_right zp ex
    have bound : (n:ℝ) ≤ 10^200 := by exact_mod_cast nmax
    linarith
  | succ k ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨eq,_,sep⟩,next⟩ := ok
    cases h with
    | zero =>
      simp only [Nat.cast_zero, exp_zero, mul_one] at *
      let f := l/scale
      have fL : (f:ℝ)*scale ≤ z*scale := (lower_div l).trans zl
      have fU : u < (f+1)*scale := by
        have h' := quot_upper u
        simpa only [← eq, f] using h'
      have uf : z*scale < ((f:ℝ)+1)*scale := zu.trans_lt (by exact_mod_cast fU)
      have left := (mul_le_mul_iff_left₀ sp).mp fL
      have right := (mul_lt_mul_iff_left₀ sp).mp uf
      have ident : n=f := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with hn'|hn'
        · have : (n:ℝ)+1 ≤ f := by exact_mod_cast hn'
          linarith
        · have : (f:ℝ)+1 ≤ n := by exact_mod_cast hn'
          linarith
      change 6*f*u < scale*(6*f^2+3*f-2) ∨ 2*f^2*scale ≤ l*(2*f-1) at sep
      rw [← ident] at sep
      rcases sep with less|more
      · left
        have sub : 2 ≤ 6*n^2+3*n := by omega
        have cc := (show ((6*n*u:ℕ):ℝ) < ((scale*(6*n^2+3*n-2):ℕ):ℝ) by exact_mod_cast less)
        push_cast [Nat.cast_sub sub] at cc
        have prod := mul_le_mul_of_nonneg_left zu (by positivity : 0 ≤ (6:ℝ)*n)
        have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
        have hpos : 0 < (3:ℝ)*n := by linarith
        suffices 1/(3*(n:ℝ)) < n+1/2-z by linarith
        rw [div_lt_iff₀ hpos]
        apply (mul_lt_mul_iff_left₀ sp).mp
        nlinarith
      · right
        have sub : 1 ≤ 2*n := by omega
        have cc : (2:ℝ)*n^2*scale ≤ l*(2*n-1) := by
          have := (show ((2*n^2*scale:ℕ):ℝ) ≤ ((l*(2*n-1):ℕ):ℝ) by exact_mod_cast more)
          push_cast [Nat.cast_sub sub] at this
          exact this
        have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
        have pos : (0:ℝ) < 4*n-2 := by linarith
        have prod := mul_le_mul_of_nonneg_right zl (by linarith : (0:ℝ) ≤ 2*n-1)
        suffices 1/(4*(n:ℝ)-2) ≤ z-(n+1/2) by linarith
        rw [div_le_iff₀ pos]
        apply (mul_le_mul_iff_left₀ sp).mp
        nlinarith
    | succ h =>
      have lo := lower_div (l*eLower)
      have hi := upper_div (u*(eLower+1))
      push_cast at lo hi
      have prodL := mul_le_mul zl eLo (Nat.cast_nonneg _) (mul_nonneg zp sp.le)
      have prodU := mul_le_mul zu eHi (mul_nonneg (exp_pos _).le sp.le) (Nat.cast_nonneg _)
      have L : ((l*eLower/scale:ℕ):ℝ) ≤ z*exp 1*scale := by
        apply (mul_le_mul_iff_left₀ sp).mp; nlinarith
      have U : z*exp 1*scale ≤ (((u*(eLower+1)+scale-1)/scale:ℕ):ℝ) := by
        apply (mul_le_mul_iff_left₀ sp).mp; nlinarith
      rw [Nat.cast_succ, add_comm (h:ℝ) 1, exp_add, ← mul_assoc] at unitL unitU ⊢
      exact ih _ _ next L U h unitL unitU (mul_nonneg zp (exp_pos _).le)

/-- For every integer offset the numerical table excludes the possible
window on the entire input range. Only the two transcendental enclosures
are supplied from outside the kernel. -/
theorem no_finite_window {c : ℝ}
    (alpha : (alphaLower:ℝ) ≤ exp (-c)*scale ∧ exp (-c)*scale ≤ alphaLower+1)
    (eb : (eLower:ℝ) ≤ exp 1*scale ∧ exp 1*scale ≤ eLower+1)
    (h : ℤ) (n : ℕ) (hn : 2 ≤ n) (hm : n ≤ 10^200)
    (lower : (n:ℝ) < exp (h-c)) (upper : exp (h-c) < n+1) :
    exp (h-c) < (n:ℝ)+1/2-1/(3*n) ∨ (n:ℝ)+1/2+1/(4*n-2) ≤ exp (h-c) := by
  by_cases nonneg : 0 ≤ h
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
    simp only [Int.cast_natCast] at *
    rw [sub_eq_neg_add, exp_add] at lower upper ⊢
    exact sound 460 _ _ finite_integer_certificate.2 eb.1 eb.2 alpha.1
      (by simpa using alpha.2) i n hn hm lower upper
  · have small : (h:ℝ) ≤ -1 := by exact_mod_cast (show h ≤ -1 by omega)
    have bound := Real.exp_le_exp.mpr (by linarith : (h:ℝ)-c ≤ -c-1)
    rw [Real.exp_sub (-c) 1] at bound
    have sp : (0:ℝ)<scale := by exact_mod_cast scpos
    have cert : (alphaLower:ℝ)+1 < 2*eLower := by exact_mod_cast finite_integer_certificate.1
    have sz : exp (-c) < 2*exp 1 := by
      apply (mul_lt_mul_iff_left₀ sp).mp
      linarith [eb.1,alpha.2,cert]
    have hz := (div_lt_iff₀ (exp_pos 1)).mpr sz
    have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith

theorem checked_range {c : ℝ}
    (lim : Tendsto (fun k : ℕ => (k:ℝ)-1/inverseOrbit k+log (inverseOrbit k)) atTop (𝓝 c))
    (alpha : (alphaLower:ℝ) ≤ exp (-c)*scale ∧ exp (-c)*scale ≤ alphaLower+1)
    (eb : (eLower:ℝ) ≤ exp 1*scale ∧ exp 1*scale ≤ eLower+1)
    (n : ℕ) (hn : 2 ≤ n) (hm : n ≤ 10^200) :
    ∃ k : ℕ, IsLeast {j : ℕ | 1 ≤ (step^[j]) (1/(n:ℝ))} k ∧
      (k:ℤ) = ⌈(n:ℝ)+log n+c+1/(2*n)⌉ := by
  obtain ⟨d,hd,err⟩ := OMA.R_oeis_a340745_R1.rounded_formula_error A5A340745.solution
  obtain rfl := tendsto_nhds_unique lim hd
  obtain ⟨k,least,bound,win⟩ := err n (by omega)
  refine ⟨k,least,eq_of_le_of_not_lt bound ?_⟩
  intro bad
  obtain ⟨l,u⟩ := win bad
  let h : ℤ := (k:ℤ)-n
  have cast : (h:ℝ) = (k:ℝ)-n := by dsimp [h]; push_cast; rfl
  have a : (h:ℝ) < log n+c+1/(2*n) := by rw [cast]; linarith
  have b : log n+c+1/(2*n) ≤ h+1/(3*(n:ℝ)^2) := by rw [cast]; linarith
  have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨lo,hi⟩ := AddSquare.unit_window nr a b
  obtain ⟨lo',hi'⟩ := AddSquare.half_window nr a b
  exact (no_finite_window alpha eb h n hn hm lo hi).elim (not_lt_of_ge lo') (not_le_of_gt hi')
end AddSquare.Certificate
#print axioms AddSquare.Certificate.checked_range

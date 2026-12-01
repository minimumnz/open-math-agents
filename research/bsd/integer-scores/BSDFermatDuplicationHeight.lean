import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

/-! Degree-four duplication on the scaled x-coordinate of a Fermat twist.
The gcd and archimedean bounds control every error in the canonical-height limit. -/
namespace BSDFermatDuplicationHeight

def F {R : Type*} [CommRing R] (a b : R) := a*(a^3-2*b^3)
def G {R : Type*} [CommRing R] (a b : R) := b*(4*a^3+b^3)

theorem gcd_dvd_nine {a b : ℤ} (h : IsCoprime a b) : Int.gcd (F a b) (G a b) ∣ 9 := by
  let n : ℤ := Int.gcd (F a b) (G a b)
  have hf : n ∣ F a b := Int.gcd_dvd_left ..
  have hg : n ∣ G a b := Int.gcd_dvd_right ..
  have ha : n ∣ 9*a^7 := by
    rw [show 9*a^7=(9*a^3+2*b^3)*F a b+(4*a*b^2)*G a b by unfold F G; ring]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)
  have hb : n ∣ 9*b^7 := by
    rw [show 9*b^7=(16*a^2*b)*F a b+(9*b^3-4*a^3)*G a b by unfold F G; ring]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)
  obtain ⟨x,y,he⟩ := (h.pow_left (m:=7)).pow_right (n:=7)
  have hn : n ∣ 9 := by
    rw [show (9:ℤ)=x*(9*a^7)+y*(9*b^7) by linear_combination -9*he]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  exact Int.natCast_dvd_natCast.mp (show ((Int.gcd (F a b) (G a b):ℕ):ℤ) ∣ ((9:ℕ):ℤ) from hn)

private theorem mod_nine : ∀ a b : ZMod 9, F a b=0 → G a b=0 → 3*a=0 ∧ 3*b=0 := by
  decide +kernel

theorem gcd_le_three {a b : ℤ} (h : IsCoprime a b) : Int.gcd (F a b) (G a b) ≤ 3 := by
  have hd := gcd_dvd_nine h
  have hn : Int.gcd (F a b) (G a b) ≠ 9 := by
    intro he
    have hf : (9:ℤ) ∣ F a b := by simpa [he] using Int.gcd_dvd_left (F a b) (G a b)
    have hg : (9:ℤ) ∣ G a b := by simpa [he] using Int.gcd_dvd_right (F a b) (G a b)
    obtain ⟨x,y,eq⟩ := h
    have eq' : (x:ZMod 9)*a+(y:ZMod 9)*b=1 := by
      simpa using congrArg (Int.cast : ℤ → ZMod 9) eq
    have hf' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf
    have hg' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg
    simp only [F,G,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat] at hf' hg'
    obtain ⟨ha,hb⟩ := mod_nine a b hf' hg'
    have bad : (3:ZMod 9)=0 := by linear_combination -3*eq'+(x:ZMod 9)*ha+(y:ZMod 9)*hb
    exact (by decide : (3:ZMod 9)≠0) bad
  have hle := Nat.le_of_dvd (by decide : 0<9) hd
  generalize Int.gcd (F a b) (G a b) = n at *
  interval_cases n <;> norm_num at *

theorem unit_box {x y : ℝ} (hx : |x|≤1) (hy : 0≤y) (hy' : y≤1) (edge : |x|=1 ∨ y=1) :
    1/2 ≤ max |F x y| |G x y| ∧ max |F x y| |G x y| ≤ 5 := by
  have hx' := abs_le.mp hx
  have py := pow_le_pow_left₀ hy hy' 3
  have px := pow_le_pow_left₀ (abs_nonneg x) hx 3
  norm_num at px py
  constructor
  · rcases edge with e|rfl
    · rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp e with rfl|rfl
      · by_cases h : y≤1/2
        · apply le_trans _ (le_max_left ..)
          have pow := pow_le_pow_left₀ hy h 3
          unfold F; exact le_trans (by norm_num at pow ⊢; linarith) (le_abs_self _)
        · apply le_trans _ (le_max_right ..)
          unfold G; exact le_trans (by nlinarith [pow_nonneg hy 4]) (le_abs_self _)
      · apply le_trans _ (le_max_left ..)
        unfold F; exact le_trans (by nlinarith [pow_nonneg hy 3]) (le_abs_self _)
    · by_cases h : 0≤x
      · apply le_trans _ (le_max_right ..)
        unfold G; exact le_trans (by nlinarith [pow_nonneg h 3]) (le_abs_self _)
      · by_cases hb : x ≤ -(1/2)
        · apply le_trans _ (le_max_left ..)
          unfold F; exact le_trans (by nlinarith [sq_nonneg (x^2)]) (le_abs_self _)
        · apply le_trans _ (le_max_right ..)
          have pow := pow_le_pow_left₀ (show 0 ≤ -x by linarith) (show -x≤1/2 by linarith) 3
          unfold G; exact le_trans (by nlinarith) (le_abs_self _)
  · apply max_le
    · rw [F,abs_mul]
      have ht : |x^3-2*y^3| ≤ 3 := by
        calc
          _ ≤ |x^3|+|2*y^3| := abs_sub _ _
          _ ≤ _ := by rw [abs_pow,abs_of_nonneg (by positivity : 0≤2*y^3)]; linarith
      nlinarith [mul_le_mul hx ht (abs_nonneg _) (by norm_num : (0:ℝ)≤1)]
    · rw [G,abs_mul,abs_of_nonneg hy]
      have ht : |4*x^3+y^3|≤5 := by
        calc
          _ ≤ |4*x^3|+|y^3| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul,abs_pow,abs_of_nonneg (pow_nonneg hy 3)]; norm_num; linarith
      exact le_trans (mul_le_mul hy' ht (abs_nonneg _) (by norm_num)) (by norm_num)

theorem homogeneous {a b : ℝ} (hb : 0<b) :
    (max |a| b)^4/2 ≤ max |F a b| |G a b| ∧
    max |F a b| |G a b| ≤ 5*(max |a| b)^4 := by
  let h := max |a| b
  have hh : 0<h := hb.trans_le (le_max_right ..)
  have ha : |a/h|≤1 := by rw [abs_div,abs_of_pos hh]; exact (div_le_one hh).mpr (le_max_left ..)
  have hy : b/h≤1 := (div_le_one hh).mpr (le_max_right ..)
  have edge : |a/h|=1 ∨ b/h=1 := by
    rcases le_total b |a| with e|e
    · left; rw [abs_div,abs_of_pos hh,div_eq_one_iff_eq hh.ne']; exact (max_eq_left e).symm
    · right; rw [div_eq_one_iff_eq hh.ne']; exact (max_eq_right e).symm
  obtain ⟨lo,hi⟩ := unit_box ha (div_nonneg hb.le hh.le) hy edge
  have he : max |F (a/h) (b/h)| |G (a/h) (b/h)| *h^4=max |F a b| |G a b| := by
    rw [max_mul_of_nonneg _ _ (pow_nonneg hh.le _)]
    have e (v : ℝ) : |v| *h^4=|v*h^4| := by rw [abs_mul,abs_of_nonneg (pow_nonneg hh.le _)]
    simp only [e]
    have f : F (a/h) (b/h)*h^4=F a b := by unfold F; field_simp
    have g : G (a/h) (b/h)*h^4=G a b := by unfold G; field_simp
    rw [f,g]
  change h^4/2≤_ ∧ _≤5*h^4
  rw [←he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lo (pow_nonneg hh.le 4)]
  · exact mul_le_mul_of_nonneg_right hi (pow_nonneg hh.le 4)

theorem twist_denominator {d : ℤ} (hs : Squarefree d) (hd : d≠0) (a b : ℤ) (w : ℚ)
    (hw : w^2=(d*G a b : ℤ)) : d ∣ G a b := by
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare ((d*G a b:ℤ):ℚ) from ⟨w,by rw [←hw,sq]⟩)
  obtain ⟨k,hk⟩ := hs.isRadical 2 z (show d∣z^2 by rw [sq,←hz]; exact dvd_mul_right ..)
  refine ⟨k^2,?_⟩
  apply mul_left_cancel₀ hd
  rw [hz,hk]; ring

theorem twist_height {d a b : ℤ} (hd : 0<d) (hs : Squarefree d) (hb : 0<b) (w : ℚ)
    (hw : w^2=(d*G a b : ℤ)) (hn : G a b≠0) :
    (d:ℝ) ≤ 5*(max |(a:ℝ)| (b:ℝ))^4 := by
  have div := twist_denominator hs hd.ne' a b w hw
  have hn' : 0<(G a b).natAbs := Int.natAbs_pos.mpr hn
  have cmp := Nat.le_of_dvd hn' (Int.natAbs_dvd_natAbs.mpr div)
  have ci : (d.natAbs:ℤ) ≤ ((G a b).natAbs:ℤ) := by exact_mod_cast cmp
  simp only [Int.natCast_natAbs] at ci
  have cmp' : |(d:ℝ)| ≤ |((G a b:ℤ):ℝ)| := by exact_mod_cast ci
  rw [abs_of_pos (by exact_mod_cast hd : (0:ℝ)<d)] at cmp'
  have h := (homogeneous (a:=(a:ℝ)) (b:=(b:ℝ)) (by exact_mod_cast hb)).2
  apply (cmp'.trans _).trans h
  simpa only [G,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat] using (le_max_right |F (a:ℝ) (b:ℝ)| |G (a:ℝ) (b:ℝ)|)

private theorem real_natAbs (a : ℤ) : (a.natAbs:ℝ)=|(a:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

/-- Cancelling the common divisor scales the naive projective height exactly. -/
theorem mul_height_divInt (a b : ℤ) (hb : b≠0) :
    Height.mulHeight₁ (Rat.divInt a b) * (a.gcd b : ℝ) = max |(a:ℝ)| |(b:ℝ)| := by
  let q := Rat.divInt a b
  have hn : q.num * (b.gcd a : ℤ) = b.sign*a := by
    dsimp [q]; rw [Rat.num_divInt]
    exact Int.ediv_mul_cancel (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
  have hn' := congrArg Int.natAbs hn
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_sign_of_ne_zero hb,one_mul] at hn'
  have hd : q.den * (b.gcd a) = b.natAbs := by
    dsimp [q]; rw [Rat.den_divInt,if_neg hb]
    exact Nat.div_mul_cancel (by rw [Int.gcd_eq_natAbs]; exact Nat.gcd_dvd_left ..)
  have hm : max q.num.natAbs q.den * (b.gcd a)=max a.natAbs b.natAbs := by
    rw [max_mul_of_nonneg _ _ (Nat.zero_le _),hn',hd]
  rw [Rat.mulHeight₁_eq_max,Int.gcd_comm]
  change ((max q.num.natAbs q.den:ℕ):ℝ) * _=_
  have hr := congrArg (fun n : ℕ => (n:ℝ)) hm
  push_cast only [Nat.cast_mul,Nat.cast_max] at hr ⊢
  simpa only [real_natAbs] using hr

def double (q : ℚ) : ℚ := Rat.divInt (F q.num (q.den:ℤ)) (G q.num (q.den:ℤ))

/-- One step of duplication on a finite scaled x-coordinate. -/
theorem double_height (q : ℚ) (hn : G q.num (q.den:ℤ) ≠ 0) :
    |Height.logHeight₁ (double q)-4*Height.logHeight₁ q| ≤ Real.log 6 := by
  let a : ℤ := q.num
  let b : ℤ := q.den
  let H := max |(a:ℝ)| (b:ℝ)
  let r := Height.mulHeight₁ (double q)
  let c : ℕ := (F a b).gcd (G a b)
  have hb : 0 < (b:ℝ) := by dsimp [b]; exact_mod_cast q.den_pos
  have hH : 0 < H := hb.trans_le (le_max_right ..)
  have hr : 0 < r := Height.mulHeight₁_pos _
  have hc0 : 0<c := Int.gcd_pos_of_ne_zero_right _ hn
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc0
  have hc3 : (c:ℝ) ≤ 3 := by exact_mod_cast gcd_le_three (Rat.isCoprime_num_den q)
  have eq := mul_height_divInt (F a b) (G a b) hn
  have eq' : r*(c:ℝ)=max |F (a:ℝ) (b:ℝ)| |G (a:ℝ) (b:ℝ)| := by
    change Height.mulHeight₁ (Rat.divInt (F a b) (G a b)) * ((F a b).gcd (G a b):ℝ) = _
    simpa only [F,G,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat] using eq
  have ⟨lo,hi⟩ := homogeneous (a:=(a:ℝ)) hb
  change H^4/2 ≤ _ at lo
  change _ ≤ 5*H^4 at hi
  rw [←eq'] at lo hi
  have low : H^4/6 ≤ r := by nlinarith [mul_le_mul_of_nonneg_left hc3 hr.le]
  have high : r ≤ 6*H^4 := by nlinarith [mul_le_mul_of_nonneg_left hc1 hr.le, pow_nonneg hH.le 4]
  have qh : Height.mulHeight₁ q = H := by
    rw [Rat.mulHeight₁_eq_max,Nat.cast_max]; dsimp [H,a,b]
    simp only [real_natAbs,Int.cast_natCast]
  rw [Height.logHeight₁_eq_log_mulHeight₁,Height.logHeight₁_eq_log_mulHeight₁,qh]
  change |Real.log r-4*Real.log H| ≤ Real.log 6
  rw [abs_le]
  have ll := Real.log_le_log (by positivity) low
  have lh := Real.log_le_log hr high
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at ll
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lh
  norm_num at ll lh
  constructor <;> linarith

/-- An explicit error bound on every truncation of the normalized duplication height. -/
theorem canonical_tail (f : ℕ → ℝ) (C : ℝ) (err : ∀ n, |f (n+1)-4*f n| ≤ C) :
    ∃ h : ℝ, Filter.Tendsto (fun n : ℕ => f n/4^n) Filter.atTop (nhds h) ∧
      ∀ n : ℕ, |f n/4^n-h| ≤ C/(3*4^n) := by
  let u : ℕ → ℝ := fun n => f n/4^n
  have step (n : ℕ) : dist (u n) (u (n+1)) ≤ (C/4)*(1/4:ℝ)^n := by
    rw [Real.dist_eq,abs_sub_comm]
    have id : u (n+1)-u n=(f (n+1)-4*f n)/(4*4^n) := by
      dsimp [u]; rw [pow_succ]; field_simp
    rw [id,abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)*4^n),div_pow,one_pow]
    calc
      _ ≤ C/(4*4^n) := div_le_div_of_nonneg_right (err n) (by positivity)
      _ = _ := by field_simp
  obtain ⟨h,hh⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/4:ℝ) (C/4) (by norm_num) step)
  refine ⟨h,hh,fun n => ?_⟩
  have tail := dist_le_of_le_geometric_of_tendsto (1/4:ℝ) (C/4) (by norm_num) step hh n
  rw [Real.dist_eq,div_pow,one_pow] at tail
  apply tail.trans_eq
  ring

/-- The scaled duplication map has no rational pole. -/
theorem denominator_ne_zero (q : ℚ) : G q.num (q.den:ℤ) ≠ 0 := by
  intro hz
  obtain hz|hz := mul_eq_zero.mp hz
  · exact (by exact_mod_cast q.den_nz : (q.den:ℤ) ≠ 0) hz
  have hh := congrArg (Int.cast : ℤ → ZMod 8) hz
  push_cast at hh
  have test : ∀ a b : ZMod 8, 4*a^3+b^3=0 → 4*a=0 ∧ 4*b=0 := by decide +kernel
  obtain ⟨h1,h2⟩ := test _ _ hh
  obtain ⟨x,y,h⟩ := Rat.isCoprime_num_den q
  have h' := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h'
  have bad : (4:ZMod 8)=0 := by linear_combination -4*h'+(x:ZMod 8)*h1+(y:ZMod 8)*h2
  exact (by decide : (4:ZMod 8)≠0) bad

/-- The full canonical height of the scaled rational map, with a uniform truncation error. -/
theorem rational_orbit (q : ℚ) :
    ∃ h : ℝ, Filter.Tendsto (fun n : ℕ => Height.logHeight₁ (double^[n] q)/4^n)
      Filter.atTop (nhds h) ∧ ∀ n : ℕ,
      |Height.logHeight₁ (double^[n] q)/4^n-h| ≤ Real.log 6/(3*4^n) := by
  apply canonical_tail (fun n => Height.logHeight₁ (double^[n] q)) (Real.log 6)
  intro n
  rw [Function.iterate_succ_apply']
  exact double_height _ (denominator_ne_zero _)

noncomputable def orbitHeight (q : ℚ) : ℝ :=
  Filter.atTop.limUnder (fun n : ℕ => Height.logHeight₁ (double^[n] q)/4^n)

/-- A squarefree twist parameter forces a lower bound on its rational orbit height. -/
theorem squarefree_orbit_lower {d : ℤ} (hd : 0<d) (hs : Squarefree d) (q w : ℚ)
    (hw : w^2=(d*G q.num (q.den:ℤ):ℤ)) :
    Real.log ((d:ℝ)/5)/4-Real.log 6/3 ≤ orbitHeight q := by
  obtain ⟨h,ht,he⟩ := rational_orbit q
  rw [orbitHeight, ht.limUnder_eq]
  have h0 := (abs_le.mp (he 0)).2
  simp only [Function.iterate_zero_apply,pow_zero,div_one,mul_one] at h0
  have heq : Height.logHeight₁ q=Real.log (max |(q.num:ℝ)| (q.den:ℝ)) := by
    rw [Rat.logHeight₁_eq_log_max,Nat.cast_max,real_natAbs]
  rw [heq] at h0
  have hb : 0<(q.den:ℤ) := by exact_mod_cast q.den_pos
  have cmp := twist_height hd hs hb w hw (denominator_ne_zero q)
  rw [Int.cast_natCast] at cmp
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  have ll := Real.log_le_log (by positivity : (0:ℝ)<d/5)
    (show (d:ℝ)/5 ≤ (max |(q.num:ℝ)| (q.den:ℝ))^4 by linarith)
  rw [Real.log_pow] at ll
  norm_num at ll
  linarith

end BSDFermatDuplicationHeight

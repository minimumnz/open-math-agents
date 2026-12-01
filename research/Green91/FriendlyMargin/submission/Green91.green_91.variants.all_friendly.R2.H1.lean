import OMAReductions.R_Green91_green_91_variants_all_friendly_R2


/-! Numerical Gaussian rate via the interval mesh and two analytic optimization identities. -/


namespace FriendlyGaussian
structure Box where
  lo : ℚ
  hi : ℚ
  deriving Repr
namespace Box
def Holds (s : Box) (x : ℝ) := (s.lo:ℝ)≤x ∧ x≤(s.hi:ℝ)
def point (q : ℚ) : Box := ⟨q,q⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def recip (a : Box) : Box := ⟨1/a.hi,1/a.lo⟩
def div (a b : Box) : Box := a.mul b.recip

theorem holds_point (q : ℚ) : (point q).Holds (q:ℝ) := ⟨le_rfl,le_rfl⟩
theorem Holds.add {a b x y} (h : Holds a x) (k : Holds b y) : (a.add b).Holds (x+y) := by
  unfold Holds Box.add; push_cast; exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩
theorem Holds.sub {a b x y} (h : Holds a x) (k : Holds b y) : (a.sub b).Holds (x-y) := by
  unfold Holds Box.sub; push_cast; exact ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩

private theorem upper {a b c d x y U : ℝ} (h : a≤x ∧ x≤b) (k : c≤y ∧ y≤d)
    (ac : a*c≤U) (ad : a*d≤U) (bc : b*c≤U) (bd : b*d≤U) : x*y≤U := by
  have one {u : ℝ} (uc : u*c≤U) (ud : u*d≤U) : u*y≤U := by
    rcases le_total 0 u with p|p
    · exact (mul_le_mul_of_nonneg_left k.2 p).trans ud
    · exact (mul_le_mul_of_nonpos_left k.1 p).trans uc
  rcases le_total 0 y with p|p
  · exact (mul_le_mul_of_nonneg_right h.2 p).trans (one bc bd)
  · exact (mul_le_mul_of_nonpos_right h.1 p).trans (one ac ad)

theorem Holds.mul {a b x y} (h : Holds a x) (k : Holds b y) : (a.mul b).Holds (x*y) := by
  unfold Holds Box.mul; push_cast
  constructor
  · suffices e : (-x)*y ≤ -min (min ((a.lo:ℝ)*b.lo) (a.lo*b.hi)) (min ((a.hi:ℝ)*b.lo) (a.hi*b.hi)) by
      linarith
    apply upper ⟨neg_le_neg h.2,neg_le_neg h.1⟩ k <;> simp [neg_mul]
  · apply upper h k <;> grind

theorem Holds.recip {a x} (h : Holds a x) (pos : 0<a.lo) : a.recip.Holds (1/x) := by
  have p : 0<(a.lo:ℝ) := by exact_mod_cast pos
  unfold Holds Box.recip; push_cast
  exact ⟨one_div_le_one_div_of_le (p.trans_le h.1) h.2,one_div_le_one_div_of_le p h.1⟩

theorem Holds.div {a b x y} (h : Holds a x) (k : Holds b y) (pos : 0<b.lo) :
    (a.div b).Holds (x/y) := by simpa [Box.div,div_eq_mul_inv] using h.mul (k.recip pos)

theorem Holds.widen {a b x} (h : Holds a x) (lo : b.lo≤a.lo) (hi : a.hi≤b.hi) : Holds b x :=
  ⟨(by exact_mod_cast lo : (b.lo:ℝ)≤a.lo).trans h.1,h.2.trans (by exact_mod_cast hi)⟩
end Box
end FriendlyGaussian

namespace FriendlyGaussian.Box

/-- Number of lattice units per unit of the real line. -/
def scale : ℚ := 2^160

private theorem scale_pos : 0 < scale := by unfold scale; positivity

def rounded (a : Box) : Box :=
  ⟨(⌊a.lo * scale⌋ : ℚ) / scale, (⌈a.hi * scale⌉ : ℚ) / scale⟩

theorem Holds.rounded {a : Box} {x : ℝ} (h : a.Holds x) : a.rounded.Holds x := by
  apply h.widen
  · exact (div_le_iff₀ scale_pos).2 (Int.floor_le _)
  · exact (le_div_iff₀ scale_pos).2 (Int.le_ceil _)

/-- Square-root endpoints are integers on the same dyadic lattice. -/
def rootCandidate (q : ℚ) : ℕ := (⌊q * scale^2⌋.toNat).sqrt

def rootBox (a : Box) : Box :=
  ⟨(rootCandidate a.lo : ℚ)/scale, ((rootCandidate a.hi : ℚ)+1)/scale⟩

private theorem rootCandidate_bounds (q : ℚ) (hq : 0≤q) :
    (rootCandidate q : ℚ)^2 ≤ q * scale^2 ∧ q * scale^2 < ((rootCandidate q : ℚ)+1)^2 := by
  let k := ⌊q * scale^2⌋
  have hk : 0≤k := Int.floor_nonneg.mpr (mul_nonneg hq (sq_nonneg _))
  have cast : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk
  have lo : (k.toNat.sqrt : ℚ)^2 ≤ (k.toNat : ℚ) := by exact_mod_cast Nat.sqrt_le' k.toNat
  have hi : (k.toNat : ℚ)+1 ≤ ((k.toNat.sqrt : ℚ)+1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' k.toNat)
  rw [cast] at lo hi
  exact ⟨lo.trans (Int.floor_le _), (Int.lt_floor_add_one _).trans_le hi⟩

theorem Holds.rootBox {a : Box} {x : ℝ} (h : a.Holds x) (h0 : 0≤a.lo) :
    a.rootBox.Holds (Real.sqrt x) := by
  have ha : (0:ℝ)≤a.lo := by exact_mod_cast h0
  have hx := ha.trans h.1
  have hab : a.lo≤a.hi := by exact_mod_cast h.1.trans h.2
  have sl := (rootCandidate_bounds a.lo h0).1
  have su := (rootCandidate_bounds a.hi (h0.trans hab)).2
  have s : (0:ℝ)<scale := by exact_mod_cast scale_pos
  have l : (rootCandidate a.lo : ℝ)^2 ≤ (a.lo:ℝ)*(scale:ℝ)^2 := by exact_mod_cast sl
  have u : (a.hi:ℝ)*(scale:ℝ)^2 < ((rootCandidate a.hi : ℝ)+1)^2 := by exact_mod_cast su
  change (((rootCandidate a.lo : ℚ)/scale : ℚ):ℝ) ≤ _ ∧ _ ≤ ((((rootCandidate a.hi : ℚ)+1)/scale : ℚ):ℝ)
  push_cast
  constructor
  · apply (div_le_iff₀ s).2
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) s.le)
    rw [mul_pow,Real.sq_sqrt hx]
    exact l.trans (mul_le_mul_of_nonneg_right h.1 (sq_nonneg _))
  · apply (le_div_iff₀ s).2
    apply le_of_sq_le_sq _ (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    rw [mul_pow,Real.sq_sqrt hx]
    exact (mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)).trans u.le



end FriendlyGaussian.Box

namespace FriendlyGaussian
open Real Set

/-- Polynomial for twice the inverse hyperbolic tangent. -/
noncomputable def logPoly : Nat → ℝ → ℝ
  | 0, _ => 0
  | n+1, u => logPoly n u + 2*u^(2*n+1)/(2*(n:ℝ)+1)

private theorem logPoly_deriv (n : Nat) {u : ℝ} (h : u^2≠1) :
    HasDerivAt (logPoly n) (2*(1-u^(2*n))/(1-u^2)) u := by
  induction n with
  | zero => simpa [logPoly] using hasDerivAt_const u (0:ℝ)
  | succ n ih =>
    have d := ((((hasDerivAt_id u).pow (2*n+1)).const_mul 2).div_const (2*(n:ℝ)+1))
    apply (ih.add d).congr_deriv
    simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,id_eq,mul_one]
    rw [show 2*(n+1)=2*n+2 by omega,pow_add]
    field_simp [show 2*(n:ℝ)+1≠0 by positivity,sub_ne_zero.mpr h.symm]
    ring

private theorem logPoly_zero (n : Nat) : logPoly n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change logPoly n 0+_=0; simp [ih]

theorem unit_log_bound {x : ℝ} (hx : 1≤x) (hx' : x≤2) :
    |log x-logPoly 40 ((x-1)/(x+1))| ≤ 1/10^38 := by
  let u := (x-1)/(x+1)
  have xp : 0<x+1 := by linarith
  have u0 : 0≤u := div_nonneg (sub_nonneg.mpr hx) xp.le
  have u1 : u≤1/3 := (div_le_iff₀ xp).mpr (by linarith)
  let r (t : ℝ) := log (1+t)-log (1-t)-logPoly 40 t
  let d (t : ℝ) := 2*t^80/(1-t^2)
  have dr (t : ℝ) (ht : t∈Icc 0 u) : HasDerivAt r (d t) t := by
    have bound := ht.2.trans u1
    have sq := pow_le_pow_left₀ ht.1 bound 2
    have pos : 0<1-t^2 := by linarith
    have a := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith [ht.1])
    have b := ((hasDerivAt_id t).const_sub 1).log (by dsimp; linarith)
    apply ((a.sub b).sub (logPoly_deriv 40 (by linarith : t^2≠1))).congr_deriv
    dsimp [d]; field_simp [pos.ne',show 1+t≠0 by linarith [ht.1],show 1-t≠0 by linarith]
    ring
  have r0 : r 0=0 := by simp [r,logPoly_zero]
  have eq : r u=log x-logPoly 40 u := by
    unfold r
    rw [← log_div (by linarith : 1+u≠0) (by linarith : 1-u≠0)]
    have den : 1-u≠0 := by linarith
    have ratio : (1+u)/(1-u)=x := (div_eq_iff den).mpr (by dsimp [u]; field_simp; ring)
    rw [ratio]
  change |log x-logPoly 40 u| ≤ _
  rw [← eq]
  rcases eq_or_lt_of_le u0 with h|hu
  · rw [← h,r0]; norm_num
  obtain ⟨v,hv,e⟩ := exists_hasDerivAt_eq_slope r d hu
    (fun v h => (dr v h).continuousAt.continuousWithinAt) (fun v h => dr v ⟨h.1.le,h.2.le⟩)
  rw [r0,sub_zero,sub_zero,eq_div_iff hu.ne'] at e
  have v1 := hv.2.le.trans u1
  have sq := pow_le_pow_left₀ hv.1.le v1 2
  have den : (8/9:ℝ)≤1-v^2 := by linarith
  have upper : d v ≤ 2*(1/3:ℝ)^80/(8/9) := by
    apply div_le_div₀ (by positivity) _ (by norm_num) den
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1.le v1 80) (by norm_num)
  have nonneg : 0≤d v := div_nonneg (by positivity) (by linarith)
  rw [← e,abs_mul,abs_of_nonneg nonneg,abs_of_pos hu]
  exact (mul_le_mul upper u1 hu.le (by positivity)).trans (by norm_num)


end FriendlyGaussian

namespace FriendlyGaussian.Box

/-- Accumulate twice the odd powers divided by their degrees, retaining the
next odd power so the interval computation uses one multiplication per term. -/
def logSeries (x xSq : Box) : Nat → Box × Box
  | 0 => (point 0, x)
  | n+1 =>
    let (sum, term) := logSeries x xSq n
    let coefficient := point (2/(2*(n:ℚ)+1))
    ((sum.add ((term.mul coefficient).rounded)).rounded, (term.mul xSq).rounded)

theorem logSeries_sound {x xSq : Box} {u : ℝ} (h : x.Holds u)
    (hsq : xSq.Holds (u^2)) (n : Nat) :
    (logSeries x xSq n).1.Holds (logPoly n u) ∧
    (logSeries x xSq n).2.Holds (u^(2*n+1)) := by
  induction n with
  | zero => simpa [logSeries,logPoly] using And.intro (holds_point 0) h
  | succ n ih =>
    obtain ⟨sum, term⟩ := ih
    constructor
    · have c := holds_point (2/(2*(n:ℚ)+1))
      have e := (sum.add (term.mul c).rounded).rounded
      push_cast at e
      convert e using 1 <;> first | rfl | (rw [logPoly]; ring)
    · have e := (term.mul hsq).rounded
      convert e using 1 <;> first | rfl | (rw [← pow_add]; congr 1)

def normalizedLog (x : Box) : Box :=
  let u := ((x.sub (point 1)).div (x.add (point 1))).rounded
  let poly := (logSeries u ((u.mul u).rounded) 40).1
  poly.add ⟨-(1/10^38),1/10^38⟩

theorem normalizedLog_sound {x : Box} {v : ℝ} (h : x.Holds v)
    (lo : 0 ≤ x.lo) (h1 : 1≤v) (h2 : v≤2) : x.normalizedLog.Holds (Real.log v) := by
  have hden : 0 < (x.add (point 1)).lo := by change 0<x.lo+1; linarith
  have one : (point 1).Holds (1:ℝ) := by simpa using holds_point 1
  have hu := ((h.sub one).div (h.add one) hden).rounded
  have hsq := (hu.mul hu).rounded
  rw [← sq ((v-1)/(v+1))] at hsq
  have hp := (logSeries_sound hu hsq 40).1
  have err := abs_le.mp (unit_log_bound h1 h2)
  let radius : Box := ⟨-(1/10^38),1/10^38⟩
  have hr : radius.Holds (Real.log v-logPoly 40 ((v-1)/(v+1))) := by
    unfold Holds radius; norm_num at err ⊢; exact err
  exact (show logPoly 40 ((v-1)/(v+1)) + (Real.log v-logPoly 40 ((v-1)/(v+1))) = Real.log v by ring) ▸ hp.add hr


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

/-- Concrete replay of the normalizing constant in every logarithm. -/
theorem log_two_enclosure :
    (⟨6931471805599453094172321214581765680 / 10^37,
       6931471805599453094172321214581765681 / 10^37⟩ : Box).Holds (Real.log 2) := by
  have h : (point 2).Holds (2:ℝ) := by simpa using holds_point 2
  have log := normalizedLog_sound h (by decide) (by norm_num) (by norm_num)
  apply log.widen <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

def logTwoBox : Box :=
  ⟨6931471805599453094172321214581765680 / 10^37,
   6931471805599453094172321214581765681 / 10^37⟩

/-- The difference of bit lengths gives one of two possible exponents. -/
def logExponent (q : ℚ) : ℤ :=
  let k : ℤ := (q.num.natAbs.log2 : ℤ) - q.den.log2
  if q < (2:ℚ)^k then k-1 else k

def mantissa (q : ℚ) := q/(2:ℚ)^logExponent q

def logEndpoint (q : ℚ) : Box :=
  ((point (mantissa q)).normalizedLog.add ((point (logExponent q)).mul logTwoBox)).rounded

theorem logEndpoint_sound {q : ℚ} (h1 : 1≤ mantissa q) (h2 : mantissa q≤2) :
    (logEndpoint q).Holds (Real.log (q:ℝ)) := by
  have h := normalizedLog_sound (holds_point (mantissa q)) (zero_le_one.trans h1)
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  have t := (h.add ((holds_point (logExponent q)).mul log_two_enclosure)).rounded
  have id : (q:ℝ) = (mantissa q : ℝ)*(2:ℝ)^logExponent q := by
    unfold mantissa; push_cast; field_simp
  have pos : 0 < (mantissa q : ℝ) := by exact_mod_cast zero_lt_one.trans_le h1
  change (logEndpoint q).Holds _ at t
  rw [id, Real.log_mul pos.ne' (by positivity), Real.log_zpow]
  simpa only [Rat.cast_intCast] using t

def logRange (a : Box) : Box := ⟨(logEndpoint a.lo).lo,(logEndpoint a.hi).hi⟩

theorem logRange_sound {a : Box} {x : ℝ} (h : a.Holds x) (pos : 0<a.lo)
    (l1 : 1≤ mantissa a.lo) (l2 : mantissa a.lo≤2)
    (h1 : 1≤ mantissa a.hi) (h2 : mantissa a.hi≤2) : a.logRange.Holds (Real.log x) := by
  have hp : 0<(a.lo:ℝ) := by exact_mod_cast pos
  exact ⟨(logEndpoint_sound l1 l2).1.trans (Real.log_le_log hp h.1),
    (Real.log_le_log (hp.trans_le h.1) h.2).trans (logEndpoint_sound h1 h2).2⟩


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

def entropyBox (q : ℚ) : Box :=
  ((point (-q)).mul (logEndpoint q)).sub ((point (1-q)).mul (logEndpoint (1-q)))

theorem entropyBox_sound {q : ℚ}
    (l : 1 ≤ mantissa q) (u : mantissa q ≤ 2)
    (l' : 1 ≤ mantissa (1-q)) (u' : mantissa (1-q) ≤ 2) :
    (entropyBox q).Holds (-(q:ℝ) * Real.log q - (1-q) * Real.log (1-q)) := by
  unfold entropyBox
  simpa only [Rat.cast_neg,Rat.cast_sub,Rat.cast_one] using
    ((holds_point (-q)).mul (logEndpoint_sound l u)).sub
      ((holds_point (1-q)).mul (logEndpoint_sound l' u'))

/-- Upper endpoint of the leftmost leaf of the published mesh. -/
theorem first_entropy :
    let q : ℝ := 617/128000
    (⟨30524640864563/10^15,30524640864564/10^15⟩ : Box).Holds
      (-q*Real.log q-(1-q)*Real.log (1-q)) := by
  let r : ℚ := 617/128000
  have h := entropyBox_sound (q := r) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hx : (r:ℝ)=617/128000 := by norm_num [r]
  dsimp only
  rw [← hx]
  apply h.widen <;> decide +kernel


end FriendlyGaussian.Box

/-! Calculus for the angular integral used in the friendly-bisection certificate.
The parameter a is the square root of (1-b)/b for interior overlap b. -/
namespace FriendlyGaussian
open Real Filter MeasureTheory Set
open scoped Topology Interval

noncomputable def Q (z : ℝ) := 1/2 - (∫ v in (0:ℝ)..z, exp (-v^2))/√π
private noncomputable def kernel (z t : ℝ) := exp (-(z^2)*(1+t^2))/(1+t^2)
noncomputable def F (a z : ℝ) := Q z - (∫ t in (0:ℝ)..a, kernel z t)/π

private theorem ftc {f : ℝ → ℝ} (hc : Continuous f) (a b : ℝ) :
    HasDerivAt (fun y => ∫ x in a..y, f x) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem Q_derivative (z : ℝ) : HasDerivAt Q (-exp (-z^2)/√π) z := by
  have h := (ftc (f := fun v : ℝ => exp (-v^2)) (by fun_prop) 0 z).div_const (√π)
  unfold Q
  simpa only [neg_div] using h.const_sub (1/2:ℝ)

private theorem continuous_kernel (z : ℝ) : Continuous (kernel z) := by
  unfold kernel
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

theorem angular_derivative (a z : ℝ) :
    HasDerivAt (fun t => F t z) (-exp (-(z^2)*(1+a^2))/((1+a^2)*π)) a := by
  have h := ((ftc (continuous_kernel z) 0 a).div_const π).const_sub (Q z)
  change HasDerivAt (fun t => F t z) (-(kernel z a / π)) a at h
  simpa only [kernel,div_div,neg_div] using h

private theorem kernel_diff (z t : ℝ) :
    HasDerivAt (fun x => kernel x t) (-2*z*exp (-(z^2)*(1+t^2))) z := by
  unfold kernel
  have h := (((((hasDerivAt_id z).pow 2).neg.mul_const (1+t^2)).exp).div_const (1+t^2))
  change HasDerivAt (fun x : ℝ => exp (-(x^2)*(1+t^2))/(1+t^2))
    (exp (-(z^2)*(1+t^2)) * (-(2*z^1*1)*(1+t^2))/(1+t^2)) z at h
  exact h.congr_deriv (by field_simp [show 1+t^2 ≠ 0 by positivity])

private theorem integral_diff (a z : ℝ) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..a, kernel y t)
      (∫ t in (0:ℝ)..a, -2*z*exp (-(z^2)*(1+t^2))) z := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel)
    (F' := fun x t => -2*x*exp (-(x^2)*(1+t^2))) (s := Metric.ball z 1)
    (bound := fun _ => 2*(|z|+1)) (Metric.ball_mem_nhds _ (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun y => (continuous_kernel y).aestronglyMeasurable
  · exact (continuous_kernel z).intervalIntegrable _ _
  · exact (show Continuous (fun t : ℝ => -2*z*exp (-(z^2)*(1+t^2))) by fun_prop).aestronglyMeasurable
  · filter_upwards with t _ x hx
    have dist : |x-z|<1 := by simpa [Real.dist_eq] using hx
    have ax : |x| ≤ |z|+1 := by linarith [abs_sub_abs_le_abs_sub x z]
    have ex : exp (-(x^2)*(1+t^2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x*t),sq_nonneg x])
    simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (exp_pos _)]
    calc 2*|x| *exp _ ≤ 2*|x| *1 := by gcongr
         _ ≤ _ := by linarith
  · exact intervalIntegrable_const
  · exact .of_forall fun t _ x _ => kernel_diff x t

theorem threshold_derivative (a z : ℝ) :
    HasDerivAt (F a) (-2*exp (-z^2)*Q (a*z)/√π) z := by
  have d := (Q_derivative z).sub ((integral_diff a z).div_const π)
  have ex (t : ℝ) : -2*z*exp (-(z^2)*(1+t^2)) =
      (-2*z*exp (-z^2))*exp (-(z*t)^2) := by
    rw [mul_assoc (-2*z),← exp_add]; ring_nf
  have scale := intervalIntegral.smul_integral_comp_mul_left (fun v : ℝ => exp (-v^2)) (a:=0) (b:=a) z
  simp only [smul_eq_mul,mul_zero] at scale
  have sq := Real.sq_sqrt pi_pos.le
  change HasDerivAt (F a) (-exp (-z^2)/√π - (∫ t in (0:ℝ)..a, -2*z*exp (-(z^2)*(1+t^2))) / π) z at d
  suffices he : -exp (-z^2)/√π - (∫ t in (0:ℝ)..a, -2*z*exp (-(z^2)*(1+t^2))) / π =
      -2*exp (-z^2)*Q (a*z)/√π by rw [← he]; exact d
  rw [intervalIntegral.integral_congr (fun t _ => ex t),intervalIntegral.integral_const_mul]
  unfold Q
  rw [mul_comm a z,← scale]
  field_simp [pi_pos.ne', (Real.sqrt_pos.mpr pi_pos).ne']
  ring_nf
  rw [sq]

noncomputable def aspect (b : ℝ) := √((1-b)/b)
noncomputable def overlap (b z : ℝ) := F (aspect b) z

/-- Plackett's derivative in the overlap coordinate, from the angular integral. -/
theorem overlap_derivative {b : ℝ} (lo : 0<b) (hi : b<1) (z : ℝ) :
    HasDerivAt (fun s => overlap s z) (exp (-(z^2)/b)/(2*π*√(b*(1-b)))) b := by
  have pos : 0<(1-b)/b := div_pos (by linarith) lo
  have ap : 0<aspect b := sqrt_pos.mpr pos
  have asq : (aspect b)^2=(1-b)/b := sq_sqrt pos.le
  have one : 1+(aspect b)^2=1/b := by rw [asq]; field_simp; ring
  have sqrt_eq : √(b*(1-b)) = b*aspect b := by
    apply (sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    calc
      b*(1-b) = b^2*((1-b)/b) := by field_simp
      _ = _ := by rw [← asq]; ring
  have da := ((((hasDerivAt_id b).const_sub (1:ℝ)).div (hasDerivAt_id b) lo.ne').sqrt pos.ne')
  have h := (angular_derivative (aspect b) z).comp b da
  apply h.congr_deriv
  change -exp (-(z^2)*(1+(aspect b)^2))/((1+(aspect b)^2)*π) *
    (((-1*b-(1-b)*1)/b^2)/(2*aspect b)) = _
  rw [one,sqrt_eq,show -(z^2)*(1/b) = -(z^2)/b by ring]
  field_simp [lo.ne',ap.ne',pi_pos.ne']; ring

theorem overlap_threshold (b z : ℝ) :
    HasDerivAt (overlap b) (-2*exp (-z^2)*Q (aspect b*z)/√π) z :=
  threshold_derivative _ _

theorem Q_tail (z : ℝ) :
    Q z = (∫ x in Ioi z, exp (-x^2))/√π := by
  have hi : Integrable (fun x : ℝ => exp (-x^2)) := by simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have add := intervalIntegral.integral_interval_add_Ioi (a:=0) (b:=z) hi.integrableOn hi.integrableOn
  have half : (∫ x in Ioi (0:ℝ), exp (-x^2)) = √π/2 := by simpa using integral_gaussian_Ioi 1
  rw [half] at add
  unfold Q
  field_simp [(sqrt_pos.mpr pi_pos).ne']
  linarith

theorem Q_probability (z : ℝ) :
    (ProbabilityTheory.gaussianReal 0 (1/2) (Ioi z)).toReal = Q z := by
  have pdf (x : ℝ) : ProbabilityTheory.gaussianPDFReal 0 (1/2) x = (√π)⁻¹*exp (-x^2) := by
    norm_num [ProbabilityTheory.gaussianPDFReal,show (2:ℝ)*π/2=π by ring,
      show (2:ℝ)*π*2⁻¹=π by ring] <;> field_simp
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral _ (by norm_num),Q_tail]
  simp_rw [pdf]
  rw [integral_const_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The integral evaluated by the interval verifier and the angular quadrature
used for its independent cross-check agree for every real threshold. -/
theorem evaluator_eq {a : ℝ} (ha : 0<a) (z : ℝ) :
    F a z = arctan (1/a)/π -
      (∫ v in (0:ℝ)..z, 2*exp (-v^2)*Q (a*v))/√π := by
  have qcont : Continuous Q := continuous_iff_continuousAt.mpr (fun x => (Q_derivative x).continuousAt)
  have cont : Continuous (fun v : ℝ => -2*exp (-v^2)*Q (a*v)/√π) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=z) (fun v _ => threshold_derivative a v) (cont.intervalIntegrable 0 z)
  have init : F a 0 = arctan (1/a)/π := by
    simp only [F,Q,kernel,intervalIntegral.integral_same,zero_div,sub_zero,zero_pow (by decide : 2≠0),neg_zero,zero_mul,exp_zero,
      integral_one_div_one_add_sq, arctan_zero,one_div a,arctan_inv_of_pos ha]
    field_simp [pi_pos.ne'] <;> ring
  rw [init] at h
  have convertInt : (∫ v in (0:ℝ)..z, -2*exp (-v^2)*Q (a*v)/√π) =
      -(∫ v in (0:ℝ)..z, 2*exp (-v^2)*Q (a*v))/√π := by
    simp only [neg_mul, neg_div, intervalIntegral.integral_neg, intervalIntegral.integral_div]
  rw [convertInt,neg_div] at h
  linarith




end FriendlyGaussian

namespace FriendlyGaussian
open Real Set
/-- Taylor polynomials for exp(-x), indexed by the number of terms. -/
noncomputable def expPoly : Nat → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => expPoly n x + (-x)^n / n.factorial

private theorem term_deriv (n : Nat) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-t)^(n+1)/((n+1).factorial:ℝ)) (-((-x)^n / n.factorial)) x := by
  apply (((hasDerivAt_id x).neg.pow (n+1)).div_const _).congr_deriv
  simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,id_eq,Pi.neg_apply,Nat.factorial_succ,Nat.cast_mul]
  field_simp [show (n:ℝ)+1≠0 by positivity,show (n.factorial:ℝ)≠0 by positivity]

private theorem expPoly_deriv (n : Nat) (x : ℝ) :
    HasDerivAt (expPoly (n+1)) (-expPoly n x) x := by
  induction n with
  | zero => simpa [expPoly] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    apply (ih.add (term_deriv n x)).congr_deriv
    change -expPoly n x + -((-x)^n/n.factorial) = -(expPoly n x+(-x)^n/n.factorial)
    ring

/-- If a residual starts at zero and the absolute value of its derivative is
bounded by g', its absolute value is bounded by the increment of g. -/
private theorem residual_bound {r g r' g' : ℝ → ℝ} (dr : ∀ x, HasDerivAt r (r' x) x)
    (dg : ∀ x, HasDerivAt g (g' x) x) (r0 : r 0=0) (g0 : g 0=0)
    (dom : ∀ x, 0≤x → |r' x|≤g' x) {x : ℝ} (hx : 0≤x) : |r x|≤g x := by
  have mono {f f' : ℝ → ℝ} (df : ∀ x, HasDerivAt f (f' x) x)
      (pos : ∀ x, 0≤x → 0≤f' x) : f 0≤f x := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      (fun y _ => (df y).continuousAt.continuousWithinAt)
      (fun y _ => (df y).differentiableAt.differentiableWithinAt) _ (show (0:ℝ)∈Ici 0 by simp) (show x∈Ici 0 from hx) hx
    exact fun y hy => (df y).deriv ▸ pos y (interior_subset hy)
  have a := mono (fun u => (dg u).sub (dr u)) (fun u hu => by linarith [(abs_le.mp (dom u hu)).2])
  have b := mono (fun u => (dg u).add (dr u)) (fun u hu => by linarith [(abs_le.mp (dom u hu)).1])
  simp [Pi.sub_apply,Pi.add_apply,g0,r0] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem expPoly_error (n : Nat) {x : ℝ} (hx : 0≤x) :
    |exp (-x)-expPoly n x| ≤ x^n/n.factorial := by
  induction n generalizing x with
  | zero => simpa [expPoly] using exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  | succ n ih =>
    have rem (u : ℝ) := (((hasDerivAt_id u).neg.exp).sub (expPoly_deriv n u))
    have maj (u : ℝ) : HasDerivAt (fun t : ℝ => t^(n+1)/((n+1).factorial:ℝ)) (u^n/n.factorial) u := by
      apply (((hasDerivAt_id u).pow (n+1)).div_const _).congr_deriv
      simp [Nat.factorial_succ]; field_simp
    have init (k : Nat) : expPoly (k+1) 0=1 := by
      induction k with
      | zero => norm_num [expPoly]
      | succ k h => change expPoly (k+1) 0 + (-0:ℝ)^(k+1)/_ = 1; simp [h]
    apply residual_bound rem maj _ _ _ hx
    · simp [init]
    · simp
    · intro u hu
      simpa [neg_sub,sub_eq_add_neg,add_comm] using (show |-(exp (-u)-expPoly n u)|≤_ by rw [abs_neg]; exact ih hu)

/-- Termwise primitive of the Taylor polynomial of exp(-t²), based at zero. -/
noncomputable def gaussianPoly : Nat → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => gaussianPoly n t + (-1:ℝ)^n*t^(2*n+1)/((2*(n:ℝ)+1)*n.factorial)

private theorem monomial_primitive (n : Nat) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^(2*n+1)/((2*(n:ℝ)+1)*n.factorial))
      (x^(2*n)/n.factorial) x := by
  apply (((hasDerivAt_id x).pow (2*n+1)).div_const _).congr_deriv
  simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,id_eq,mul_one]
  field_simp [show 2*(n:ℝ)+1≠0 by positivity,show (n.factorial:ℝ)≠0 by positivity]

private theorem gaussianPoly_deriv (n : Nat) (x : ℝ) :
    HasDerivAt (gaussianPoly n) (expPoly n (x^2)) x := by
  induction n with
  | zero => exact hasDerivAt_const x 0
  | succ n ih =>
    have h := ih.add ((monomial_primitive n x).const_mul ((-1:ℝ)^n))
    have e : (fun t => gaussianPoly n t+(-1:ℝ)^n*(t^(2*n+1)/((2*(n:ℝ)+1)*n.factorial))) =
        gaussianPoly (n+1) := by funext t; change _ = gaussianPoly n t+_; ring
    rw [← e]
    apply h.congr_deriv
    change _ = expPoly n (x^2)+(-(x^2))^n/n.factorial
    rw [show -(x^2)=(-1:ℝ)*x^2 by ring,mul_pow,← pow_mul]; ring

theorem gaussianPoly_error (n : Nat) {x : ℝ} (hx : 0≤x) :
    |(Q (-x)-1/2)*√π-gaussianPoly n x| ≤ x^(2*n+1)/((2*(n:ℝ)+1)*n.factorial) := by
  let r (u : ℝ) := (Q (-u)-1/2)*√π-gaussianPoly n u
  have dr (u : ℝ) : HasDerivAt r (exp (-u^2)-expPoly n (u^2)) u := by
    have q := (Q_derivative (-u)).comp u (hasDerivAt_id u).neg
    apply ((((q.sub_const (1/2)).mul_const (√π))).sub (gaussianPoly_deriv n u)).congr_deriv
    simp [div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  have init (k : Nat) : gaussianPoly k 0=0 := by
    induction k with
    | zero => rfl
    | succ k ih => change gaussianPoly k 0+_ = 0; simp [ih]
  apply residual_bound dr (monomial_primitive n) _ _ _ hx
  · simp [r,Q,init]
  · simp
  · intro u _
    simpa only [← pow_mul] using expPoly_error n (sq_nonneg u)

private theorem Q_reflect (x : ℝ) : Q x + Q (-x) = 1 := by
  have d (t : ℝ) : HasDerivAt (fun u => Q u + Q (-u)) 0 t := by
    apply ((Q_derivative t).add ((Q_derivative (-t)).comp t (hasDerivAt_id t).neg)).congr_deriv
    simp
  have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) x 0
  norm_num [show Q 0=1/2 by simp [Q]] at h
  exact h

theorem gaussianPoly_uniform (x : ℝ) (hx : |x|≤3) :
    |(Q (-x)-1/2)*√π-gaussianPoly 60 x| ≤ 1/10^22 := by
  have pos {v : ℝ} (hv : 0≤v) (hu : v≤3) :
      |(Q (-v)-1/2)*√π-gaussianPoly 60 v| ≤ 1/10^22 := by
    apply (gaussianPoly_error 60 hv).trans
    apply (div_le_iff₀ (by positivity)).mpr
    apply (pow_le_pow_left₀ hv hu _).trans
    norm_num [Nat.factorial]
  rcases le_total 0 x with h|h
  · exact pos h ((le_abs_self _).trans hx)
  · have h' := pos (neg_nonneg.mpr h) ((neg_le_abs _).trans hx)
    have odd (n : Nat) : gaussianPoly n (-x)= -gaussianPoly n x := by
      induction n with
      | zero => simp [gaussianPoly]
      | succ n ih =>
        change gaussianPoly n (-x)+_ = -(gaussianPoly n x+_)
        rw [ih,show (-x)^(2*n+1) = -(x^(2*n+1)) by rw [pow_succ,pow_succ, pow_mul,neg_sq,← pow_mul]; ring]
        ring
    rw [neg_neg,odd] at h'
    rw [← abs_neg]
    convert h' using 2
    linear_combination -√π * Q_reflect x



end FriendlyGaussian

namespace FriendlyGaussian.Box
open Real

def gaussianSeriesBox (x step : Box) : Nat → Box × Box
  | 0 => (point 0, x)
  | n+1 =>
    let (sum, power) := gaussianSeriesBox x step n
    let coeff := point (1 / ((2*(n:ℚ)+1)*n.factorial))
    ((sum.add (power.mul coeff)).rounded, (power.mul step).rounded)

theorem gaussianSeriesBox_sound {x step : Box} {v : ℝ} (h : x.Holds v)
    (hs : step.Holds (-v^2)) (n : Nat) :
    (gaussianSeriesBox x step n).1.Holds (gaussianPoly n v) ∧
    (gaussianSeriesBox x step n).2.Holds ((-1:ℝ)^n*v^(2*n+1)) := by
  induction n with
  | zero => simpa [gaussianSeriesBox, gaussianPoly] using And.intro (holds_point 0) h
  | succ n ih =>
    obtain ⟨s,p⟩ := ih
    constructor
    · have c := holds_point (1/((2*(n:ℚ)+1)*n.factorial))
      have e := (s.add (p.mul c)).rounded
      push_cast at e
      convert e using 1 <;> first | rfl | (rw [gaussianPoly]; ring)
    · have e := (p.mul hs).rounded
      convert e using 1 <;> first | rfl | (rw [pow_succ (-1:ℝ),show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add]; ring)

def precisePi : Box := ⟨3.14159265358979323846,3.14159265358979323847⟩
theorem precisePi_sound : precisePi.Holds π := by
  norm_num [precisePi,Holds]; constructor <;> linarith [pi_gt_d20,pi_lt_d20]

def normTail (x : Box) : Box :=
  (gaussianSeriesBox x ((point 0).sub (x.mul x)).rounded 60).1

theorem normTail_sound {x : Box} {v : ℝ} (h : x.Holds v) :
    x.normTail.Holds (gaussianPoly 60 v) := by
  unfold normTail
  have s := ((holds_point 0).sub (h.mul h)).rounded
  simpa only [Rat.cast_zero,zero_sub,←sq] using
    (gaussianSeriesBox_sound h (by simpa only [Rat.cast_zero,zero_sub,←sq] using s) 60).1

def scalarTail (x : Box) : Box :=
  (point (1/2)).add (((normTail x).add ⟨-(1/10^22),1/10^22⟩).div precisePi.rootBox)

theorem scalarTail_sound {x : Box} {v : ℝ} (h : x.Holds v) (hv : |v| ≤ 3) :
    x.scalarTail.Holds (Q (-v)) := by
  unfold scalarTail
  have err := abs_le.mp (gaussianPoly_uniform v hv)
  let radius : Box := ⟨-(1/10^22),1/10^22⟩
  have hr : radius.Holds ((Q (-v)-1/2)*√π-gaussianPoly 60 v) := by
    unfold radius Holds; norm_num at err ⊢; exact err
  have r := (normTail_sound h).add hr
  rw [add_sub_cancel] at r
  have e := (holds_point (1/2)).add (r.div (precisePi_sound.rootBox (by decide +kernel)) (by decide +kernel))
  have pos := (sqrt_pos.mpr pi_pos).ne'
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,mul_div_cancel_right₀ _ pos,add_sub_cancel] using e


end FriendlyGaussian.Box

namespace FriendlyGaussian
open Real Set

/-- Integrals of (1+t²)^n on [0,a], evaluated by a scalar recurrence. -/
noncomputable def moment : Nat → ℝ → ℝ
  | 0, a => a
  | n+1, a => (a*(1+a^2)^(n+1)+2*((n:ℝ)+1)*moment n a)/(2*((n:ℝ)+1)+1)

private theorem moment_deriv (n : Nat) (a : ℝ) : HasDerivAt (moment n) ((1+a^2)^n) a := by
  induction n with
  | zero => rw [pow_zero]; exact hasDerivAt_id a
  | succ n ih =>
    have dh := (((hasDerivAt_id a).pow 2).const_add 1).pow (n+1)
    apply ((((hasDerivAt_id a).mul dh).add (ih.const_mul (2*((n:ℝ)+1)))).div_const _).congr_deriv
    simp only [Pi.pow_apply,id_eq,Nat.cast_add,Nat.cast_one,Nat.succ_sub_one,Nat.cast_ofNat,
      one_mul,mul_one,pow_succ]
    field_simp [show 2*((n:ℝ)+1)+1≠0 by positivity]
    ring

private theorem moment_zero (n : Nat) : moment n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change (0*_+_*moment n 0)/_=0; simp [ih]

/-- Integral of the truncated exponential divided by 1+t². The constant
term integrates to arctan; each higher term uses one polynomial moment. -/
noncomputable def angularPoly : Nat → ℝ → ℝ → ℝ
  | 0, _, a => arctan a
  | n+1, z, a => angularPoly n z a + (-z^2)^(n+1)/((n+1).factorial:ℝ)*moment n a

private theorem angularPoly_deriv (n : Nat) (z a : ℝ) :
    HasDerivAt (angularPoly n z) (expPoly (n+1) (z^2*(1+a^2))/(1+a^2)) a := by
  induction n with
  | zero => simpa [angularPoly,expPoly,one_div] using hasDerivAt_arctan a
  | succ n ih =>
    apply (ih.add ((moment_deriv n a).const_mul ((-z^2)^(n+1)/((n+1).factorial:ℝ)))).congr_deriv
    change _ = (expPoly (n+1) (z^2*(1+a^2))+(-(z^2*(1+a^2)))^(n+1)/_)/(1+a^2)
    rw [← neg_mul,mul_pow]
    have nonzero : 1+a^2≠0 := by positivity
    field_simp [nonzero,show ((n+1).factorial:ℝ)≠0 by positivity]
    ring

private theorem angularPoly_zero (n : Nat) (z : ℝ) : angularPoly n z 0=0 := by
  induction n with
  | zero => exact arctan_zero
  | succ n ih => change angularPoly n z 0+_*moment n 0=0; rw [ih,moment_zero]; ring

/-- Absolute error in the unnormalized angular integral for positive a.
The upper bound on the exponential argument is uniform on the entire path. -/
theorem angularPoly_error (n : Nat) {a z U : ℝ} (ha : 0≤a) (hU : z^2*(1+a^2)≤U) :
    |(Q z-F a z)*π-angularPoly n z a| ≤ a*U^(n+1)/(n+1).factorial := by
  let r (v : ℝ) := (Q z-F v z)*π-angularPoly n z v
  let d (v : ℝ) := (exp (-(z^2*(1+v^2)))-expPoly (n+1) (z^2*(1+v^2)))/(1+v^2)
  have dr (v : ℝ) : HasDerivAt r (d v) v := by
    apply ((((angular_derivative v z).const_sub (Q z)).mul_const π).sub (angularPoly_deriv n z v)).congr_deriv
    unfold d; rw [neg_mul]; field_simp [pi_pos.ne',show 1+v^2≠0 by positivity]
  have r0 : r 0=0 := by simp [r,F,angularPoly_zero]
  rcases eq_or_lt_of_le ha with rfl|ha'
  · change |r 0|≤_; rw [r0]; simp
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope r d ha'
    (fun v _ => (dr v).continuousAt.continuousWithinAt) (fun v _ => dr v)
  rw [r0,sub_zero,sub_zero,eq_div_iff ha'.ne'] at eq
  change |r a|≤_
  rw [← eq,abs_mul,abs_of_pos ha']; unfold d
  rw [abs_div,abs_of_pos (by positivity : 0<1+v^2)]
  have arg : z^2*(1+v^2)≤U := by
    apply le_trans _ hU
    exact mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_left₀ hv.1.le hv.2.le 2]) (sq_nonneg _)
  have powBound := pow_le_pow_left₀ (show 0≤z^2*(1+v^2) by positivity) arg (n+1)
  have err := expPoly_error (n+1) (show 0≤z^2*(1+v^2) by positivity)
  have small := div_le_self (abs_nonneg (exp (-(z^2*(1+v^2)))-expPoly (n+1) (z^2*(1+v^2)))) (by nlinarith [sq_nonneg v] : 1≤1+v^2)
  calc _ ≤ (U^(n+1)/(n+1).factorial)*a := by
            apply mul_le_mul_of_nonneg_right _ ha'.le
            exact small.trans (err.trans (div_le_div_of_nonneg_right powBound (by positivity)))
       _ = _ := by ring

theorem angularPoly_uniform {b z : ℝ} (hb : 0<b) (h1 : b≤1) (hsize : (1-b)/b≤225)
    (hz : z^2/b≤9) :
    |(Q z-overlap b z)*π-angularPoly 59 z (aspect b)| ≤ 1/10^23 := by
  have sq : (aspect b)^2=(1-b)/b := sq_sqrt (div_nonneg (sub_nonneg.mpr h1) hb.le)
  have size : aspect b≤15 := by nlinarith [sqrt_nonneg ((1-b)/b)]
  have arg : z^2*(1+(aspect b)^2)≤9 := by
    rw [sq,show 1+(1-b)/b=1/b by field_simp; ring]; simpa [div_eq_mul_inv] using hz
  apply (angularPoly_error 59 (sqrt_nonneg _) arg).trans
  calc _ ≤ 15*(9:ℝ)^60/(60:Nat).factorial := by gcongr; exact size
       _ ≤ _ := by norm_num [Nat.factorial]


end FriendlyGaussian

namespace FriendlyGaussian
open Real Set

noncomputable def atanPoly : Nat → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => atanPoly n x + (-1:ℝ)^n*x^(2*n+1)/(2*(n:ℝ)+1)

private theorem atanPoly_deriv (n : Nat) (x : ℝ) :
    HasDerivAt (atanPoly n) ((1-(-x^2)^n)/(1+x^2)) x := by
  induction n with
  | zero => simpa [atanPoly] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have d := ((((hasDerivAt_id x).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const (2*(n:ℝ)+1))
    apply (ih.add d).congr_deriv
    simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,id_eq,mul_one]
    have e : (-x^2)^n=(-1:ℝ)^n*x^(2*n) := by rw [pow_mul,← mul_pow]; simp
    rw [pow_succ (-x^2) n,e]
    field_simp [show 2*(n:ℝ)+1≠0 by positivity,show 1+x^2≠0 by positivity]; ring

private theorem atanPoly_zero (n : Nat) : atanPoly n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change atanPoly n 0+_=0; simp [ih]

theorem atanPoly_error (n : Nat) {x : ℝ} (hx : 0≤x) :
    |arctan x-atanPoly n x| ≤ x^(2*n+1) := by
  let r (u : ℝ) := arctan u-atanPoly n u
  let d (u : ℝ) := (-u^2)^n/(1+u^2)
  have der (u : ℝ) : HasDerivAt r (d u) u := by
    apply ((hasDerivAt_arctan u).sub (atanPoly_deriv n u)).congr_deriv
    unfold d; field_simp [show 1+u^2≠0 by positivity]; ring
  have init : r 0=0 := by simp [r,atanPoly_zero]
  rcases eq_or_lt_of_le hx with rfl|pos
  · simp [atanPoly_zero]
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope r d pos
    (fun u _ => (der u).continuousAt.continuousWithinAt) (fun u _ => der u)
  rw [init,sub_zero,sub_zero,eq_div_iff pos.ne'] at h
  change |r x|≤_
  rw [← h,abs_mul,abs_of_pos pos]
  change |(-u^2)^n/(1+u^2)| * x ≤ _
  rw [abs_div,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg u),abs_of_pos (by positivity : 0<1+u^2)]
  rw [← pow_mul,pow_succ x]
  apply mul_le_mul_of_nonneg_right _ pos.le
  exact (div_le_self (pow_nonneg hu.1.le (2*n)) (by nlinarith [sq_nonneg u])).trans
    (pow_le_pow_left₀ hu.1.le hu.2.le _)

private noncomputable def smallAngle (u : ℝ) :=
  if u≤1/2 then atanPoly 40 u else π/4-atanPoly 40 ((1-u)/(1+u))

/-- Argument reduction guarantees a power-series argument of at most one half,
including at a=1. -/
noncomputable def approxAngle (a : ℝ) :=
  if a≤1 then smallAngle a else π/2-smallAngle a⁻¹

theorem approxAngle_error {a : ℝ} (ha : 0≤a) : |arctan a-approxAngle a| ≤ 1/10^24 := by
  have poly {t : ℝ} (ht : 0≤t) (h : t≤1/2) : |arctan t-atanPoly 40 t| ≤ 1/10^24 :=
    (atanPoly_error 40 ht).trans ((pow_le_pow_left₀ ht h _).trans (by norm_num))
  have unit {u : ℝ} (hu : 0≤u) (hu1 : u≤1) : |arctan u-smallAngle u| ≤ 1/10^24 := by
    unfold smallAngle
    split_ifs with h
    · exact poly hu h
    let v := (1-u)/(1+u)
    have pos : 0<1+u := by linarith
    have v0 : 0≤v := div_nonneg (sub_nonneg.mpr hu1) pos.le
    have v1 : v≤1/2 := (div_le_iff₀ pos).mpr (by linarith)
    have id := arctan_add (x := 1) (y := -u) (by linarith)
    rw [arctan_one,arctan_neg] at id
    have eq : arctan v=π/4-arctan u := by simpa [v,sub_eq_add_neg] using id.symm
    calc _ = |-(arctan v-atanPoly 40 v)| := by rw [eq]; congr 1; ring
         _ ≤ _ := by rw [abs_neg]; exact poly v0 v1
  unfold approxAngle
  split_ifs with h
  · exact unit ha h
  · have pos : 0<a := by linarith
    have u := unit (inv_pos.mpr pos).le (inv_le_one_of_one_le₀ (by linarith : 1≤a))
    rw [arctan_inv_of_pos pos] at u
    calc _ = |-((π/2-arctan a)-smallAngle a⁻¹)| := by congr 1; ring
         _ ≤ _ := by rw [abs_neg]; exact u


end FriendlyGaussian

namespace FriendlyGaussian
open Real Set

noncomputable def angularTerms : Nat → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, z, a => angularTerms n z a + (-z^2)^(n+1)/((n+1).factorial:ℝ)*moment n a

private theorem terms_eq (n : Nat) (z a : ℝ) :
    angularPoly n z a = arctan a+angularTerms n z a := by
  induction n with
  | zero => simp [angularTerms,angularPoly]
  | succ n ih =>
    change angularPoly n z a+_ = arctan a+(angularTerms n z a+_)
    rw [ih]; ring

/-- Finite arithmetic approximation for the joint probability. It uses the
overlap aspect, pi and its square root, and elementary argument reductions. -/
noncomputable def jointApprox (b z : ℝ) :=
  1/2 + gaussianPoly 60 (-z)/√π -
    (approxAngle (aspect b)+angularTerms 59 z (aspect b))/π

theorem jointApprox_error {b z : ℝ} (hb : 0<b) (h1 : b≤1) (hsize : (1-b)/b≤225)
    (hz : z^2/b≤9) : |overlap b z-jointApprox b z| ≤ 2/10^22 := by
  let a := aspect b
  have z3 : |z|≤3 := by
    have sq := (div_le_iff₀ hb).mp hz
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have q := gaussianPoly_uniform (-z) (by simpa using z3)
  rw [neg_neg] at q
  have H := angularPoly_uniform hb h1 hsize hz
  rw [terms_eq] at H
  have phase := approxAngle_error (a := a) (sqrt_nonneg _)
  have magQ :
      |((Q z-1/2)*√π-gaussianPoly 60 (-z))/√π| ≤ 1/10^22 := by
    rw [abs_div,abs_of_pos (sqrt_pos.mpr pi_pos)]
    exact (div_le_self (abs_nonneg _) ((le_sqrt (by norm_num) pi_pos.le).mpr (by linarith [pi_gt_d2]))).trans q
  have magA :
      |((Q z-overlap b z)*π-(arctan a+angularTerms 59 z a))/π| ≤ 1/10^23 := by
    rw [abs_div,abs_of_pos pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [pi_gt_d2])).trans H
  have magP : |(arctan a-approxAngle a)/π| ≤ 1/10^24 := by
    rw [abs_div,abs_of_pos pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [pi_gt_d2])).trans phase
  let qerr := ((Q z-1/2)*√π-gaussianPoly 60 (-z))/√π
  let aerr := ((Q z-overlap b z)*π-(arctan a+angularTerms 59 z a))/π
  let perr := (arctan a-approxAngle a)/π
  have diff : overlap b z-jointApprox b z = qerr-aerr-perr := by
    unfold jointApprox qerr aerr perr a
    field_simp [pi_pos.ne',(sqrt_pos.mpr pi_pos).ne']; ring
  rw [diff]
  calc _ ≤ |qerr-aerr|+|perr| := abs_sub _ _
       _ ≤ |qerr|+|aerr|+|perr| := by linarith [abs_sub qerr aerr]
       _ ≤ _ := by
         change |qerr|≤_ at magQ
         change |aerr|≤_ at magA
         change |perr|≤_ at magP
         linarith


end FriendlyGaussian

namespace FriendlyGaussian.Box



structure ScaledState where
  total : Box
  term : Box
  power : Box

/-- Store the factorial-scaled powers and moments. Their intermediate sizes are
controlled by the product z²(1+a²), even at very small overlaps. -/
def scaledState (a step jump : Box) : Nat → ScaledState
  | 0 => ⟨point 0,(step.mul a).rounded,point 1⟩
  | n+1 =>
    let t := scaledState a step jump n
    let k := (n:ℚ)+1
    let power := ((t.power.mul jump).mul (point (1/k))).rounded
    let numer := (a.mul power).add ((point (2*k)).mul t.term)
    let term := ((step.mul numer).mul (point (1/((k+1)*(2*k+1))))).rounded
    ⟨(t.total.add t.term).rounded,term,power⟩

theorem scaledState_sound {a step jump : Box} {u z : ℝ} (ha : a.Holds u)
    (hs : step.Holds (-z^2)) (hj : jump.Holds ((-z^2)*(1+u^2))) (n : Nat) :
    let t := scaledState a step jump n
    t.total.Holds (angularTerms n z u) ∧
    t.term.Holds ((-z^2)^(n+1)/((n+1).factorial:ℝ)*moment n u) ∧
    t.power.Holds (((-z^2)*(1+u^2))^n/(n.factorial:ℝ)) := by
  induction n with
  | zero =>
    simpa [scaledState,angularTerms,moment] using
      And.intro (holds_point 0) ⟨(by simpa only [neg_mul] using (hs.mul ha).rounded : (step.mul a).rounded.Holds (-(z^2*u))),(by simpa using holds_point 1 : (point 1).Holds (1:ℝ))⟩
  | succ n ih =>
    obtain ⟨h,m,p⟩ := ih
    have power := ((p.mul hj).mul (holds_point (1/((n:ℚ)+1)))).rounded
    push_cast at power
    have eqP : (((-z^2)*(1+u^2))^n/(n.factorial:ℝ)*((-z^2)*(1+u^2)))*(1/((n:ℝ)+1))
        = ((-z^2)*(1+u^2))^(n+1)/((n+1).factorial:ℝ) := by
      rw [pow_succ,Nat.factorial_succ]; push_cast; field_simp; ring
    rw [eqP] at power
    have num := (ha.mul power).add ((holds_point (2*((n:ℚ)+1))).mul m)
    have term := ((hs.mul num).mul (holds_point (1/(((n:ℚ)+1+1)*(2*((n:ℚ)+1)+1))))).rounded
    push_cast at term
    refine ⟨(h.add m).rounded,?_,power⟩
    convert term using 1 <;> first | rfl | skip
    rw [moment,pow_succ (-z^2) (n+1),mul_pow,Nat.factorial_succ (n+1)]
    push_cast
    field_simp

end FriendlyGaussian.Box

namespace FriendlyGaussian.Box
open Real

def atanState (x step : Box) : Nat → Box × Box
  | 0 => (point 0,x)
  | n+1 =>
    let (s,p) := atanState x step n
    ((s.add (p.mul (point (1/(2*(n:ℚ)+1))))).rounded,(p.mul step).rounded)

theorem atanState_sound {x step : Box} {t : ℝ} (h : x.Holds t) (hs : step.Holds (-t^2)) (n : Nat) :
    (atanState x step n).1.Holds (atanPoly n t) ∧
    (atanState x step n).2.Holds ((-1:ℝ)^n*t^(2*n+1)) := by
  induction n with
  | zero => simpa [atanState,atanPoly] using And.intro (holds_point 0) h
  | succ n ih =>
    constructor
    · have e := (ih.1.add (ih.2.mul (holds_point (1/(2*(n:ℚ)+1))))).rounded
      push_cast at e
      convert e using 1 <;> first | rfl | (rw [atanPoly];ring)
    · have e := (ih.2.mul hs).rounded
      convert e using 1 <;> first | rfl | (rw [pow_succ (-1:ℝ),show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add];ring)

def atanBox (x : Box) := (atanState x ((point 0).sub (x.mul x)).rounded 40).1

theorem atanBox_sound {x : Box} {u : ℝ} (h : x.Holds u) : x.atanBox.Holds (atanPoly 40 u) := by
  apply (atanState_sound h _ 40).1
  simpa only [Rat.cast_zero,zero_sub,←sq] using ((holds_point 0).sub (h.mul h)).rounded

def unitAngle (x : Box) : Box :=
  if x.hi ≤ 1/2 then atanBox x else
    (precisePi.mul (point (1/4))).sub (atanBox (((point 1).sub x).div ((point 1).add x)).rounded)

def unitValid (x : Box) : Prop := x.hi ≤ 1/2 ∨ (1/2 < x.lo ∧ 0 < ((point 1).add x).lo)
instance (x : Box) : Decidable (unitValid x) := by unfold unitValid; infer_instance

theorem unitAngle_sound {x : Box} {u : ℝ} (h : x.Holds u) (valid : unitValid x) :
    x.unitAngle.Holds (if u≤1/2 then atanPoly 40 u else π/4-atanPoly 40 ((1-u)/(1+u))) := by
  unfold unitAngle
  split_ifs with hq hu hu
  · exact atanBox_sound h
  · exact False.elim (hu (h.2.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq)))
  · have lo := (valid.resolve_left hq).1
    exact False.elim ((not_lt_of_ge hu) ((by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr lo : (1:ℝ)/2 < x.lo).trans_le h.1))
  · have one : (point 1).Holds (1:ℝ) := by simpa using holds_point 1
    have v := ((one.sub h).div (one.add h) (valid.resolve_left hq).2).rounded
    have e := (precisePi_sound.mul (holds_point (1/4))).sub (atanBox_sound v)
    convert e using 1 <;> first | rfl | (push_cast;ring)

def inverseBox (x : Box) := ((point 1).div x).rounded

def angleBox (x : Box) :=
  if x.hi ≤ 1 then x.unitAngle else
    (precisePi.mul (point (1/2))).sub x.inverseBox.unitAngle

def angleValid (x : Box) : Prop :=
  if x.hi ≤ 1 then x.unitValid else 1 < x.lo ∧ x.inverseBox.unitValid
instance (x : Box) : Decidable (angleValid x) := by unfold angleValid; split <;> infer_instance

theorem angleBox_sound {x : Box} {u : ℝ} (h : x.Holds u) (valid : angleValid x) :
    x.angleBox.Holds (approxAngle u) := by
  change x.angleBox.Holds (if u≤1 then (if u≤1/2 then _ else _) else π/2-(if u⁻¹≤1/2 then _ else _))
  unfold angleValid at valid
  unfold angleBox
  by_cases k : x.hi ≤ 1
  · rw [if_pos k,if_pos (h.2.trans (by exact_mod_cast k))]
    exact unitAngle_sound h (by simpa [k] using valid)
  · rw [if_neg k] at valid ⊢
    have lo : (1:ℝ)<x.lo := by exact_mod_cast valid.1
    rw [if_neg (not_le.mpr (lo.trans_le h.1))]
    have one : (point 1).Holds (1:ℝ) := by simpa using holds_point 1
    have inv : x.inverseBox.Holds u⁻¹ := by
      simpa only [inverseBox,one_div] using (one.div h (zero_lt_one.trans valid.1)).rounded
    have e := (precisePi_sound.mul (holds_point (1/2))).sub (unitAngle_sound inv valid.2)
    convert e using 1 <;> first | rfl | (push_cast;ring)


end FriendlyGaussian.Box

namespace FriendlyGaussian
open Real MeasureTheory Set ProbabilityTheory

noncomputable abbrev halfVarianceNormal := gaussianReal 0 (1/2)

/-- Simultaneously passing the two correlated thresholds in independent coordinates
of variance one half. The first coordinate carries the sign change. -/
def jointEvent (b z : ℝ) : Set (ℝ × ℝ) :=
  {p | z ≤ √b * p.2 + √(1-b) * p.1 ∧ z ≤ √b * p.2 - √(1-b) * p.1}

theorem joint_probability {b : ℝ} (hb : 0 < b) (z : ℝ) :
    ((halfVarianceNormal.prod halfVarianceNormal) (jointEvent b z)).toReal =
      ∫ t, Q ((z + √(1-b) * |t|) / √b) ∂halfVarianceNormal := by
  have hs : MeasurableSet (jointEvent b z) := by
    exact (measurableSet_le (f := fun _ : ℝ × ℝ => z)
      (g := fun p => √b * p.2 + √(1-b) * p.1) measurable_const (by fun_prop)).inter
      (measurableSet_le (f := fun _ : ℝ × ℝ => z)
      (g := fun p => √b * p.2 - √(1-b) * p.1) measurable_const (by fun_prop))
  have section_eq (t : ℝ) : Prod.mk t ⁻¹' jointEvent b z =
      Ici ((z + √(1-b) * |t|) / √b) := by
    ext x
    change (z ≤ √b * x + √(1-b)*t ∧ z ≤ √b*x - √(1-b)*t) ↔ _ / √b ≤ x
    rw [div_le_iff₀ (sqrt_pos.mpr hb)]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
      have := mul_nonneg (sqrt_nonneg (1-b)) h
      constructor <;> intro h' <;> first | obtain ⟨_, _⟩ := h'; nlinarith | constructor <;> nlinarith
    · rw [abs_of_nonpos h]
      have := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg (1-b)) h
      constructor <;> intro h' <;> first | obtain ⟨_, _⟩ := h'; nlinarith | constructor <;> nlinarith
  rw [Measure.prod_apply hs, ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ (fun _ => measure_lt_top _ _))]
  have atomless : NullSingletonClass halfVarianceNormal :=
    nullSingletonClass_gaussianReal (by norm_num)
  simp_rw [section_eq, ← measure_congr (μ := halfVarianceNormal) Ioi_ae_eq_Ici, Q_probability]

theorem joint_density_integral {b : ℝ} (hb : 0 < b) (z : ℝ) :
    ((halfVarianceNormal.prod halfVarianceNormal) (jointEvent b z)).toReal =
      (∫ t : ℝ, exp (-t^2) * Q ((z + √(1-b) * |t|) / √b)) / √π := by
  rw [joint_probability hb, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have pdf (t : ℝ) : gaussianPDFReal 0 (1/2) t = (√π)⁻¹ * exp (-t^2) := by
    norm_num [gaussianPDFReal, show (2:ℝ)*π*2⁻¹=π by ring] <;> field_simp
  simp_rw [pdf, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, div_eq_inv_mul]



end FriendlyGaussian

namespace FriendlyGaussian
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

noncomputable def conditionalTail (c a z : ℝ) :=
  ∫ t, Q (c*z + a*|t|) ∂halfVarianceNormal

private theorem qc : Continuous Q :=
  continuous_iff_continuousAt.mpr fun z => (Q_derivative z).continuousAt

private theorem qbound (z : ℝ) : ‖Q z‖ ≤ 1 := by
  rw [← Q_probability, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa [halfVarianceNormal] using
    (show halfVarianceNormal (Ioi z) ≤ 1 from prob_le_one)))

private theorem conditional_deriv_integral (c a z : ℝ) :
    HasDerivAt (conditionalTail c a)
      (∫ t, (-exp (-(c*z+a*|t|)^2)/√π)*c ∂halfVarianceNormal) z := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := halfVarianceNormal)
    (F := fun x t : ℝ => Q (c*x+a*|t|)) (F' := fun x t => (-exp (-(c*x+a*|t|)^2)/√π)*c)
    (s := univ) (bound := fun _ => |c|/√π) univ_mem ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact .of_forall fun x => (qc.comp (by fun_prop)).aestronglyMeasurable
  · apply (integrable_const (1:ℝ)).mono' (qc.comp (by fun_prop)).aestronglyMeasurable
    exact .of_forall fun t => qbound _
  · exact (show Continuous _ by fun_prop).aestronglyMeasurable
  · filter_upwards with t x _
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (exp_pos _),
      abs_of_nonneg (sqrt_nonneg _)]
    calc exp _ / √π * |c| ≤ 1 / √π * |c| := by
           gcongr
           exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
         _ = _ := by ring
  · exact .of_forall fun t x _ => by
      simpa [Function.comp_def] using (Q_derivative _).comp x (((hasDerivAt_id x).const_mul c).add_const (a*|t|))

private theorem shifted_tail {c : ℝ} (hc : 0<c) (d : ℝ) :
    (∫ t in Ioi (0:ℝ), exp (-(c*t+d)^2)) = c⁻¹ * (Q d * √π) := by
  have scale := integral_comp_mul_left_Ioi (fun x : ℝ => exp (-(x+d)^2)) 0 hc
  simp only [mul_zero, smul_eq_mul] at scale
  rw [scale, Q_tail, div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_right_eq_self (fun x : ℝ => (Ioi d).indicator (fun u : ℝ => exp (-u^2)) x) d]
  apply integral_congr_ae
  exact .of_forall fun x => by
    by_cases hx : 0 < x
    · simp [indicator_of_mem, mem_Ioi, hx, show d < x+d by linarith]
    · simp [mem_Ioi, hx, show ¬d < x+d by linarith]

theorem conditional_derivative {c : ℝ} (hc : 0<c) (a z : ℝ) (hsq : c^2=1+a^2) :
    HasDerivAt (conditionalTail c a) (-2*exp (-z^2)*Q (a*z)/√π) z := by
  apply (conditional_deriv_integral c a z).congr_deriv
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have pdf (t : ℝ) : gaussianPDFReal 0 (1/2) t = (√π)⁻¹ * exp (-t^2) := by
    norm_num [gaussianPDFReal, show (2:ℝ)*π*2⁻¹=π by ring]; field_simp
  have sq (t : ℝ) : t^2+(c*z+a*t)^2=z^2+(c*t+a*z)^2 := by
    linear_combination (z^2-t^2)*hsq
  have point (t : ℝ) : gaussianPDFReal 0 (1/2) t • ((-exp (-(c*z+a*|t|)^2)/√π)*c) =
      ((-c/π)*exp (-z^2))*exp (-(c*|t|+a*z)^2) := by
    rw [pdf, smul_eq_mul]
    have comb : exp (-t^2)*exp (-(c*z+a*|t|)^2)=exp (-z^2)*exp (-(c*|t|+a*z)^2) := by
      rw [← exp_add, ← exp_add]
      congr 1
      have h := sq |t|
      rw [sq_abs] at h
      linarith
    calc
      _ = (-c/(√π)^2)*(exp (-t^2)*exp (-(c*z+a*|t|)^2)) := by ring
      _ = _ := by rw [sq_sqrt pi_pos.le, comb]; ring
  simp_rw [point]
  rw [integral_const_mul, integral_comp_abs (f := fun t => exp (-(c*t+a*z)^2)),
    shifted_tail hc, ← sq_sqrt pi_pos.le, sqrt_sq (sqrt_nonneg π)]
  field_simp [(sqrt_pos.mpr pi_pos).ne',hc.ne']

theorem qlimit : Tendsto Q atTop (𝓝 0) := by
  simp_rw [funext Q_tail]
  simpa using (tendsto_integral_Ioi_zero (f := fun t : ℝ => exp (-t^2)) (μ := volume)
    (tendsto_id (α := ℝ))).div_const (√π)

private theorem conditional_limit {c : ℝ} (hc : 0<c) (a : ℝ) :
    Tendsto (conditionalTail c a) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := halfVarianceNormal)
    (F := fun z t : ℝ => Q (c*z+a*|t|)) (f := fun _ => 0) (fun _ => 1)
    (.of_forall fun z => (qc.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun t => qbound _) (integrable_const _)
    (.of_forall fun t => qlimit.comp (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc)))
  change Tendsto (fun z => ∫ t, Q (c*z+a*|t|) ∂halfVarianceNormal) atTop (𝓝 0)
  simpa using h

theorem angular_limit {a : ℝ} (ha : 0 ≤ a) : Tendsto (F a) atTop (𝓝 0) := by
  let k (z t : ℝ) := exp (-(z^2)*(1+t^2))/(1+t^2)
  have kd (t : ℝ) : Tendsto (fun z => k z t) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity : 0<1+t^2))
    have he (z : ℝ) : -(1+t^2)*z^2 = -(z^2)*(1+t^2) := by ring
    simpa only [Function.comp_def, he, zero_div, k] using (tendsto_exp_atBot.comp h).div_const (1+t^2)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 a))
    (F := k) (f := fun _ => 0) (fun _ => 1)
    (.of_forall fun z => (show Continuous (k z) by
      unfold k; exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun t => by
      dsimp [k]
      rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
      exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))).trans (by nlinarith [sq_nonneg t]))
    (integrable_const _) (.of_forall kd)
  change Tendsto (fun z => Q z - (∫ t in (0:ℝ)..a, k z t)/π) atTop (𝓝 0)
  simp_rw [intervalIntegral.integral_of_le ha]
  simpa using qlimit.sub (h.div_const π)

theorem conditional_eq_angular {c a : ℝ} (hc : 0<c) (ha : 0 ≤ a) (hsq : c^2=1+a^2)
    (z : ℝ) : conditionalTail c a z = F a z := by
  let g (x : ℝ) := conditionalTail c a x - F a x
  have deriv0 (x : ℝ) : HasDerivAt g 0 x := by
    simpa only [g, Pi.sub_def, sub_self] using (conditional_derivative hc a x hsq).sub (threshold_derivative a x)
  have eq (x : ℝ) := is_const_of_deriv_eq_zero (fun y => (deriv0 y).differentiableAt)
    (fun y => (deriv0 y).deriv) x z
  have lim : Tendsto g atTop (𝓝 0) := by simpa [g] using (conditional_limit hc a).sub (angular_limit ha)
  have lim' : Tendsto g atTop (𝓝 (g z)) := tendsto_const_nhds.congr (fun x => (eq x).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique lim' lim)

/-- The interval certificate evaluates the probability of the simultaneous Gaussian
thresholds exactly, for every positive overlap up to and including one. -/
theorem joint_eq_overlap {b : ℝ} (hb : 0<b) (h1 : b≤1) (z : ℝ) :
    ((halfVarianceNormal.prod halfVarianceNormal) (jointEvent b z)).toReal = overlap b z := by
  have asp : aspect b = √(1-b)/√b := sqrt_div (sub_nonneg.mpr h1) _
  have eq (t : ℝ) : (z+√(1-b)*|t|)/√b = (√b)⁻¹*z+aspect b*|t| := by
    rw [asp]; ring
  rw [joint_probability hb]; simp_rw [eq]
  apply conditional_eq_angular (inv_pos.mpr (sqrt_pos.mpr hb)) (sqrt_nonneg _)
  rw [inv_pow, sq_sqrt hb.le, sq_sqrt (div_nonneg (sub_nonneg.mpr h1) hb.le)]
  field_simp [hb.ne']
  ring



end FriendlyGaussian

namespace FriendlyGaussian
open Real Set

/-- The square-root parametrization removes the singularity of the overlap
derivative at perfect correlation. -/
theorem root_loss_derivative {u : ℝ} (hu : 0<u) (hu1 : u^2<1) (z : ℝ) :
    HasDerivAt (fun t => Q z - overlap (1-t^2) z)
      (exp (-(z^2)/(1-u^2))/(π*√(1-u^2))) u := by
  have h := ((overlap_derivative (sub_pos.mpr hu1) (by nlinarith [sq_pos_of_pos hu]) z).comp u
    (((hasDerivAt_id u).pow 2).const_sub 1)).const_sub (Q z)
  apply h.congr_deriv
  rw [show 1-(1-u^2)=u^2 by ring,sqrt_mul (sub_nonneg.mpr hu1.le),sqrt_sq hu.le]
  field_simp [hu.ne',pi_pos.ne',(sqrt_pos.mpr (sub_pos.mpr hu1)).ne']
  simp [mul_comm]

/-- Uniform lower bound on the loss of joint probability near perfect overlap. -/
theorem overlap_endpoint_loss {b δ R z : ℝ} (hb : 0<b) (hδ : b≤δ) (h1 : δ<1)
    (hz : |z|≤R) :
    exp (-(R^2)/(1-δ))/π * √b ≤ Q z - overlap (1-b) z := by
  let f (t : ℝ) := Q z - overlap (1-t^2) z
  let d (t : ℝ) := exp (-(z^2)/(1-t^2))/(π*√(1-t^2))
  have sb := sqrt_pos.mpr hb
  have bs := sq_sqrt hb.le
  have small (t : ℝ) (ht : t ∈ Icc 0 (√b)) : t^2≤b := by
    calc t^2 ≤ (√b)^2 := pow_le_pow_left₀ ht.1 ht.2 2
         _ = b := bs
  have cont : ContinuousOn f (Icc 0 (√b)) := by
    intro t ht
    have pos : 0<1-t^2 := by linarith [small t ht]
    have ac : ContinuousAt (fun v : ℝ => aspect (1-v^2)) t := by
      unfold aspect
      exact ((show ContinuousAt (fun v : ℝ => 1-(1-v^2)) t by fun_prop).div
        (by fun_prop) pos.ne').sqrt
    exact (continuousAt_const.sub ((angular_derivative _ z).continuousAt.comp ac)).continuousWithinAt
  obtain ⟨t,ht,mean⟩ := exists_hasDerivAt_eq_slope f d sb cont (fun t ht =>
    root_loss_derivative ht.1 (by linarith [small t ⟨ht.1.le,ht.2.le⟩]) z)
  have ht2 := small t ⟨ht.1.le,ht.2.le⟩
  have den : 0<1-t^2 := by linarith
  have sq : z^2≤R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have ee : exp (-(R^2)/(1-δ)) ≤ exp (-(z^2)/(1-t^2)) := by
    apply exp_le_exp.mpr
    simp only [neg_div, neg_le_neg_iff]
    exact div_le_div₀ (sq_nonneg _) sq (sub_pos.mpr h1) (by linarith)
  have sd : √(1-t^2)≤1 := (sqrt_le_one).mpr (by nlinarith [sq_nonneg t])
  have lower : exp (-(R^2)/(1-δ))/π ≤ d t := by
    unfold d
    exact div_le_div₀ (exp_pos _).le ee (mul_pos pi_pos (sqrt_pos.mpr den))
      (by nlinarith [mul_le_mul_of_nonneg_left sd pi_pos.le])
  have f0 : f 0 = 0 := by simp [f,overlap,aspect,F]
  rw [f0,sub_zero,sub_zero,eq_div_iff sb.ne'] at mean
  calc _ ≤ d t * √b := mul_le_mul_of_nonneg_right lower sb.le
       _ = _ := by simpa [f,bs] using mean

private theorem probability_log_loss {p q v : ℝ} (hp : 0<p) (hq : 0<q) (hq1 : q≤1)
    (hv : 0≤v) (hl : v≤q-p) : log p ≤ log q - v := by
  have logratio := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at logratio
  have ratio : p/q ≤ 1-v := (div_le_iff₀ hq).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hq1 hv])
  linarith

private theorem entropy_upper {b : ℝ} (h1 : b<1) :
    -b*log b-(1-b)*log (1-b) ≤ b*(1-log b) := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr h1))
  rw [log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1.le)
  rw [mul_sub, mul_inv_cancel₀ (sub_pos.mpr h1).ne',mul_one] at hm
  linarith

private theorem penalty_mono {b δ q : ℝ} (hb : 0<b) (hδ : b≤δ)
    (hlog : log δ+log q≤ -1) :
    √b*(1-log b-log q) ≤ √δ*(1-log δ-log q) := by
  let f (u : ℝ) := √u*(1-log u-log q)
  have diff (u : ℝ) (hu : 0<u) : HasDerivAt f ((-1-log u-log q)/(2*√u)) u := by
    have h := ((hasDerivAt_id u).sqrt hu.ne').mul (((hasDerivAt_log hu.ne').const_sub 1).sub_const (log q))
    apply h.congr_deriv
    change 1/(2*√u)*(1-log u-log q) + √u*(-u⁻¹) = _
    field_simp [hu.ne',(sqrt_pos.mpr hu).ne']
    nlinarith [sq_sqrt hu.le]
  have mono : MonotoneOn f (Icc b δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u hu => (diff u (hb.trans_le hu.1)).continuousAt.continuousWithinAt
    · exact fun u hu => (diff u (hb.trans_le (interior_subset hu).1)).differentiableAt.differentiableWithinAt
    · intro u hu
      have mem := interior_subset hu
      have pos := hb.trans_le mem.1
      rw [(diff u pos).deriv]
      apply div_nonneg _ (by positivity)
      linarith [log_le_log pos mem.2]
  exact mono ⟨le_rfl,hδ⟩ ⟨hδ,le_rfl⟩ hδ

open MeasureTheory

theorem overlap_strictMonoOn (z : ℝ) : StrictMonoOn (fun t => overlap t z) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun t ht => (overlap_derivative ht.1 ht.2 z).continuousAt.continuousWithinAt
  · intro t ht
    have mt := interior_subset ht
    rw [(overlap_derivative mt.1 mt.2 z).deriv]
    exact div_pos (exp_pos _) (mul_pos (by positivity) (sqrt_pos.mpr (mul_pos mt.1 (sub_pos.mpr mt.2))))

theorem overlap_pos {s : ℝ} (hs : 0<s) (h1 : s<1) (z : ℝ) : 0<overlap s z := by
  have lo : 0<s/2 := by linarith
  have hi : s/2<1 := by linarith
  have nonneg : 0≤overlap (s/2) z := by
    rw [← joint_eq_overlap lo hi.le]; exact ENNReal.toReal_nonneg
  exact nonneg.trans_lt (overlap_strictMonoOn z ⟨lo,hi⟩ ⟨hs,h1⟩ (by linarith))

/-- The verifier's scalar test at δ implies the strict endpoint comparison
throughout the entire punctured interval, uniformly in the first threshold. -/
theorem boundary_score_lt_of_lower {b δ R z q : ℝ} (hb : 0<b) (hδ : b≤δ) (h1 : δ<1)
    (hz : |z|≤R) (hq : 0<q) (qr : q≤Q z) (hlog : log δ+log q≤ -1)
    (htest : √δ*(1-log δ-log q) < (1-δ)*(exp (-(R^2)/(1-δ))/π))
    (x y w : ℝ) :
    2*log 2 + 2*(-b*log b-(1-b)*log (1-b)) - 2*x^2 + 2*b*log (overlap b w)
        - 2*y^2 + 2*(1-b)*log (overlap (1-b) z)
      < 2*(-y^2+log 2+log (Q z)) := by
  let c := exp (-(R^2)/(1-δ))/π
  have hc : 0<c := div_pos (exp_pos _) pi_pos
  have b1 := hδ.trans_lt h1
  have q1 : Q z ≤ 1 := by rw [← Q_probability]; exact measureReal_le_one
  have logloss := probability_log_loss (overlap_pos (sub_pos.mpr b1) (by linarith) z)
    (hq.trans_le qr) q1 (mul_nonneg hc.le (sqrt_nonneg b)) (overlap_endpoint_loss hb hδ h1 hz)
  have lq := log_le_log hq qr
  have first : log (overlap b w) ≤ 0 := by
    apply log_nonpos (overlap_pos hb b1 w).le
    rw [← joint_eq_overlap hb b1.le]; exact measureReal_le_one
  have strict : √b*(1-log b-log q) < (1-b)*c := by
    calc _ ≤ _ := penalty_mono hb hδ hlog
         _ < (1-δ)*c := htest
         _ ≤ _ := by gcongr
  have pen := mul_lt_mul_of_pos_right strict (sqrt_pos.mpr hb)
  have fac : √b*(1-log b-log q)*√b = b*(1-log b-log q) := by
    rw [mul_right_comm, mul_self_sqrt hb.le]
  rw [fac] at pen
  have loss := mul_le_mul_of_nonneg_left logloss (sub_nonneg.mpr b1.le)
  nlinarith [entropy_upper b1, mul_nonpos_of_nonneg_of_nonpos hb.le first,
    mul_le_mul_of_nonneg_left lq hb.le, sq_nonneg x]

theorem boundary_score_lt {b δ R z : ℝ} (hb : 0<b) (hδ : b≤δ) (h1 : δ<1)
    (hz : |z|≤R) (hq : 0<Q R) (hlog : log δ+log (Q R)≤ -1)
    (htest : √δ*(1-log δ-log (Q R)) < (1-δ)*(exp (-(R^2)/(1-δ))/π))
    (x y w : ℝ) :
    2*log 2 + 2*(-b*log b-(1-b)*log (1-b)) - 2*x^2 + 2*b*log (overlap b w)
        - 2*y^2 + 2*(1-b)*log (overlap (1-b) z)
      < 2*(-y^2+log 2+log (Q z)) := by
  have qr : Q R ≤ Q z := by
    rw [← Q_probability,← Q_probability]
    exact measureReal_mono (Ioi_subset_Ioi (le_trans (le_abs_self _) hz))
  exact boundary_score_lt_of_lower hb hδ h1 hz hq qr hlog htest x y w



end FriendlyGaussian

namespace FriendlyGaussian
open Real Set Filter
open scoped Topology

/-- A positive differentiable density with concave logarithm has a log-concave
positive survival function. The boundary conditions specify the integration constant. -/
theorem log_concave_tail {p g : ℝ → ℝ} (hp : ∀ x, 0<p x) (hg : ∀ x, 0<g x)
    (dp : ∀ x, HasDerivAt p (-g x) x) (dg : Differentiable ℝ g)
    (lp : Tendsto p atTop (𝓝 0)) (lg : Tendsto g atTop (𝓝 0))
    (conc : ConcaveOn ℝ univ (fun x => log (g x))) :
    ConcaveOn ℝ univ (fun x => log (p x)) := by
  have ld (x : ℝ) := (dg x).hasDerivAt.log (hg x).ne'
  have anti := conc.antitoneOn_deriv (fun x _ => (ld x).differentiableAt)
  have bound (x : ℝ) : 0 ≤ deriv g x * p x + (g x)^2 := by
    let r := deriv g x / g x
    let h (t : ℝ) := r * p t + g t
    have dh (t : ℝ) : HasDerivAt h (r*(-g t)+deriv g t) t :=
      ((dp t).const_mul r).add (dg t).hasDerivAt
    have mono : AntitoneOn h (Ici x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici x)
      · exact fun t _ => (dh t).continuousAt.continuousWithinAt
      · exact fun t _ => (dh t).differentiableAt.differentiableWithinAt
      · intro t ht
        have hxt : x≤t := interior_subset ht
        have hratio := anti (mem_univ x) (mem_univ t) hxt
        rw [(ld t).deriv,(ld x).deriv] at hratio
        have := (div_le_iff₀ (hg t)).mp hratio
        rw [(dh t).deriv]
        dsimp [r]; linarith
    have lim : Tendsto h atTop (𝓝 0) := by simpa [h] using (lp.const_mul r).add lg
    have atx : 0≤h x := le_of_tendsto lim (eventually_atTop.mpr ⟨x,fun t ht =>
      mono (le_refl x) ht ht⟩)
    have prod := mul_nonneg atx (hg x).le
    dsimp [h,r] at prod
    field_simp [(hg x).ne'] at prod
    nlinarith
  have dlog (x : ℝ) := (dp x).log (hp x).ne'
  apply Antitone.concaveOn_univ_of_deriv (fun x => (dlog x).differentiableAt)
  have hd (x : ℝ) := ((dg x).hasDerivAt.neg.div (dp x) (hp x).ne')
  have rat : Antitone (fun x => -g x/p x) := by
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simp only [Pi.neg_apply]
    nlinarith [bound x]
  intro x y hxy
  rw [(dlog x).deriv,(dlog y).deriv]
  exact rat hxy

private theorem exp_limit : Tendsto (fun x : ℝ => exp (-x^2)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ)≠0)))

theorem Q_pos (x : ℝ) : 0<Q x := by
  have anti : StrictAnti Q := strictAnti_of_deriv_neg (fun x => by
    rw [(Q_derivative x).deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _)) (sqrt_pos.mpr pi_pos))
  have h : 0≤Q (x+1) := by rw [← Q_probability]; exact ENNReal.toReal_nonneg
  exact h.trans_lt (anti (show x<x+1 by linarith))

private theorem negsq : ConcaveOn ℝ univ (fun x : ℝ => -x^2) :=
  (even_two.convexOn_pow (𝕜 := ℝ)).neg

theorem Q_log_concave : ConcaveOn ℝ univ (fun x => log (Q x)) := by
  let g (x : ℝ) := exp (-x^2)/√π
  apply log_concave_tail (g := g) Q_pos (fun x => div_pos (exp_pos _) (sqrt_pos.mpr pi_pos))
  · exact fun x => by simpa [g,neg_div] using Q_derivative x
  · dsimp [g]; fun_prop
  · exact qlimit
  · simpa [g] using exp_limit.div_const (√π)
  · simpa [g,log_div (exp_pos _).ne' (sqrt_pos.mpr pi_pos).ne',sub_eq_add_neg,Pi.add_def] using
      negsq.add_const (-log (√π))

theorem overlap_log_concave {s : ℝ} (hs : 0<s) (h1 : s<1) :
    ConcaveOn ℝ univ (fun x => log (overlap s x)) := by
  let a := aspect s
  let g (x : ℝ) := (2/√π)*exp (-x^2)*Q (a*x)
  have ha : 0<a := sqrt_pos.mpr (div_pos (sub_pos.mpr h1) hs)
  have hk : 0<(2:ℝ)/√π := by positivity
  have qd : Differentiable ℝ Q := fun x => (Q_derivative x).differentiableAt
  apply log_concave_tail (g := g) (overlap_pos hs h1)
    (fun x => mul_pos (mul_pos hk (exp_pos _)) (Q_pos _))
  · intro x
    apply (overlap_threshold s x).congr_deriv
    dsimp [g,a]; ring
  · dsimp [g]; fun_prop
  · exact angular_limit ha.le
  · have lim := ((exp_limit.const_mul (2/√π)).mul (qlimit.comp (tendsto_id.const_mul_atTop ha)))
    simpa [g] using lim
  · have qa : ConcaveOn ℝ univ (fun x => log (Q (a*x))) :=
      by simpa [Function.comp_def,smul_eq_mul] using Q_log_concave.comp_linearMap (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    have h := ((concaveOn_const (log (2/√π)) (convex_univ (𝕜 := ℝ) (E := ℝ))).add negsq).add qa
    simpa only [g,log_mul (mul_pos hk (exp_pos _)).ne' (Q_pos _).ne',
      log_mul hk.ne' (exp_pos _).ne',log_exp,Pi.add_def] using h



end FriendlyGaussian

/-! Elementary optimization lemmas used in the interval certificate for MSS Assumption 1.5. -/
namespace FriendlyProfile
open Set

/-- Enclose the global maximum of a concave perturbation of a quadratic using
one certified function value and derivative. -/
theorem upper_tangent {v : ℝ → ℝ} (hv : ConcaveOn ℝ univ v) {s x : ℝ}
    (hd : HasDerivAt v s x) (y : ℝ) :
    -2*y^2+v y ≤ -2*x^2+v x+(s-4*x)^2/8 := by
  have h : v y ≤ v x+s*(y-x) := by
    rcases lt_trichotomy x y with xy|rfl|yx
    · have h := hv.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) xy hd
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr xy)] at h
      linarith
    · simp
    · have h := hv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) yx hd
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr yx)] at h
      linarith
  nlinarith [sq_nonneg (4*y-s)]

/-- The profiled second derivative is the Schur complement after maximizing
in two separate coordinates. Its strict negativity certifies the full Hessian. -/
theorem hessian_negative (a b c d e : ℝ) (ha : a<0) (hb : b<0)
    (h : e-c^2/a-d^2/b<0) (x y t : ℝ) (nz : x≠0 ∨ y≠0 ∨ t≠0) :
    a*x^2 + b*y^2 + 2*c*x*t + 2*d*y*t + e*t^2 < 0 := by
  by_cases ht : t=0
  · subst t; rcases nz with hx|hy|h0
    · nlinarith [mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hx),
        mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg y)]
    · nlinarith [mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hy),
        mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg x)]
    · exact (h0 rfl).elim
  have eq : a*x^2 + b*y^2 + 2*c*x*t + 2*d*y*t + e*t^2 =
      a*(x+c*t/a)^2 + b*(y+d*t/b)^2 + (e-c^2/a-d^2/b)*t^2 := by
    field_simp [ha.ne,hb.ne]; ring
  rw [eq]
  linarith [mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (x+c*t/a)),
    mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg (y+d*t/b)),
    mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero ht)]

/-- Profiling each coordinate contributes strictly less than four units of
curvature, while twice the entropy contributes at most minus eight. -/
theorem profile_negative {b u v : ℝ} (hb : 0<b) (hb' : b<1) (hu : u<4) (hv : v<4) :
    -2/(b*(1-b))+u+v<0 := by
  have pos : 0<b*(1-b) := mul_pos hb (by linarith)
  have h : -2/(b*(1-b)) ≤ -8 := (div_le_iff₀ pos).mpr (by nlinarith [sq_nonneg (2*b-1)])
  linarith




end FriendlyProfile

namespace FriendlyGaussian
open Real Set MeasureTheory

noncomputable def scoreTerm (γ s w x : ℝ) :=
  -2*x^2 + 2*w*log (overlap s (γ+x))

noncomputable def score (γ b x y : ℝ) :=
  2*log 2 + 2*binEntropy b + scoreTerm γ b b x + scoreTerm γ (1-b) (1-b) y

theorem overlap_antitone {s : ℝ} (hs : 0<s) (h1 : s≤1) : Antitone (overlap s) := by
  intro z w hzw
  rw [← joint_eq_overlap hs h1, ← joint_eq_overlap hs h1]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro p hp
  exact ⟨hzw.trans hp.1,hzw.trans hp.2⟩

private theorem term_box {s u w l γ₀ γ : ℝ} (hs : 0<s) (hsu : s≤u) (hu : u<1)
    (hl : 0≤l) (hlw : l≤w) (hg : γ₀≤γ) (x : ℝ) :
    scoreTerm γ s w x ≤ scoreTerm γ₀ u l x := by
  have hsu' := (overlap_strictMonoOn (γ+x)).monotoneOn
    (show s ∈ Ioo 0 1 from ⟨hs,hsu.trans_lt hu⟩)
    (show u ∈ Ioo 0 1 from ⟨hs.trans_le hsu,hu⟩) hsu
  have hh := log_le_log (overlap_pos hs (hsu.trans_lt hu) _) (hsu'.trans
    (overlap_antitone (hs.trans_le hsu) hu.le (show γ₀+x ≤ γ+x by linarith)))
  have lp : log (overlap s (γ+x)) ≤ 0 := by
    apply log_nonpos (overlap_pos hs (hsu.trans_lt hu) _).le
    rw [← joint_eq_overlap hs (hsu.trans hu.le)]
    exact measureReal_le_one
  unfold scoreTerm
  linarith [mul_le_mul_of_nonpos_right hlw lp, mul_le_mul_of_nonneg_left hh hl]

theorem score_box {l b u γ₀ γ : ℝ} (hl : 0<l) (hlb : l≤b) (hbu : b≤u) (hu : u≤1/2)
    (hg : γ₀≤γ) (x y : ℝ) :
    score γ b x y ≤ 2*log 2 + 2*binEntropy u + scoreTerm γ₀ u l x + scoreTerm γ₀ (1-l) (1-u) y := by
  have hb := hl.trans_le hlb
  have ent := binEntropy_strictMonoOn.monotoneOn
    (show b ∈ Icc 0 (2:ℝ)⁻¹ from ⟨hb.le,by linarith⟩)
    (show u ∈ Icc 0 (2:ℝ)⁻¹ from ⟨(hb.trans_le hbu).le,by linarith⟩) hbu
  have f := term_box hb hbu (by linarith) hl.le hlb hg x
  have g := term_box (show 0<1-b by linarith) (show 1-b≤1-l by linarith)
    (by linarith) (show 0≤1-u by linarith) (show 1-u≤1-b by linarith) hg y
  unfold score
  linarith

noncomputable def logSlope (γ s w v : ℝ) :=
  2*w*((-2*exp (-(γ+v)^2)*Q (aspect s*(γ+v))/√π)/overlap s (γ+v))

noncomputable def tangentBound (γ s w v : ℝ) :=
  scoreTerm γ s w v + (logSlope γ s w v - 4*v)^2/8

/-- The candidate v is arbitrary. Its numerical selection never enters the proof. -/
theorem tangent_bound {γ s w : ℝ} (hs : 0<s) (h1 : s<1)
    (hw : 0≤w) (v x : ℝ) :
    scoreTerm γ s w x ≤ tangentBound γ s w v := by
  have dz := (overlap_threshold s (γ+v)).comp v ((hasDerivAt_id v).const_add γ)
  have hd := (dz.log (overlap_pos hs h1 _).ne').const_mul (2*w)
  have shift := (overlap_log_concave hs h1).comp_affineMap
    (AffineEquiv.constVAdd ℝ ℝ γ).toAffineMap
  have hc : ConcaveOn ℝ univ (fun x => log (overlap s (γ+x))) := by
    simpa [Function.comp_def] using shift
  apply FriendlyProfile.upper_tangent (hc.smul (show 0≤2*w by positivity)) _ x
  simpa [logSlope,Function.comp_def] using hd

theorem certified_box_bound {l b u γ₀ γ : ℝ} (hl : 0<l) (hlb : l≤b) (hbu : b≤u)
    (hu : u≤1/2) (hg : γ₀≤γ) (v₁ v₂ x y : ℝ) :
    score γ b x y ≤ 2*log 2 + 2*binEntropy u +
      tangentBound γ₀ u l v₁ + tangentBound γ₀ (1-l) (1-u) v₂ := by
  calc _ ≤ _ := score_box hl hlb hbu hu hg x y
       _ ≤ _ := by
         have h := tangent_bound (hl.trans_le (hlb.trans hbu)) (by linarith) hl.le v₁ x (γ := γ₀)
         have k := tangent_bound (show 0<1-l by linarith) (by linarith)
           (show 0≤1-u by linarith) v₂ y (γ := γ₀)
         linarith

/-- On the six intervals closest to the endpoint, discarding the first
nonpositive term gives the simpler bound used by the boundary verifier. -/
theorem reduced_box_bound {l b u γ₀ γ : ℝ} (hl : 0<l) (hlb : l≤b) (hbu : b≤u)
    (hu : u≤1/2) (hg : γ₀≤γ) (v x y : ℝ) :
    score γ b x y ≤ 2*log 2 + 2*binEntropy u + tangentBound γ₀ (1-l) (1-u) v := by
  have box := score_box hl hlb hbu hu hg x y
  have hpos := hl.trans_le (hlb.trans hbu)
  have h1 : u<1 := by linarith
  have lp : log (overlap u (γ₀+x)) ≤ 0 := by
    apply log_nonpos (overlap_pos hpos h1 _).le
    rw [← joint_eq_overlap hpos h1.le]; exact measureReal_le_one
  have k := tangent_bound (show 0<1-l by linarith) (by linarith)
    (show 0≤1-u by linarith) v y (γ := γ₀)
  have h : scoreTerm γ₀ u l x ≤ 0 := by
    unfold scoreTerm; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl.le lp,sq_nonneg x]
  linarith





end FriendlyGaussian

namespace FriendlyGaussian
open Real Set MeasureTheory

noncomputable def firstScore (γ x : ℝ) := -x^2 + log 2 + log (Q (γ+x))
noncomputable def firstPeak (γ : ℝ) := ⨆ x : ℝ, firstScore γ x

private theorem logQ_nonpos (z : ℝ) : log (Q z) ≤ 0 := by
  apply log_nonpos (Q_pos _).le
  rw [← Q_probability]; exact measureReal_le_one

private theorem max_exists (γ : ℝ) : ∃ v : ℝ, ∀ x, firstScore γ x ≤ firstScore γ v := by
  let R := |log (Q γ)|+2
  have hr : 2≤R := by dsimp [R]; linarith [abs_nonneg (log (Q γ))]
  have hz : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith,by linarith⟩
  have qc : Continuous Q := continuous_iff_continuousAt.mpr (fun z => (Q_derivative z).continuousAt)
  have cont : Continuous (firstScore γ) := by
    unfold firstScore
    exact (by fun_prop : Continuous (fun x : ℝ => -x^2+log 2)).add
      ((qc.comp (continuous_const.add continuous_id)).log (fun _ => (Q_pos _).ne'))
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ cont.continuousOn
  refine ⟨v,fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact hm hx
  apply le_trans _ (hm hz)
  have out : R≤|x| := by
    by_contra! h
    exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
  have hsq := pow_le_pow_left₀ (show 0≤R by linarith) out 2
  rw [sq_abs] at hsq
  have h2 : -log (Q γ) ≤ R := by dsimp [R]; linarith [neg_le_abs (log (Q γ))]
  simp only [firstScore,add_zero]
  nlinarith [logQ_nonpos (γ+x), sq_nonneg (R-1)]

theorem firstPeak_attained (γ : ℝ) : ∃ v, firstPeak γ = firstScore γ v := by
  obtain ⟨v,hv⟩ := max_exists γ
  exact ⟨v,le_antisymm (ciSup_le hv) (le_ciSup ⟨_,forall_mem_range.mpr hv⟩ v)⟩

theorem firstScore_le_peak (γ x : ℝ) : firstScore γ x ≤ firstPeak γ := by
  obtain ⟨v,hv⟩ := max_exists γ
  exact le_ciSup ⟨_,forall_mem_range.mpr hv⟩ x

theorem firstPeak_strictAnti : StrictAnti firstPeak := by
  have qa : StrictAnti Q := strictAnti_of_deriv_neg (fun z => by
    rw [(Q_derivative z).deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _)) (sqrt_pos.mpr pi_pos))
  intro γ η h
  obtain ⟨v,hv⟩ := firstPeak_attained η
  rw [hv]
  apply lt_of_lt_of_le _ (firstScore_le_peak γ v)
  unfold firstScore
  linarith [log_lt_log (Q_pos _) (qa (show γ+v<η+v by linarith))]

theorem firstPeak_concave : ConcaveOn ℝ univ firstPeak := by
  refine ⟨convex_univ,?_⟩
  intro γ _ η _ a b ha hb hab
  obtain ⟨v,hv⟩ := firstPeak_attained γ
  obtain ⟨w,hw⟩ := firstPeak_attained η
  rw [hv,hw]
  apply le_trans _ (firstScore_le_peak _ (a*v+b*w))
  have q := Q_log_concave.2 (mem_univ (γ+v)) (mem_univ (η+w)) ha hb hab
  have sq := (even_two.convexOn_pow (𝕜 := ℝ)).2 (mem_univ v) (mem_univ w) ha hb hab
  simp only [smul_eq_mul] at q sq ⊢
  rw [show a*(γ+v)+b*(η+w)=a*γ+b*η+(a*v+b*w) by ring] at q
  unfold firstScore
  nlinarith [congrArg (fun t : ℝ => t*log 2) hab]

noncomputable def firstSlope (γ v : ℝ) :=
  -2*v+(-exp (-(γ+v)^2)/√π)/Q (γ+v)

theorem firstPeak_tangent (γ v : ℝ) :
    firstPeak γ ≤ firstScore γ v + (firstSlope γ v)^2/4 := by
  obtain ⟨w,hw⟩ := firstPeak_attained γ
  rw [hw]
  have shift := Q_log_concave.comp_affineMap (AffineEquiv.constVAdd ℝ ℝ γ).toAffineMap
  have hc : ConcaveOn ℝ univ (fun x => log (Q (γ+x))) := by simpa [Function.comp_def] using shift
  have d := (((Q_derivative (γ+v)).comp v ((hasDerivAt_id v).const_add γ)).log (Q_pos _).ne').const_mul 2
  have t := FriendlyProfile.upper_tangent (hc.smul (c := 2) (by norm_num)) (by
    simpa only [smul_eq_mul,Pi.smul_def,Function.comp_def,id_eq,one_mul,mul_one] using d) w
  simp only [smul_eq_mul] at t
  unfold firstScore firstSlope
  nlinarith

theorem firstPeak_continuous : Continuous firstPeak :=
  continuousOn_univ.mp (firstPeak_concave.continuousOn isOpen_univ)

/-- A positive sample at the left endpoint and a negative tangent upper bound at
the right endpoint enclose the unique zero of the optimized first moment. -/
theorem critical_bracket {l u v w : ℝ} (hlu : l≤u) (hl : 0<firstScore l v)
    (hu : firstScore u w + (firstSlope u w)^2/4 < 0) :
    ∃ γ ∈ Ioo l u, firstPeak γ = 0 ∧ ∀ η, firstPeak η = 0 → η=γ := by
  have pos := hl.trans_le (firstScore_le_peak l v)
  have neg := (firstPeak_tangent u w).trans_lt hu
  obtain ⟨γ,hm,hγ⟩ := intermediate_value_Icc' hlu firstPeak_continuous.continuousOn
    (show (0:ℝ) ∈ Icc (firstPeak u) (firstPeak l) from ⟨neg.le,pos.le⟩)
  refine ⟨γ,⟨lt_of_le_of_ne hm.1 ?_,lt_of_le_of_ne hm.2 ?_⟩,hγ,fun η hη =>
    firstPeak_strictAnti.injective (hη.trans hγ.symm)⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- The numerical bracket is wide enough to contain the perturbations of the
critical parameter required in Assumption 1.5. -/
theorem critical_window {v w : ℝ} (hl : 0<firstScore 0.24841951 v)
    (hu : firstScore 0.24841959 w + (firstSlope 0.24841959 w)^2/4 < 0) :
    ∃ γ, firstPeak γ = 0 ∧ (∀ η, firstPeak η = 0 → η=γ) ∧
      Icc (γ-10^(-25:ℤ)) (γ+10^(-25:ℤ)) ⊆ Icc (0.24841950:ℝ) 0.24841960 := by
  obtain ⟨γ,hm,hγ,unique⟩ := critical_bracket (by norm_num) hl hu
  refine ⟨γ,hγ,unique,?_⟩
  intro ζ hz
  obtain ⟨low,high⟩ := hm
  obtain ⟨left,right⟩ := hz
  constructor <;> norm_num at * <;> linarith

theorem firstPeak_unique (γ : ℝ) : ∃! v, firstScore γ v = firstPeak γ := by
  obtain ⟨v,hv⟩ := firstPeak_attained γ
  refine ⟨v,hv.symm,fun w hw => ?_⟩
  have shift := Q_log_concave.comp_affineMap (AffineEquiv.constVAdd ℝ ℝ γ).toAffineMap
  have hc : ConcaveOn ℝ univ (fun x => log (Q (γ+x))) := by simpa [Function.comp_def] using shift
  have strict : StrictConcaveOn ℝ univ (firstScore γ) :=
    (((even_two.strictConvexOn_pow (by norm_num)).neg.add_const (log 2)).add_concaveOn hc)
  apply strict.eq_of_isMaxOn _ _ (mem_univ _) (mem_univ _)
  · exact fun t _ => (firstScore_le_peak γ t).trans_eq hw.symm
  · exact fun t _ => (firstScore_le_peak γ t).trans_eq hv

theorem overlap_half (z : ℝ) : overlap (1/2) z = (Q z)^2 := by
  have ha : aspect (1/2) = 1 := by norm_num [aspect]
  let g (x : ℝ) := overlap (1/2) x - (Q x)^2
  have hd (x : ℝ) : HasDerivAt g 0 x := by
    apply ((overlap_threshold (1/2) x).sub ((Q_derivative x).pow 2)).congr_deriv
    rw [ha,one_mul]; ring
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) z 0
  have f0 : overlap (1/2) 0 = 1/4 := by
    rw [overlap,ha,evaluator_eq (by norm_num)]
    simp [arctan_one]; field_simp
  change overlap (1/2) z - (Q z)^2 = overlap (1/2) 0 - (Q 0)^2 at he
  rw [f0,show Q 0=1/2 by simp [Q]] at he
  linarith

theorem center_score (γ x y : ℝ) :
    score γ (1/2) x y = 2*firstScore γ x+2*firstScore γ y := by
  unfold score scoreTerm firstScore
  rw [show (1:ℝ)-1/2=1/2 by norm_num,overlap_half,overlap_half,log_pow,log_pow,
    show (1:ℝ)/2=2⁻¹ by ring,binEntropy_two_inv]
  ring

theorem endpoint_score (γ x y : ℝ) :
    score γ 0 x y = -2*x^2+2*firstScore γ y := by
  have ho (t : ℝ) : overlap 1 t=Q t := by simp [overlap,aspect,F]
  simp [score,scoreTerm,firstScore,ho]; ring

theorem score_symmetry (γ b x y : ℝ) : score γ (1-b) y x = score γ b x y := by
  simp [score,binEntropy,sub_sub_cancel]; ring

theorem candidate_scores (γ : ℝ) :
    ∃ v, (∀ w, firstScore γ w = firstPeak γ ↔ w=v) ∧
      score γ 0 0 v = 2*firstPeak γ ∧ score γ (1/2) v v = 4*firstPeak γ ∧
      (∀ x y, score γ (1/2) x y = 4*firstPeak γ ↔ x=v ∧ y=v) := by
  obtain ⟨v,hv,hu⟩ := firstPeak_unique γ
  refine ⟨v,fun w => ⟨hu w,fun e => e ▸ hv⟩,?_,?_,?_⟩
  · rw [endpoint_score,hv]; ring
  · rw [center_score,hv]; ring
  · intro x y
    rw [center_score]
    constructor
    · intro h
      have hx := firstScore_le_peak γ x
      have hy := firstScore_le_peak γ y
      exact ⟨hu x (by linarith),hu y (by linarith)⟩
    · rintro ⟨rfl,rfl⟩; rw [hv]; ring

/-- Near zero overlap every threshold pair is strictly below the endpoint
optimum. The two scalar comparisons are those checked in boundary.py. -/
theorem near_endpoint_strict {γ b δ R : ℝ} (hb : 0<b) (hδ : b≤δ) (hhalf : δ≤1/2)
    (hR : |γ|+1≤R) (hq : 0<Q R) (hlog : log δ+log (Q R)≤ -1)
    (htest : √δ*(1-log δ-log (Q R)) < (1-δ)*(exp (-(R^2)/(1-δ))/π))
    (hfar : 2*log 2+2*binEntropy δ-2 < 2*firstPeak γ) (x y : ℝ) :
    score γ b x y < 2*firstPeak γ := by
  have h1 : δ<1 := by linarith
  have b1 := hδ.trans_lt h1
  by_cases hy : |y|≤1
  · have hz := (abs_add_le γ y).trans (by linarith : |γ|+|y|≤R)
    have bd := boundary_score_lt hb hδ h1 hz hq hlog htest x y (γ+x)
    have he : binEntropy b = -b*log b-(1-b)*log (1-b) := by simp [binEntropy]; ring
    unfold score scoreTerm
    rw [he]
    have peak := firstScore_le_peak γ y
    unfold firstScore at peak
    linarith
  · have ysq : 1≤y^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (le_of_lt (lt_of_not_ge hy)) 2
      simpa using h
    have lp (s : ℝ) (hs : 0<s) (hs' : s<1) (z : ℝ) : log (overlap s z) ≤ 0 := by
      apply log_nonpos (overlap_pos hs hs' _).le
      rw [← joint_eq_overlap hs hs'.le]; exact measureReal_le_one
    have e := binEntropy_strictMonoOn.monotoneOn
      (show b ∈ Icc 0 (2:ℝ)⁻¹ from ⟨hb.le,by linarith⟩)
      (show δ ∈ Icc 0 (2:ℝ)⁻¹ from ⟨hb.le.trans hδ,by linarith⟩) hδ
    have t₁ := mul_nonpos_of_nonneg_of_nonpos hb.le (lp b hb b1 (γ+x))
    have t₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b1.le)
      (lp (1-b) (sub_pos.mpr b1) (by linarith) (γ+y))
    unfold score scoreTerm
    nlinarith [sq_nonneg x]




end FriendlyGaussian

namespace FriendlyGaussian
open Real Filter Set
open scoped Topology

noncomputable def fb (b z : ℝ) := exp (-z^2/b)/(2*π*√(b*(1-b)))
noncomputable def fz (b z : ℝ) := -2*exp (-z^2)*Q (aspect b*z)/√π
noncomputable def fbb (b z : ℝ) := fb b z*(z^2/b^2-1/(2*b)+1/(2*(1-b)))
noncomputable def fbz (b z : ℝ) := (-2*z/b)*fb b z
noncomputable def fzz (b z : ℝ) := -2*z*fz b z+2*aspect b/π*exp (-z^2/b)

theorem fb_threshold (b z : ℝ) : HasDerivAt (fb b) (fbz b z) z := by
  have h := ((((((hasDerivAt_id z).pow 2).neg.div_const b).exp).div_const (2*π*√(b*(1-b)))))
  apply h.congr_deriv
  simp [fbz,fb]; ring

theorem fb_overlap {b : ℝ} (lo : 0<b) (hi : b<1) (z : ℝ) :
    HasDerivAt (fun s => fb s z) (fbb b z) b := by
  have t := hasDerivAt_id b
  have w := t.mul (t.const_sub 1)
  have d := (w.sqrt (mul_pos lo (sub_pos.mpr hi)).ne').const_mul (2*π)
  have n := ((hasDerivAt_const b (-z^2)).div t lo.ne').exp
  have h := n.div d (by dsimp; positivity [sub_pos.mpr hi])
  apply h.congr_deriv
  let E := exp (-z^2/b)
  let r := √(b*(1-b))
  have rs : r^2=b*(1-b) := sq_sqrt (mul_pos lo (sub_pos.mpr hi)).le
  have rp : 0<r := sqrt_pos.mpr (mul_pos lo (sub_pos.mpr hi))
  change (E*((0*b-(-z^2)*1)/b^2)*(2*π*r) - E*(2*π*((1*(1-b)+b*(-1))/(2*r)))) /
    (2*π*r)^2 = E/(2*π*r)*(z^2/b^2-1/(2*b)+1/(2*(1-b)))
  have dr : 2*π*((1*(1-b)+b*(-1))/(2*r))=(2*π*r)*(1/(2*b)-1/(2*(1-b))) := by
    field_simp [rp.ne',lo.ne',(sub_pos.mpr hi).ne']
    linear_combination (2*b-1)*rs
  rw [dr]
  field_simp [rp.ne',lo.ne',pi_pos.ne',(sub_pos.mpr hi).ne']
  ring

theorem fz_threshold {b : ℝ} (lo : 0<b) (hi : b<1) (z : ℝ) :
    HasDerivAt (fz b) (fzz b z) z := by
  have de := (((hasDerivAt_id z).pow 2).neg.exp).const_mul (-2)
  have dq := (Q_derivative _).comp z ((hasDerivAt_id z).const_mul (aspect b))
  apply ((de.mul dq).div_const (√π)).congr_deriv
  have asq : (aspect b)^2=(1-b)/b := sq_sqrt (div_nonneg (sub_nonneg.mpr hi.le) lo.le)
  have ex : exp (-z^2)*exp (-(aspect b*z)^2)=exp (-z^2/b) := by
    rw [← exp_add]; congr 1
    rw [mul_pow,asq]; field_simp; ring
  change ((-2*(exp (-z^2)*(-(2*z^1*1))))*Q (aspect b*z)+
    (-2*exp (-z^2))*((-exp (-(aspect b*z)^2)/√π)*(aspect b*1)))/√π = _
  calc
    _ = -2*z*fz b z + 2*aspect b/(√π)^2*(exp (-z^2)*exp (-(aspect b*z)^2)) := by
      unfold fz; ring
    _ = _ := by rw [ex,sq_sqrt pi_pos.le]; rfl

theorem fz_overlap {b : ℝ} (lo : 0<b) (hi : b<1) (z : ℝ) :
    HasDerivAt (fun s => fz s z) (fbz b z) b := by
  have pos := div_pos (sub_pos.mpr hi) lo
  have ap : 0<aspect b := sqrt_pos.mpr pos
  have asq : (aspect b)^2=(1-b)/b := sq_sqrt pos.le
  have root : √(b*(1-b))=b*aspect b := by
    apply (sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    calc _ = b^2*((1-b)/b) := by field_simp
         _ = _ := by rw [← asq]; ring
  have da := ((((hasDerivAt_id b).const_sub (1:ℝ)).div (hasDerivAt_id b) lo.ne').sqrt pos.ne')
  have a' : HasDerivAt aspect (-1/(2*b^2*aspect b)) b := by
    apply da.congr_deriv
    change ((-1*b-(1-b)*1)/b^2)/(2*aspect b) = _
    field_simp [lo.ne',ap.ne']; ring
  have dq := (Q_derivative (aspect b*z)).comp b (a'.mul_const z)
  apply ((dq.const_mul (-2*exp (-z^2))).div_const (√π)).congr_deriv
  have ex : exp (-z^2)*exp (-(aspect b*z)^2)=exp (-z^2/b) := by
    rw [← exp_add]; congr 1
    rw [mul_pow,asq]; field_simp; ring
  change -2*exp (-z^2)*((-exp (-(aspect b*z)^2)/√π)*(-1/(2*b^2*aspect b)*z))/√π = _
  calc _ = (-z/(b^2*aspect b*(√π)^2))*(exp (-z^2)*exp (-(aspect b*z)^2)) := by ring
       _ = _ := by rw [ex,sq_sqrt pi_pos.le]; unfold fbz fb; rw [root]; ring

private theorem along_path {f p q : ℝ → ℝ → ℝ} {B Z : ℝ → ℝ} {t db dz : ℝ}
    (hB : HasDerivAt B db t) (hZ : HasDerivAt Z dz t) (lo : 0<B t) (hi : B t<1)
    (hp : ∀ b z, 0<b → b<1 → HasDerivAt (fun s => f s z) (p b z) b)
    (hq : ∀ b z, 0<b → b<1 → HasDerivAt (f b) (q b z) z)
    (cp : ContinuousAt (Function.uncurry p) (B t,Z t))
    (cq : ContinuousAt (Function.uncurry q) (B t,Z t)) :
    HasDerivAt (fun u => f (B u) (Z u)) (p (B t) (Z t)*db+q (B t) (Z t)*dz) t := by
  let L (v : ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have cL : Continuous L := by unfold L; fun_prop
  have near : ∀ᶠ v : ℝ × ℝ in 𝓝 (B t,Z t), v.1 ∈ Ioo 0 1 :=
    continuous_fst.continuousAt (Ioo_mem_nhds lo hi)
  have joint := hasStrictFDerivAt_uncurry_coprod (f := f)
    (f₁ := fun b z => L (p b z)) (f₂ := fun b z => L (q b z))
    (near.mono fun v hv => (hp v.1 v.2 hv.1 hv.2).hasFDerivAt)
    (near.mono fun v hv => (hq v.1 v.2 hv.1 hv.2).hasFDerivAt)
    (cL.continuousAt.comp cp) (cL.continuousAt.comp cq)
  have path := joint.hasFDerivAt.comp_hasDerivAt t (hB.prodMk hZ)
  change HasDerivAt (fun u => f (B u) (Z u)) (db*p (B t) (Z t)+dz*q (B t) (Z t)) t at path
  simpa only [mul_comm] using path

private theorem qcont : Continuous Q :=
  continuous_iff_continuousAt.mpr (fun x => (Q_derivative x).continuousAt)

private theorem fb_cont {b z : ℝ} (lo : 0<b) (hi : b<1) :
    ContinuousAt (Function.uncurry fb) (b,z) := by
  unfold Function.uncurry fb
  fun_prop (disch := first | positivity [sub_pos.mpr hi] | exact lo.ne')

private theorem fz_cont {b z : ℝ} (lo : 0<b) :
    ContinuousAt (Function.uncurry fz) (b,z) := by
  unfold Function.uncurry fz aspect
  have hQ : Continuous Q := qcont
  fun_prop (disch := first | positivity | exact lo.ne')

theorem overlap_path {B Z : ℝ → ℝ} {t db dz : ℝ}
    (hB : HasDerivAt B db t) (hZ : HasDerivAt Z dz t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => overlap (B u) (Z u)) (fb (B t) (Z t)*db+fz (B t) (Z t)*dz) t :=
  along_path hB hZ lo hi (fun _ z l h => overlap_derivative l h z)
    (fun b z _ _ => overlap_threshold b z) (fb_cont lo hi) (fz_cont lo)

private theorem fbz_cont {b z : ℝ} (lo : 0<b) (hi : b<1) :
    ContinuousAt (Function.uncurry fbz) (b,z) := by
  unfold Function.uncurry fbz fb
  fun_prop (disch := first | positivity [sub_pos.mpr hi] | exact lo.ne')

theorem fb_path {B Z : ℝ → ℝ} {t db dz : ℝ}
    (hB : HasDerivAt B db t) (hZ : HasDerivAt Z dz t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => fb (B u) (Z u)) (fbb (B t) (Z t)*db+fbz (B t) (Z t)*dz) t := by
  apply along_path hB hZ lo hi (fun _ z l h => fb_overlap l h z)
    (fun b z _ _ => fb_threshold b z) _ (fbz_cont lo hi)
  unfold Function.uncurry fbb fb
  fun_prop (disch := first | positivity [sub_pos.mpr hi] | exact lo.ne')

theorem fz_path {B Z : ℝ → ℝ} {t db dz : ℝ}
    (hB : HasDerivAt B db t) (hZ : HasDerivAt Z dz t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => fz (B u) (Z u)) (fbz (B t) (Z t)*db+fzz (B t) (Z t)*dz) t := by
  apply along_path hB hZ lo hi (fun _ z l h => fz_overlap l h z)
    (fun _ z l h => fz_threshold l h z) (fbz_cont lo hi)
  unfold Function.uncurry fzz fz aspect
  have hQ : Continuous Q := qcont
  fun_prop (disch := first | positivity [sub_pos.mpr hi] | exact lo.ne')

noncomputable def Gxx (b z : ℝ) :=
  -4+2*b*(fzz b z/overlap b z-(fz b z/overlap b z)^2)
noncomputable def Gbx (b z : ℝ) :=
  2*fz b z/overlap b z+2*b*(fbz b z/overlap b z-(fz b z/overlap b z)*(fb b z/overlap b z))
noncomputable def Gbb (b z : ℝ) :=
  4*fb b z/overlap b z+2*b*(fbb b z/overlap b z-(fb b z/overlap b z)^2)

noncomputable def termSlope (γ db dx b x : ℝ) :=
  -4*x*dx + 2*db*log (overlap b (γ+x)) +
    2*b*((fb b (γ+x)*db+fz b (γ+x)*dx)/overlap b (γ+x))

theorem term_path {B X : ℝ → ℝ} {t db dx : ℝ} (γ : ℝ)
    (hB : HasDerivAt B db t) (hX : HasDerivAt X dx t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => scoreTerm γ (B u) (B u) (X u))
      (termSlope γ db dx (B t) (X t)) t := by
  have df := overlap_path hB (hX.const_add γ) lo hi
  have lg := df.log (overlap_pos lo hi _).ne'
  apply (((hX.pow 2).const_mul (-2)).add ((hB.const_mul 2).mul lg)).congr_deriv
  simp only [termSlope, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

theorem term_slope_path {B X : ℝ → ℝ} {t db dx : ℝ} (γ : ℝ)
    (hB : HasDerivAt B db t) (hX : HasDerivAt X dx t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => termSlope γ db dx (B u) (X u))
      (Gxx (B t) (γ+X t)*dx^2 + 2*Gbx (B t) (γ+X t)*db*dx + Gbb (B t) (γ+X t)*db^2) t := by
  have hz := hX.const_add γ
  have df := overlap_path hB hz lo hi
  have lg := df.log (overlap_pos lo hi _).ne'
  have n := ((fb_path hB hz lo hi).mul_const db).add ((fz_path hB hz lo hi).mul_const dx)
  have rat := n.div df (overlap_pos lo hi _).ne'
  apply ((((hX.const_mul (-4)).mul_const dx).add (lg.const_mul (2*db))).add
    ((hB.const_mul 2).mul rat)).congr_deriv
  dsimp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply,Function.comp_apply,Gxx,Gbx,Gbb]
  field_simp [(overlap_pos lo hi (γ+X t)).ne']
  ring

noncomputable def scoreSlope (γ db dx dy b x y : ℝ) :=
  2*(log (1-b)-log b)*db + termSlope γ db dx b x + termSlope γ (-db) dy (1-b) y

noncomputable def scoreCurvature (γ db dx dy b x y : ℝ) :=
  Gxx b (γ+x)*dx^2 + Gxx (1-b) (γ+y)*dy^2 +
  2*Gbx b (γ+x)*dx*db - 2*Gbx (1-b) (γ+y)*dy*db +
  (-2/(b*(1-b))+Gbb b (γ+x)+Gbb (1-b) (γ+y))*db^2

theorem score_path {B X Y : ℝ → ℝ} {t db dx dy : ℝ} (γ : ℝ)
    (hB : HasDerivAt B db t) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => score γ (B u) (X u) (Y u))
      (scoreSlope γ db dx dy (B t) (X t) (Y t)) t := by
  have ent := (((hasDerivAt_binEntropy lo.ne' hi.ne).comp t hB).const_mul 2).const_add (2*log 2)
  apply ((ent.add (term_path γ hB hX lo hi)).add
    (term_path γ (hB.const_sub 1) hY (sub_pos.mpr hi) (by linarith))).congr_deriv
  unfold scoreSlope; ring

theorem score_slope_path {B X Y : ℝ → ℝ} {t db dx dy : ℝ} (γ : ℝ)
    (hB : HasDerivAt B db t) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => scoreSlope γ db dx dy (B u) (X u) (Y u))
      (scoreCurvature γ db dx dy (B t) (X t) (Y t)) t := by
  have ent := (((((hB.const_sub 1).log (sub_pos.mpr hi).ne').sub (hB.log lo.ne')).const_mul 2).mul_const db)
  apply ((ent.add (term_slope_path γ hB hX lo hi)).add
    (term_slope_path γ (hB.const_sub 1) hY (sub_pos.mpr hi) (by linarith))).congr_deriv
  unfold scoreCurvature
  field_simp [lo.ne',(sub_pos.mpr hi).ne']
  ring

/-- The two interval bounds in center.py imply strictly negative curvature along
every nonconstant affine line through the certified central rectangle. -/
theorem scoreCurvature_neg {γ b x y db dx dy : ℝ} (lo : 0<b) (hi : b<1)
    (hx : Gxx b (γ+x)<0) (hy : Gxx (1-b) (γ+y)<0)
    (cx : Gbb b (γ+x)-(Gbx b (γ+x))^2/Gxx b (γ+x)<4)
    (cy : Gbb (1-b) (γ+y)-(Gbx (1-b) (γ+y))^2/Gxx (1-b) (γ+y)<4)
    (ne : dx≠0 ∨ dy≠0 ∨ db≠0) : scoreCurvature γ db dx dy b x y < 0 := by
  have e := FriendlyProfile.profile_negative lo hi cx cy
  have d := FriendlyProfile.hessian_negative _ _ (Gbx b (γ+x)) (-Gbx (1-b) (γ+y))
    (-2/(b*(1-b))+Gbb b (γ+x)+Gbb (1-b) (γ+y)) hx hy (by rw [neg_sq]; linarith) dx dy db ne
  unfold scoreCurvature
  linarith




end FriendlyGaussian

namespace FriendlyGaussian.Box
open Real

def expSeriesBox (step : Box) : Nat → Box × Box
  | 0 => (point 0,point 1)
  | n+1 =>
    let (s,p) := expSeriesBox step n
    ((s.add (p.mul (point (1/(n.factorial:ℚ))))).rounded,(p.mul step).rounded)

theorem expSeriesBox_sound {s : Box} {u : ℝ} (h : s.Holds (-u)) (n : Nat) :
    (expSeriesBox s n).1.Holds (expPoly n u) ∧ (expSeriesBox s n).2.Holds ((-u)^n) := by
  induction n with
  | zero => simpa [expSeriesBox,expPoly] using And.intro (holds_point 0) (holds_point 1)
  | succ n ih =>
    constructor
    · have e := (ih.1.add (ih.2.mul (holds_point (1/(n.factorial:ℚ))))).rounded
      push_cast at e
      convert e using 1 <;> first | rfl | (rw [expPoly]; ring)
    · simpa only [expSeriesBox,pow_succ] using (ih.2.mul h).rounded

def expNegBox (u : Box) : Box :=
  let e : ℚ := 1/(20:Nat).factorial
  ((expSeriesBox ((point 0).sub u) 20).1.add ⟨-e,e⟩).rounded

theorem expNegBox_sound {u : Box} {v : ℝ} (h : u.Holds v) (h0 : 0≤v) (h1 : v≤1) :
    u.expNegBox.Holds (exp (-v)) := by
  unfold expNegBox
  have s := (holds_point 0).sub h
  have p := (expSeriesBox_sound (by simpa only [Rat.cast_zero,zero_sub] using s) 20).1
  have le := div_le_div_of_nonneg_right (pow_le_one₀ h0 h1 (n := 20)) (Nat.cast_nonneg (20:Nat).factorial : (0:ℝ)≤_)
  have err := abs_le.mp ((expPoly_error 20 h0).trans le)
  let rad : ℚ := 1/(20:Nat).factorial
  have hr : (⟨-rad,rad⟩ : Box).Holds (exp (-v)-expPoly 20 v) := by
    unfold Holds rad; push_cast; exact err
  simpa only [add_sub_cancel] using (p.add hr).rounded

def derivativeBox (a z : Box) : Box :=
  let negAZ := (point 0).sub (a.mul z)
  ((((point (-2)).mul ((z.mul z).expNegBox)).mul negAZ.scalarTail).div precisePi.rootBox).rounded

theorem derivativeBox_sound {a z : Box} {b t : ℝ} (ha : a.Holds (aspect b)) (hz : z.Holds t)
    (ht : t^2 ≤ 1) (hsize : |aspect b*t| ≤ 3) :
    (derivativeBox a z).Holds (fz b t) := by
  unfold derivativeBox fz
  have s := (holds_point 0).sub (ha.mul hz)
  simp only [Rat.cast_zero,zero_sub] at s
  have q := scalarTail_sound s (by simpa using hsize)
  rw [neg_neg] at q
  have hsq := hz.mul hz
  rw [←sq] at hsq
  have e := expNegBox_sound hsq (sq_nonneg _) ht
  have result := ((((holds_point (-2)).mul e).mul q).div
    (precisePi_sound.rootBox (by decide +kernel)) (by decide +kernel)).rounded
  simpa only [Rat.cast_neg,Rat.cast_ofNat] using result


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box
open Real

def aspectBox (b : ℚ) := (point ((1-b)/b)).rootBox

theorem aspectBox_sound {b : ℚ} (h : 0 ≤ (1-b)/b) : (aspectBox b).Holds (aspect b) := by
  unfold aspectBox aspect
  simpa only [Rat.cast_div,Rat.cast_sub,Rat.cast_one] using (holds_point ((1-b)/b)).rootBox h

def witnessDerivative (b z : ℚ) := derivativeBox (aspectBox b) (point z)

theorem witnessDerivative_sound {b z : ℚ} (hb : 0 ≤ (1-b)/b)
    (hz : z^2 ≤ 1) (hsize : ((1-b)/b)*z^2 ≤ 9) :
    (witnessDerivative b z).Holds (fz b z) := by
  have pos : 0 ≤ (1-(b:ℝ))/b := by exact_mod_cast hb
  have sq : (aspect b)^2 = (1-(b:ℝ))/b := Real.sq_sqrt pos
  apply derivativeBox_sound (aspectBox_sound hb) (holds_point z) (by exact_mod_cast hz)
  have H : ((1-(b:ℝ))/b)*(z:ℝ)^2 ≤ 9 := by exact_mod_cast hsize
  rw [←sq,←mul_pow] at H
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem first_derivative_left :
    let b : ℚ := 617/128000
    let z : ℚ := 2484195/10^7-379/8192
    (⟨-21631212819/10^15, -21631212816/10^15⟩ : Box).Holds (fz b z) := by
  dsimp only
  apply (witnessDerivative_sound (by decide +kernel) (by decide +kernel) (by decide +kernel)).widen <;>
    decide +kernel

theorem first_derivative_right :
    let b : ℚ := 999/1000
    let z : ℚ := 2484195/10^7-3689/8192
    (⟨-545558179922/10^12,-545558179920/10^12⟩ : Box).Holds (fz b z) := by
  dsimp only
  apply (witnessDerivative_sound (by decide +kernel) (by decide +kernel) (by decide +kernel)).widen <;>
    decide +kernel



end FriendlyGaussian.Box

namespace FriendlyGaussian.Box
open Real

def jointBox (a z : Box) : Box :=
  let step := (point 0).sub (z.mul z)
  let base := (point 1).add (a.mul a)
  let scalar := (point (1/2)).add ((normTail ((point 0).sub z)).div precisePi.rootBox)
  let phase := a.angleBox.add (scaledState a step.rounded (step.rounded.mul base.rounded).rounded 59).total
  ((scalar.sub (phase.div precisePi)).add ⟨-(2/10^22),2/10^22⟩).rounded

theorem jointBox_sound {a z : Box} {b t : ℝ} (ha : a.Holds (aspect b)) (hz : z.Holds t)
    (valid : angleValid a) (hb : 0<b) (h1 : b≤1) (hsize : (1-b)/b≤225) (ht : t^2/b≤9) :
    (jointBox a z).Holds (overlap b t) := by
  unfold jointBox
  have neg := (holds_point 0).sub hz
  simp only [Rat.cast_zero,zero_sub] at neg
  have s := (holds_point (1/2)).add ((normTail_sound neg).div
    (precisePi_sound.rootBox (by decide +kernel)) (by decide +kernel))
  have step := ((holds_point 0).sub (hz.mul hz)).rounded
  have base := ((holds_point 1).add (ha.mul ha)).rounded
  simp only [Rat.cast_zero,zero_sub,←sq] at step
  simp only [Rat.cast_one,←sq] at base
  have ph := (angleBox_sound ha valid).add (scaledState_sound ha step (step.mul base).rounded 59).1
  have p := s.sub (ph.div precisePi_sound (by decide +kernel))
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at p
  change Holds _ (jointApprox b t) at p
  have err := abs_le.mp (jointApprox_error hb h1 hsize ht)
  have hr : (⟨-(2/10^22),2/10^22⟩ : Box).Holds (overlap b t-jointApprox b t) := by
    unfold Holds; norm_num at err ⊢; exact err
  simpa only [add_sub_cancel] using (p.add hr).rounded

def witnessJoint (b z : ℚ) := jointBox (aspectBox b) (point z)

theorem witnessJoint_sound {b z : ℚ} (hb : 0<b) (h1 : b≤1) (size : (1-b)/b≤225)
    (hz : z^2/b≤9) (hangle : angleValid (aspectBox b)) :
    (witnessJoint b z).Holds (overlap b z) := by
  apply jointBox_sound (aspectBox_sound (div_nonneg (sub_nonneg.mpr h1) hb.le)) (holds_point z)
    hangle (by exact_mod_cast hb) (by exact_mod_cast h1) (by exact_mod_cast size) (by exact_mod_cast hz)


end FriendlyGaussian.Box

namespace FriendlyGaussian
open Real Set Filter
open scoped Topology

private def line (a b t : ℝ) := a+t*(b-a)

private theorem line_deriv (a b t : ℝ) : HasDerivAt (line a b) (b-a) t := by
  change HasDerivAt (fun x => a+x*(b-a)) (b-a) t
  simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (b-a)).const_add a

private theorem line_mem {a b l r t : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
    (ht : t ∈ Icc 0 1) : line a b t ∈ Icc l r := by
  have h := (convex_Icc l r (𝕜 := ℝ)) ha hb (sub_nonneg.mpr ht.2) ht.1
    (show (1-t)+t=1 by ring)
  simpa only [smul_eq_mul,show (1-t)*a+t*b=line a b t by unfold line; ring] using h

/-- Within the central rectangle, reflection about the central overlap strictly
improves any point that is different from its reflection by taking their midpoint. -/
theorem central_midpoint {γ l L R b x y : ℝ} (hl : 0<l) (hb : b∈Icc l (1-l))
    (hx : x∈Icc L R) (hy : y∈Icc L R) (ne : b≠1/2 ∨ x≠y)
    (bounds : ∀ s∈Icc l (1-l), ∀ v∈Icc L R, Gxx s (γ+v)<0 ∧
      Gbb s (γ+v)-(Gbx s (γ+v))^2/Gxx s (γ+v)<4) :
    score γ b x y < 4*firstPeak γ := by
  let B := line b (1-b)
  let X := line x y
  let Y := line y x
  let db := (1-b)-b
  let dx := y-x
  let dy := x-y
  let f (t : ℝ) := score γ (B t) (X t) (Y t)
  let slope (t : ℝ) := scoreSlope γ db dx dy (B t) (X t) (Y t)
  have hB (t : ℝ) : HasDerivAt B db t := line_deriv _ _ _
  have hX (t : ℝ) : HasDerivAt X dx t := line_deriv _ _ _
  have hY (t : ℝ) : HasDerivAt Y dy t := line_deriv _ _ _
  have symm_mem {s : ℝ} (hs : s ∈ Icc l (1-l)) : 1-s ∈ Icc l (1-l) :=
    ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have bm {t : ℝ} (ht : t∈Icc 0 1) : B t ∈ Icc l (1-l) := line_mem hb (symm_mem hb) ht
  have op {t : ℝ} (ht : t∈Icc 0 1) : B t ∈ Ioo 0 1 :=
    ⟨hl.trans_le (bm ht).1,by linarith [(bm ht).2]⟩
  have first (t : ℝ) (ht : B t ∈ Ioo 0 1) : HasDerivAt f (slope t) t :=
    score_path γ (hB t) (hX t) (hY t) ht.1 ht.2
  have conc : StrictConcaveOn ℝ (Icc 0 1) f := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    · exact fun t ht => (first t (op ht)).continuousAt.continuousWithinAt
    · intro t ht
      have mem : t ∈ Icc 0 1 := interior_subset ht
      have rat := op mem
      have near : ∀ᶠ u in 𝓝 t, B u ∈ Ioo 0 1 := (hB t).continuousAt (Ioo_mem_nhds rat.1 rat.2)
      have eq : deriv f =ᶠ[𝓝 t] slope :=
        near.mono (fun u hu => (first u hu).deriv)
      change deriv (deriv f) t < 0
      rw [eq.deriv_eq,(score_slope_path γ (hB t) (hX t) (hY t) rat.1 rat.2).deriv]
      have k := bounds _ (bm mem) _ (line_mem hx hy mem)
      have j := bounds _ (symm_mem (bm mem)) _ (line_mem hy hx mem)
      apply scoreCurvature_neg rat.1 rat.2 k.1 j.1 k.2 j.2
      rcases ne with n|n
      · right; right; dsimp [db]; intro e; apply n; linarith
      · left; exact sub_ne_zero.mpr (Ne.symm n)
  have mid := conc.2 (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num) zero_ne_one
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have f0 : f 0=score γ b x y := by simp [f,B,X,Y,line]
  have f1 : f 1=score γ b x y := by simpa [f,B,X,Y,line] using score_symmetry γ b x y
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,f0,f1] at mid
  have mB : B (1/2)=1/2 := by dsimp [B,line]; ring
  change _ < score γ (B (1/2)) (X (1/2)) (Y (1/2)) at mid
  rw [mB,center_score] at mid
  linarith [firstScore_le_peak γ (X (1/2)),firstScore_le_peak γ (Y (1/2))]

noncomputable def thresholdSlope (γ s x : ℝ) :=
  -4*x+2*s*(fz s (γ+x)/overlap s (γ+x))

theorem threshold_restrict {γ s L R : ℝ} (hs : 0<s) (hs' : s<1) (hLR : L≤R)
    (hL : 0≤thresholdSlope γ s L) (hR : thresholdSlope γ s R≤0) (x : ℝ) :
    ∃ v∈Icc L R, scoreTerm γ s s x ≤ scoreTerm γ s s v := by
  have hd (v : ℝ) : HasDerivAt (scoreTerm γ s s) (thresholdSlope γ s v) v := by
    have h := term_path γ (hasDerivAt_const v s) (hasDerivAt_id v) hs hs'
    change HasDerivAt (fun x => scoreTerm γ s s x) _ v
    simpa [scoreTerm,termSlope,thresholdSlope] using h
  have shift := (overlap_log_concave hs hs').comp_affineMap (AffineEquiv.constVAdd ℝ ℝ γ).toAffineMap
  have hc : ConcaveOn ℝ univ (fun x => log (overlap s (γ+x))) := by simpa [Function.comp_def] using shift
  have quad : ConcaveOn ℝ univ (fun x : ℝ => -2*x^2) := by
    simpa [Pi.smul_def,Pi.neg_def,smul_eq_mul] using
      ((even_two.convexOn_pow (𝕜 := ℝ)).neg.smul (c := 2) (by norm_num))
  have conc : ConcaveOn ℝ univ (scoreTerm γ s s) :=
    quad.add (hc.smul (show 0≤2*s by positivity))
  by_cases left : x<L
  · refine ⟨L,⟨le_rfl,hLR⟩,?_⟩
    have h := conc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) left (hd L)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr left)] at h
    nlinarith [mul_nonneg hL (sub_nonneg.mpr left.le)]
  by_cases right : R<x
  · refine ⟨R,⟨hLR,le_rfl⟩,?_⟩
    have h := conc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) right (hd R)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr right)] at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hR (sub_nonneg.mpr right.le)]
  exact ⟨x,⟨le_of_not_gt left,le_of_not_gt right⟩,le_rfl⟩

/-- For all real thresholds and every central overlap, the cell curvature
bounds and two face slope tests imply the exact maximum and equality cases. -/
theorem central_optimum {γ l L R : ℝ} (hl : 0<l) (hLR : L≤R)
    (faces : ∀ s∈Icc l (1-l), 0≤thresholdSlope γ s L ∧ thresholdSlope γ s R≤0)
    (bounds : ∀ s∈Icc l (1-l), ∀ v∈Icc L R, Gxx s (γ+v)<0 ∧
      Gbb s (γ+v)-(Gbx s (γ+v))^2/Gxx s (γ+v)<4) :
    ∃ v, firstScore γ v = firstPeak γ ∧
      ∀ b∈Icc l (1-l), ∀ x y, score γ b x y ≤ 4*firstPeak γ ∧
        (score γ b x y = 4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) := by
  obtain ⟨v,hv,_,_,center⟩ := candidate_scores γ
  refine ⟨v,(hv v).mpr rfl,?_⟩
  intro b hb x y
  by_cases half : b=1/2
  · subst b
    refine ⟨?_,by simpa using center x y⟩
    rw [center_score]
    linarith [firstScore_le_peak γ x,firstScore_le_peak γ y]
  have hb' : 1-b ∈ Icc l (1-l) := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have pos := hl.trans_le hb.1
  have pos' := hl.trans_le hb'.1
  obtain ⟨v₁,h₁,up₁⟩ := threshold_restrict pos (by linarith) hLR (faces b hb).1 (faces b hb).2 x
  obtain ⟨v₂,h₂,up₂⟩ := threshold_restrict pos' (by linarith) hLR (faces _ hb').1 (faces _ hb').2 y
  have str := central_midpoint hl hb h₁ h₂ (Or.inl half) bounds
  have below : score γ b x y < 4*firstPeak γ := by unfold score at str ⊢; linarith
  exact ⟨below.le,⟨fun h => (below.ne h).elim,fun h => (half h.1).elim⟩⟩

/-- At the central optimizer, the actual second derivative in every nonzero
affine direction is negative. -/
theorem central_second_derivative {γ L R v db dx dy : ℝ} (hLR : L≤R)
    (hv : firstScore γ v = firstPeak γ)
    (faces : 0≤thresholdSlope γ (1/2) L ∧ thresholdSlope γ (1/2) R≤0)
    (bounds : ∀ w∈Icc L R, Gxx (1/2) (γ+w)<0 ∧
      Gbb (1/2) (γ+w)-(Gbx (1/2) (γ+w))^2/Gxx (1/2) (γ+w)<4)
    (ne : dx≠0 ∨ dy≠0 ∨ db≠0) :
    deriv^[2] (fun t => score γ (1/2+t*db) (v+t*dx) (v+t*dy)) 0 < 0 := by
  obtain ⟨w,hw,up⟩ := threshold_restrict (by norm_num) (by norm_num) hLR faces.1 faces.2 v
  have sc : score γ (1/2) v v ≤ score γ (1/2) w w := by
    unfold score
    rw [show (1:ℝ)-1/2=1/2 by norm_num]
    linarith
  simp only [center_score,hv] at sc
  obtain ⟨u,hu,unique⟩ := firstPeak_unique γ
  have hwv : w=v := (unique w (by linarith [firstScore_le_peak γ w])).trans (unique v hv).symm
  have k := bounds v (hwv ▸ hw)
  let B (t : ℝ) := 1/2+t*db
  let X (t : ℝ) := v+t*dx
  let Y (t : ℝ) := v+t*dy
  have dB (t : ℝ) : HasDerivAt B db t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const db).const_add (1/2)
  have dX (t : ℝ) : HasDerivAt X dx t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const dx).const_add v
  have dY (t : ℝ) : HasDerivAt Y dy t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const dy).const_add v
  have ok : B 0 ∈ Ioo 0 1 := by norm_num [B,mem_Ioo]
  have near : ∀ᶠ t in 𝓝 0, B t ∈ Ioo 0 1 := (dB 0).continuousAt (Ioo_mem_nhds ok.1 ok.2)
  have eq : deriv (fun t => score γ (B t) (X t) (Y t)) =ᶠ[𝓝 0]
      (fun t => scoreSlope γ db dx dy (B t) (X t) (Y t)) :=
    near.mono fun t ht => (score_path γ (dB t) (dX t) (dY t) ht.1 ht.2).deriv
  change deriv (deriv (fun t => score γ (B t) (X t) (Y t))) 0 < 0
  rw [eq.deriv_eq,(score_slope_path γ (dB 0) (dX 0) (dY 0) ok.1 ok.2).deriv]
  simp only [B,X,Y,zero_mul,add_zero]
  have k' := k
  rw [show (1:ℝ)/2 = 1-(1/2) by norm_num] at k'
  exact scoreCurvature_neg (by norm_num) (by norm_num) k.1 k'.1 k.2 k'.2 ne



end FriendlyGaussian

namespace FriendlyGaussian
open Real Set

/-- Degree-five exponential polynomial and the integrated Gaussian polynomial. -/
noncomputable def ep (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120
noncomputable def gp (x : ℝ) := x-x^3/3+x^5/10-x^7/42+x^9/216-x^11/1320

theorem ep_bound {x : ℝ} (hx : |x|≤1) :
    |exp x-ep x| ≤ |x|^6*7/4320 := by
  have h := Real.exp_bound hx (by norm_num : 0<(6:ℕ))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold ep
  convert h using 2; ring

private theorem gp_deriv (x : ℝ) : HasDerivAt gp (ep (-x^2)) x := by
  have d := hasDerivAt_id x
  apply (((((d.sub ((d.pow 3).div_const 3)).add ((d.pow 5).div_const 10)).sub
    ((d.pow 7).div_const 42)).add ((d.pow 9).div_const 216)).sub
    ((d.pow 11).div_const 1320)).congr_deriv
  unfold ep; simp only [id_eq]; norm_num; ring

theorem rootpi_enclosure : 1.77245385090 ≤ √π ∧ √π ≤ 1.77245385091 := by
  constructor
  · apply (le_sqrt (by norm_num) pi_pos.le).mpr
    linarith [pi_gt_d20]
  · apply sqrt_le_iff.mpr
    constructor <;> linarith [pi_lt_d20]

/-- An absolute enclosure, uniform on the interval used by the critical bracket. -/
theorem q_small {t : ℝ} (ht : 0≤t) (hu : t≤0.2) :
    |(Q (-t)-1/2)*√π - gp t| ≤ 0.000000000002 := by
  let H (u : ℝ) := (Q (-u)-1/2)*√π - gp u
  have d (u : ℝ) : HasDerivAt H (exp (-u^2)-ep (-u^2)) u := by
    have q := (Q_derivative (-u)).comp u (hasDerivAt_id u).neg
    apply (((q.sub_const (1/2)).mul_const (√π)).sub (gp_deriv u)).congr_deriv
    simp [div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  have h0 : H 0=0 := by simp [H,Q,gp]
  rcases eq_or_lt_of_le ht with rfl|ht'
  · change |H 0|≤_; rw [h0]; norm_num
  obtain ⟨u,mem,h⟩ := exists_hasDerivAt_eq_slope H (fun u => exp (-u^2)-ep (-u^2)) ht'
    (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
  rw [h0,sub_zero,sub_zero,eq_div_iff ht'.ne'] at h
  change |H t|≤_
  rw [← h,abs_mul,abs_of_pos ht']
  have sq := pow_le_pow_left₀ mem.1.le (mem.2.le.trans hu) 2
  have absq : |-(u^2)| ≤ 0.04 := by rw [abs_neg,abs_of_nonneg (sq_nonneg _)]; linarith
  have err := ep_bound (absq.trans (by norm_num))
  have p6 := pow_le_pow_left₀ (abs_nonneg _) absq 6
  calc _ ≤ ((0.04:ℝ)^6*7/4320)*0.2 := by gcongr; linarith
       _ ≤ _ := by norm_num

theorem q_bounds_of_poly {t l r : ℝ} (ht : 0≤t) (hu : t≤0.2) (hl : 1/2≤l) (hr : 1/2≤r)
    (low : (l-1/2)*1.77245385091+0.000000000002 ≤ gp t)
    (high : gp t+0.000000000002 ≤ (r-1/2)*1.77245385090) :
    l ≤ Q (-t) ∧ Q (-t) ≤ r := by
  obtain ⟨a,b⟩ := abs_le.mp (q_small ht hu)
  obtain ⟨s₁,s₂⟩ := rootpi_enclosure
  constructor
  · have m := mul_le_mul_of_nonneg_left s₂ (sub_nonneg.mpr hl)
    have res : (l-1/2)*√π ≤ (Q (-t)-1/2)*√π := by linarith
    linarith [(le_of_mul_le_mul_right res (sqrt_pos.mpr pi_pos))]
  · have m := mul_le_mul_of_nonneg_left s₁ (sub_nonneg.mpr hr)
    have res : (Q (-t)-1/2)*√π ≤ (r-1/2)*√π := by linarith
    linarith [(le_of_mul_le_mul_right res (sqrt_pos.mpr pi_pos))]

/-- Eight Taylor terms suffice for the exponential tests in the critical bracket. -/
noncomputable def e8 (x : ℝ) :=
  ep x + x^6/720 + x^7/5040

theorem e8_bound {x : ℝ} (hx : |x|≤1) :
    |exp x-e8 x| ≤ |x|^8*9/322560 := by
  have h := Real.exp_bound hx (by norm_num : 0<(8:ℕ))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold e8 ep
  convert h using 2; ring


end FriendlyGaussian

namespace FriendlyGaussian
open Real Set

/-- A mean-value representation anchored at independent Gaussian coordinates. -/
theorem overlap_secant {l r b : ℝ} (hl : 0<l) (hr : r<1) (hb : b∈Icc l r)
    (hh : (1/2:ℝ)∈Icc l r) (z : ℝ) :
    ∃ s∈Icc l r, overlap b z = (Q z)^2+(b-1/2)*fb s z := by
  have sec (a d : ℝ) (h : a<d) (ha : l≤a) (hd : d≤r) :
      ∃ s∈Icc l r, fb s z*(d-a)=overlap d z-overlap a z := by
    have diff (x : ℝ) (hx : x∈Icc a d) := overlap_derivative (hl.trans_le (ha.trans hx.1))
      ((hx.2.trans hd).trans_lt hr) z
    obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope (fun t => overlap t z) (fun t => fb t z) h
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => diff t ⟨ht.1.le,ht.2.le⟩)
    exact ⟨s,⟨ha.trans hs.1.le,hs.2.le.trans hd⟩,(eq_div_iff (sub_pos.mpr h).ne').mp eq⟩
  rcases lt_trichotomy b (1/2) with h|eq|h
  · obtain ⟨s,hs,e⟩ := sec _ _ h hb.1 hh.2
    rw [overlap_half] at e
    exact ⟨s,hs,by linarith⟩
  · subst b; exact ⟨_,hh,by rw [overlap_half,sub_self,zero_mul,add_zero]⟩
  · obtain ⟨s,hs,e⟩ := sec _ _ h hh.1 hb.2
    rw [overlap_half] at e
    exact ⟨s,hs,by linarith⟩

/-- Elementary bounds with rational operations for the small negative exponential. -/
theorem exp_neg_bounds {u : ℝ} (hu : 0≤u) :
    1-u ≤ exp (-u) ∧ exp (-u) ≤ 1/(1+u) := by
  constructor
  · linarith [add_one_le_exp (-u)]
  · rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp u])

/-- Bounds obtained by integrating 1-x² ≤ exp(-x²) ≤ 1. -/
theorem q_negative_bounds {t : ℝ} (ht : 0≤t) :
    1/2+(t-t^3/3)/√π ≤ Q (-t) ∧ Q (-t) ≤ 1/2+t/√π := by
  let A (x : ℝ) := (Q (-x)-1/2)*√π
  have d (x : ℝ) : HasDerivAt A (exp (-x^2)) x := by
    have q := (Q_derivative (-x)).comp x (hasDerivAt_id x).neg
    apply ((q.sub_const (1/2)).mul_const (√π)).congr_deriv
    simp [div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  have init : A 0=0 := by simp [A,Q]
  have low (x : ℝ) := ((d x).sub (hasDerivAt_id x)).add (((hasDerivAt_id x).pow 3).div_const 3)
  have up (x : ℝ) := (hasDerivAt_id x).sub (d x)
  have l := monotone_of_deriv_nonneg (fun x => (low x).differentiableAt) (fun x => by
    rw [(low x).deriv]; simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
    linarith [(exp_neg_bounds (sq_nonneg x)).1])
  have u := monotone_of_deriv_nonneg (fun x => (up x).differentiableAt) (fun x => by
    rw [(up x).deriv]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))])
  have ll := l ht
  have uu := u ht
  simp [Pi.add_apply,Pi.sub_apply,init] at ll uu
  dsimp [A] at ll uu
  constructor
  · rw [← le_sub_iff_add_le',div_le_iff₀ (sqrt_pos.mpr pi_pos)]; linarith
  · rw [← sub_le_iff_le_add',le_div_iff₀ (sqrt_pos.mpr pi_pos)]; linarith



end FriendlyGaussian

namespace FriendlyGaussian
open Real Set
namespace CentralEnclosure
open Box

private abbrev C := Box.point
private def piBox : Box := ⟨3.14159,3.14160⟩
private def rootBox : Box := ⟨1.77245,1.77246⟩
private def aspects : Box := ⟨0.979,1.021⟩
private def overlaps : Box := ⟨0.49,0.51⟩
private def weights : Box := ⟨0.49,0.51⟩
private def phases : Box := ⟨-0.01,0.01⟩

private theorem hp : piBox.Holds π := by
  norm_num [piBox,Holds]; constructor <;> linarith [pi_gt_d20,pi_lt_d20]
private theorem hr : rootBox.Holds (√π) := by
  norm_num [rootBox,Holds]; constructor <;> linarith [rootpi_enclosure.1,rootpi_enclosure.2]

private theorem b_range {b : ℝ} (hb : b∈Icc 0.49 (1-0.49)) :
    overlaps.Holds b ∧ weights.Holds (√(b*(1-b))) ∧ aspects.Holds (aspect b) := by
  obtain ⟨l,r⟩ := hb
  have u : b ≤ 0.51 := by linarith
  have s : 0<b := by linarith
  have ab : (aspect b)^2=(1-b)/b := sq_sqrt (div_nonneg (by linarith) s.le)
  have a0 : 0≤aspect b := sqrt_nonneg _
  have al : 0.979^2 ≤ (1-b)/b := (le_div_iff₀ s).mpr (by linarith)
  have au : (1-b)/b ≤ 1.021^2 := (div_le_iff₀ s).mpr (by linarith)
  have wl := mul_le_mul l (show 0.49 ≤ 1-b by linarith) (by norm_num) s.le
  have wu := mul_le_mul u (show 1-b ≤ 0.51 by linarith) (by linarith) (by norm_num)
  have ws := sq_sqrt (show 0≤b*(1-b) from mul_nonneg s.le (by linarith))
  norm_num [Holds,overlaps,weights,aspects]
  exact ⟨⟨by linarith,by linarith⟩,⟨by nlinarith [sqrt_nonneg (b*(1-b))],by nlinarith [sqrt_nonneg (b*(1-b))]⟩,
    by nlinarith,by nlinarith⟩

private def qBox (t : Box) : Box :=
  let low := (C (1/2)).add ((t.sub (((t.mul t).mul t).div (C 3))).div rootBox)
  let high := (C (1/2)).add (t.div rootBox)
  ⟨low.lo,high.hi⟩

private theorem q_bound {T : Box} {t : ℝ} (h : T.Holds t) (pos : 0≤t) : (qBox T).Holds (Q (-t)) := by
  have one := holds_point (1/2)
  have three := holds_point 3
  have low := one.add ((h.sub (((h.mul h).mul h).div three (by decide +kernel))).div hr (by decide +kernel))
  have high := one.add (h.div hr (by decide +kernel))
  have q := q_negative_bounds pos
  constructor
  · apply low.1.trans; simpa [pow_succ,mul_assoc] using q.1
  · exact q.2.trans (by simpa [qBox,C] using high.2)

private def expBox (u : Box) : Box :=
  let low := (C 1).sub u
  let high := low.add ((u.mul u).div (C 2))
  ⟨low.lo,high.hi⟩

private theorem exp_bound_box {U : Box} {u : ℝ} (h : U.Holds u) (pos : 0≤u) : (expBox U).Holds (exp (-u)) := by
  have low := (holds_point 1).sub h
  have high := low.add ((h.mul h).div (holds_point 2) (by decide +kernel))
  have d (x : ℝ) := (((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).sub
    ((hasDerivAt_id x).neg.exp)
  have m := monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) (fun x => by
    rw [(d x).deriv]; simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.neg_apply]
    linarith [add_one_le_exp (-x)])
  have v := m pos
  simp [Pi.sub_apply,Pi.add_apply] at v
  constructor
  · apply low.1.trans; simpa using (exp_neg_bounds pos).1
  · apply le_trans _ high.2; push_cast; nlinarith

private def barBox (t : Box) := expBox ((t.mul t).div overlaps)
private def fbBox (t : Box) := (barBox t).div (((C 2).mul piBox).mul weights)
private def densityBox (t : Box) :=
  (((C 2).mul (expBox (t.mul t))).mul (qBox (aspects.mul t))).div rootBox

private theorem primitives {T : Box} {t b : ℝ} (h : T.Holds t) (pos : 0≤t)
    (hb : b∈Icc 0.49 (1-0.49)) :
    (barBox T).Holds (exp (-(-t)^2/b)) ∧ (fbBox T).Holds (fb b (-t)) ∧
      (densityBox T).Holds (-fz b (-t)) := by
  obtain ⟨hb',hw,ha⟩ := b_range hb
  have sq := h.mul h
  have ep := exp_bound_box sq (mul_self_nonneg _)
  have epb := exp_bound_box (sq.div hb' (by decide +kernel)) (div_nonneg (mul_self_nonneg _) (by linarith [hb.1]))
  have eq : -(t*t/b) = -(-t)^2/b := by ring
  rw [eq] at epb
  have f := epb.div (((holds_point 2).mul hp).mul hw) (by decide +kernel)
  have z := ((((holds_point 2).mul ep).mul (q_bound (ha.mul h) (mul_nonneg (sqrt_nonneg _) pos))).div hr (by decide +kernel))
  refine ⟨epb,?_,?_⟩
  · simpa [fb,fbBox,barBox,C] using f
  · unfold fz
    simpa [densityBox,C,pow_two, mul_neg,neg_div] using z

private def probBox (t : Box) := ((qBox t).mul (qBox t)).add (phases.mul (fbBox t))

private theorem prob_bound {T : Box} {b t : ℝ} (h : T.Holds t) (pos : 0≤t)
    (hb : b∈Icc 0.49 (1-0.49)) : (probBox T).Holds (overlap b (-t)) := by
  obtain ⟨s,hs,eq⟩ := overlap_secant (by norm_num) (by norm_num) hb
    (by constructor <;> norm_num) (-t)
  have ph : phases.Holds (b-1/2) := by norm_num [phases,Holds]; constructor <;> linarith [hb.1,hb.2]
  have q := q_bound h pos
  rw [eq,pow_two]
  exact (q.mul q).add (ph.mul (primitives h pos hs).2.1)

private def allT : Box := ⟨0.1815,0.2116⟩
private def leftT : Box := ⟨0.2115,0.2116⟩
private def rightT : Box := ⟨0.1815,0.1816⟩

theorem face_bounds {γ s : ℝ} (hg : γ∈Icc 0.24841950 0.24841960) (hs : s∈Icc 0.49 (1-0.49)) :
    0≤thresholdSlope γ s (-0.46) ∧ thresholdSlope γ s (-0.43)≤0 := by
  have hB := (b_range hs).1
  have face {T : Box} {x : ℝ} (h : T.Holds (-(γ+x))) (pos : 0≤ -(γ+x))
      (valid : 0 < (probBox T).lo) := by
    have f := prob_bound h pos hs
    have d := (primitives h pos hs).2.2
    simp only [neg_neg] at d f
    exact ((holds_point 2).mul hB).mul (d.div f valid)
  have ll : leftT.Holds (-(γ+(-0.46))) := by norm_num [leftT,Holds]; constructor <;> linarith [hg.1,hg.2]
  have rr : rightT.Holds (-(γ+(-0.43))) := by norm_num [rightT,Holds]; constructor <;> linarith [hg.1,hg.2]
  have l := face ll (by linarith [hg.2]) (by decide +kernel)
  have r := face rr (by linarith [hg.2]) (by decide +kernel)
  have lu := l.widen (b := ⟨0,1.84⟩) (by decide +kernel) (by decide +kernel)
  have rl := r.widen (b := ⟨1.72,3⟩) (by decide +kernel) (by decide +kernel)
  unfold thresholdSlope
  have left := lu.2
  have right := rl.1
  norm_num [neg_div,mul_neg] at left right ⊢
  constructor <;> linarith

/-- One uniform rational enclosure handles the entire central rectangle. -/
theorem curvature_bounds {γ s x : ℝ} (hg : γ∈Icc 0.24841950 0.24841960)
    (hs : s∈Icc 0.49 (1-0.49)) (hx : x∈Icc (-0.46) (-0.43)) :
    Gxx s (γ+x)<0 ∧ Gbb s (γ+x)-(Gbx s (γ+x))^2/Gxx s (γ+x)<4 := by
  let t := -(γ+x)
  have tpos : 0≤t := by dsimp [t]; linarith [hg.2,hx.2]
  have ht : allT.Holds t := by norm_num [allT,Holds,t]; constructor <;> linarith [hg.1,hg.2,hx.1,hx.2]
  have ⟨B,_,A⟩ := b_range hs
  obtain ⟨bar,fb',d⟩ := primitives ht tpos hs
  have f := prob_bound ht tpos hs
  have F := f.widen (b := ⟨0.357,0.388⟩) (by decide +kernel) (by decide +kernel)
  have D := d.widen (b := ⟨0.644,0.681⟩) (by decide +kernel) (by decide +kernel)
  have P := fb'.widen (b := ⟨0.283,0.307⟩) (by decide +kernel) (by decide +kernel)
  have E := bar.widen (b := ⟨0.908,0.941⟩) (by decide +kernel) (by decide +kernel)
  have one := holds_point 1
  have two := holds_point 2
  have four := holds_point 4
  have L := D.div F (by decide +kernel)
  have M := P.div F (by decide +kernel)
  have zz := (((two.mul A).div hp (by decide +kernel)).mul E).sub ((two.mul ht).mul D)
  have bz := (((two.mul ht).div B (by decide +kernel)).mul P)
  have bb := P.mul ((((ht.mul ht).div (B.mul B) (by decide +kernel)).sub
    (one.div (two.mul B) (by decide +kernel))).add
    (one.div (two.mul (one.sub B)) (by decide +kernel)))
  have xx := ((two.mul B).mul ((zz.div F (by decide +kernel)).sub (L.mul L))).sub four
  have bx := ((two.mul B).mul ((bz.div F (by decide +kernel)).add (L.mul M))).sub (two.mul L)
  have hh := (four.mul M).add ((two.mul B).mul ((bb.div F (by decide +kernel)).sub (M.mul M)))
  have xx' := xx.widen (b := ⟨-7,-5.65⟩) (by decide +kernel) (by decide +kernel)
  have bx' := bx.widen (b := ⟨-2.13,-0.88⟩) (by decide +kernel) (by decide +kernel)
  have hh' := hh.widen (b := ⟨2.22,3.12⟩) (by decide +kernel) (by decide +kernel)
  have Hxx : Box.Holds ⟨-7,-5.65⟩ (Gxx s (-t)) := by
    unfold Gxx fzz
    convert xx' using 1; push_cast; ring
  have Hbx : Box.Holds ⟨-2.13,-0.88⟩ (Gbx s (-t)) := by
    unfold Gbx fbz
    convert bx' using 1; push_cast; ring
  have Hbb : Box.Holds ⟨2.22,3.12⟩ (Gbb s (-t)) := by
    unfold Gbb fbb
    convert hh' using 1; push_cast; ring
  have e : -t=γ+x := neg_neg _
  rw [e] at Hxx Hbx Hbb
  norm_num [Holds] at Hxx Hbx Hbb
  have nx : Gxx s (γ+x)<0 := by linarith [Hxx.2]
  refine ⟨nx,?_⟩
  rw [sub_lt_comm,lt_div_iff_of_neg nx]
  nlinarith [mul_nonneg (sub_nonneg.mpr Hbx.1) (sub_nonneg.mpr Hbx.2),
    mul_nonneg (show 0≤4-Gbb s (γ+x) by linarith [Hbb.2])
      (show 0≤ -5.65-Gxx s (γ+x) by linarith [Hxx.2]),Hbb.2,Hbx.1]



end CentralEnclosure
end FriendlyGaussian

namespace FriendlyGaussian
open Set

/-- The two natural numbers encode candidate thresholds in units of -1/8192.
Each split bisects its parent interval exactly. -/
inductive Mesh where
  | box (a b : Nat)
  | split (left right : Mesh)

def Mesh.All (test : ℝ → ℝ → ℝ → ℝ → Prop) : Mesh → ℝ → ℝ → Prop
  | .box a b, l, u => test l u (-(a:ℝ)/8192) (-(b:ℝ)/8192)
  | .split left right, l, u =>
    left.All test l ((l+u)/2) ∧ right.All test ((l+u)/2) u

/-- Every real point in the root interval belongs to a tested leaf. -/
theorem Mesh.cover {test : ℝ → ℝ → ℝ → ℝ → Prop} (mesh : Mesh)
    {l u : ℝ} (valid : mesh.All test l u) {t : ℝ} (ht : t ∈ Icc l u) :
    ∃ a b x y, l≤a ∧ a≤t ∧ t≤b ∧ b≤u ∧ test a b x y := by
  induction mesh generalizing l u with
  | box a b => exact ⟨l,u,_,_,le_rfl,ht.1,ht.2,le_rfl,valid⟩
  | split left right ihl ihr =>
    have mid₁ : l≤(l+u)/2 := by linarith [ht.1,ht.2]
    have mid₂ : (l+u)/2≤u := by linarith [ht.1,ht.2]
    by_cases side : t≤(l+u)/2
    · obtain ⟨a,b,x,y,la,at',tb,bu,h⟩ := ihl valid.1 ⟨ht.1,side⟩
      exact ⟨a,b,x,y,la,at',tb,bu.trans mid₂,h⟩
    · obtain ⟨a,b,x,y,la,at',tb,bu,h⟩ := ihr valid.2 ⟨le_of_not_ge side,ht.2⟩
      exact ⟨a,b,x,y,mid₁.trans la,at',tb,bu,h⟩

def gridCell (k : ℝ) (i : Nat) := Icc ((k+i)/1000) ((k+i+1)/1000)

/-- Both endpoints of the uniform grid are included. -/
theorem grid_cover (n : Nat) (hn : 0<n) (k x : ℝ)
    (hx : x∈Icc (k/1000) ((k+n)/1000)) : ∃ i : Fin n, x∈gridCell k i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases right : (k+n)/1000≤x
    · refine ⟨⟨n,Nat.lt_succ_self _⟩,right,?_⟩
      simpa only [Nat.cast_succ,add_assoc] using hx.2
    · have pos : 0<n := by
        by_contra! h
        have eq : n=0 := by omega
        subst n; simp at right; linarith [hx.1]
      obtain ⟨i,cell⟩ := ih pos ⟨hx.1,(lt_of_not_ge right).le⟩
      exact ⟨i.castSucc,cell⟩

end FriendlyGaussian

namespace FriendlyGaussian
open Real Set MeasureTheory
open scoped Interval

private theorem angular_sandwich {b : ℝ} (ha : 0≤aspect b) (z : ℝ) :
    Q z-aspect b/π ≤ overlap b z ∧ overlap b z ≤ Q z := by
  let a := aspect b
  let k (t : ℝ) := exp (-(z^2)*(1+t^2))/(1+t^2)
  have cont : Continuous k := by
    unfold k; exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)
  have low : 0 ≤ ∫ t in (0:ℝ)..a, k t :=
    intervalIntegral.integral_nonneg ha (fun t _ => by dsimp [k]; positivity)
  have up := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := a) ha
    (cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => by
      unfold k
      rw [div_le_one (by positivity)]
      exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))).trans
        (by nlinarith [sq_nonneg t]))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at up
  change Q z-a/π ≤ Q z-(∫ t in (0:ℝ)..a, k t)/π ∧ Q z-(∫ t in (0:ℝ)..a, k t)/π ≤ Q z
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_right up pi_pos.le) _,sub_le_self _ (div_nonneg low pi_pos.le)⟩

private theorem tail_half {u : ℝ} (hu : 0≤u) : 1/2≤Q (-u) := by
  rw [← show Q 0=1/2 by simp [Q],← Q_probability,← Q_probability]
  exact measureReal_mono (Ioi_subset_Ioi (by linarith))

private theorem almost_full_faces {γ s : ℝ} (hg : γ∈Icc 0.24841950 0.24841960)
    (hs : s∈Ico 0.999 1) :
    0≤thresholdSlope γ s (-0.57) ∧ thresholdSlope γ s (-0.3)≤0 := by
  have s0 : 0<s := by linarith [hs.1]
  have a0 : 0≤aspect s := sqrt_nonneg _
  have a1 : aspect s ≤ 0.032 := by
    apply sqrt_le_iff.mpr
    exact ⟨by norm_num,(div_le_iff₀ s0).mpr (by linarith [hs.1])⟩
  have density (t : ℝ) (ht : t∈Icc 0 (1/3)) : 0.44 ≤ -fz s (-t) ∧ -fz s (-t) ≤ 0.6 := by
    have at0 := mul_nonneg a0 ht.1
    have at1 := mul_le_mul a1 ht.2 ht.1 (by norm_num)
    have q := q_negative_bounds at0
    have qu : Q (-(aspect s*t)) ≤ 0.51 := by
      have div : (aspect s*t)/√π ≤ 0.01 := (div_le_iff₀ (sqrt_pos.mpr pi_pos)).mpr
        (by linarith [rootpi_enclosure.1])
      linarith [q.2]
    have el : 0.88 ≤ exp (-t^2) := by
      have h := pow_le_pow_left₀ ht.1 ht.2 2
      linarith [(exp_neg_bounds (sq_nonneg t)).1]
    have eu := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
    unfold fz; rw [neg_sq,mul_neg]
    simp only [neg_mul,neg_div,neg_neg]
    constructor
    · apply (le_div_iff₀ (sqrt_pos.mpr pi_pos)).mpr
      nlinarith [mul_le_mul el (tail_half at0) (by norm_num : 0≤(1/2:ℝ)) (exp_pos _).le,rootpi_enclosure.2]
    · apply (div_le_iff₀ (sqrt_pos.mpr pi_pos)).mpr
      nlinarith [mul_le_mul eu qu (Q_pos _).le (by norm_num : (0:ℝ)≤1),rootpi_enclosure.1]
  let tl := -(γ+(-0.57))
  let tr := -(γ+(-0.3))
  have lm : tl∈Icc 0 (1/3) := ⟨by dsimp [tl]; linarith [hg.2],by dsimp [tl]; linarith [hg.1]⟩
  have rm : tr∈Icc 0 (1/3) := ⟨by dsimp [tr]; linarith [hg.2],by dsimp [tr]; linarith [hg.1]⟩
  have lp : 0.6 ≤ overlap s (-tl) := by
    have q := (q_negative_bounds lm.1).1
    have cube := pow_le_pow_left₀ lm.1 lm.2 3
    have grow : 0.15 ≤ (tl-tl^3/3)/√π := (le_div_iff₀ (sqrt_pos.mpr pi_pos)).mpr (by
      have tmin : 0.32≤tl := by dsimp [tl]; linarith [hg.2]
      linarith [rootpi_enclosure.2])
    have loss : aspect s/π ≤ 0.05 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d2])
    linarith [(angular_sandwich a0 (-tl)).1]
  have rp : overlap s (-tr) ≤ 0.55 := by
    have q := (q_negative_bounds rm.1).2
    have tmax : tr≤0.06 := by dsimp [tr]; linarith [hg.1]
    have div : tr/√π ≤0.05 := (div_le_iff₀ (sqrt_pos.mpr pi_pos)).mpr (by linarith [rootpi_enclosure.1])
    linarith [(angular_sandwich a0 (-tr)).2]
  have dL := (density tl lm).2
  have dR := (density tr rm).1
  have left : -1 ≤ fz s (-tl)/overlap s (-tl) := (le_div_iff₀ (overlap_pos s0 hs.2 _)).mpr (by linarith)
  have right : fz s (-tr)/overlap s (-tr) ≤ -0.8 := (div_le_iff₀ (overlap_pos s0 hs.2 _)).mpr (by linarith)
  simp only [tl,tr,neg_neg] at left right
  unfold thresholdSlope
  constructor
  · linarith [mul_le_mul_of_nonneg_left left (show 0≤2*s by linarith),hs.2]
  · linarith [mul_le_mul_of_nonneg_left right (show 0≤2*s by linarith),hs.1]

/-- Strict endpoint comparison up to the full cutoff .001, uniformly over the
critical window and both unbounded threshold coordinates. -/
theorem full_endpoint_strict {γ b : ℝ} (hg : γ∈Icc 0.24841950 0.24841960)
    (hb : 0<b) (hu : b≤0.001) (x y : ℝ) : score γ b x y < 2*firstPeak γ := by
  have s : 1-b∈Ico 0.999 1 := ⟨by linarith,by linarith⟩
  have f := almost_full_faces hg s
  obtain ⟨v,hv,up⟩ := threshold_restrict (show 0<1-b by linarith) s.2
    (by norm_num) f.1 f.2 y
  have zrange : |γ+v|≤1/3 := abs_le.mpr ⟨by linarith [hg.1,hv.1],by linarith [hg.2,hv.2]⟩
  have half : 1/2≤Q (γ+v) := by
    simpa only [neg_neg] using tail_half (show 0≤ -(γ+v) by linarith [hg.2,hv.2])
  have ld : -7≤log (0.001:ℝ) := by
    apply (le_log_iff_exp_le (by norm_num)).mpr
    rw [exp_neg,show (7:ℝ)=(7:ℕ)*1 by norm_num,exp_nat_mul,← one_div]
    apply (div_le_iff₀ (pow_pos (exp_pos _) _)).mpr
    have e := pow_le_pow_left₀ (by norm_num : 0≤(2.7:ℝ)) (by linarith [exp_one_gt_d9] : (2.7:ℝ)≤exp 1) 7
    linarith
  have lhalf : -0.7≤log (1/2:ℝ) := by rw [one_div,log_inv]; linarith [log_two_lt_d9]
  have sum : log (0.001:ℝ)+log (1/2:ℝ)≤ -1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.001), log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)]
  have p : (0.28:ℝ)≤exp (-((1/3:ℝ)^2)/(1-0.001))/π := by
    apply (le_div_iff₀ pi_pos).mpr
    linarith [add_one_le_exp (-((1/3:ℝ)^2)/(1-0.001)),pi_lt_d4]
  have test : √(0.001:ℝ)*(1-log 0.001-log (1/2)) < (1-0.001)*(exp (-((1/3:ℝ)^2)/(1-0.001))/π) := by
    have rt : √(0.001:ℝ) ≤ 0.032 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have bound := mul_le_mul_of_nonneg_left (show 1-log (0.001:ℝ)-log (1/2)≤8.7 by linarith) (sqrt_nonneg (0.001:ℝ))
    linarith
  have cmp := boundary_score_lt_of_lower hb hu (by norm_num) zrange (by norm_num) half sum test x v (γ+x)
  have ent : binEntropy b = -b*log b-(1-b)*log (1-b) := by simp [binEntropy]; ring
  have orig : score γ b x y ≤ score γ b x v := by unfold score; linarith
  apply orig.trans_lt
  unfold score scoreTerm; rw [ent]
  have peak := firstScore_le_peak γ v
  unfold firstScore at peak
  linarith


end FriendlyGaussian

namespace FriendlyGaussian
open Real Set MeasureTheory
open scoped Interval

private theorem gaussian_lower : (1:ℝ)/256 ≤ Q 1.25 := by
  have hi : Integrable (fun x : ℝ => exp (-x^2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have split := intervalIntegral.integral_interval_add_Ioi (a := (1.25:ℝ)) (b := 2)
    hi.integrableOn hi.integrableOn
  have e4 : exp (-4) ≥ 1/81 := by
    rw [exp_neg, show (4:ℝ) = (4:ℕ)*1 by norm_num, exp_nat_mul]
    simpa [show (3:ℝ)^4=81 by norm_num] using (one_div_le_one_div_of_le (pow_pos (exp_pos 1) 4)
      (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 4))
  have int := intervalIntegral.integral_mono_on (a := (1.25:ℝ)) (b := 2)
    (μ := volume) (f := fun _ => (1:ℝ)/81) (g := fun x => exp (-x^2))
    (by norm_num) intervalIntegrable_const hi.intervalIntegrable
    (fun x hx => by
      apply e4.trans (exp_le_exp.mpr _)
      have h := pow_le_pow_left₀ (show 0≤x by linarith [hx.1]) hx.2 2
      linarith)
  rw [intervalIntegral.integral_const] at int
  have tail : 0 ≤ ∫ x in Ioi (2:ℝ), exp (-x^2) := integral_nonneg (fun x => (exp_pos _).le)
  have root : √π ≤ 2 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_four]⟩)
  rw [Q_tail,le_div_iff₀ (sqrt_pos.mpr pi_pos)]
  simp only [smul_eq_mul] at int
  linarith

private theorem exp_neg_nat_le (n : Nat) :
    exp (-(n:ℝ)) ≤ 1/(2.5:ℝ)^n := by
  rw [exp_neg,show (n:ℝ) = (n:ℝ)*1 by ring,exp_nat_mul]
  simpa using (one_div_le_one_div_of_le (by positivity : 0<(2.5:ℝ)^n)
    (pow_le_pow_left₀ (by norm_num : 0≤(2.5:ℝ)) (by linarith [exp_one_gt_d9] : 2.5≤exp 1) n))

private theorem delta_log_lower : -16 ≤ log (0.000001:ℝ) := by
  apply (le_log_iff_exp_le (by norm_num)).mpr
  exact (exp_neg_nat_le 16).trans (by norm_num)

private theorem q_log_lower : -7 ≤ log (Q 1.25) := by
  apply (le_log_iff_exp_le (Q_pos _)).mpr
  exact ((exp_neg_nat_le 7).trans (by norm_num : 1/(2.5:ℝ)^7 ≤1/256)).trans gaussian_lower

theorem endpoint_log_numeric : log (0.000001:ℝ)+log (Q 1.25)≤ -1 := by
  have hq : log (Q 1.25) ≤ 0 := by
    apply log_nonpos (Q_pos _).le
    rw [← Q_probability]; exact measureReal_le_one
  have hd : log (0.000001:ℝ)≤ -1 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [exp_neg]
    simpa [one_div] using (show (0.000001:ℝ) ≤ 1/exp 1 from (le_div_iff₀ (exp_pos _)).mpr
      (by linarith [exp_one_lt_three]))
  linarith

theorem endpoint_loss_numeric :
    √(0.000001:ℝ)*(1-log (0.000001:ℝ)-log (Q 1.25)) <
      (1-0.000001)*(exp (-(1.25^2)/(1-0.000001))/π) := by
  have e2 : (1:ℝ)/9 ≤ exp (-2) := by
    rw [exp_neg, show (2:ℝ)=(2:ℕ)*1 by norm_num,exp_nat_mul]
    simpa [show (3:ℝ)^2=9 by norm_num] using (one_div_le_one_div_of_le (pow_pos (exp_pos 1) 2)
      (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 2))
  have ec := e2.trans (exp_le_exp.mpr (by norm_num : (-2:ℝ) ≤ -(1.25^2)/(1-0.000001)))
  have ed : (1:ℝ)/36 ≤ exp (-(1.25^2)/(1-0.000001))/π := (le_div_iff₀ pi_pos).mpr
    (by linarith [pi_lt_four])
  rw [show √(0.000001:ℝ)=0.001 from (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  linarith [delta_log_lower,q_log_lower]

theorem endpoint_far_numeric : 2*log 2+2*binEntropy 0.000001-2 < -0.1 := by
  let d : ℝ := 0.000001
  have pos : 0<1-d := by norm_num [d]
  have h := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h pos.le
  rw [mul_sub,mul_inv_cancel₀ pos.ne',mul_one] at hm
  change 2*log 2+2*binEntropy d-2 < _
  simp only [binEntropy,log_inv]
  dsimp [d] at *
  linarith [delta_log_lower,log_two_lt_d9]




end FriendlyGaussian

namespace FriendlyGaussian
open Real

private theorem score_lt_iff (γ x v : ℝ) :
    firstScore γ x < v ↔ 2*Q (γ+x)<exp (v+x^2) := by
  rw [← log_lt_iff_lt_exp (mul_pos (by norm_num) (Q_pos _)), log_mul (by norm_num) (Q_pos _).ne']
  unfold firstScore; constructor <;> intro h <;> linarith

private theorem lt_score_iff (γ x v : ℝ) :
    v < firstScore γ x ↔ exp (v+x^2)<2*Q (γ+x) := by
  rw [← lt_log_iff_exp_lt (mul_pos (by norm_num) (Q_pos _)), log_mul (by norm_num) (Q_pos _).ne']
  unfold firstScore; constructor <;> intro h <;> linarith

private theorem exp_bounds {x l r : ℝ} (hx : |x|≤1)
    (a : l≤e8 x-|x|^8*9/322560) (b : e8 x+|x|^8*9/322560≤r) :
    l≤exp x ∧ exp x≤r := by
  obtain ⟨p,q⟩ := abs_le.mp (e8_bound hx)
  constructor <;> linarith

theorem critical_low_numeric : 0<firstScore 0.24841951 (-0.445183267) := by
  have q := q_bounds_of_poly (t := 0.196763757) (l := 0.609595902) (r := 0.609595904)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [gp]) (by norm_num [gp])
  have e := exp_bounds (x := (0:ℝ)+(-0.445183267)^2) (l := 1.219191751) (r := 1.219191754)
    (by norm_num) (by norm_num [e8,ep]) (by norm_num [e8,ep])
  apply (lt_score_iff _ _ _).mpr
  rw [show (0.24841951:ℝ)+(-0.445183267)= -0.196763757 by norm_num]
  linarith [q.1,e.2]

theorem critical_high_numeric : firstScore 0.24841959 (-0.44518333) +
    (firstSlope 0.24841959 (-0.44518333))^2/4 < 0 := by
  have q := q_bounds_of_poly (t := 0.19676374) (l := 0.609595893) (r := 0.609595895)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [gp]) (by norm_num [gp])
  have e := exp_bounds (x := (-0.00000001:ℝ)+(-0.44518333)^2) (l := 1.219191807) (r := 1.219191810)
    (by norm_num) (by norm_num [e8,ep]) (by norm_num [e8,ep])
  have z : (0.24841959:ℝ)+(-0.44518333) = -0.19676374 := by norm_num
  have upper : firstScore 0.24841959 (-0.44518333) < -0.00000001 := by
    apply (score_lt_iff _ _ _).mpr
    rw [z]; linarith [q.2,e.1]
  have f := exp_bounds (x := -(-0.19676374:ℝ)^2) (l := 0.962023913) (r := 0.962023916)
    (by norm_num) (by norm_num [e8,ep]) (by norm_num [e8,ep])
  have prod := mul_le_mul q.1 rootpi_enclosure.1 (by norm_num) (Q_pos _).le
  have prod' := mul_le_mul q.2 rootpi_enclosure.2 (sqrt_nonneg _) (by norm_num)
  let ratio := exp (-(-0.19676374:ℝ)^2)/(Q (-0.19676374)*√π)
  have pos := mul_pos (Q_pos (-0.19676374)) (sqrt_pos.mpr pi_pos)
  have lb : 0.8903≤ratio := (le_div_iff₀ pos).mpr (by linarith [f.1])
  have ub : ratio≤0.8904 := (div_le_iff₀ pos).mpr (by linarith [f.2])
  have de : firstSlope 0.24841959 (-0.44518333) = -2*(-0.44518333)-ratio := by
    unfold firstSlope ratio; rw [z]; ring
  rw [de]
  nlinarith [mul_nonneg (sub_nonneg.mpr lb) (sub_nonneg.mpr ub)]

theorem peak_lower_numeric : -0.0000003 < 4*firstScore 0.24841960 (-0.4451833) := by
  have q := q_bounds_of_poly (t := 0.1967637) (l := 0.609595871) (r := 0.609595874)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [gp]) (by norm_num [gp])
  have e := exp_bounds (x := (-0.000000075:ℝ)+(-0.4451833)^2) (l := 1.219191695) (r := 1.219191699)
    (by norm_num) (by norm_num [e8,ep]) (by norm_num [e8,ep])
  have lower : -0.000000075 < firstScore 0.24841960 (-0.4451833) := by
    apply (lt_score_iff _ _ _).mpr
    rw [show (0.24841960:ℝ)+(-0.4451833) = -0.1967637 by norm_num]
    linarith [q.1,e.2]
  linarith




end FriendlyGaussian

/-! The numerical interface and the variational conclusion of MSS Assumption 1.5. -/
namespace FriendlyGaussian
open Real Set

abbrev gammaLo : ℝ := 0.24841950
abbrev gammaHi : ℝ := 0.24841960
abbrev delta : ℝ := 0.000001
abbrev cutoff : ℝ := -0.0000003

def scoreValues (γ l u : ℝ) : Set ℝ := {s | ∃ b∈Icc l u, ∃ x y, score γ b x y=s}

/-- Attainment strengthens the two supremum identities. The direction
derivative uses the actual score along affine lines through the maximizer. -/
structure VariationalConclusion (γ v : ℝ) : Prop where
  firstOptimizer : ∀ w, firstScore γ w=firstPeak γ ↔ w=v
  endpoint : IsGreatest (scoreValues γ 0 0.001) (2*firstPeak γ)
  interior : IsGreatest (scoreValues γ 0.001 0.999) (4*firstPeak γ)
  uniqueInterior : ∀ b∈Icc 0.001 0.999, ∀ x y,
    score γ b x y=4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v
  curvature : ∀ db dx dy : ℝ, dx≠0 ∨ dy≠0 ∨ db≠0 →
    deriv^[2] (fun t => score γ (1/2+t*db) (v+t*dx) (v+t*dy)) 0 < 0

theorem certified_near_zero {γ b : ℝ} (mem : γ∈Icc gammaLo gammaHi) (hb : 0<b) (hu : b≤delta)
    (x y : ℝ) : score γ b x y < 2*firstPeak γ := by
  have hr : |γ|+1≤1.25 := by
    rw [abs_of_nonneg ((by norm_num [gammaLo] : 0≤gammaLo).trans mem.1)]
    exact (add_le_add_left mem.2 1).trans (by norm_num [gammaHi])
  apply near_endpoint_strict hb hu (by norm_num) hr (Q_pos _) endpoint_log_numeric endpoint_loss_numeric _ x y
  have floor := (firstScore_le_peak gammaHi (-0.4451833)).trans (firstPeak_strictAnti.antitone mem.2)
  have low₄ : cutoff<4*firstPeak γ := peak_lower_numeric.trans_le (mul_le_mul_of_nonneg_left floor (by norm_num))
  exact endpoint_far_numeric.trans (by dsimp [cutoff] at low₄; linarith)

/-- The first supremum identity in Assumption 1.5, including attainment at zero. -/
theorem certified_endpoint_optimum {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    IsGreatest (scoreValues γ 0 0.001) (2*firstPeak γ) := by
  obtain ⟨v,hv⟩ := firstPeak_attained γ
  constructor
  · refine ⟨0,by constructor <;> norm_num,0,v,?_⟩
    rw [endpoint_score,← hv]; ring
  · rintro _ ⟨b,hb,x,y,rfl⟩
    rcases eq_or_lt_of_le hb.1 with e|pos
    · subst b; rw [endpoint_score]; nlinarith [firstScore_le_peak γ y,sq_nonneg x]
    exact (full_endpoint_strict mem pos hb.2 x y).le

/-- The full central assertion is independent of the outer partition witnesses. -/
theorem certified_central_optimum {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    ∃ v, firstScore γ v = firstPeak γ ∧
      (∀ b∈Icc 0.49 0.51, ∀ x y, score γ b x y ≤ 4*firstPeak γ ∧
        (score γ b x y = 4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v)) ∧
      ∀ db dx dy : ℝ, dx≠0 ∨ dy≠0 ∨ db≠0 →
        deriv^[2] (fun t => score γ (1/2+t*db) (v+t*dx) (v+t*dy)) 0 < 0 := by
  have edge (s : ℝ) (hs : s∈Icc 0.49 (1-0.49)) := CentralEnclosure.face_bounds mem hs
  have curve (s : ℝ) (hs : s∈Icc 0.49 (1-0.49)) (v : ℝ) (hv : v∈Icc (-0.46) (-0.43)) :=
    CentralEnclosure.curvature_bounds mem hs hv
  obtain ⟨v,hv,central⟩ := central_optimum (by norm_num : (0:ℝ)<0.49)
    (by norm_num : (-0.46:ℝ)≤ -0.43) edge curve
  have half : (1/2:ℝ)∈Icc 0.49 (1-0.49) := by constructor <;> norm_num
  refine ⟨v,hv,?_,fun _ _ _ ne =>
    central_second_derivative (by norm_num) hv (edge _ half) (curve _ half) ne⟩
  rwa [show (0.51:ℝ)=1-0.49 by norm_num]

def outerTest (l u v w : ℝ) : Prop :=
  2*log 2+2*binEntropy u+tangentBound gammaLo u l v+tangentBound gammaLo (1-l) (1-u) w < cutoff

theorem variational_conclusion_of_mesh {mesh : Mesh}
    (fullChecks : mesh.All outerTest 0.001 0.49) {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    ∃ v, VariationalConclusion γ v := by
  have floor := (firstScore_le_peak gammaHi (-0.4451833)).trans (firstPeak_strictAnti.antitone mem.2)
  have low₄ : cutoff<4*firstPeak γ := peak_lower_numeric.trans_le (mul_le_mul_of_nonneg_left floor (by norm_num))
  obtain ⟨v,hv,central,hessian⟩ := certified_central_optimum mem
  obtain ⟨v',unique⟩ := firstPeak_unique γ
  have same := unique.2 v hv
  subst v'
  have first (w : ℝ) : firstScore γ w=firstPeak γ ↔ w=v :=
    ⟨unique.2 w,fun e => e ▸ hv⟩
  have outer (b : ℝ) (hb : b∈Icc 0.001 0.49) (x y : ℝ) : score γ b x y < cutoff := by
    obtain ⟨l,u,s,r,hl,lb,bu,hu,box⟩ := mesh.cover fullChecks hb
    exact (certified_box_bound (lt_of_lt_of_le (by norm_num) hl) lb bu (hu.trans (by norm_num)) mem.1 s r x y).trans_lt box
  have middle (b : ℝ) (hb : b∈Icc 0.001 0.999) (x y : ℝ) :
      score γ b x y ≤ 4*firstPeak γ ∧
      (score γ b x y=4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) := by
    by_cases left : b<0.49
    · have lt := (outer _ ⟨hb.1,left.le⟩ x y).trans low₄
      exact ⟨lt.le,⟨fun e => (lt.ne e).elim,fun e => by linarith [e.1]⟩⟩
    by_cases right : 1-0.49<b
    · have lt := (outer (1-b) ⟨by linarith [hb.2],by linarith⟩ y x).trans low₄
      rw [score_symmetry] at lt
      exact ⟨lt.le,⟨fun e => (lt.ne e).elim,fun e => by linarith [e.1]⟩⟩
    exact central _ ⟨le_of_not_gt left,by linarith⟩ x y
  refine ⟨v,first,certified_endpoint_optimum mem,⟨?_,?_⟩,fun b hb x y => (middle b hb x y).2,?_⟩
  · refine ⟨1/2,by constructor <;> norm_num,v,v,?_⟩
    rw [center_score,hv]; ring
  · rintro _ ⟨b,hb,x,y,rfl⟩; exact (middle b hb x y).1
  · exact hessian

theorem VariationalConclusion.suprema {γ v : ℝ} (h : VariationalConclusion γ v) :
    sSup (scoreValues γ 0 0.001)=2*firstPeak γ ∧
      sSup (scoreValues γ 0.001 0.999)=4*firstPeak γ := ⟨h.endpoint.csSup_eq,h.interior.csSup_eq⟩

/-- The calibrated critical parameter exists and is unique with no interval-oracle hypothesis. -/
theorem certified_critical_parameter :
    ∃ c∈Ioo (0.24841951:ℝ) 0.24841959, firstPeak c=0 ∧ ∀ η, firstPeak η=0 → η=c :=
  critical_bracket (by norm_num) critical_low_numeric critical_high_numeric

end FriendlyGaussian

namespace FriendlyGaussian.Box
open Real

def tangentBox (w v : ℚ) (p d : Box) : Box :=
  let slope := ((point (2*w)).mul (d.div p)).sub (point (4*v))
  (((point (-2*v^2)).add ((point (2*w)).mul p.logRange)).add
    ((slope.mul slope).mul (point (1/8)))).rounded

def goodLog (p : Box) : Prop :=
  0<p.lo ∧ 1 ≤ mantissa p.lo ∧ mantissa p.lo ≤ 2 ∧ 1 ≤ mantissa p.hi ∧ mantissa p.hi ≤ 2
instance (p : Box) : Decidable (goodLog p) := by unfold goodLog; infer_instance

theorem tangentBox_sound {γ b : ℝ} {w v : ℚ} {p d : Box}
    (hp : p.Holds (overlap b (γ+v))) (hd : d.Holds (fz b (γ+v))) (valid : goodLog p) :
    (tangentBox w v p d).Holds (tangentBound γ b w v) := by
  obtain ⟨pos,l1,l2,h1,h2⟩ := valid
  have slope := ((holds_point (2*w)).mul (hd.div hp pos)).sub (holds_point (4*v))
  have val := (holds_point (-2*v^2)).add ((holds_point (2*w)).mul (logRange_sound hp pos l1 l2 h1 h2))
  have e := (val.add ((slope.mul slope).mul (holds_point (1/8)))).rounded
  unfold tangentBox tangentBound scoreTerm logSlope
  push_cast at e
  unfold fz at e
  convert e using 1 <;> first | rfl | ring

def leafBox (u : ℚ) (left right : Box) : Box :=
  ((((point 2).mul logTwoBox).add ((point 2).mul (entropyBox u))).add left).add right

theorem leafBox_sound {l u v w : ℚ} {left right : Box}
    (hl : left.Holds (tangentBound gammaLo u l v))
    (hr : right.Holds (tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w))
    (h1 : 1 ≤ mantissa u) (h2 : mantissa u ≤ 2)
    (h3 : 1 ≤ mantissa (1-u)) (h4 : mantissa (1-u) ≤ 2) :
    (leafBox u left right).Holds (2*log 2+2*binEntropy u+
      tangentBound gammaLo u l v+tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w) := by
  have h := entropyBox_sound h1 h2 h3 h4
  have he : binEntropy (u:ℝ) = -(u:ℝ)*log u-(1-(u:ℝ))*log (1-(u:ℝ)) := by simp [binEntropy];ring
  rw [←he] at h
  unfold leafBox logTwoBox
  simpa only [Rat.cast_ofNat] using ((((holds_point 2).mul log_two_enclosure).add ((holds_point 2).mul h)).add hl).add hr


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box
open Real

def meshGamma : ℚ := 2484195/10^7

theorem check_leaf {l u v w : ℚ} {pl dl pr dr : Box}
    (plH : pl.Holds (overlap u ((meshGamma+v:ℚ):ℝ)))
    (dlH : dl.Holds (fz u ((meshGamma+v:ℚ):ℝ)))
    (prH : pr.Holds (overlap ((1-l:ℚ):ℝ) ((meshGamma+w:ℚ):ℝ)))
    (drH : dr.Holds (fz ((1-l:ℚ):ℝ) ((meshGamma+w:ℚ):ℝ)))
    (gl : goodLog pl) (gr : goodLog pr)
    (h1 : 1 ≤ mantissa u) (h2 : mantissa u ≤ 2)
    (h3 : 1 ≤ mantissa (1-u)) (h4 : mantissa (1-u) ≤ 2)
    (check : (leafBox u (tangentBox l v pl dl) (tangentBox (1-u) w pr dr)).hi < -3/10^7) :
    2*log 2+2*binEntropy (u:ℝ)+tangentBound gammaLo u l v+
      tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w < cutoff := by
  have g : (meshGamma:ℝ)=gammaLo := by norm_num [meshGamma,gammaLo]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_one,g] at plH dlH prH drH
  have left := tangentBox_sound (w := l) plH dlH gl
  have right := tangentBox_sound (w := 1-u) prH drH gr
  rw [Rat.cast_sub,Rat.cast_one] at right
  apply (leafBox_sound left right h1 h2 h3 h4).2.trans_lt
  have c := (Rat.cast_lt (K := ℝ)).mpr check
  norm_num only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] at c
  convert c using 1 <;> norm_num [cutoff]


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box
open Real

def eligible (b z : ℚ) : Prop :=
  0 < b ∧ b ≤ 1 ∧ (1-b)/b ≤ 225 ∧ z^2/b ≤ 9 ∧ angleValid (aspectBox b) ∧
  z^2 ≤ 1 ∧ ((1-b)/b)*z^2 ≤ 9
instance (b z : ℚ) : Decidable (eligible b z) := by unfold eligible; infer_instance

def encloses (outer inner : Box) : Prop := outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi
instance (outer inner : Box) : Decidable (encloses outer inner) := by unfold encloses; infer_instance

theorem validated_witness {b z : ℚ} {p d : Box} (he : eligible b z)
    (hp : encloses p (witnessJoint b z)) (hd : encloses d (witnessDerivative b z)) :
    p.Holds (overlap b z) ∧ d.Holds (fz b z) := by
  obtain ⟨hb,h1,ha,hz,angle,hzz,haz⟩ := he
  exact ⟨(witnessJoint_sound hb h1 ha hz angle).widen hp.1 hp.2,
    (witnessDerivative_sound (div_nonneg (sub_nonneg.mpr h1) hb.le) hzz haz).widen hd.1 hd.2⟩

def leafClaim (l u v w : ℚ) : Prop :=
  2*log 2+2*binEntropy (u:ℝ)+tangentBound gammaLo u l v+
      tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w < cutoff

theorem replay {l u v w : ℚ} (pl dl pr dr : Box)
    (hl : eligible u (meshGamma+v))
    (hp : encloses pl (witnessJoint u (meshGamma+v)))
    (hd : encloses dl (witnessDerivative u (meshGamma+v)))
    (hr : eligible (1-l) (meshGamma+w))
    (hq : encloses pr (witnessJoint (1-l) (meshGamma+w)))
    (he : encloses dr (witnessDerivative (1-l) (meshGamma+w)))
    (gl : goodLog pl) (gr : goodLog pr)
    (h1 : 1 ≤ mantissa u) (h2 : mantissa u ≤ 2)
    (h3 : 1 ≤ mantissa (1-u)) (h4 : mantissa (1-u) ≤ 2)
    (check : (leafBox u (tangentBox l v pl dl) (tangentBox (1-u) w pr dr)).hi < -3/10^7) :
    leafClaim l u v w := by
  obtain ⟨P,D⟩ := validated_witness hl hp hd
  obtain ⟨Q,E⟩ := validated_witness hr hq he
  exact check_leaf P D Q E gl gr h1 h2 h3 h4 check


end FriendlyGaussian.Box

namespace FriendlyGaussian
open Real Set

/-- A rational interval with a complete proof on some binary partition. -/
def CheckedRange (l u : ℚ) : Prop := ∃ mesh : Mesh, mesh.All outerTest l u

theorem checkedBox {l u : ℚ} (a b : ℕ)
    (h : Box.leafClaim l u (-(a:ℚ)/8192) (-(b:ℚ)/8192)) : CheckedRange l u := by
  refine ⟨.box a b,?_⟩
  change outerTest _ _ _ _
  unfold Box.leafClaim at h
  unfold outerTest
  simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h

theorem checkedBoxAt {l u v w : ℚ} (a b : ℕ) (hv : -(a:ℚ)/8192=v)
    (hw : -(b:ℚ)/8192=w) (h : Box.leafClaim l u v w) : CheckedRange l u := by
  apply checkedBox a b
  rwa [hv,hw]

theorem checkedSplit {l m u : ℚ} (h : (l+u)/2 = m)
    (left : CheckedRange l m) (right : CheckedRange m u) : CheckedRange l u := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  refine ⟨.split a b,?_⟩
  have mid : ((l:ℝ)+u)/2=(m:ℝ) := by exact_mod_cast h
  change a.All outerTest _ _ ∧ b.All outerTest _ _
  rw [mid]
  exact ⟨ha,hb⟩

theorem conclusion_of_checked_range (h : CheckedRange (1/1000) (49/100)) :
    ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v := by
  obtain ⟨mesh,hm⟩ := h
  have hmesh : mesh.All outerTest 0.001 0.49 := by
    convert hm using 1 <;> norm_num
  obtain ⟨c,hc,unique,win⟩ := critical_window critical_low_numeric critical_high_numeric
  exact ⟨c,hc,unique,fun _ hγ => variational_conclusion_of_mesh hmesh (win hγ)⟩


end FriendlyGaussian

namespace FriendlyGraph
open FriendlyGaussian Real Set

theorem global_score_bound {γ v : ℝ} (h : VariationalConclusion γ v) (pos : 0≤firstPeak γ)
    {b : ℝ} (hb : b∈Icc 0 1) (x y : ℝ) : score γ b x y ≤ 4*firstPeak γ := by
  have endpoint {u : ℝ} (hu : u∈Icc 0 0.001) (x y : ℝ) : score γ u x y ≤ 4*firstPeak γ :=
    (h.endpoint.2 ⟨u,hu,x,y,rfl⟩).trans (by linarith)
  by_cases lo : b≤0.001
  · exact endpoint ⟨hb.1,lo⟩ x y
  by_cases hi : 0.999≤b
  · rw [←score_symmetry]; exact endpoint ⟨by linarith [hb.2],by linarith⟩ y x
  exact h.interior.2 ⟨b,⟨by linarith,by linarith⟩,x,y,rfl⟩



noncomputable def fullPeak (γ : ℝ) := sSup (scoreValues γ 0 1)

theorem fullPeak_eq {γ v : ℝ} (h : VariationalConclusion γ v) (pos : 0≤firstPeak γ) :
    fullPeak γ=4*firstPeak γ := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨b,hb,x,y,eq⟩ := h.interior.1
    exact ⟨b,⟨by linarith [hb.1],by linarith [hb.2]⟩,x,y,eq⟩
  · rintro _ ⟨b,hb,x,y,rfl⟩
    exact global_score_bound h pos hb x y



end FriendlyGraph

/-! # Numerical rate needed by the four-step Green 91 reduction -/

namespace FriendlyGraph
open FriendlyGaussian Real Set

def numericalRate : Prop := StrictAnti firstPeak ∧ ∃ c : ℝ, (10:ℝ)^(-25:ℤ)<c ∧ firstPeak c=0 ∧
  ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), 0≤firstPeak γ → fullPeak γ=4*firstPeak γ

theorem numericalRate_of_variation
    (h : ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v) : numericalRate := by
  obtain ⟨c,root,unique,var⟩ := h
  obtain ⟨c',bracket,other,_⟩ := certified_critical_parameter
  have ident := unique c' other
  subst c'
  refine ⟨firstPeak_strictAnti,c,lt_trans (by norm_num) bracket.1,root,?_⟩
  intro γ win pos
  obtain ⟨v,hv⟩ := var γ win
  exact fullPeak_eq hv pos


end FriendlyGraph

/-! # Identifying the first proposed reduction step with the certified rate -/

theorem FriendlyGraph.proposed_rate (h : FriendlyGraph.numericalRate) :
    OMA.R_Green91_green_91_variants_all_friendly_R2.H1 := h


namespace FriendlyGaussian
open Real Set
namespace WideCentral
open Box

private abbrev C := Box.point
private def piBox : Box := ⟨3.14159,3.14160⟩
private def rootBox : Box := ⟨1.77245,1.77246⟩
private def aspects : Box := ⟨0.90,1.11⟩
private def overlaps : Box := ⟨0.45,0.55⟩
private def weights : Box := ⟨0.497,0.50⟩
private theorem hp : piBox.Holds π := by
  norm_num [piBox,Holds]; constructor <;> linarith [pi_gt_d20,pi_lt_d20]
private theorem hr : rootBox.Holds (√π) := by
  norm_num [rootBox,Holds]; constructor <;> linarith [rootpi_enclosure.1,rootpi_enclosure.2]

private theorem b_range {b : ℝ} (hb : b∈Icc 0.45 (1-0.45)) :
    overlaps.Holds b ∧ weights.Holds (√(b*(1-b))) ∧ aspects.Holds (aspect b) := by
  obtain ⟨l,r⟩ := hb
  have u : b ≤ 0.55 := by linarith
  have s : 0<b := by linarith
  have ab : (aspect b)^2=(1-b)/b := sq_sqrt (div_nonneg (by linarith) s.le)
  have a0 : 0≤aspect b := sqrt_nonneg _
  have al : 0.90^2 ≤ (1-b)/b := (le_div_iff₀ s).mpr (by linarith)
  have au : (1-b)/b ≤ 1.11^2 := (div_le_iff₀ s).mpr (by linarith)
  have wl : 0.497^2 ≤ b*(1-b) := by nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
  have wu : b*(1-b)≤0.50^2 := by nlinarith [sq_nonneg (b-1/2)]
  have ws := sq_sqrt (show 0≤b*(1-b) from mul_nonneg s.le (by linarith))
  norm_num [Holds,overlaps,weights,aspects]
  exact ⟨⟨by linarith,by linarith⟩,⟨by nlinarith [sqrt_nonneg (b*(1-b))],by nlinarith [sqrt_nonneg (b*(1-b))]⟩,
    by nlinarith,by nlinarith⟩

private def qBox (t : Box) : Box :=
  let low := (C (1/2)).add ((t.sub (((t.mul t).mul t).div (C 3))).div rootBox)
  let high := (C (1/2)).add (t.div rootBox)
  ⟨low.lo,high.hi⟩

private theorem q_bound {T : Box} {t : ℝ} (h : T.Holds t) (pos : 0≤t) : (qBox T).Holds (Q (-t)) := by
  have one := holds_point (1/2)
  have three := holds_point 3
  have low := one.add ((h.sub (((h.mul h).mul h).div three (by decide +kernel))).div hr (by decide +kernel))
  have high := one.add (h.div hr (by decide +kernel))
  have q := q_negative_bounds pos
  constructor
  · apply low.1.trans; simpa [pow_succ,mul_assoc] using q.1
  · exact q.2.trans (by simpa [qBox,C] using high.2)

private def expBox (u : Box) : Box :=
  let low := (C 1).sub u
  let high := low.add ((u.mul u).div (C 2))
  ⟨low.lo,high.hi⟩

private theorem exp_bound_box {U : Box} {u : ℝ} (h : U.Holds u) (pos : 0≤u) : (expBox U).Holds (exp (-u)) := by
  have low := (holds_point 1).sub h
  have high := low.add ((h.mul h).div (holds_point 2) (by decide +kernel))
  have d (x : ℝ) := (((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).sub
    ((hasDerivAt_id x).neg.exp)
  have m := monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) (fun x => by
    rw [(d x).deriv]; simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.neg_apply]
    linarith [add_one_le_exp (-x)])
  have v := m pos
  simp [Pi.sub_apply,Pi.add_apply] at v
  constructor
  · apply low.1.trans; simpa using (exp_neg_bounds pos).1
  · apply le_trans _ high.2; push_cast; nlinarith

private def barBox (t : Box) := expBox ((t.mul t).div overlaps)
private def fbBox (t : Box) := (barBox t).div (((C 2).mul piBox).mul weights)
private def densityBox (t : Box) :=
  (((C 2).mul (expBox (t.mul t))).mul (qBox (aspects.mul t))).div rootBox

private theorem primitives {T : Box} {t b : ℝ} (h : T.Holds t) (pos : 0≤t)
    (hb : b∈Icc 0.45 (1-0.45)) :
    (barBox T).Holds (exp (-(-t)^2/b)) ∧ (fbBox T).Holds (fb b (-t)) ∧
      (densityBox T).Holds (-fz b (-t)) := by
  obtain ⟨hb',hw,ha⟩ := b_range hb
  have sq := h.mul h
  have ep := exp_bound_box sq (mul_self_nonneg _)
  have epb := exp_bound_box (sq.div hb' (by decide +kernel)) (div_nonneg (mul_self_nonneg _) (by linarith [hb.1]))
  have eq : -(t*t/b) = -(-t)^2/b := by ring
  rw [eq] at epb
  have f := epb.div (((holds_point 2).mul hp).mul hw) (by decide +kernel)
  have z := ((((holds_point 2).mul ep).mul (q_bound (ha.mul h) (mul_nonneg (sqrt_nonneg _) pos))).div hr (by decide +kernel))
  refine ⟨epb,?_,?_⟩
  · simpa [fb,fbBox,barBox,C] using f
  · unfold fz
    simpa [densityBox,C,pow_two, mul_neg,neg_div] using z


private def probability (B T : Box) :=
  ((qBox T).mul (qBox T)).add ((B.sub (C (1/2))).mul (fbBox T))

private theorem probability_sound {B T : Box} {b t : ℝ} (cell : B.Holds b) (h : T.Holds t)
    (pos : 0≤t) (hb : b∈Icc 0.45 (1-0.45)) : (probability B T).Holds (overlap b (-t)) := by
  obtain ⟨s,hs,eq⟩ := overlap_secant (by norm_num) (by norm_num) hb (by constructor <;> norm_num) (-t)
  have q := q_bound h pos
  rw [eq,pow_two]
  exact (q.mul q).add ((cell.sub (by simpa using holds_point (1/2))).mul (primitives h pos hs).2.1)

private def ratio (B T : Box) := ((C 2).mul B).mul ((densityBox T).div (probability B T))

theorem ratio_sound {B T : Box} {b t : ℝ} (cell : B.Holds b) (h : T.Holds t)
    (pos : 0≤t) (hb : b∈Icc 0.45 (1-0.45)) (valid : 0<(probability B T).lo) :
    (ratio B T).Holds (2*b*(-fz b (-t)/overlap b (-t))) := by
  simpa only [ratio,C,Rat.cast_ofNat] using ((holds_point 2).mul cell).mul
    ((primitives h pos hb).2.2.div (probability_sound cell h pos hb) valid)

private structure HessianBoxes where
  xx : Box
  bx : Box
  bb : Box

private def coeffs (B T : Box) : HessianBoxes :=
  let F := probability B T
  let D := densityBox T
  let P := fbBox T
  let E := barBox T
  let L := D.div F
  let M := P.div F
  let zz := ((((C 2).mul aspects).div piBox).mul E).sub (((C 2).mul T).mul D)
  let bz := (((C 2).mul T).div B).mul P
  let bb := P.mul ((((T.mul T).div (B.mul B)).sub ((C 1).div ((C 2).mul B))).add
       ((C 1).div ((C 2).mul ((C 1).sub B))))
  ⟨(((C 2).mul B).mul ((zz.div F).sub (L.mul L))).sub (C 4),
    (((C 2).mul B).mul ((bz.div F).add (L.mul M))).sub ((C 2).mul L),
    ((C 4).mul M).add (((C 2).mul B).mul ((bb.div F).sub (M.mul M)))⟩

def validCell (B T : Box) : Prop :=
  0<(probability B T).lo ∧ 0<B.lo ∧ 0<(B.mul B).lo ∧ 0<((C 2).mul B).lo ∧
  0<((C 2).mul ((C 1).sub B)).lo ∧
  let H := coeffs B T
  H.xx.hi<0 ∧ ((H.bx.mul H.bx).add (((C 4).sub H.bb).mul H.xx)).hi<0
instance (B T : Box) : Decidable (validCell B T) := by unfold validCell; infer_instance

theorem curvature_cell {B T : Box} {b t : ℝ} (cell : B.Holds b) (h : T.Holds t)
    (pos : 0≤t) (hb : b∈Icc 0.45 (1-0.45)) (valid : validCell B T) :
    Gxx b (-t)<0 ∧ Gbb b (-t)-(Gbx b (-t))^2/Gxx b (-t)<4 := by
  obtain ⟨fpos,bpos,bbpos,tbpos,tcpos,xneg,disc⟩ := valid
  obtain ⟨_,_,A⟩ := b_range hb
  obtain ⟨E,P,D⟩ := primitives h pos hb
  have F := probability_sound cell h pos hb
  have one := holds_point 1
  have two := holds_point 2
  have four := holds_point 4
  have L := D.div F fpos
  have M := P.div F fpos
  have zz := (((two.mul A).div hp (by decide +kernel)).mul E).sub ((two.mul h).mul D)
  have bz := (((two.mul h).div cell bpos).mul P)
  have bb := P.mul ((((h.mul h).div (cell.mul cell) bbpos).sub
    (one.div (two.mul cell) tbpos)).add (one.div (two.mul (one.sub cell)) tcpos))
  have xx := ((two.mul cell).mul ((zz.div F fpos).sub (L.mul L))).sub four
  have bx := ((two.mul cell).mul ((bz.div F fpos).add (L.mul M))).sub (two.mul L)
  have hh := (four.mul M).add ((two.mul cell).mul ((bb.div F fpos).sub (M.mul M)))
  have X : (coeffs B T).xx.Holds (Gxx b (-t)) := by
    unfold Gxx fzz; convert xx using 1 <;> first | rfl | (norm_num; ring)
  have Y : (coeffs B T).bx.Holds (Gbx b (-t)) := by
    unfold Gbx fbz; convert bx using 1 <;> first | rfl | (norm_num; ring)
  have Z : (coeffs B T).bb.Holds (Gbb b (-t)) := by
    unfold Gbb fbb; convert hh using 1 <;> first | rfl | (norm_num; ring)
  have neg : Gxx b (-t)<0 := X.2.trans_lt (by exact_mod_cast xneg)
  have cert := ((Y.mul Y).add ((four.sub Z).mul X)).2
  have lt : Gbx b (-t)*Gbx b (-t)+(4-Gbb b (-t))*Gxx b (-t)<0 :=
    cert.trans_lt (by exact_mod_cast disc)
  refine ⟨neg,?_⟩
  rw [sub_lt_comm,lt_div_iff_of_neg neg]; nlinarith


def leftFace : Box := ⟨0.2315,0.2316⟩
def rightFace : Box := ⟨0.1615,0.1616⟩

def validFaces (B : Box) : Prop :=
  0<(probability B leftFace).lo ∧ (ratio B leftFace).hi≤1.92 ∧
  0<(probability B rightFace).lo ∧ 1.64≤(ratio B rightFace).lo

instance (B : Box) : Decidable (validFaces B) := by unfold validFaces; infer_instance

theorem faces_cell {B : Box} {b γ : ℝ} (cell : B.Holds b) (hb : b∈Icc 0.45 (1-0.45))
    (hg : γ∈Icc 0.24841950 0.24841960) (check : validFaces B) :
    0≤thresholdSlope γ b (-0.48) ∧ thresholdSlope γ b (-0.41)≤0 := by
  obtain ⟨lp,ll,rp,rr⟩ := check
  have l : leftFace.Holds (-(γ+(-0.48))) := by
    norm_num [leftFace,Holds]; constructor <;> linarith [hg.1,hg.2]
  have r : rightFace.Holds (-(γ+(-0.41))) := by
    norm_num [rightFace,Holds]; constructor <;> linarith [hg.1,hg.2]
  have left := (ratio_sound cell l (by linarith [hg.2]) hb lp).2.trans (show ((ratio B leftFace).hi:ℝ)≤1.92 by simpa only [show ((1.92:ℚ):ℝ)=1.92 by norm_num] using (Rat.cast_le (K := ℝ)).mpr ll)
  have right := (show (1.64:ℝ)≤(ratio B rightFace).lo by simpa only [show ((1.64:ℚ):ℝ)=1.64 by norm_num] using (Rat.cast_le (K := ℝ)).mpr rr).trans (ratio_sound cell r (by linarith [hg.2]) hb rp).1
  simp only [neg_neg,neg_div,mul_neg] at left right
  unfold thresholdSlope; constructor <;> linarith


end WideCentral
end FriendlyGaussian

/-! # A finite curvature certificate on overlaps from 0.45 to 0.55 -/

namespace FriendlyGaussian.WideCentral
open Set Real Box

def tile (a d : ℚ) (i : ℕ) : Box := ⟨a+i*d,a+(i+1)*d⟩

theorem tile_cover {a d : ℚ} {x : ℝ} (n : ℕ) (pos : 0<n) (start : (a:ℝ)≤x)
    (finish : x≤(a:ℝ)+n*(d:ℝ)) : ∃ i : Fin n, (tile a d i).Holds x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases left : (a:ℝ)+n*(d:ℝ)≤x
    · refine ⟨⟨n,by omega⟩,?_,?_⟩
      · simpa [tile] using left
      · simpa [tile,Nat.cast_succ] using finish
    · have hn : 0<n := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst n; simp_all
      obtain ⟨i,cell⟩ := ih hn (le_of_not_ge left)
      exact ⟨i.castSucc,cell⟩

private def bTile (i : Nat) := tile 0.45 0.01 i
private def tTile (i : Nat) := tile 0.16 0.008 i

set_option maxHeartbeats 8000000 in
private theorem test_faces : ∀ i : Fin 10, validFaces (bTile i) := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem test_curves : ∀ i j : Fin 10, validCell (bTile i) (tTile j) := by decide +kernel

theorem wide_optimum {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    ∃ v, firstScore γ v=firstPeak γ ∧
      ∀ b∈Icc (0.45:ℝ) (1-0.45), ∀ x y, score γ b x y ≤ 4*firstPeak γ ∧
        (score γ b x y=4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) := by
  apply central_optimum (L := -0.48) (R := -0.41) (by norm_num) (by norm_num)
  · intro b hb
    obtain ⟨i,cell⟩ := tile_cover (a := 0.45) (d := 0.01) 10 (by decide)
      (by exact_mod_cast hb.1) (by push_cast; linarith [hb.2])
    exact faces_cell cell hb mem (test_faces i)
  · intro b hb x hx
    obtain ⟨i,cell⟩ := tile_cover (a := 0.45) (d := 0.01) 10 (by decide)
      (by exact_mod_cast hb.1) (by push_cast; linarith [hb.2])
    have g : γ∈Icc (0.24841950:ℝ) 0.24841960 := mem
    obtain ⟨j,t⟩ := tile_cover (x := -(γ+x)) (a := 0.16) (d := 0.008) 10 (by decide)
      (by push_cast; linarith [g.2,hx.2]) (by push_cast; linarith [g.1,hx.1])
    simpa only [neg_neg] using curvature_cell cell t (by linarith [g.2,hx.2]) hb (test_curves i j)


end FriendlyGaussian.WideCentral

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_000 : leafClaim (1/1000) (617/128000) (-379/8192) (-3689/8192) := by
  apply replay ⟨233878971783/10^18,233878971786/10^18⟩ ⟨-21631212817752/10^18,-21631212817749/10^18⟩ ⟨602714422242705844/10^18,602714422242705847/10^18⟩ ⟨-545558179921266359/10^18,-545558179921266356/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_001 : leafClaim (617/128000) (553/64000) (-853/8192) (-3747/8192) := by
  apply replay ⟨368642380430852/10^18,368642380430855/10^18⟩ ⟨-15931701324707503/10^18,-15931701324707500/10^18⟩ ⟨595038150701399392/10^18,595038150701399395/10^18⟩ ⟨-548943475692776608/10^18,-548943475692776605/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_002 : leafClaim (553/64000) (521/32000) (-903/8192) (-3771/8192) := by
  apply replay ⟨2791776064889370/10^18,2791776064889373/10^18⟩ ⟨-71259919565355543/10^18,-71259919565355540/10^18⟩ ⟨589463971977589407/10^18,589463971977589410/10^18⟩ ⟨-551455107292866352/10^18,-551455107292866349/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_003 : leafClaim (521/32000) (1531/64000) (-1153/8192) (-3815/8192) := by
  apply replay ⟨10669480546122898/10^18,10669480546122901/10^18⟩ ⟨-184437422145556206/10^18,-184437422145556203/10^18⟩ ⟨581845687094803273/10^18,581845687094803276/10^18⟩ ⟨-555143418252300634/10^18,-555143418252300631/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_004 : leafClaim (1531/64000) (101/3200) (-1317/8192) (-3847/8192) := by
  apply replay ⟨20514887757100403/10^18,20514887757100406/10^18⟩ ⟨-275628853469773947/10^18,-275628853469773943/10^18⟩ ⟨575733061799944736/10^18,575733061799944739/10^18⟩ ⟨-558235297105660665/10^18,-558235297105660661/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_005 : leafClaim (101/3200) (1499/32000) (-1341/8192) (-3851/8192) := by
  apply replay ⟨31783851896548083/10^18,31783851896548086/10^18⟩ ⟨-329858744674852931/10^18,-329858744674852927/10^18⟩ ⟨568949628063241163/10^18,568949628063241166/10^18⟩ ⟨-561378114986061840/10^18,-561378114986061837/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_006 : leafClaim (1499/32000) (497/8000) (-1565/8192) (-3889/8192) := by
  apply replay ⟨51878240788656775/10^18,51878240788656778/10^18⟩ ⟨-423180317221080690/10^18,-423180317221080687/10^18⟩ ⟨559615127756509084/10^18,559615127756509087/10^18⟩ ⟨-566340570243494415/10^18,-566340570243494412/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_007 : leafClaim (497/8000) (2477/32000) (-1741/8192) (-3915/8192) := by
  apply replay ⟨70912814496887389/10^18,70912814496887392/10^18⟩ ⟨-485074285347861006/10^18,-485074285347861002/10^18⟩ ⟨551252740184010480/10^18,551252740184010483/10^18⟩ ⟨-570876452004058397/10^18,-570876452004058393/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_008 : leafClaim (2477/32000) (1483/16000) (-1889/8192) (-3933/8192) := by
  apply replay ⟨88730046193160782/10^18,88730046193160785/10^18⟩ ⟨-528547000308515608/10^18,-528547000308515604/10^18⟩ ⟨543482201394248193/10^18,543482201394248196/10^18⟩ ⟨-575133076776016499/10^18,-575133076776016496/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_009 : leafClaim (1483/16000) (691/6400) (-2019/8192) (-3947/8192) := by
  apply replay ⟨105470035461061995/10^18,105470035461061998/10^18⟩ ⟨-560601759825964534/10^18,-560601759825964530/10^18⟩ ⟨536242284777336475/10^18,536242284777336478/10^18⟩ ⟨-579167817613896360/10^18,-579167817613896357/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_010 : leafClaim (691/6400) (493/4000) (-2135/8192) (-3957/8192) := by
  apply replay ⟨121191475539035146/10^18,121191475539035149/10^18⟩ ⟨-584811236465147846/10^18,-584811236465147842/10^18⟩ ⟨529329255503071684/10^18,529329255503071687/10^18⟩ ⟨-583044719341430356/10^18,-583044719341430352/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_011 : leafClaim (493/4000) (4433/32000) (-2241/8192) (-3963/8192) := by
  apply replay ⟨136077692128830191/10^18,136077692128830194/10^18⟩ ⟨-603666695751173036/10^18,-603666695751173032/10^18⟩ ⟨522608281006036208/10^18,522608281006036211/10^18⟩ ⟨-586800598308895142/10^18,-586800598308895139/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_012 : leafClaim (4433/32000) (2461/16000) (-2337/8192) (-3965/8192) := by
  apply replay ⟨150080514880527465/10^18,150080514880527468/10^18⟩ ⟨-618249807473270794/10^18,-618249807473270791/10^18⟩ ⟨515984090018554612/10^18,515984090018554615/10^18⟩ ⟨-590456559921758506/10^18,-590456559921758502/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_013 : leafClaim (2461/16000) (5411/32000) (-2427/8192) (-3967/8192) := by
  apply replay ⟨163477277306626117/10^18,163477277306626120/10^18⟩ ⟨-630013078467522154/10^18,-630013078467522150/10^18⟩ ⟨509676019730645621/10^18,509676019730645624/10^18⟩ ⟨-594011195661115208/10^18,-594011195661115205/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_014 : leafClaim (5411/32000) (59/320) (-2513/8192) (-3965/8192) := by
  apply replay ⟨176419742251351652/10^18,176419742251351655/10^18⟩ ⟨-639738322887116153/10^18,-639738322887116150/10^18⟩ ⟨503342884101723977/10^18,503342884101723980/10^18⟩ ⟨-597494490865898834/10^18,-597494490865898831/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_015 : leafClaim (59/320) (6389/32000) (-2591/8192) (-3963/8192) := by
  apply replay ⟨188596104683495385/10^18,188596104683495388/10^18⟩ ⟨-647173607357443998/10^18,-647173607357443994/10^18⟩ ⟨497234590249144598/10^18,497234590249144601/10^18⟩ ⟨-600906439550740970/10^18,-600906439550740966/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_016 : leafClaim (6389/32000) (3439/16000) (-2667/8192) (-3957/8192) := by
  apply replay ⟨200480335291041074/10^18,200480335291041077/10^18⟩ ⟨-653470758242680068/10^18,-653470758242680065/10^18⟩ ⟨491025464940222636/10^18,491025464940222639/10^18⟩ ⟨-604256298938510198/10^18,-604256298938510194/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_017 : leafClaim (3439/16000) (7367/32000) (-2737/8192) (-3951/8192) := by
  apply replay ⟨211761077395899128/10^18,211761077395899131/10^18⟩ ⟨-658277146748643349/10^18,-658277146748643346/10^18⟩ ⟨484982414743749889/10^18,484982414743749892/10^18⟩ ⟨-607550883935253924/10^18,-607550883935253921/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_018 : leafClaim (7367/32000) (15223/64000) (-2833/8192) (-3967/8192) := by
  apply replay ⟨222302381174935087/10^18,222302381174935090/10^18⟩ ⟨-667709379656107000/10^18,-667709379656106996/10^18⟩ ⟨480725352059986259/10^18,480725352059986262/10^18⟩ ⟨-610902660957427821/10^18,-610902660957427817/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_019 : leafClaim (15223/64000) (491/2000) (-2865/8192) (-3963/8192) := by
  apply replay ⟨227640460456043486/10^18,227640460456043489/10^18⟩ ⟨-669177238299598789/10^18,-669177238299598786/10^18⟩ ⟨477755225474887680/10^18,477755225474887683/10^18⟩ ⟨-612526905492764465/10^18,-612526905492764462/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_020 : leafClaim (491/2000) (16201/64000) (-2895/8192) (-3957/8192) := by
  apply replay ⟨232786719477264329/10^18,232786719477264332/10^18⟩ ⟨-670319241445403030/10^18,-670319241445403027/10^18⟩ ⟨474664862205727684/10^18,474664862205727687/10^18⟩ ⟨-614130084977839921/10^18,-614130084977839917/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_021 : leafClaim (16201/64000) (1669/6400) (-2925/8192) (-3953/8192) := by
  apply replay ⟨237905662306118384/10^18,237905662306118387/10^18⟩ ⟨-671373861064636963/10^18,-671373861064636960/10^18⟩ ⟨471751982955658292/10^18,471751982955658295/10^18⟩ ⟨-615735687868870981/10^18,-615735687868870978/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_022 : leafClaim (1669/6400) (17179/64000) (-2955/8192) (-3947/8192) := by
  apply replay ⟨242998637256459394/10^18,242998637256459397/10^18⟩ ⟨-672343819999889998/10^18,-672343819999889994/10^18⟩ ⟨468714699059448035/10^18,468714699059448038/10^18⟩ ⟨-617318964574772131/10^18,-617318964574772128/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_023 : leafClaim (17179/64000) (4417/16000) (-2985/8192) (-3941/8192) := by
  apply replay ⟨248066892189784272/10^18,248066892189784275/10^18⟩ ⟨-673231623592181477/10^18,-673231623592181473/10^18⟩ ⟨465701431880162154/10^18,465701431880162157/10^18⟩ ⟨-618892897283396821/10^18,-618892897283396818/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_024 : leafClaim (4417/16000) (18157/64000) (-3013/8192) (-3935/8192) := by
  apply replay ⟨252947048069002657/10^18,252947048069002660/10^18⟩ ⟨-673844066175998337/10^18,-673844066175998333/10^18⟩ ⟨462710767502965189/10^18,462710767502965192/10^18⟩ ⟨-620458398736478846/10^18,-620458398736478842/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_025 : leafClaim (18157/64000) (9323/32000) (-3041/8192) (-3927/8192) := by
  apply replay ⟨257804405877755877/10^18,257804405877755880/10^18⟩ ⟨-674390635867005751/10^18,-674390635867005748/10^18⟩ ⟨459589525361628468/10^18,459589525361628471/10^18⟩ ⟨-621995732588687148/10^18,-621995732588687144/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_026 : leafClaim (9323/32000) (3827/12800) (-3067/8192) (-3921/8192) := by
  apply replay ⟨262475278123290057/10^18,262475278123290060/10^18⟩ ⟨-674688709712409044/10^18,-674688709712409040/10^18⟩ ⟨456639798707200044/10^18,456639798707200047/10^18⟩ ⟨-623545226669644892/10^18,-623545226669644889/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_027 : leafClaim (3827/12800) (2453/8000) (-3093/8192) (-3913/8192) := by
  apply replay ⟨267125229564068865/10^18,267125229564068868/10^18⟩ ⟨-674934739740705987/10^18,-674934739740705984/10^18⟩ ⟨453556335499423859/10^18,453556335499423862/10^18⟩ ⟨-625064640162136892/10^18,-625064640162136889/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_028 : leafClaim (2453/8000) (20113/64000) (-3119/8192) (-3907/8192) := by
  apply replay ⟨271755225518164783/10^18,271755225518164786/10^18⟩ ⟨-675129603286233523/10^18,-675129603286233519/10^18⟩ ⟨450642871800604058/10^18,450642871800604061/10^18⟩ ⟨-626601333056362285/10^18,-626601333056362281/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_029 : leafClaim (20113/64000) (10301/32000) (-3145/8192) (-3899/8192) := by
  apply replay ⟨276366174193792488/10^18,276366174193792491/10^18⟩ ⟨-675274124224737317/10^18,-675274124224737314/10^18⟩ ⟨447592786761715181/10^18,447592786761715184/10^18⟩ ⟨-628105895012171787/10^18,-628105895012171783/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_030 : leafClaim (10301/32000) (21091/64000) (-3171/8192) (-3889/8192) := by
  apply replay ⟨280958931838529455/10^18,280958931838529458/10^18⟩ ⟨-675369076976717739/10^18,-675369076976717735/10^18⟩ ⟨444403996960817452/10^18,444403996960817455/10^18⟩ ⟨-629573517473863577/10^18,-629573517473863573/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_031 : leafClaim (21091/64000) (42671/128000) (-3207/8192) (-3895/8192) := by
  apply replay ⟨285147592996073353/10^18,285147592996073356/10^18⟩ ⟨-677240118396067526/10^18,-677240118396067523/10^18⟩ ⟨442461285879702118/10^18,442461285879702121/10^18⟩ ⟨-631281154681162529/10^18,-631281154681162526/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_032 : leafClaim (42671/128000) (1079/3200) (-3219/8192) (-3891/8192) := by
  apply replay ⟨287350500573814810/10^18,287350500573814813/10^18⟩ ⟨-677150718641759107/10^18,-677150718641759103/10^18⟩ ⟨440956870885762386/10^18,440956870885762389/10^18⟩ ⟨-632029857789521322/10^18,-632029857789521319/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_033 : leafClaim (1079/3200) (43649/128000) (-3231/8192) (-3887/8192) := by
  apply replay ⟨289549236142062426/10^18,289549236142062429/10^18⟩ ⟨-677051964244705000/10^18,-677051964244704997/10^18⟩ ⟨439455642236236598/10^18,439455642236236601/10^18⟩ ⟨-632777186173587759/10^18,-632777186173587756/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_034 : leafClaim (43649/128000) (22069/64000) (-3241/8192) (-3883/8192) := by
  apply replay ⟨291578644804563507/10^18,291578644804563511/10^18⟩ ⟨-676791414466135294/10^18,-676791414466135290/10^18⟩ ⟨437957495568847896/10^18,437957495568847899/10^18⟩ ⟨-633523222399458490/10^18,-633523222399458487/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_035 : leafClaim (22069/64000) (44627/128000) (-3253/8192) (-3877/8192) := by
  apply replay ⟨293769350341746321/10^18,293769350341746324/10^18⟩ ⟨-676676324890117994/10^18,-676676324890117991/10^18⟩ ⟨436307482507102850/10^18,436307482507102853/10^18⟩ ⟨-634233344900529028/10^18,-634233344900529025/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_036 : leafClaim (44627/128000) (11279/32000) (-3265/8192) (-3873/8192) := by
  apply replay ⟨295956167086631126/10^18,295956167086631129/10^18⟩ ⟨-676551952469061367/10^18,-676551952469061364/10^18⟩ ⟨434815014558531124/10^18,434815014558531127/10^18⟩ ⟨-634976100137310176/10^18,-634976100137310172/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_037 : leafClaim (11279/32000) (9121/25600) (-3277/8192) (-3869/8192) := by
  apply replay ⟨298139184195240595/10^18,298139184195240598/10^18⟩ ⟨-676418328879118759/10^18,-676418328879118756/10^18⟩ ⟨433325329446339817/10^18,433325329446339820/10^18⟩ ⟨-635717803721327607/10^18,-635717803721327603/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_038 : leafClaim (9121/25600) (23047/64000) (-3287/8192) (-3863/8192) := by
  apply replay ⟨300153399956939905/10^18,300153399956939908/10^18⟩ ⟨-676131832162942106/10^18,-676131832162942102/10^18⟩ ⟨431682950788869998/10^18,431682950788870001/10^18⟩ ⟨-636420900713890854/10^18,-636420900713890851/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_039 : leafClaim (23047/64000) (46583/128000) (-3299/8192) (-3859/8192) := by
  apply replay ⟨302329113883793236/10^18,302329113883793239/10^18⟩ ⟨-675981976713326957/10^18,-675981976713326953/10^18⟩ ⟨430198366035027206/10^18,430198366035027209/10^18⟩ ⟨-637159789180398237/10^18,-637159789180398234/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_040 : leafClaim (46583/128000) (1471/4000) (-3309/8192) (-3853/8192) := by
  apply replay ⟨304336306948646526/10^18,304336306948646529/10^18⟩ ⟨-675683487995540123/10^18,-675683487995540119/10^18⟩ ⟨428560551402290065/10^18,428560551402290068/10^18⟩ ⟨-637858222021736225/10^18,-637858222021736221/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_041 : leafClaim (1471/4000) (47561/128000) (-3321/8192) (-3849/8192) := by
  apply replay ⟨306505058944515366/10^18,306505058944515369/10^18⟩ ⟨-675517428678942721/10^18,-675517428678942717/10^18⟩ ⟨427080700907738573/10^18,427080700907738576/10^18⟩ ⟨-638594597945249692/10^18,-638594597945249688/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_042 : leafClaim (47561/128000) (961/2560) (-3331/8192) (-3843/8192) := by
  apply replay ⟨308505570155831751/10^18,308505570155831754/10^18⟩ ⟨-675206887639755071/10^18,-675206887639755067/10^18⟩ ⟨425447092980787721/10^18,425447092980787724/10^18⟩ ⟨-639288652505587791/10^18,-639288652505587788/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_043 : leafClaim (961/2560) (48539/128000) (-3341/8192) (-3839/8192) := by
  apply replay ⟨310502902533584938/10^18,310502902533584941/10^18⟩ ⟨-674891280173681850/10^18,-674891280173681846/10^18⟩ ⟨423971624456956190/10^18,423971624456956193/10^18⟩ ⟨-640022814854819353/10^18,-640022814854819349/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_044 : leafClaim (48539/128000) (12257/32000) (-3353/8192) (-3833/8192) := by
  apply replay ⟨312661843759271402/10^18,312661843759271405/10^18⟩ ⟨-674702004233584038/10^18,-674702004233584035/10^18⟩ ⟨422341878967592767/10^18,422341878967592770/10^18⟩ ⟨-640712773133093924/10^18,-640712773133093921/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_045 : leafClaim (12257/32000) (49517/128000) (-3363/8192) (-3829/8192) := by
  apply replay ⟨314652981833605217/10^18,314652981833605220/10^18⟩ ⟨-674374242630760198/10^18,-674374242630760194/10^18⟩ ⟨420870452727121845/10^18,420870452727121848/10^18⟩ ⟨-641445018227667086/10^18,-641445018227667083/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_046 : leafClaim (49517/128000) (99523/256000) (-3379/8192) (-3831/8192) := by
  apply replay ⟨316553226332848424/10^18,316553226332848427/10^18⟩ ⟨-674913201345530392/10^18,-674913201345530389/10^18⟩ ⟨419871407689989001/10^18,419871407689989004/10^18⟩ ⟨-642313529765524269/10^18,-642313529765524265/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_047 : leafClaim (99523/256000) (25003/64000) (-3383/8192) (-3827/8192) := by
  apply replay ⟨317464372952807889/10^18,317464372952807892/10^18⟩ ⟨-674677451020347239/10^18,-674677451020347236/10^18⟩ ⟨418980777210916689/10^18,418980777210916692/10^18⟩ ⟨-642634901028607614/10^18,-642634901028607610/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_048 : leafClaim (25003/64000) (100501/256000) (-3389/8192) (-3825/8192) := by
  apply replay ⟨318539526119897036/10^18,318539526119897039/10^18⟩ ⟨-674567303897669670/10^18,-674567303897669667/10^18⟩ ⟨418247422453748767/10^18,418247422453748770/10^18⟩ ⟨-643001654102358064/10^18,-643001654102358060/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_049 : leafClaim (100501/256000) (10099/25600) (-3393/8192) (-3823/8192) := by
  apply replay ⟨319449289994279084/10^18,319449289994279087/10^18⟩ ⟨-674329953949116893/10^18,-674329953949116890/10^18⟩ ⟨417514524241641424/10^18,417514524241641427/10^18⟩ ⟨-643368358076550010/10^18,-643368358076550007/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_050 : leafClaim (10099/25600) (101479/256000) (-3399/8192) (-3819/8192) := by
  apply replay ⟨320522994425196833/10^18,320522994425196836/10^18⟩ ⟨-674216317335253219/10^18,-674216317335253216/10^18⟩ ⟨416624916683543631/10^18,416624916683543634/10^18⟩ ⟨-643687515866438472/10^18,-643687515866438468/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_051 : leafClaim (101479/256000) (6373/16000) (-3403/8192) (-3817/8192) := by
  apply replay ⟨321431413943967103/10^18,321431413943967106/10^18⟩ ⟨-673977342903119195/10^18,-673977342903119192/10^18⟩ ⟨415892812735169613/10^18,415892812735169616/10^18⟩ ⟨-644053657108941599/10^18,-644053657108941595/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_052 : leafClaim (6373/16000) (102457/256000) (-3409/8192) (-3813/8192) := by
  apply replay ⟨322503706467783944/10^18,322503706467783947/10^18⟩ ⟨-673860210240344725/10^18,-673860210240344722/10^18⟩ ⟨415003812993860767/10^18,415003812993860770/10^18⟩ ⟨-644371179537661315/10^18,-644371179537661311/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_053 : leafClaim (102457/256000) (51473/128000) (-3413/8192) (-3811/8192) := by
  apply replay ⟨323410819405102728/10^18,323410819405102731/10^18⟩ ⟨-673619587145562043/10^18,-673619587145562040/10^18⟩ ⟨414272464774775869/10^18,414272464774775872/10^18⟩ ⟨-644736792685815107/10^18,-644736792685815103/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_054 : leafClaim (51473/128000) (20687/51200) (-3419/8192) (-3809/8192) := by
  apply replay ⟨324481736242160417/10^18,324481736242160420/10^18⟩ ⟨-673498952132347320/10^18,-673498952132347316/10^18⟩ ⟨413541524756573296/10^18,413541524756573299/10^18⟩ ⟨-645102403385412917/10^18,-645102403385412913/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_055 : leafClaim (20687/51200) (25981/64000) (-3423/8192) (-3805/8192) := by
  apply replay ⟨325387579785230803/10^18,325387579785230806/10^18⟩ ⟨-673256656837634668/10^18,-673256656837634664/10^18⟩ ⟨412653404638223823/10^18,412653404638223826/10^18⟩ ⟨-645417829029602398/10^18,-645417829029602394/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_056 : leafClaim (25981/64000) (104413/256000) (-3429/8192) (-3803/8192) := by
  apply replay ⟨326457156575711955/10^18,326457156575711958/10^18⟩ ⟨-673132513403302164/10^18,-673132513403302161/10^18⟩ ⟨411923163504468857/10^18,411923163504468860/10^18⟩ ⟨-645782964711550562/10^18,-645782964711550558/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_057 : leafClaim (104413/256000) (52451/128000) (-3433/8192) (-3799/8192) := by
  apply replay ⟨327361767352653540/10^18,327361767352653543/10^18⟩ ⟨-672888522975709462/10^18,-672888522975709459/10^18⟩ ⟨411035557638687271/10^18,411035557638687274/10^18⟩ ⟨-646096830219276905/10^18,-646096830219276901/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_058 : leafClaim (52451/128000) (105391/256000) (-3439/8192) (-3797/8192) := by
  apply replay ⟨328430039184191156/10^18,328430039184191159/10^18⟩ ⟨-672760865256383989/10^18,-672760865256383985/10^18⟩ ⟨410305978173426511/10^18,410305978173426514/10^18⟩ ⟨-646461525498581110/10^18,-646461525498581106/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_059 : leafClaim (105391/256000) (2647/6400) (-3443/8192) (-3793/8192) := by
  apply replay ⟨329333453290997623/10^18,329333453290997626/10^18⟩ ⟨-672515157331615236/10^18,-672515157331615233/10^18⟩ ⟨409418850072315593/10^18,409418850072315596/10^18⟩ ⟨-646773860239668818/10^18,-646773860239668815/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_060 : leafClaim (2647/6400) (106369/256000) (-3449/8192) (-3791/8192) := by
  apply replay ⟨330400454725382012/10^18,330400454725382015/10^18⟩ ⟨-672383979647374075/10^18,-672383979647374071/10^18⟩ ⟨408689895539763785/10^18,408689895539763788/10^18⟩ ⟨-647138149756561903/10^18,-647138149756561899/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_061 : leafClaim (106369/256000) (53429/128000) (-3453/8192) (-3787/8192) := by
  apply replay ⟨331302707752017735/10^18,331302707752017738/10^18⟩ ⟨-672136532395770887/10^18,-672136532395770883/10^18⟩ ⟨407803209167491276/10^18,407803209167491279/10^18⟩ ⟨-647448983030397464/10^18,-647448983030397460/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_062 : leafClaim (53429/128000) (107347/256000) (-3457/8192) (-3785/8192) := by
  apply replay ⟨332204423721634388/10^18,332204423721634391/10^18⟩ ⟨-671888618298267452/10^18,-671888618298267448/10^18⟩ ⟨407074843287259572/10^18,407074843287259575/10^18⟩ ⟨-647812901475448304/10^18,-647812901475448301/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_063 : leafClaim (107347/256000) (26959/64000) (-3463/8192) (-3783/8192) := by
  apply replay ⟨333269599906743223/10^18,333269599906743226/10^18⟩ ⟨-671752621322982822/10^18,-671752621322982818/10^18⟩ ⟨406346802681859455/10^18,406346802681859458/10^18⟩ ⟨-648176901523906651/10^18,-648176901523906647/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_064 : leafClaim (26959/64000) (216161/512000) (-3469/8192) (-3783/8192) := by
  apply replay ⟨334047965977729377/10^18,334047965977729380/10^18⟩ ⟨-671851436848014721/10^18,-671851436848014717/10^18⟩ ⟨405777420357008931/10^18,405777420357008934/10^18⟩ ⟨-648596036481276932/10^18,-648596036481276928/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_065 : leafClaim (216161/512000) (4333/10240) (-3473/8192) (-3781/8192) := by
  apply replay ⟨334662153320781969/10^18,334662153320781972/10^18⟩ ⟨-671836926160379682/10^18,-671836926160379678/10^18⟩ ⟨405334523685830598/10^18,405334523685830601/10^18⟩ ⟨-648750738733221387/10^18,-648750738733221383/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_066 : leafClaim (4333/10240) (217139/512000) (-3475/8192) (-3779/8192) := by
  apply replay ⟨335112173048542340/10^18,335112173048542343/10^18⟩ ⟨-671710681781425206/10^18,-671710681781425203/10^18⟩ ⟨404891661673353509/10^18,404891661673353512/10^18⟩ ⟨-648905186247099409/10^18,-648905186247099406/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_067 : leafClaim (217139/512000) (54407/128000) (-3477/8192) (-3779/8192) := by
  apply replay ⟨335562066109496272/10^18,335562066109496275/10^18⟩ ⟨-671584316501287670/10^18,-671584316501287666/10^18⟩ ⟨404607301843517685/10^18,404607301843517688/10^18⟩ ⟨-649115241924611763/10^18,-649115241924611760/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_068 : leafClaim (54407/128000) (218117/512000) (-3479/8192) (-3777/8192) := by
  apply replay ⟨336011833592042287/10^18,336011833592042290/10^18⟩ ⟨-671457829223807024/10^18,-671457829223807021/10^18⟩ ⟨404164543592036796/10^18,404164543592036799/10^18⟩ ⟨-649269490915233257/10^18,-649269490915233253/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_069 : leafClaim (218117/512000) (109303/256000) (-3481/8192) (-3775/8192) := by
  apply replay ⟨336461476581498149/10^18,336461476581498152/10^18⟩ ⟨-671331218859828786/10^18,-671331218859828783/10^18⟩ ⟨403721816765830499/10^18,403721816765830502/10^18⟩ ⟨-649423487733889367/10^18,-649423487733889364/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_070 : leafClaim (109303/256000) (43819/102400) (-3483/8192) (-3773/8192) := by
  apply replay ⟨336910996160144327/10^18,336910996160144330/10^18⟩ ⟨-671204484327112332/10^18,-671204484327112328/10^18⟩ ⟨403279120313079476/10^18,403279120313079479/10^18⟩ ⟨-649577233097941754/10^18,-649577233097941751/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_071 : leafClaim (43819/102400) (3431/8000) (-3487/8192) (-3773/8192) := by
  apply replay ⟨337524243985241060/10^18,337524243985241063/10^18⟩ ⟨-671186289708671819/10^18,-671186289708671815/10^18⟩ ⟨402995085809910505/10^18,402995085809910508/10^18⟩ ⟨-649787721742913928/10^18,-649787721742913924/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_072 : leafClaim (3431/8000) (220073/512000) (-3489/8192) (-3771/8192) := by
  apply replay ⟨337973488925874904/10^18,337973488925874907/10^18⟩ ⟨-671058903564469253/10^18,-671058903564469249/10^18⟩ ⟨402552484409957509/10^18,402552484409957512/10^18⟩ ⟨-649941276703728279/10^18,-649941276703728275/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_073 : leafClaim (220073/512000) (110281/256000) (-3491/8192) (-3769/8192) := by
  apply replay ⟨338422613653754449/10^18,338422613653754452/10^18⟩ ⟨-670931390903760839/10^18,-670931390903760835/10^18⟩ ⟨402109910182418668/10^18,402109910182418671/10^18⟩ ⟨-650094582775562938/10^18,-650094582775562934/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_074 : leafClaim (110281/256000) (221051/512000) (-3493/8192) (-3767/8192) := by
  apply replay ⟨338871619239181722/10^18,338871619239181725/10^18⟩ ⟨-670803750666468576/10^18,-670803750666468572/10^18⟩ ⟨401667362085663922/10^18,401667362085663925/10^18⟩ ⟨-650247640673457465/10^18,-650247640673457462/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_075 : leafClaim (221051/512000) (11077/25600) (-3495/8192) (-3767/8192) := by
  apply replay ⟨339320506749636181/10^18,339320506749636184/10^18⟩ ⟨-670675981799018566/10^18,-670675981799018563/10^18⟩ ⟨401383635351416595/10^18,401383635351416598/10^18⟩ ⟨-650458582832012447/10^18,-650458582832012443/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_076 : leafClaim (11077/25600) (222029/512000) (-3497/8192) (-3765/8192) := by
  apply replay ⟨339769277249816533/10^18,339769277249816536/10^18⟩ ⟨-670548083254254993/10^18,-670548083254254989/10^18⟩ ⟨400941173685972787/10^18,400941173685972790/10^18⟩ ⟨-650611458472930910/10^18,-650611458472930907/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_077 : leafClaim (222029/512000) (111259/256000) (-3499/8192) (-3763/8192) := by
  apply replay ⟨340217931801682290/10^18,340217931801682293/10^18⟩ ⟨-670420053991355040/10^18,-670420053991355037/10^18⟩ ⟨400498734980639682/10^18,400498734980639685/10^18⟩ ⟨-650764088507189450/10^18,-650764088507189447/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_078 : leafClaim (111259/256000) (223007/512000) (-3503/8192) (-3761/8192) := by
  apply replay ⟨340830129858882835/10^18,340830129858882838/10^18⟩ ⟨-670397653489383999/10^18,-670397653489383995/10^18⟩ ⟨400056318203312488/10^18,400056318203312491/10^18⟩ ⟨-650916473648174138/10^18,-650916473648174134/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_079 : leafClaim (223007/512000) (27937/64000) (-3505/8192) (-3759/8192) := by
  apply replay ⟨341278524319420004/10^18,341278524319420007/10^18⟩ ⟨-670268965681051115/10^18,-670268965681051111/10^18⟩ ⟨399613922324122377/10^18,399613922324122380/10^18⟩ ⟨-651068614608469538/10^18,-651068614608469535/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_080 : leafClaim (27937/64000) (44797/102400) (-3507/8192) (-3759/8192) := by
  apply replay ⟨341726805968931896/10^18,341726805968931899/10^18⟩ ⟨-670140144895817577/10^18,-670140144895817574/10^18⟩ ⟨399330542974450898/10^18,399330542974450901/10^18⟩ ⟨-651280101074811319/10^18,-651280101074811315/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_081 : leafClaim (44797/102400) (112237/256000) (-3509/8192) (-3757/8192) := by
  apply replay ⟨342174975858583273/10^18,342174975858583276/10^18⟩ ⟨-670011190112994313/10^18,-670011190112994309/10^18⟩ ⟨398888222874086011/10^18,398888222874086014/10^18⟩ ⟨-651432069815225123/10^18,-651432069815225119/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_082 : leafClaim (112237/256000) (224963/512000) (-3511/8192) (-3755/8192) := by
  apply replay ⟨342623035037005299/10^18,342623035037005302/10^18⟩ ⟨-669882100317844808/10^18,-669882100317844805/10^18⟩ ⟨398445920536226529/10^18,398445920536226532/10^18⟩ ⟨-651583796945839512/10^18,-651583796945839509/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_083 : leafClaim (224963/512000) (56363/128000) (-3513/8192) (-3753/8192) := by
  apply replay ⟨343070984550335653/10^18,343070984550335656/10^18⟩ ⟨-669752874501505127/10^18,-669752874501505123/10^18⟩ ⟨398003634939721330/10^18,398003634939721333/10^18⟩ ⟨-651735283178412724/10^18,-651735283178412720/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_084 : leafClaim (56363/128000) (225941/512000) (-3515/8192) (-3751/8192) := by
  apply replay ⟨343518825442258411/10^18,343518825442258414/10^18⟩ ⟨-669623511660904775/10^18,-669623511660904771/10^18⟩ ⟨397561365065456376/10^18,397561365065456379/10^18⟩ ⟨-651886529224097202/10^18,-651886529224097199/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_085 : leafClaim (225941/512000) (22643/51200) (-3517/8192) (-3751/8192) := by
  apply replay ⟨343966558754043716/10^18,343966558754043719/10^18⟩ ⟨-669494010798688411/10^18,-669494010798688408/10^18⟩ ⟨397278306203146162/10^18,397278306203146165/10^18⟩ ⟨-652098591872491996/10^18,-652098591872491993/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_086 : leafClaim (22643/51200) (226919/512000) (-3519/8192) (-3749/8192) := by
  apply replay ⟨344414185524587225/10^18,344414185524587228/10^18⟩ ⟨-669364370923138384/10^18,-669364370923138380/10^18⟩ ⟨396836101571108418/10^18,396836101571108421/10^18⟩ ⟨-652249675788326121/10^18,-652249675788326118/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_087 : leafClaim (226919/512000) (14213/32000) (-3523/8192) (-3747/8192) := by
  apply replay ⟨345025106610401472/10^18,345025106610401475/10^18⟩ ⟨-669336713824514991/10^18,-669336713824514987/10^18⟩ ⟨396393909557736767/10^18,396393909557736770/10^18⟩ ⟨-652400522095059897/10^18,-652400522095059893/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_088 : leafClaim (14213/32000) (227897/512000) (-3525/8192) (-3745/8192) := by
  apply replay ⟨345472491639692623/10^18,345472491639692626/10^18⟩ ⟨-669206406368887664/10^18,-669206406368887661/10^18⟩ ⟨395951729151850019/10^18,395951729151850022/10^18⟩ ⟨-652551131503848359/10^18,-652551131503848356/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_089 : leafClaim (227897/512000) (456283/1024000) (-3527/8192) (-3745/8192) := by
  apply replay ⟨345777830659329871/10^18,345777830659329874/10^18⟩ ⟨-669191926021171026/10^18,-669191926021171022/10^18⟩ ⟨395668917894266219/10^18,395668917894266222/10^18⟩ ⟨-652763720187336987/10^18,-652763720187336984/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_090 : leafClaim (456283/1024000) (114193/256000) (-3529/8192) (-3745/8192) := by
  apply replay ⟨346083134178089504/10^18,346083134178089507/10^18⟩ ⟨-669177187287397825/10^18,-669177187287397821/10^18⟩ ⟨395527549162997192/10^18,395527549162997195/10^18⟩ ⟨-652870124016786070/10^18,-652870124016786066/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_091 : leafClaim (114193/256000) (457261/1024000) (-3531/8192) (-3745/8192) := by
  apply replay ⟨346388402272657727/10^18,346388402272657730/10^18⟩ ⟨-669162190381152697/10^18,-669162190381152694/10^18⟩ ⟨395386204868081320/10^18,395386204868081323/10^18⟩ ⟨-652976601127780058/10^18,-652976601127780054/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_092 : leafClaim (457261/1024000) (1831/4096) (-3531/8192) (-3743/8192) := by
  apply replay ⟨346530281361490456/10^18,346530281361490459/10^18⟩ ⟨-669046211620984540/10^18,-669046211620984537/10^18⟩ ⟨395085448390326704/10^18,395085448390326707/10^18⟩ ⟨-653020621311405130/10^18,-653020621311405126/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_093 : leafClaim (1831/4096) (458239/1024000) (-3533/8192) (-3743/8192) := by
  apply replay ⟨346835482593710504/10^18,346835482593710507/10^18⟩ ⟨-669030951462319704/10^18,-669030951462319701/10^18⟩ ⟨394944126586017037/10^18,394944126586017040/10^18⟩ ⟨-653127140539823370/10^18,-653127140539823366/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_094 : leafClaim (458239/1024000) (57341/128000) (-3533/8192) (-3741/8192) := by
  apply replay ⟨346977327093998895/10^18,346977327093998898/10^18⟩ ⟨-668915093623979653/10^18,-668915093623979649/10^18⟩ ⟨394643355614556683/10^18,394643355614556686/10^18⟩ ⟨-653170884879295302/10^18,-653170884879295299/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

namespace FriendlyGaussian.Box

set_option maxHeartbeats 8000000 in
theorem leaf_095 : leafClaim (57341/128000) (459217/1024000) (-3535/8192) (-3741/8192) := by
  apply replay ⟨347282461959223696/10^18,347282461959223699/10^18⟩ ⟨-668899570117119297/10^18,-668899570117119293/10^18⟩ ⟨394502055770706317/10^18,394502055770706320/10^18⟩ ⟨-653277446810395728/10^18,-653277446810395725/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_096 : leafClaim (459217/1024000) (229853/512000) (-3535/8192) (-3741/8192) := by
  apply replay ⟨347424272400610064/10^18,347424272400610067/10^18⟩ ⟨-668783832328839872/10^18,-668783832328839868/10^18⟩ ⟨394360779722468997/10^18,394360779722469000/10^18⟩ ⟨-653384083003858366/10^18,-653384083003858363/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_097 : leafClaim (229853/512000) (92039/204800) (-3537/8192) (-3739/8192) := by
  apply replay ⟨347729341393019146/10^18,347729341393019149/10^18⟩ ⟨-668768045378595260/10^18,-668768045378595257/10^18⟩ ⟨394059991420154105/10^18,394059991420154108/10^18⟩ ⟨-653427520653179292/10^18,-653427520653179288/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_098 : leafClaim (92039/204800) (115171/256000) (-3537/8192) (-3739/8192) := by
  apply replay ⟨347871118304217713/10^18,347871118304217716/10^18⟩ ⟨-668652426773195448/10^18,-668652426773195444/10^18⟩ ⟨393918736544216339/10^18,393918736544216342/10^18⟩ ⟨-653534200518460124/10^18,-653534200518460120/10^18⟩ <;> decide +kernel


set_option maxHeartbeats 8000000 in
theorem leaf_099 : leafClaim (115171/256000) (461173/1024000) (-3539/8192) (-3737/8192) := by
  apply replay ⟨348176121916836770/10^18,348176121916836773/10^18⟩ ⟨-668636376284942833/10^18,-668636376284942829/10^18⟩ ⟨393617932534020153/10^18,393617932534020156/10^18⟩ ⟨-653577362781653341/10^18,-653577362781653337/10^18⟩ <;> decide +kernel


end FriendlyGaussian.Box

/-! # A 100-leaf numerical certificate using central curvature on [.45,.55] -/

namespace FriendlyGaussian
open Real Set
private theorem prefix_128 : CheckedRange (1/1000) (617/128000) :=
  checkedBoxAt 379 3689 (by decide +kernel) (by decide +kernel) Box.leaf_000

private theorem prefix_129 : CheckedRange (617/128000) (553/64000) :=
  checkedBoxAt 853 3747 (by decide +kernel) (by decide +kernel) Box.leaf_001

private theorem prefix_64 : CheckedRange (1/1000) (553/64000) :=
  checkedSplit (m := (617/128000)) (by decide +kernel) prefix_128 prefix_129

private theorem prefix_65 : CheckedRange (553/64000) (521/32000) :=
  checkedBoxAt 903 3771 (by decide +kernel) (by decide +kernel) Box.leaf_002

private theorem prefix_32 : CheckedRange (1/1000) (521/32000) :=
  checkedSplit (m := (553/64000)) (by decide +kernel) prefix_64 prefix_65

private theorem prefix_66 : CheckedRange (521/32000) (1531/64000) :=
  checkedBoxAt 1153 3815 (by decide +kernel) (by decide +kernel) Box.leaf_003

private theorem prefix_67 : CheckedRange (1531/64000) (101/3200) :=
  checkedBoxAt 1317 3847 (by decide +kernel) (by decide +kernel) Box.leaf_004

private theorem prefix_33 : CheckedRange (521/32000) (101/3200) :=
  checkedSplit (m := (1531/64000)) (by decide +kernel) prefix_66 prefix_67

private theorem prefix_16 : CheckedRange (1/1000) (101/3200) :=
  checkedSplit (m := (521/32000)) (by decide +kernel) prefix_32 prefix_33

private theorem prefix_34 : CheckedRange (101/3200) (1499/32000) :=
  checkedBoxAt 1341 3851 (by decide +kernel) (by decide +kernel) Box.leaf_005

private theorem prefix_35 : CheckedRange (1499/32000) (497/8000) :=
  checkedBoxAt 1565 3889 (by decide +kernel) (by decide +kernel) Box.leaf_006

private theorem prefix_17 : CheckedRange (101/3200) (497/8000) :=
  checkedSplit (m := (1499/32000)) (by decide +kernel) prefix_34 prefix_35

private theorem prefix_8 : CheckedRange (1/1000) (497/8000) :=
  checkedSplit (m := (101/3200)) (by decide +kernel) prefix_16 prefix_17

private theorem prefix_36 : CheckedRange (497/8000) (2477/32000) :=
  checkedBoxAt 1741 3915 (by decide +kernel) (by decide +kernel) Box.leaf_007

private theorem prefix_37 : CheckedRange (2477/32000) (1483/16000) :=
  checkedBoxAt 1889 3933 (by decide +kernel) (by decide +kernel) Box.leaf_008

private theorem prefix_18 : CheckedRange (497/8000) (1483/16000) :=
  checkedSplit (m := (2477/32000)) (by decide +kernel) prefix_36 prefix_37

private theorem prefix_38 : CheckedRange (1483/16000) (691/6400) :=
  checkedBoxAt 2019 3947 (by decide +kernel) (by decide +kernel) Box.leaf_009

private theorem prefix_39 : CheckedRange (691/6400) (493/4000) :=
  checkedBoxAt 2135 3957 (by decide +kernel) (by decide +kernel) Box.leaf_010

private theorem prefix_19 : CheckedRange (1483/16000) (493/4000) :=
  checkedSplit (m := (691/6400)) (by decide +kernel) prefix_38 prefix_39

private theorem prefix_9 : CheckedRange (497/8000) (493/4000) :=
  checkedSplit (m := (1483/16000)) (by decide +kernel) prefix_18 prefix_19

private theorem prefix_4 : CheckedRange (1/1000) (493/4000) :=
  checkedSplit (m := (497/8000)) (by decide +kernel) prefix_8 prefix_9

private theorem prefix_40 : CheckedRange (493/4000) (4433/32000) :=
  checkedBoxAt 2241 3963 (by decide +kernel) (by decide +kernel) Box.leaf_011

private theorem prefix_41 : CheckedRange (4433/32000) (2461/16000) :=
  checkedBoxAt 2337 3965 (by decide +kernel) (by decide +kernel) Box.leaf_012

private theorem prefix_20 : CheckedRange (493/4000) (2461/16000) :=
  checkedSplit (m := (4433/32000)) (by decide +kernel) prefix_40 prefix_41

private theorem prefix_42 : CheckedRange (2461/16000) (5411/32000) :=
  checkedBoxAt 2427 3967 (by decide +kernel) (by decide +kernel) Box.leaf_013

private theorem prefix_43 : CheckedRange (5411/32000) (59/320) :=
  checkedBoxAt 2513 3965 (by decide +kernel) (by decide +kernel) Box.leaf_014

private theorem prefix_21 : CheckedRange (2461/16000) (59/320) :=
  checkedSplit (m := (5411/32000)) (by decide +kernel) prefix_42 prefix_43

private theorem prefix_10 : CheckedRange (493/4000) (59/320) :=
  checkedSplit (m := (2461/16000)) (by decide +kernel) prefix_20 prefix_21

private theorem prefix_44 : CheckedRange (59/320) (6389/32000) :=
  checkedBoxAt 2591 3963 (by decide +kernel) (by decide +kernel) Box.leaf_015

private theorem prefix_45 : CheckedRange (6389/32000) (3439/16000) :=
  checkedBoxAt 2667 3957 (by decide +kernel) (by decide +kernel) Box.leaf_016

private theorem prefix_22 : CheckedRange (59/320) (3439/16000) :=
  checkedSplit (m := (6389/32000)) (by decide +kernel) prefix_44 prefix_45

private theorem prefix_46 : CheckedRange (3439/16000) (7367/32000) :=
  checkedBoxAt 2737 3951 (by decide +kernel) (by decide +kernel) Box.leaf_017

private theorem prefix_94 : CheckedRange (7367/32000) (15223/64000) :=
  checkedBoxAt 2833 3967 (by decide +kernel) (by decide +kernel) Box.leaf_018

private theorem prefix_95 : CheckedRange (15223/64000) (491/2000) :=
  checkedBoxAt 2865 3963 (by decide +kernel) (by decide +kernel) Box.leaf_019

private theorem prefix_47 : CheckedRange (7367/32000) (491/2000) :=
  checkedSplit (m := (15223/64000)) (by decide +kernel) prefix_94 prefix_95

private theorem prefix_23 : CheckedRange (3439/16000) (491/2000) :=
  checkedSplit (m := (7367/32000)) (by decide +kernel) prefix_46 prefix_47

private theorem prefix_11 : CheckedRange (59/320) (491/2000) :=
  checkedSplit (m := (3439/16000)) (by decide +kernel) prefix_22 prefix_23

private theorem prefix_5 : CheckedRange (493/4000) (491/2000) :=
  checkedSplit (m := (59/320)) (by decide +kernel) prefix_10 prefix_11

private theorem prefix_2 : CheckedRange (1/1000) (491/2000) :=
  checkedSplit (m := (493/4000)) (by decide +kernel) prefix_4 prefix_5

private theorem prefix_96 : CheckedRange (491/2000) (16201/64000) :=
  checkedBoxAt 2895 3957 (by decide +kernel) (by decide +kernel) Box.leaf_020

private theorem prefix_97 : CheckedRange (16201/64000) (1669/6400) :=
  checkedBoxAt 2925 3953 (by decide +kernel) (by decide +kernel) Box.leaf_021

private theorem prefix_48 : CheckedRange (491/2000) (1669/6400) :=
  checkedSplit (m := (16201/64000)) (by decide +kernel) prefix_96 prefix_97

private theorem prefix_98 : CheckedRange (1669/6400) (17179/64000) :=
  checkedBoxAt 2955 3947 (by decide +kernel) (by decide +kernel) Box.leaf_022

private theorem prefix_99 : CheckedRange (17179/64000) (4417/16000) :=
  checkedBoxAt 2985 3941 (by decide +kernel) (by decide +kernel) Box.leaf_023

private theorem prefix_49 : CheckedRange (1669/6400) (4417/16000) :=
  checkedSplit (m := (17179/64000)) (by decide +kernel) prefix_98 prefix_99

private theorem prefix_24 : CheckedRange (491/2000) (4417/16000) :=
  checkedSplit (m := (1669/6400)) (by decide +kernel) prefix_48 prefix_49

private theorem prefix_100 : CheckedRange (4417/16000) (18157/64000) :=
  checkedBoxAt 3013 3935 (by decide +kernel) (by decide +kernel) Box.leaf_024

private theorem prefix_101 : CheckedRange (18157/64000) (9323/32000) :=
  checkedBoxAt 3041 3927 (by decide +kernel) (by decide +kernel) Box.leaf_025

private theorem prefix_50 : CheckedRange (4417/16000) (9323/32000) :=
  checkedSplit (m := (18157/64000)) (by decide +kernel) prefix_100 prefix_101

private theorem prefix_102 : CheckedRange (9323/32000) (3827/12800) :=
  checkedBoxAt 3067 3921 (by decide +kernel) (by decide +kernel) Box.leaf_026

private theorem prefix_103 : CheckedRange (3827/12800) (2453/8000) :=
  checkedBoxAt 3093 3913 (by decide +kernel) (by decide +kernel) Box.leaf_027

private theorem prefix_51 : CheckedRange (9323/32000) (2453/8000) :=
  checkedSplit (m := (3827/12800)) (by decide +kernel) prefix_102 prefix_103

private theorem prefix_25 : CheckedRange (4417/16000) (2453/8000) :=
  checkedSplit (m := (9323/32000)) (by decide +kernel) prefix_50 prefix_51

private theorem prefix_12 : CheckedRange (491/2000) (2453/8000) :=
  checkedSplit (m := (4417/16000)) (by decide +kernel) prefix_24 prefix_25

private theorem prefix_104 : CheckedRange (2453/8000) (20113/64000) :=
  checkedBoxAt 3119 3907 (by decide +kernel) (by decide +kernel) Box.leaf_028

private theorem prefix_105 : CheckedRange (20113/64000) (10301/32000) :=
  checkedBoxAt 3145 3899 (by decide +kernel) (by decide +kernel) Box.leaf_029

private theorem prefix_52 : CheckedRange (2453/8000) (10301/32000) :=
  checkedSplit (m := (20113/64000)) (by decide +kernel) prefix_104 prefix_105

private theorem prefix_106 : CheckedRange (10301/32000) (21091/64000) :=
  checkedBoxAt 3171 3889 (by decide +kernel) (by decide +kernel) Box.leaf_030

private theorem prefix_214 : CheckedRange (21091/64000) (42671/128000) :=
  checkedBoxAt 3207 3895 (by decide +kernel) (by decide +kernel) Box.leaf_031

private theorem prefix_215 : CheckedRange (42671/128000) (1079/3200) :=
  checkedBoxAt 3219 3891 (by decide +kernel) (by decide +kernel) Box.leaf_032

private theorem prefix_107 : CheckedRange (21091/64000) (1079/3200) :=
  checkedSplit (m := (42671/128000)) (by decide +kernel) prefix_214 prefix_215

private theorem prefix_53 : CheckedRange (10301/32000) (1079/3200) :=
  checkedSplit (m := (21091/64000)) (by decide +kernel) prefix_106 prefix_107

private theorem prefix_26 : CheckedRange (2453/8000) (1079/3200) :=
  checkedSplit (m := (10301/32000)) (by decide +kernel) prefix_52 prefix_53

private theorem prefix_216 : CheckedRange (1079/3200) (43649/128000) :=
  checkedBoxAt 3231 3887 (by decide +kernel) (by decide +kernel) Box.leaf_033

private theorem prefix_217 : CheckedRange (43649/128000) (22069/64000) :=
  checkedBoxAt 3241 3883 (by decide +kernel) (by decide +kernel) Box.leaf_034

private theorem prefix_108 : CheckedRange (1079/3200) (22069/64000) :=
  checkedSplit (m := (43649/128000)) (by decide +kernel) prefix_216 prefix_217

private theorem prefix_218 : CheckedRange (22069/64000) (44627/128000) :=
  checkedBoxAt 3253 3877 (by decide +kernel) (by decide +kernel) Box.leaf_035

private theorem prefix_219 : CheckedRange (44627/128000) (11279/32000) :=
  checkedBoxAt 3265 3873 (by decide +kernel) (by decide +kernel) Box.leaf_036

private theorem prefix_109 : CheckedRange (22069/64000) (11279/32000) :=
  checkedSplit (m := (44627/128000)) (by decide +kernel) prefix_218 prefix_219

private theorem prefix_54 : CheckedRange (1079/3200) (11279/32000) :=
  checkedSplit (m := (22069/64000)) (by decide +kernel) prefix_108 prefix_109

private theorem prefix_220 : CheckedRange (11279/32000) (9121/25600) :=
  checkedBoxAt 3277 3869 (by decide +kernel) (by decide +kernel) Box.leaf_037

private theorem prefix_221 : CheckedRange (9121/25600) (23047/64000) :=
  checkedBoxAt 3287 3863 (by decide +kernel) (by decide +kernel) Box.leaf_038

private theorem prefix_110 : CheckedRange (11279/32000) (23047/64000) :=
  checkedSplit (m := (9121/25600)) (by decide +kernel) prefix_220 prefix_221

private theorem prefix_222 : CheckedRange (23047/64000) (46583/128000) :=
  checkedBoxAt 3299 3859 (by decide +kernel) (by decide +kernel) Box.leaf_039

private theorem prefix_223 : CheckedRange (46583/128000) (1471/4000) :=
  checkedBoxAt 3309 3853 (by decide +kernel) (by decide +kernel) Box.leaf_040

private theorem prefix_111 : CheckedRange (23047/64000) (1471/4000) :=
  checkedSplit (m := (46583/128000)) (by decide +kernel) prefix_222 prefix_223

private theorem prefix_55 : CheckedRange (11279/32000) (1471/4000) :=
  checkedSplit (m := (23047/64000)) (by decide +kernel) prefix_110 prefix_111

private theorem prefix_27 : CheckedRange (1079/3200) (1471/4000) :=
  checkedSplit (m := (11279/32000)) (by decide +kernel) prefix_54 prefix_55

private theorem prefix_13 : CheckedRange (2453/8000) (1471/4000) :=
  checkedSplit (m := (1079/3200)) (by decide +kernel) prefix_26 prefix_27

private theorem prefix_6 : CheckedRange (491/2000) (1471/4000) :=
  checkedSplit (m := (2453/8000)) (by decide +kernel) prefix_12 prefix_13

private theorem prefix_224 : CheckedRange (1471/4000) (47561/128000) :=
  checkedBoxAt 3321 3849 (by decide +kernel) (by decide +kernel) Box.leaf_041

private theorem prefix_225 : CheckedRange (47561/128000) (961/2560) :=
  checkedBoxAt 3331 3843 (by decide +kernel) (by decide +kernel) Box.leaf_042

private theorem prefix_112 : CheckedRange (1471/4000) (961/2560) :=
  checkedSplit (m := (47561/128000)) (by decide +kernel) prefix_224 prefix_225

private theorem prefix_226 : CheckedRange (961/2560) (48539/128000) :=
  checkedBoxAt 3341 3839 (by decide +kernel) (by decide +kernel) Box.leaf_043

private theorem prefix_227 : CheckedRange (48539/128000) (12257/32000) :=
  checkedBoxAt 3353 3833 (by decide +kernel) (by decide +kernel) Box.leaf_044

private theorem prefix_113 : CheckedRange (961/2560) (12257/32000) :=
  checkedSplit (m := (48539/128000)) (by decide +kernel) prefix_226 prefix_227

private theorem prefix_56 : CheckedRange (1471/4000) (12257/32000) :=
  checkedSplit (m := (961/2560)) (by decide +kernel) prefix_112 prefix_113

private theorem prefix_228 : CheckedRange (12257/32000) (49517/128000) :=
  checkedBoxAt 3363 3829 (by decide +kernel) (by decide +kernel) Box.leaf_045

private theorem prefix_458 : CheckedRange (49517/128000) (99523/256000) :=
  checkedBoxAt 3379 3831 (by decide +kernel) (by decide +kernel) Box.leaf_046

private theorem prefix_459 : CheckedRange (99523/256000) (25003/64000) :=
  checkedBoxAt 3383 3827 (by decide +kernel) (by decide +kernel) Box.leaf_047

private theorem prefix_229 : CheckedRange (49517/128000) (25003/64000) :=
  checkedSplit (m := (99523/256000)) (by decide +kernel) prefix_458 prefix_459

private theorem prefix_114 : CheckedRange (12257/32000) (25003/64000) :=
  checkedSplit (m := (49517/128000)) (by decide +kernel) prefix_228 prefix_229

private theorem prefix_460 : CheckedRange (25003/64000) (100501/256000) :=
  checkedBoxAt 3389 3825 (by decide +kernel) (by decide +kernel) Box.leaf_048

private theorem prefix_461 : CheckedRange (100501/256000) (10099/25600) :=
  checkedBoxAt 3393 3823 (by decide +kernel) (by decide +kernel) Box.leaf_049

private theorem prefix_230 : CheckedRange (25003/64000) (10099/25600) :=
  checkedSplit (m := (100501/256000)) (by decide +kernel) prefix_460 prefix_461

private theorem prefix_462 : CheckedRange (10099/25600) (101479/256000) :=
  checkedBoxAt 3399 3819 (by decide +kernel) (by decide +kernel) Box.leaf_050

private theorem prefix_463 : CheckedRange (101479/256000) (6373/16000) :=
  checkedBoxAt 3403 3817 (by decide +kernel) (by decide +kernel) Box.leaf_051

private theorem prefix_231 : CheckedRange (10099/25600) (6373/16000) :=
  checkedSplit (m := (101479/256000)) (by decide +kernel) prefix_462 prefix_463

private theorem prefix_115 : CheckedRange (25003/64000) (6373/16000) :=
  checkedSplit (m := (10099/25600)) (by decide +kernel) prefix_230 prefix_231

private theorem prefix_57 : CheckedRange (12257/32000) (6373/16000) :=
  checkedSplit (m := (25003/64000)) (by decide +kernel) prefix_114 prefix_115

private theorem prefix_28 : CheckedRange (1471/4000) (6373/16000) :=
  checkedSplit (m := (12257/32000)) (by decide +kernel) prefix_56 prefix_57

private theorem prefix_464 : CheckedRange (6373/16000) (102457/256000) :=
  checkedBoxAt 3409 3813 (by decide +kernel) (by decide +kernel) Box.leaf_052

private theorem prefix_465 : CheckedRange (102457/256000) (51473/128000) :=
  checkedBoxAt 3413 3811 (by decide +kernel) (by decide +kernel) Box.leaf_053

private theorem prefix_232 : CheckedRange (6373/16000) (51473/128000) :=
  checkedSplit (m := (102457/256000)) (by decide +kernel) prefix_464 prefix_465

private theorem prefix_466 : CheckedRange (51473/128000) (20687/51200) :=
  checkedBoxAt 3419 3809 (by decide +kernel) (by decide +kernel) Box.leaf_054

private theorem prefix_467 : CheckedRange (20687/51200) (25981/64000) :=
  checkedBoxAt 3423 3805 (by decide +kernel) (by decide +kernel) Box.leaf_055

private theorem prefix_233 : CheckedRange (51473/128000) (25981/64000) :=
  checkedSplit (m := (20687/51200)) (by decide +kernel) prefix_466 prefix_467

private theorem prefix_116 : CheckedRange (6373/16000) (25981/64000) :=
  checkedSplit (m := (51473/128000)) (by decide +kernel) prefix_232 prefix_233

private theorem prefix_468 : CheckedRange (25981/64000) (104413/256000) :=
  checkedBoxAt 3429 3803 (by decide +kernel) (by decide +kernel) Box.leaf_056

private theorem prefix_469 : CheckedRange (104413/256000) (52451/128000) :=
  checkedBoxAt 3433 3799 (by decide +kernel) (by decide +kernel) Box.leaf_057

private theorem prefix_234 : CheckedRange (25981/64000) (52451/128000) :=
  checkedSplit (m := (104413/256000)) (by decide +kernel) prefix_468 prefix_469

private theorem prefix_470 : CheckedRange (52451/128000) (105391/256000) :=
  checkedBoxAt 3439 3797 (by decide +kernel) (by decide +kernel) Box.leaf_058

private theorem prefix_471 : CheckedRange (105391/256000) (2647/6400) :=
  checkedBoxAt 3443 3793 (by decide +kernel) (by decide +kernel) Box.leaf_059

private theorem prefix_235 : CheckedRange (52451/128000) (2647/6400) :=
  checkedSplit (m := (105391/256000)) (by decide +kernel) prefix_470 prefix_471

private theorem prefix_117 : CheckedRange (25981/64000) (2647/6400) :=
  checkedSplit (m := (52451/128000)) (by decide +kernel) prefix_234 prefix_235

private theorem prefix_58 : CheckedRange (6373/16000) (2647/6400) :=
  checkedSplit (m := (25981/64000)) (by decide +kernel) prefix_116 prefix_117

private theorem prefix_472 : CheckedRange (2647/6400) (106369/256000) :=
  checkedBoxAt 3449 3791 (by decide +kernel) (by decide +kernel) Box.leaf_060

private theorem prefix_473 : CheckedRange (106369/256000) (53429/128000) :=
  checkedBoxAt 3453 3787 (by decide +kernel) (by decide +kernel) Box.leaf_061

private theorem prefix_236 : CheckedRange (2647/6400) (53429/128000) :=
  checkedSplit (m := (106369/256000)) (by decide +kernel) prefix_472 prefix_473

private theorem prefix_474 : CheckedRange (53429/128000) (107347/256000) :=
  checkedBoxAt 3457 3785 (by decide +kernel) (by decide +kernel) Box.leaf_062

private theorem prefix_475 : CheckedRange (107347/256000) (26959/64000) :=
  checkedBoxAt 3463 3783 (by decide +kernel) (by decide +kernel) Box.leaf_063

private theorem prefix_237 : CheckedRange (53429/128000) (26959/64000) :=
  checkedSplit (m := (107347/256000)) (by decide +kernel) prefix_474 prefix_475

private theorem prefix_118 : CheckedRange (2647/6400) (26959/64000) :=
  checkedSplit (m := (53429/128000)) (by decide +kernel) prefix_236 prefix_237

private theorem prefix_952 : CheckedRange (26959/64000) (216161/512000) :=
  checkedBoxAt 3469 3783 (by decide +kernel) (by decide +kernel) Box.leaf_064

private theorem prefix_953 : CheckedRange (216161/512000) (4333/10240) :=
  checkedBoxAt 3473 3781 (by decide +kernel) (by decide +kernel) Box.leaf_065

private theorem prefix_476 : CheckedRange (26959/64000) (4333/10240) :=
  checkedSplit (m := (216161/512000)) (by decide +kernel) prefix_952 prefix_953

private theorem prefix_954 : CheckedRange (4333/10240) (217139/512000) :=
  checkedBoxAt 3475 3779 (by decide +kernel) (by decide +kernel) Box.leaf_066

private theorem prefix_955 : CheckedRange (217139/512000) (54407/128000) :=
  checkedBoxAt 3477 3779 (by decide +kernel) (by decide +kernel) Box.leaf_067

private theorem prefix_477 : CheckedRange (4333/10240) (54407/128000) :=
  checkedSplit (m := (217139/512000)) (by decide +kernel) prefix_954 prefix_955

private theorem prefix_238 : CheckedRange (26959/64000) (54407/128000) :=
  checkedSplit (m := (4333/10240)) (by decide +kernel) prefix_476 prefix_477

private theorem prefix_956 : CheckedRange (54407/128000) (218117/512000) :=
  checkedBoxAt 3479 3777 (by decide +kernel) (by decide +kernel) Box.leaf_068

private theorem prefix_957 : CheckedRange (218117/512000) (109303/256000) :=
  checkedBoxAt 3481 3775 (by decide +kernel) (by decide +kernel) Box.leaf_069

private theorem prefix_478 : CheckedRange (54407/128000) (109303/256000) :=
  checkedSplit (m := (218117/512000)) (by decide +kernel) prefix_956 prefix_957

private theorem prefix_958 : CheckedRange (109303/256000) (43819/102400) :=
  checkedBoxAt 3483 3773 (by decide +kernel) (by decide +kernel) Box.leaf_070

private theorem prefix_959 : CheckedRange (43819/102400) (3431/8000) :=
  checkedBoxAt 3487 3773 (by decide +kernel) (by decide +kernel) Box.leaf_071

private theorem prefix_479 : CheckedRange (109303/256000) (3431/8000) :=
  checkedSplit (m := (43819/102400)) (by decide +kernel) prefix_958 prefix_959

private theorem prefix_239 : CheckedRange (54407/128000) (3431/8000) :=
  checkedSplit (m := (109303/256000)) (by decide +kernel) prefix_478 prefix_479

private theorem prefix_119 : CheckedRange (26959/64000) (3431/8000) :=
  checkedSplit (m := (54407/128000)) (by decide +kernel) prefix_238 prefix_239

private theorem prefix_59 : CheckedRange (2647/6400) (3431/8000) :=
  checkedSplit (m := (26959/64000)) (by decide +kernel) prefix_118 prefix_119

private theorem prefix_29 : CheckedRange (6373/16000) (3431/8000) :=
  checkedSplit (m := (2647/6400)) (by decide +kernel) prefix_58 prefix_59

private theorem prefix_14 : CheckedRange (1471/4000) (3431/8000) :=
  checkedSplit (m := (6373/16000)) (by decide +kernel) prefix_28 prefix_29

private theorem prefix_960 : CheckedRange (3431/8000) (220073/512000) :=
  checkedBoxAt 3489 3771 (by decide +kernel) (by decide +kernel) Box.leaf_072

private theorem prefix_961 : CheckedRange (220073/512000) (110281/256000) :=
  checkedBoxAt 3491 3769 (by decide +kernel) (by decide +kernel) Box.leaf_073

private theorem prefix_480 : CheckedRange (3431/8000) (110281/256000) :=
  checkedSplit (m := (220073/512000)) (by decide +kernel) prefix_960 prefix_961

private theorem prefix_962 : CheckedRange (110281/256000) (221051/512000) :=
  checkedBoxAt 3493 3767 (by decide +kernel) (by decide +kernel) Box.leaf_074

private theorem prefix_963 : CheckedRange (221051/512000) (11077/25600) :=
  checkedBoxAt 3495 3767 (by decide +kernel) (by decide +kernel) Box.leaf_075

private theorem prefix_481 : CheckedRange (110281/256000) (11077/25600) :=
  checkedSplit (m := (221051/512000)) (by decide +kernel) prefix_962 prefix_963

private theorem prefix_240 : CheckedRange (3431/8000) (11077/25600) :=
  checkedSplit (m := (110281/256000)) (by decide +kernel) prefix_480 prefix_481

private theorem prefix_964 : CheckedRange (11077/25600) (222029/512000) :=
  checkedBoxAt 3497 3765 (by decide +kernel) (by decide +kernel) Box.leaf_076

private theorem prefix_965 : CheckedRange (222029/512000) (111259/256000) :=
  checkedBoxAt 3499 3763 (by decide +kernel) (by decide +kernel) Box.leaf_077

private theorem prefix_482 : CheckedRange (11077/25600) (111259/256000) :=
  checkedSplit (m := (222029/512000)) (by decide +kernel) prefix_964 prefix_965

private theorem prefix_966 : CheckedRange (111259/256000) (223007/512000) :=
  checkedBoxAt 3503 3761 (by decide +kernel) (by decide +kernel) Box.leaf_078

private theorem prefix_967 : CheckedRange (223007/512000) (27937/64000) :=
  checkedBoxAt 3505 3759 (by decide +kernel) (by decide +kernel) Box.leaf_079

private theorem prefix_483 : CheckedRange (111259/256000) (27937/64000) :=
  checkedSplit (m := (223007/512000)) (by decide +kernel) prefix_966 prefix_967

private theorem prefix_241 : CheckedRange (11077/25600) (27937/64000) :=
  checkedSplit (m := (111259/256000)) (by decide +kernel) prefix_482 prefix_483

private theorem prefix_120 : CheckedRange (3431/8000) (27937/64000) :=
  checkedSplit (m := (11077/25600)) (by decide +kernel) prefix_240 prefix_241

private theorem prefix_968 : CheckedRange (27937/64000) (44797/102400) :=
  checkedBoxAt 3507 3759 (by decide +kernel) (by decide +kernel) Box.leaf_080

private theorem prefix_969 : CheckedRange (44797/102400) (112237/256000) :=
  checkedBoxAt 3509 3757 (by decide +kernel) (by decide +kernel) Box.leaf_081

private theorem prefix_484 : CheckedRange (27937/64000) (112237/256000) :=
  checkedSplit (m := (44797/102400)) (by decide +kernel) prefix_968 prefix_969

private theorem prefix_970 : CheckedRange (112237/256000) (224963/512000) :=
  checkedBoxAt 3511 3755 (by decide +kernel) (by decide +kernel) Box.leaf_082

private theorem prefix_971 : CheckedRange (224963/512000) (56363/128000) :=
  checkedBoxAt 3513 3753 (by decide +kernel) (by decide +kernel) Box.leaf_083

private theorem prefix_485 : CheckedRange (112237/256000) (56363/128000) :=
  checkedSplit (m := (224963/512000)) (by decide +kernel) prefix_970 prefix_971

private theorem prefix_242 : CheckedRange (27937/64000) (56363/128000) :=
  checkedSplit (m := (112237/256000)) (by decide +kernel) prefix_484 prefix_485

private theorem prefix_972 : CheckedRange (56363/128000) (225941/512000) :=
  checkedBoxAt 3515 3751 (by decide +kernel) (by decide +kernel) Box.leaf_084

private theorem prefix_973 : CheckedRange (225941/512000) (22643/51200) :=
  checkedBoxAt 3517 3751 (by decide +kernel) (by decide +kernel) Box.leaf_085

private theorem prefix_486 : CheckedRange (56363/128000) (22643/51200) :=
  checkedSplit (m := (225941/512000)) (by decide +kernel) prefix_972 prefix_973

private theorem prefix_974 : CheckedRange (22643/51200) (226919/512000) :=
  checkedBoxAt 3519 3749 (by decide +kernel) (by decide +kernel) Box.leaf_086

private theorem prefix_975 : CheckedRange (226919/512000) (14213/32000) :=
  checkedBoxAt 3523 3747 (by decide +kernel) (by decide +kernel) Box.leaf_087

private theorem prefix_487 : CheckedRange (22643/51200) (14213/32000) :=
  checkedSplit (m := (226919/512000)) (by decide +kernel) prefix_974 prefix_975

private theorem prefix_243 : CheckedRange (56363/128000) (14213/32000) :=
  checkedSplit (m := (22643/51200)) (by decide +kernel) prefix_486 prefix_487

private theorem prefix_121 : CheckedRange (27937/64000) (14213/32000) :=
  checkedSplit (m := (56363/128000)) (by decide +kernel) prefix_242 prefix_243

private theorem prefix_60 : CheckedRange (3431/8000) (14213/32000) :=
  checkedSplit (m := (27937/64000)) (by decide +kernel) prefix_120 prefix_121

private theorem prefix_976 : CheckedRange (14213/32000) (227897/512000) :=
  checkedBoxAt 3525 3745 (by decide +kernel) (by decide +kernel) Box.leaf_088

private theorem prefix_1954 : CheckedRange (227897/512000) (456283/1024000) :=
  checkedBoxAt 3527 3745 (by decide +kernel) (by decide +kernel) Box.leaf_089

private theorem prefix_1955 : CheckedRange (456283/1024000) (114193/256000) :=
  checkedBoxAt 3529 3745 (by decide +kernel) (by decide +kernel) Box.leaf_090

private theorem prefix_977 : CheckedRange (227897/512000) (114193/256000) :=
  checkedSplit (m := (456283/1024000)) (by decide +kernel) prefix_1954 prefix_1955

private theorem prefix_488 : CheckedRange (14213/32000) (114193/256000) :=
  checkedSplit (m := (227897/512000)) (by decide +kernel) prefix_976 prefix_977

private theorem prefix_1956 : CheckedRange (114193/256000) (457261/1024000) :=
  checkedBoxAt 3531 3745 (by decide +kernel) (by decide +kernel) Box.leaf_091

private theorem prefix_1957 : CheckedRange (457261/1024000) (1831/4096) :=
  checkedBoxAt 3531 3743 (by decide +kernel) (by decide +kernel) Box.leaf_092

private theorem prefix_978 : CheckedRange (114193/256000) (1831/4096) :=
  checkedSplit (m := (457261/1024000)) (by decide +kernel) prefix_1956 prefix_1957

private theorem prefix_1958 : CheckedRange (1831/4096) (458239/1024000) :=
  checkedBoxAt 3533 3743 (by decide +kernel) (by decide +kernel) Box.leaf_093

private theorem prefix_1959 : CheckedRange (458239/1024000) (57341/128000) :=
  checkedBoxAt 3533 3741 (by decide +kernel) (by decide +kernel) Box.leaf_094

private theorem prefix_979 : CheckedRange (1831/4096) (57341/128000) :=
  checkedSplit (m := (458239/1024000)) (by decide +kernel) prefix_1958 prefix_1959

private theorem prefix_489 : CheckedRange (114193/256000) (57341/128000) :=
  checkedSplit (m := (1831/4096)) (by decide +kernel) prefix_978 prefix_979

private theorem prefix_244 : CheckedRange (14213/32000) (57341/128000) :=
  checkedSplit (m := (114193/256000)) (by decide +kernel) prefix_488 prefix_489

private theorem prefix_1960 : CheckedRange (57341/128000) (459217/1024000) :=
  checkedBoxAt 3535 3741 (by decide +kernel) (by decide +kernel) Box.leaf_095

private theorem prefix_1961 : CheckedRange (459217/1024000) (229853/512000) :=
  checkedBoxAt 3535 3741 (by decide +kernel) (by decide +kernel) Box.leaf_096

private theorem prefix_980 : CheckedRange (57341/128000) (229853/512000) :=
  checkedSplit (m := (459217/1024000)) (by decide +kernel) prefix_1960 prefix_1961

private theorem prefix_1962 : CheckedRange (229853/512000) (92039/204800) :=
  checkedBoxAt 3537 3739 (by decide +kernel) (by decide +kernel) Box.leaf_097

private theorem prefix_1963 : CheckedRange (92039/204800) (115171/256000) :=
  checkedBoxAt 3537 3739 (by decide +kernel) (by decide +kernel) Box.leaf_098

private theorem prefix_981 : CheckedRange (229853/512000) (115171/256000) :=
  checkedSplit (m := (92039/204800)) (by decide +kernel) prefix_1962 prefix_1963

private theorem prefix_490 : CheckedRange (57341/128000) (115171/256000) :=
  checkedSplit (m := (229853/512000)) (by decide +kernel) prefix_980 prefix_981

private theorem prefix_1964 : CheckedRange (115171/256000) (461173/1024000) :=
  checkedBoxAt 3539 3737 (by decide +kernel) (by decide +kernel) Box.leaf_099

private theorem range_outer {l u : ℚ} (h : CheckedRange l u) (pos : 0<l) (upper : u≤1/2)
    {γ b : ℝ} (hg : gammaLo≤γ) (hb : b∈Icc (l:ℝ) u) (x y : ℝ) : score γ b x y<cutoff := by
  obtain ⟨mesh,all⟩ := h
  obtain ⟨a,c,v,w,lo,ab,bc,hi,box⟩ := mesh.cover all hb
  exact (certified_box_bound ((show 0<(l:ℝ) by exact_mod_cast pos).trans_le lo) ab bc
    (hi.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr upper)) hg v w x y).trans_lt box

private theorem prefix_outer {γ b : ℝ} (hg : gammaLo≤γ) (hb : b∈Icc (0.001:ℝ) 0.45) (x y : ℝ) :
    score γ b x y<cutoff := by
  by_cases cut0 : b≤(491/2000)
  · apply range_outer prefix_2 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut1 : b≤(1471/4000)
  · apply range_outer prefix_6 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut2 : b≤(3431/8000)
  · apply range_outer prefix_14 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut3 : b≤(14213/32000)
  · apply range_outer prefix_60 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut4 : b≤(57341/128000)
  · apply range_outer prefix_244 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  by_cases cut5 : b≤(115171/256000)
  · apply range_outer prefix_490 (by norm_num) (by norm_num) hg _ x y
    constructor <;> push_cast <;> linarith [hb.1,hb.2]
  apply range_outer prefix_1964 (by norm_num) (by norm_num) hg _ x y
  constructor <;> push_cast <;> linarith [hb.1,hb.2]

private theorem compact_variation {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) : ∃ v, VariationalConclusion γ v := by
  have floor := (firstScore_le_peak gammaHi (-0.4451833)).trans (firstPeak_strictAnti.antitone mem.2)
  have low₄ : cutoff<4*firstPeak γ := peak_lower_numeric.trans_le (mul_le_mul_of_nonneg_left floor (by norm_num))
  obtain ⟨v,hv,central⟩ := WideCentral.wide_optimum mem
  obtain ⟨v₀,hv₀,_,hessian⟩ := certified_central_optimum mem
  obtain ⟨v',unique⟩ := firstPeak_unique γ
  have same := unique.2 v hv
  subst v'
  have first (w : ℝ) : firstScore γ w=firstPeak γ ↔ w=v :=
    ⟨unique.2 w,fun e => e ▸ hv⟩
  have middle (b : ℝ) (hb : b∈Icc 0.001 0.999) (x y : ℝ) :
      score γ b x y ≤ 4*firstPeak γ ∧
      (score γ b x y=4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) := by
    by_cases left : b<0.45
    · have lt := (prefix_outer mem.1 ⟨hb.1,left.le⟩ x y).trans low₄
      exact ⟨lt.le,⟨fun e => (lt.ne e).elim,fun e => by linarith [e.1]⟩⟩
    by_cases right : 1-0.45<b
    · have lt := (prefix_outer (b := 1-b) mem.1 ⟨by linarith [hb.2],by linarith⟩ y x).trans low₄
      rw [score_symmetry] at lt
      exact ⟨lt.le,⟨fun e => (lt.ne e).elim,fun e => by linarith [e.1]⟩⟩
    exact central _ ⟨le_of_not_gt left,by linarith⟩ x y
  refine ⟨v,first,certified_endpoint_optimum mem,⟨?_,?_⟩,fun b hb x y => (middle b hb x y).2,?_⟩
  · refine ⟨1/2,by constructor <;> norm_num,v,v,?_⟩
    rw [center_score,hv]; ring
  · rintro _ ⟨b,hb,x,y,rfl⟩; exact (middle b hb x y).1
  · have matchV := first v₀ |>.mp hv₀
    simpa [matchV] using hessian

theorem compact_assumption_1_5 :
    ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v := by
  obtain ⟨c,hc,unique,win⟩ := critical_window critical_low_numeric critical_high_numeric
  exact ⟨c,hc,unique,fun _ h => compact_variation (win h)⟩

theorem compact_numerical_rate : FriendlyGraph.numericalRate :=
  FriendlyGraph.numericalRate_of_variation compact_assumption_1_5



end FriendlyGaussian

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R2.H1 :=
  FriendlyGraph.proposed_rate FriendlyGaussian.compact_numerical_rate

import BSDCongruentContinuation

/-! Local tests on the quartics used in the two-isogeny descent for congruent-number curves. -/

namespace BSDQuarticDescent

/-- The homogeneous covering equation with primitive nonnegative coordinates.
Signs of all three integer coordinates disappear in their even powers. -/
def PrimitiveQuartic (a b : ℕ) : Prop :=
  ∃ u v w : ℕ, u.Coprime v ∧ w^2 = a*u^4 + b*v^4

/-- Clearing denominators turns an affine rational quartic into a primitive
integral quartic. -/
theorem primitive_of_rational {a b : ℕ} {x y : ℚ} (h : y^2=a*x^4+b) :
    PrimitiveQuartic a b := by
  have hx := (Rat.mul_den_eq_num x).symm
  have key : (y*(x.den:ℚ)^2)^2 = ((a*x.num^4+b*(x.den:ℤ)^4 : ℤ) : ℚ) := by
    push_cast
    rw [hx]
    linear_combination (x.den:ℚ)^4*h
  obtain ⟨w,hw⟩ := OMACM8.cm8R8_rat_eq_int_of_sq_eq_int key
  rw [hw] at key
  have hi : w^2=(a:ℤ)*x.num^4+b*(x.den:ℤ)^4 := by exact_mod_cast key
  refine ⟨x.num.natAbs,x.den,w.natAbs,x.reduced,?_⟩
  exact_mod_cast (show (w.natAbs:ℤ)^2=(a:ℤ)*(x.num.natAbs:ℤ)^4+b*(x.den:ℤ)^4 by
    simpa only [Int.natCast_natAbs,sq_abs,Even.pow_abs (by decide : Even 4)] using hi)

/-- If a rational point on y²=x³+abx has abscissa a times a nonzero square,
the corresponding two-isogeny covering has a primitive integral solution. -/
theorem primitive_of_x_class {a b : ℕ} (ha : a ≠ 0) {t y : ℚ} (ht : t ≠ 0)
    (h : y^2 = ((a:ℚ)*t^2)^3+(a*b:ℕ)*((a:ℚ)*t^2)) : PrimitiveQuartic a b := by
  apply primitive_of_rational (x:=t) (y:=y/(a*t))
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  push_cast at h
  field_simp [ht,ha']
  linear_combination h

private theorem signed_squarefree_part (m : ℤ) (hm : m ≠ 0) :
    ∃ d k : ℤ, Squarefree d ∧ d ≠ 0 ∧ k ≠ 0 ∧ m=d*k^2 := by
  obtain ⟨a,k,ha,hk,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hm)
  have he' : (k:ℤ)^2*(a:ℤ)=|m| := by
    rw [← Int.natCast_natAbs]; exact_mod_cast he
  have hsf : Squarefree (a:ℤ) := Int.squarefree_natCast.mpr hs
  by_cases hm0 : 0 ≤ m
  · rw [abs_of_nonneg hm0] at he'
    exact ⟨a,k,hsf,by exact_mod_cast ha.ne',by exact_mod_cast hk.ne',by linarith only [he']⟩
  · rw [abs_of_neg (lt_of_not_ge hm0)] at he'
    exact ⟨-(a:ℤ),k,fun z hz ↦ hsf z (dvd_neg.mp hz),neg_ne_zero.mpr (by exact_mod_cast ha.ne'),
      by exact_mod_cast hk.ne',by linarith only [he']⟩

private theorem squarefree_dvd_other_factor {d k n w : ℤ} (hs : Squarefree d) (hd : d ≠ 0)
    (hk : k ≠ 0) (h : d*k^2*n=w^2) : d ∣ n := by
  have hq : ((w:ℚ)/(k:ℚ))^2=((d*n:ℤ):ℚ) := by
    have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk
    field_simp
    exact_mod_cast (show w^2=k^2*(d*n) by linear_combination -h)
  obtain ⟨v,hv⟩ := OMACM8.cm8R8_rat_eq_int_of_sq_eq_int hq
  rw [hv] at hq
  have hi : v^2=d*n := by exact_mod_cast hq
  have hdv : d ∣ v := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (hi ▸ dvd_mul_right d n)
  obtain ⟨r,hr⟩ := hdv
  refine ⟨r^2,mul_left_cancel₀ hd ?_⟩
  rw [← hi,hr]; ring

/-- Every nonzero rational x-coordinate on y²=x³+Cx has square class a
signed squarefree integer divisor of C. This includes negative C and x. -/
theorem x_class_supported {C : ℤ} {x y : ℚ} (hx : x ≠ 0) (h : y^2=x^3+C*x) :
    ∃ d : ℤ, Squarefree d ∧ d ∣ C ∧ ∃ t : ℚ, t ≠ 0 ∧ x=d*t^2 := by
  obtain ⟨w,hw⟩ := OMACM8.cm8R1_clear_den (α:=1) (β:=C) (x:=x) (z:=y)
    (by push_cast; linear_combination h)
  simp only [one_mul] at hw
  have hb : (x.den:ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hm : x.num*(x.den:ℤ) ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hx) hb
  obtain ⟨d,k,hs,hd,hk,he⟩ := signed_squarefree_part _ hm
  have hdn := squarefree_dvd_other_factor hs hd hk (he ▸ hw)
  have hpair : IsCoprime (x.num^2+C*(x.den:ℤ)^2) (x.den:ℤ) := by
    have hc := (x.isCoprime_num_den.pow_left (m:=2)).add_mul_right_left (C*(x.den:ℤ))
    simpa only [pow_two,mul_assoc] using hc
  obtain ⟨v,hv⟩ := hdn
  rw [hv] at hpair
  have hdb : IsCoprime d (x.den:ℤ) := hpair.of_mul_left_left
  have hda : d ∣ x.num := hdb.dvd_of_dvd_mul_right ⟨k^2,he⟩
  have hdC : d ∣ C := (hdb.pow_right (n:=2)).dvd_of_dvd_mul_right
    ((dvd_add_right (hda.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mp ⟨v,hv⟩)
  refine ⟨d,hs,hdC,k/x.den,div_ne_zero (by exact_mod_cast hk) (by exact_mod_cast x.den_ne_zero),?_⟩
  exact OMACM8.cm8R1_eq_of_num_mul_den he

/-- On the positive-coefficient dual curve, the signed class is positive and
the corresponding covering is everywhere represented by a rational point. -/
theorem dual_x_cover (N : ℕ) (hN : N ≠ 0) {x y : ℚ} (hx : x ≠ 0)
    (he : y^2=x^3+((2*N:ℕ):ℚ)^2*x) :
    ∃ d : ℕ, Squarefree d ∧ d ∣ 2*N ∧ PrimitiveQuartic d ((2*N)^2/d) ∧
      ∃ t : ℚ, t ≠ 0 ∧ x=d*t^2 := by
  let C : ℕ := (2*N)^2
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have hP : y^2=x^3+((C:ℤ):ℚ)*x := by simpa [C] using he
  obtain ⟨d,hs,hd,t,ht,hxclass⟩ := x_class_supported hx hP
  have hpos : 0 < x := by
    have hcoeff : (0:ℚ) < C := by exact_mod_cast Nat.pos_of_ne_zero hC
    by_contra! h
    have hneg : x<0 := lt_of_le_of_ne h hx
    have hprod := mul_neg_of_neg_of_pos hneg (add_pos_of_nonneg_of_pos (sq_nonneg x) hcoeff)
    push_cast at hP
    nlinarith [sq_nonneg y]
  have hdpos : 0 < d := by
    have hq : (0:ℚ)<d := (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero ht)).mp (hxclass ▸ hpos)
    exact_mod_cast hq
  lift d to ℕ using hdpos.le
  have hs' := Int.squarefree_natCast.mp hs
  have hdiv : d ∣ C := by exact_mod_cast hd
  have hd0 : d ≠ 0 := by exact_mod_cast hdpos.ne'
  have he' : y^2 = ((d:ℚ)*t^2)^3+(d*(C/d):ℕ)*((d:ℚ)*t^2) := by
    rw [Nat.mul_div_cancel' hdiv]
    simpa only [Int.cast_natCast,hxclass] using hP
  exact ⟨d,hs',(hs'.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdiv,
    primitive_of_x_class hd0 ht he',t,ht,by simpa using hxclass⟩

private theorem normalize_chart {R : Type*} [CommRing R] {u v w a b : R}
    (hu : IsUnit u) (h : w^2 = a*u^4+b*v^4) :
    ∃ x y : R, y^2 = a+b*x^4 := by
  obtain ⟨t,rfl⟩ := hu
  let s : R := ↑(t⁻¹)
  have hts : (t : R)*s=1 := t.mul_inv
  refine ⟨v*s,w*s^2,?_⟩
  calc
    (w*s^2)^2 = w^2*s^4 := by ring
    _ = a*((t:R)*s)^4 + b*(v*s)^4 := by rw [h]; ring
    _ = _ := by rw [hts]; ring

/-- A primitive quartic must have a solution on one of the two unit charts
over the integers modulo every positive prime power. -/
theorem charts_at_prime_power {a b p k : ℕ} (hp : p.Prime) (hk : 0<k)
    (h : PrimitiveQuartic a b) :
    ∃ x y : ZMod (p^k), y^2=(a:ZMod (p^k))+(b:ZMod (p^k))*x^4 ∨
      y^2=(b:ZMod (p^k))+(a:ZMod (p^k))*x^4 := by
  obtain ⟨u,v,w,huv,hw⟩ := h
  have hcast : (w : ZMod (p^k))^2 = (a:ZMod (p^k))*(u:ZMod (p^k))^4+
      (b:ZMod (p^k))*(v:ZMod (p^k))^4 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (p^k)) hw
  by_cases hpu : p ∣ u
  · have hpv : ¬p ∣ v := fun h ↦ hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hpu h)
    obtain ⟨x,y,he⟩ := normalize_chart ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hpv)
      (by rw [add_comm]; exact hcast : (w : ZMod (p^k))^2 = b*(v:ZMod (p^k))^4+a*(u:ZMod (p^k))^4)
    exact ⟨x,y,Or.inr he⟩
  · obtain ⟨x,y,he⟩ := normalize_chart ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hpu) hcast
    exact ⟨x,y,Or.inl he⟩

private theorem obstruction {a b p k : ℕ} (hp : p.Prime) (hk : 0<k)
    (h : ∀ x y : ZMod (p^k), y^2 ≠ a+b*x^4 ∧ y^2 ≠ b+a*x^4) :
    ¬PrimitiveQuartic a b := by
  intro H
  obtain ⟨x,y,hxy⟩ := charts_at_prime_power hp hk H
  exact hxy.elim (h x y).1 (h x y).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Excluded classes on the dual curves y²=x³+4N²x. The two quartic
coefficients in each assertion are d and 4N²/d. -/
theorem excluded_dual_classes :
    (¬PrimitiveQuartic 2 18 ∧ ¬PrimitiveQuartic 3 12 ∧ ¬PrimitiveQuartic 6 6) ∧
    (¬PrimitiveQuartic 2 50 ∧ ¬PrimitiveQuartic 10 10) ∧
    (¬PrimitiveQuartic 2 72 ∧ ¬PrimitiveQuartic 3 48 ∧ ¬PrimitiveQuartic 6 24) ∧
    (¬PrimitiveQuartic 7 28 ∧ ¬PrimitiveQuartic 14 14) := by
  refine ⟨⟨obstruction (p:=3) (k:=3) (by decide) (by decide) ?_,
            obstruction (p:=3) (k:=2) (by decide) (by decide) ?_,
            obstruction (p:=3) (k:=2) (by decide) (by decide) ?_⟩,
          ⟨obstruction (p:=5) (k:=3) (by decide) (by decide) ?_,
           obstruction (p:=5) (k:=2) (by decide) (by decide) ?_⟩,
          ⟨obstruction (p:=2) (k:=4) (by decide) (by decide) ?_,
           obstruction (p:=3) (k:=2) (by decide) (by decide) ?_,
           obstruction (p:=3) (k:=2) (by decide) (by decide) ?_⟩,
          ⟨obstruction (p:=2) (k:=4) (by decide) (by decide) ?_,
           obstruction (p:=2) (k:=4) (by decide) (by decide) ?_⟩⟩ <;> decide +kernel

/-- Witnesses for the nontrivial dual classes needed on C5 and C7. -/
theorem soluble_dual_classes : PrimitiveQuartic 5 20 ∧ PrimitiveQuartic 2 98 := by
  exact ⟨⟨1,1,5,by decide,by decide⟩,⟨1,1,10,by decide,by decide⟩⟩

/-- Actual abscissas of points on the four dual curves, classified modulo
rational squares by the checked local obstructions. -/
theorem small_dual_x_classes (N : ℕ) (hN : N=3 ∨ N=5 ∨ N=6 ∨ N=7) {x y : ℚ}
    (hx : x ≠ 0) (he : y^2=x^3+((2*N:ℕ):ℚ)^2*x) :
    ∃ t : ℚ, t ≠ 0 ∧ (x=t^2 ∨ (N=5 ∧ x=5*t^2) ∨ (N=7 ∧ x=2*t^2)) := by
  obtain ⟨d,hs,hd,hcov,t,ht,heq⟩ := dual_x_cover N (by omega) hx he
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hle := Nat.le_of_dvd (by omega : 0<2*N) hd
  obtain ⟨⟨h32,h33,h36⟩,⟨h52,h510⟩,⟨h62,h63,h66⟩,⟨h77,h714⟩⟩ := excluded_dual_classes
  refine ⟨t,ht,?_⟩
  rcases hN with rfl|rfl|rfl|rfl <;> interval_cases d <;> norm_num at *
  all_goals tauto

end BSDQuarticDescent

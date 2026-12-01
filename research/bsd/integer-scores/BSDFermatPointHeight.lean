import BSDFermatDuplicationHeight
import BSDMordellScaling

/-! The duplication orbit and the canonical height of a rational point
on a squarefree Fermat twist, in the formal-conjectures normalization. -/
namespace BSDFermatPointHeight
open BSDFermatDuplicationHeight BSDMordellScaling WeierstrassCurve WeierstrassCurve.Affine

private theorem scaled_fg (q : ℚ) :
    ((F q.num (q.den:ℤ):ℤ):ℚ)=(q.den:ℚ)^4*(q*(q^3-2)) ∧
    ((G q.num (q.den:ℤ):ℤ):ℚ)=(q.den:ℚ)^4*(4*q^3+1) := by
  have h : (q.num:ℚ)=q*q.den := (div_eq_iff (by exact_mod_cast q.den_nz)).mp (Rat.num_div_den q)
  simp only [F,G,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,h]
  constructor <;> ring

theorem denominator (q : ℚ) : 4*q^3+1 ≠ 0 := by
  intro he
  have h := (scaled_fg q).2
  rw [he,mul_zero] at h
  exact denominator_ne_zero q (by exact_mod_cast h)

theorem dup_formula (q : ℚ) : double q=q*(q^3-2)/(4*q^3+1) := by
  rw [double,Rat.divInt_eq_div,(scaled_fg q).1,(scaled_fg q).2]
  field_simp [q.den_nz,denominator q]

abbrev twist (d : ℚ) := (curve (16*d^3)).toAffine

private theorem some_x {E : Affine ℚ} {x y z : ℚ} (p : E.Nonsingular x y) (h : x=z) :
    ∃ y' p', (Point.some x y p : E.Point)=Point.some z y' p' := by
  subst z; exact ⟨y,p,rfl⟩

private theorem point_step {d q y : ℚ} (hd : d≠0) (p : (twist d).Nonsingular (4*d*q) y) :
    ∃ y' p', (2:ℕ) • (.some (4*d*q) y p : (twist d).Point)=.some (4*d*double q) y' p' := by
  have hp := equation.mp p.1
  have he : y^2=16*d^3*(4*q^3+1) := by rw [hp]; ring
  have hy : y≠0 := fun h => (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) (denominator q))
    (he.symm.trans (by rw [h]; norm_num))
  have hn : y≠(twist d).negY (4*d*q) y := by
    simp [twist,curve,Affine.negY]; intro h; exact hy (by linarith)
  rw [two_nsmul,Point.add_some (fun h => hn h.2)]
  have hx : (twist d).addX (4*d*q) (4*d*q) ((twist d).slope (4*d*q) (4*d*q) y y)=4*d*double q := by
    rw [dup_formula,slope_of_Y_ne rfl hn]
    simp [Affine.addX,twist,curve,Affine.negY]
    field_simp [hy,denominator q]; ring_nf; simp only [he]; ring
  exact some_x _ hx

private theorem iterates {d q y : ℚ} (hd : d≠0) (p : (twist d).Nonsingular (4*d*q) y) (n : ℕ) :
    ∃ y' p', (2^n:ℕ) • (.some (4*d*q) y p : (twist d).Point)=
      .some (4*d*double^[n] q) y' p' := by
  induction n with
  | zero => exact ⟨y,p,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,hi⟩ := ih
    rw [pow_succ,mul_nsmul,hi,Function.iterate_succ_apply']
    exact point_step hd hz

private theorem height_scale (c q : ℚ) (hc : c≠0) :
    Height.logHeight₁ q - Height.logHeight₁ c⁻¹ ≤ Height.logHeight₁ (c*q) ∧
      Height.logHeight₁ (c*q) ≤ Height.logHeight₁ q + Height.logHeight₁ c := by
  have hl := Height.logHeight₁_mul_le c⁻¹ (c*q)
  rw [inv_mul_cancel_left₀ hc] at hl
  have hu := Height.logHeight₁_mul_le c q
  constructor <;> linarith

/-- The canonical height used to define the BSD regulator is the scaled orbit limit. -/
theorem canonical_eq_orbit {d q y : ℚ} (hd : d≠0) (p : (twist d).Nonsingular (4*d*q) y) :
    (Point.some (4*d*q) y p).canonicalHeight=orbitHeight q := by
  obtain ⟨h,ht,_⟩ := rational_orbit q
  rw [orbitHeight,ht.limUnder_eq,Point.canonicalHeight]
  have decay (a : ℝ) : Filter.Tendsto (fun n : ℕ => a/4^n) Filter.atTop (nhds 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul a
    simpa only [div_pow,one_pow,←mul_div_assoc,mul_one,mul_zero] using hh
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using ht.sub (decay (Height.logHeight₁ (4*d)⁻¹)))
    (by simpa only [add_zero] using ht.add (decay (Height.logHeight₁ (4*d))))
  · intro n
    obtain ⟨z,hz,hi⟩ := iterates hd p n
    change _ ≤ ((2^n:ℕ) • (Point.some (4*d*q) y p)).naiveHeight / 4^n
    rw [hi]; change _ - _ ≤ Height.logHeight₁ _/_
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (height_scale _ _ (mul_ne_zero (by norm_num) hd)).1 (by positivity)
  · intro n
    obtain ⟨z,hz,hi⟩ := iterates hd p n
    change ((2^n:ℕ) • (Point.some (4*d*q) y p)).naiveHeight / 4^n ≤ _
    rw [hi]; change Height.logHeight₁ _/_ ≤ _ + _
    rw [←add_div]
    exact div_le_div_of_nonneg_right (height_scale _ _ (mul_ne_zero (by norm_num) hd)).2 (by positivity)

/-- Every finite rational point of the squarefree twist has the stated uniform lower bound. -/
theorem rational_point_lower {d : ℤ} (hd : 0<d) (hs : Squarefree d)
    {x y : ℚ} (p : (twist d).Nonsingular x y) :
    Real.log ((d:ℝ)/5)/4-Real.log 6/3 ≤ (Point.some x y p).canonicalHeight := by
  have hn : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  let q := x/(4*d)
  have hx : x=4*d*q := by dsimp [q]; field_simp
  have hp : (twist d).Nonsingular (4*d*q) y := hx ▸ p
  have pp : (Point.some x y p : (twist d).Point)=Point.some (4*d*q) y hp := by
    rw [Point.some.injEq]; exact ⟨hx,rfl⟩
  rw [pp,canonical_eq_orbit hn hp]
  apply squarefree_orbit_lower hd hs q (y*(q.den:ℚ)^2/(4*d))
  have he := equation.mp hp.1
  rw [Int.cast_mul,(scaled_fg q).2,div_pow,mul_pow,he]
  field_simp; ring

end BSDFermatPointHeight

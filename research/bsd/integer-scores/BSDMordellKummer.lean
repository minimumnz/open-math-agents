import BSDMordellDescentImage
import BSDMordellDescentIndex
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The Kummer homomorphism on a rational Mordell curve with nonsquare b.
A point (x,y) maps to the class of y + √b modulo cubes in the quadratic
algebra. The image of the dual isogeny is precisely its kernel. -/
namespace BSDMordellKummer
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellCubicLift BSDMordellDescentImage
noncomputable section
abbrev K (b : ℚ) := QuadraticAlgebra ℚ b 0
def cubes (b : ℚ) : Subgroup (K b)ˣ := (powMonoidHom (α:=(K b)ˣ) 3).range
abbrev C (b : ℚ) := (K b)ˣ ⧸ cubes b
instance (b : ℚ) : CommGroup (C b) := QuotientGroup.Quotient.commGroup (cubes b)
private def mk (b : ℚ) := QuotientGroup.mk' (cubes b)

private def unit {b : ℚ} (hb : ¬IsSquare b) (y : ℚ) : (K b)ˣ := by
  have hn : y^2-b≠0 := fun h ↦ hb ⟨y,by rw [←pow_two]; linarith⟩
  let a : K b := ⟨y,1⟩
  let c : K b := ⟨y/(y^2-b),-1/(y^2-b)⟩
  have e : a*c=1 := by
    ext <;> simp [a,c,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;>
      field_simp [hn] <;> ring
  exact ⟨a,c,e,(mul_comm _ _).trans e⟩

def value {b : ℚ} (hb : ¬IsSquare b) (y : ℚ) : C b := mk b (unit hb y)

private theorem cube_iff {b : ℚ} (a : (K b)ˣ) :
    mk b a=1 ↔ ∃ v : K b, (a:K b)=v^3 := by
  change (QuotientGroup.mk a : C b)=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,congrArg Units.val hv.symm⟩
  · rintro ⟨v,hv⟩
    have hu : IsUnit v := (isUnit_pow_iff (by decide : 3≠0)).mp (hv ▸ a.isUnit)
    exact ⟨hu.unit,Units.ext (by change (↑hu.unit:K b)^3=a; rw [hu.unit_spec,hv])⟩

theorem value_one_iff {b y : ℚ} (hb : ¬IsSquare b) :
    value hb y=1 ↔ IsCubeAt b y := by
  rw [value,cube_iff]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    change (⟨y,1⟩ : K b)=_ at h
    have e := congrArg QuadraticAlgebra.re h
    have f := congrArg QuadraticAlgebra.im h
    simp [pow_succ] at e f
    exact ⟨u,v,by linarith only [e],by linarith only [f]⟩
  · rintro ⟨u,v,h,e⟩
    refine ⟨⟨u,v⟩,?_⟩
    change (⟨y,1⟩ : K b)=_
    ext <;> simp [pow_succ] <;> linarith only [h,e]

private theorem inverse {b x y : ℚ} (hb : ¬IsSquare b) (hp : y^2=x^3+b) :
    value hb y * value hb (-y)=1 := by
  rw [value,value,←map_mul,cube_iff]
  refine ⟨⟨-x,0⟩,?_⟩
  change (⟨y,1⟩ : K b)*⟨-y,1⟩=_
  ext <;> simp [pow_succ] <;> linarith only [hp]

/-- The product of the three values on a chord or tangent is a cube. -/
private theorem chord {b m c x u z : ℚ} (hb : ¬IsSquare b)
    (s1 : x+u+z=m^2) (s2 : x*u+x*z+u*z= -2*m*c) (s3 : x*u*z=c^2-b) :
    value hb (m*x+c)*value hb (m*u+c)*value hb (m*z+c)=1 := by
  simp only [value,←map_mul,cube_iff]
  refine ⟨⟨c,1⟩,?_⟩
  change (⟨m*x+c,1⟩ : K b)*⟨m*u+c,1⟩*⟨m*z+c,1⟩=_
  ext <;> simp [pow_succ]
  · linear_combination m^3*s3+(m^2*c)*s2+(m*c^2+b*m)*s1
  · linear_combination m^2*s2+2*m*c*s1

theorem line {b x y u v : ℚ} (p : (curve b).toAffine.Nonsingular x y)
    (q : (curve b).toAffine.Nonsingular u v)
    (H : ¬(x=u ∧ y=(curve b).toAffine.negY u v)) :
    let m := (curve b).toAffine.slope x u y v
    let c := y-m*x
    let z := m^2-x-u
    v=m*u+c ∧ x*u+x*z+u*z= -2*m*c ∧ x*u*z=c^2-b := by
  intro m c z
  have hx := equation.mp p.1
  have hu := equation.mp q.1
  have aux : v=m*u+c ∧ x^2+x*u+u^2=m^2*(x+u)+2*m*c := by
    by_cases he : x=u
    · subst u
      have hy : y≠ -v := by simpa [curve,Affine.negY] using H
      have hv : y=v := (sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hu.symm)).resolve_right hy
      subst v
      have hn : y≠0 := by rintro rfl; exact hy (by ring)
      have hm : m*(2*y)=3*x^2 := by
        dsimp [m]; rw [slope_of_Y_ne rfl (fun h ↦ H ⟨rfl,h⟩)]
        simp [curve]; field_simp [hn]; ring
      dsimp [c]; constructor
      · ring
      · linear_combination -hm
    · have hm : m*(x-u)=y-v := by
        dsimp [m]; rw [slope_of_X_ne he,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
      have vE : v=m*u+c := by dsimp [c]; linear_combination hm
      refine ⟨vE,?_⟩
      apply (mul_left_cancel₀ (sub_ne_zero.mpr he))
      dsimp [c]
      linear_combination -hx+hu+(m*(x-u)-y-v)*hm
  refine ⟨aux.1,?_,?_⟩
  · dsimp [z]; linear_combination -aux.2
  · dsimp [z]; dsimp [c] at *; linear_combination -hx-x*aux.2

def ordinate {G : Type*} [One G] (b : ℚ) (a : ℚ → G) : (curve b).toAffine.Point → G
  | .zero => 1
  | .some _ y _ => a y

/-- A function of the ordinate is multiplicative under point addition if its
values on opposite points and on each chord or tangent satisfy the group law. -/
theorem ordinate_add {G : Type*} [CommGroup G] {b : ℚ} (a : ℚ → G)
    (invLaw : ∀ x y : ℚ, y^2=x^3+b → a y*a (-y)=1)
    (chordLaw : ∀ m c x u z : ℚ, x+u+z=m^2 → x*u+x*z+u*z= -2*m*c → x*u*z=c^2-b →
      a (m*x+c)*a (m*u+c)*a (m*z+c)=1)
    (P Q : (curve b).toAffine.Point) : ordinate b a (P+Q)=ordinate b a P*ordinate b a Q := by
  cases P with
  | zero => change ordinate b a (0+Q)=1*_; rw [zero_add,one_mul]
  | some x y p =>
    cases Q with
    | zero => change ordinate b a (_+0)=_*1; rw [add_zero,mul_one]
    | some u v q =>
      by_cases H : x=u ∧ y=(curve b).toAffine.negY u v
      · rw [Point.add_of_Y_eq H.1 H.2]
        have hy : v= -y := by have h := H.2; simp [curve,Affine.negY] at h; linarith
        change 1=a y * a v
        exact hy ▸ (invLaw x y (equation.mp p.1)).symm
      let m := (curve b).toAffine.slope x u y v
      let c := y-m*x
      let z := m^2-x-u
      have h := line p q H
      change v=m*u+c ∧ x*u+x*z+u*z= -2*m*c ∧ x*u*z=c^2-b at h
      have hy : y=m*x+c := by dsimp [c]; ring
      have hc := chordLaw m c x u z (show x+u+z=m^2 by dsimp [z]; ring) h.2.1 h.2.2
      rw [←hy,←h.1] at hc
      rw [Point.add_some H]
      let Y := (curve b).toAffine.addY x u y m
      change a Y=a y*a v
      have hY : Y= -(m*z+c) := by dsimp [Y,z,c]; simp [Affine.addY,Affine.negY,Affine.negAddY,Affine.addX,curve]; ring
      have hz : (m*z+c)^2=z^3+b := by
        have HH := (equation.mp (Affine.nonsingular_add p q H).1)
        change Y^2=(curve b).toAffine.addX x u m ^3 + b at HH
        rw [hY,neg_sq,show (curve b).toAffine.addX x u m=z by simp [z,Affine.addX,curve]] at HH
        exact HH
      have hi := invLaw z (m*z+c) hz
      rw [hY]; apply mul_right_cancel (b:=a (m*z+c))
      rw [mul_comm (a (-(m*z+c))),hi,hc]

def classOf {b : ℚ} (hb : ¬IsSquare b) := ordinate b (value hb)

theorem class_add {b : ℚ} (hb : ¬IsSquare b) (P Q : (curve b).toAffine.Point) :
    classOf hb (P+Q)=classOf hb P*classOf hb Q :=
  ordinate_add _ (fun _ _ ↦ inverse hb) (fun _ _ _ _ _ ↦ chord hb) P Q

def hom {b : ℚ} (hb : ¬IsSquare b) : (curve b).toAffine.Point →+ Additive (C b) where
  toFun P := Additive.ofMul (classOf hb P)
  map_zero' := rfl
  map_add' P Q := class_add hb P Q

theorem kernel {b : ℚ} (hb : ¬IsSquare b) (h0 : b≠0) :
    (hom hb).ker=(dualHom b h0).range := by
  ext P
  cases P with
  | zero => exact ⟨fun _ ↦ AddSubgroup.zero_mem _,fun _ ↦ AddSubgroup.zero_mem _⟩
  | some x y p => exact (value_one_iff hb).trans (some_mem_iff h0 p).symm

theorem image_size {b : ℚ} (hb : ¬IsSquare b) (h0 : b≠0) :
    Nat.card (hom hb).range=(dualHom b h0).range.index := by
  rw [←AddSubgroup.index_ker,kernel]

/-- Rational Kummer-class counts give the full rank for the nonsplit pair,
including positive rank. Both counts are finite. -/
theorem rank_from_classes {b : ℚ} (hb : ¬IsSquare b) (hB : ¬IsSquare (-27*b)) :
    Nat.card (hom hb).range*Nat.card (hom hB).range=3^Module.finrank ℤ (curve b).toAffine.Point := by
  have h0 : b≠0 := fun h ↦ hb (h ▸ ⟨0,by ring⟩)
  let B := -27*b
  have hB0 : B≠0 := mul_ne_zero (by norm_num) h0
  have hC0 : -27*B≠0 := mul_ne_zero (by norm_num) hB0
  have := elliptic hB0
  have := elliptic hC0
  have hC : ¬IsSquare (-27*B) := by
    rintro ⟨s,hs⟩; apply hb
    exact ⟨s/27,by dsimp [B] at hs; linarith only [hs]⟩
  have he : (dualHom b h0).range.index=(BSDMordellThreeIsogeny.hom B hB0).range.index := by
    change (((tripleScale b h0).symm.toAddMonoidHom.comp (BSDMordellThreeIsogeny.hom B hB0)).range).index=_
    rw [AddMonoidHom.range_comp]; exact AddSubgroup.index_map_of_bijective (tripleScale b h0).symm.bijective _
  rw [image_size hb h0,image_size hB hB0,he,BSDMordellDescentIndex.rank_formula hB0,
    if_neg (not_or.mpr ⟨hB,hC⟩),mul_one,BSDMordellThreeIsogeny.rank_eq b h0]

theorem finite_image {b : ℚ} (hb : ¬IsSquare b) (hB : ¬IsSquare (-27*b)) :
    Finite (hom hb).range ∧ Finite (hom hB).range := by
  have h := rank_from_classes hb hB
  have hp : 0<Nat.card (hom hb).range*Nat.card (hom hB).range := h ▸ pow_pos (by decide) _
  exact ⟨(Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_right hp)).2,(Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_left hp)).2⟩

end
end BSDMordellKummer

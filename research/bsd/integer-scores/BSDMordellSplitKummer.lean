import BSDMordellKummer

/-! Three-descent on the split quadratic algebra, including the points
(0,±s) on y² = x³+s², through a rational cube class. -/
namespace BSDMordellSplitKummer
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellCubicLift BSDMordellDescentImage
noncomputable section

def raw (s y : ℚ) := if y+s=0 then (-2*s)⁻¹ else y+s
private theorem nz {s : ℚ} (h : s≠0) (y : ℚ) : raw s y≠0 := by
  unfold raw; split_ifs with H
  · exact inv_ne_zero (mul_ne_zero (by norm_num) h)
  · exact H
private def unit {s : ℚ} (hs : s≠0) (y : ℚ) := Units.mk0 (raw s y) (nz hs y)
def cubes : Subgroup ℚˣ := (powMonoidHom (α:=ℚˣ) 3).range
abbrev C := ℚˣ ⧸ cubes
private def mk := QuotientGroup.mk' cubes
def value {s : ℚ} (hs : s≠0) (y : ℚ) : C := mk (unit hs y)

private theorem cube_iff (a : ℚˣ) : mk a=1 ↔ ∃ v : ℚ, (a:ℚ)=v^3 := by
  change (QuotientGroup.mk a : C)=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v,hv⟩; exact ⟨v, congrArg Units.val hv.symm⟩
  · rintro ⟨v,hv⟩
    have hn : v≠0 := fun h ↦ a.ne_zero (by simpa [h] using hv)
    exact ⟨Units.mk0 v hn,Units.ext hv.symm⟩

private theorem two_components {s y : ℚ} (hs : s≠0) :
    IsCubeAt (s^2) y ↔ (∃ a : ℚ, y+s=a^3) ∧ ∃ d : ℚ, y-s=d^3 := by
  constructor
  · rintro ⟨u,v,h,e⟩; refine ⟨⟨u+s*v,?_⟩,⟨u-s*v,?_⟩⟩
    · linear_combination h+s*e
    · linear_combination h-s*e
  · rintro ⟨⟨a,ha⟩,d,hd⟩
    refine ⟨(a+d)/2,(a-d)/(2*s),?_,?_⟩ <;> field_simp [hs] <;> linarith only [ha,hd]

theorem value_one_iff {s x y : ℚ} (hs : s≠0) (hp : y^2=x^3+s^2) :
    value hs y=1 ↔ IsCubeAt (s^2) y := by
  rw [value,cube_iff,two_components hs]
  change (∃ v : ℚ, raw s y=v^3) ↔ _
  have prod : (y+s)*(y-s)=x^3 := by linarith only [hp]
  by_cases h : y+s=0
  · have hy : y-s= -2*s := by linarith
    rw [raw,if_pos h,hy]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨⟨0,by simpa using h⟩,v⁻¹,by rw [inv_pow,←hv,inv_inv]⟩
    · rintro ⟨_,d,hd⟩; exact ⟨d⁻¹,by rw [hd,inv_pow]⟩
  · rw [raw,if_neg h]
    constructor
    · rintro ⟨a,ha⟩
      have hn : a≠0 := fun H ↦ h (by simpa only [H,zero_pow (by decide : 3≠0)] using ha)
      refine ⟨⟨a,ha⟩,x/a,?_⟩
      rw [ha] at prod; field_simp [hn]; linarith only [prod]
    · exact And.left

private theorem inverse {s x y : ℚ} (hs : s≠0) (hp : y^2=x^3+s^2) :
    value hs y*value hs (-y)=1 := by
  simp only [value,←map_mul,cube_iff]
  change ∃ v : ℚ, raw s y*raw s (-y)=v^3
  by_cases h : y+s=0
  · have h' : -y+s≠0 := by intro H; exact hs (by linarith)
    refine ⟨-1,?_⟩; rw [raw,raw,if_pos h,if_neg h']; field_simp [hs]; linarith
  by_cases h' : -y+s=0
  · refine ⟨-1,?_⟩; rw [raw,raw,if_neg h,if_pos h']; field_simp [hs]; linarith
  · refine ⟨-x,?_⟩; rw [raw,raw,if_neg h,if_neg h']; linear_combination -hp

private theorem special {s m u z : ℚ} (hs : s≠0) (hm : m≠0) (h : u*z=2*m*s) :
    raw s (-s)*raw s (m*u-s)*raw s (m*z-s)=(-m)^3 := by
  have hh : u*z≠0 := h ▸ mul_ne_zero (mul_ne_zero (by norm_num) hm) hs
  have hu : m*u-s+s≠0 := by simpa using mul_ne_zero hm (left_ne_zero_of_mul hh)
  have hz : m*z-s+s≠0 := by simpa using mul_ne_zero hm (right_ne_zero_of_mul hh)
  rw [raw,raw,raw,if_pos (neg_add_cancel s),if_neg hu,if_neg hz,sub_add_cancel,sub_add_cancel]
  field_simp [hs]; linear_combination -h

private theorem chord {s m c x u z : ℚ} (hs : s≠0)
    (s1 : x+u+z=m^2) (s2 : x*u+x*z+u*z= -2*m*c) (s3 : x*u*z=c^2-s^2) :
    value hs (m*x+c)*value hs (m*u+c)*value hs (m*z+c)=1 := by
  simp only [value,←map_mul,cube_iff]
  change ∃ v : ℚ, raw s (m*x+c)*raw s (m*u+c)*raw s (m*z+c)=v^3
  by_cases hc : c+s=0
  · obtain rfl : c= -s := by linarith
    by_cases hm : m=0
    · subst m; refine ⟨raw s (-s),?_⟩; simp; ring
    have he : x*u*z=0 := by linarith only [s3]
    rcases mul_eq_zero.mp he with h|h
    · rcases mul_eq_zero.mp h with h|h
      · subst x; refine ⟨-m,?_⟩
        simpa [sub_eq_add_neg] using special hs hm (show u*z=2*m*s by linarith only [s2])
      · subst u; refine ⟨-m,?_⟩
        have H := special hs hm (show x*z=2*m*s by linarith only [s2])
        simpa [sub_eq_add_neg,mul_comm,mul_left_comm,mul_assoc] using H
    · subst z; refine ⟨-m,?_⟩
      have H := special hs hm (show x*u=2*m*s by linarith only [s2])
      simpa [sub_eq_add_neg,mul_comm,mul_left_comm,mul_assoc] using H
  · have H : (m*x+c+s)*(m*u+c+s)*(m*z+c+s)=(c+s)^3 := by
      linear_combination m^3*s3 + m^2*(c+s)*s2 + m*(c+s)^2*s1
    have hn : (m*x+c+s)*(m*u+c+s)*(m*z+c+s)≠0 := H ▸ pow_ne_zero 3 hc
    have hh := left_ne_zero_of_mul hn
    refine ⟨c+s,?_⟩
    rw [raw,raw,raw,if_neg (left_ne_zero_of_mul hh),if_neg (right_ne_zero_of_mul hh),if_neg (right_ne_zero_of_mul hn)]
    exact H

def hom {s : ℚ} (hs : s≠0) : (curve (s^2)).toAffine.Point →+ Additive C where
  toFun P := Additive.ofMul (BSDMordellKummer.ordinate _ (value hs) P)
  map_zero' := rfl
  map_add' P Q := BSDMordellKummer.ordinate_add (G:=C) (value hs) (fun _ _ ↦ inverse hs) (fun _ _ _ _ _ ↦ chord hs) P Q

theorem kernel {s : ℚ} (hs : s≠0) :
    (hom hs).ker=(dualHom (s^2) (pow_ne_zero 2 hs)).range := by
  ext P; cases P with
  | zero => exact ⟨fun _ ↦ AddSubgroup.zero_mem _,fun _ ↦ AddSubgroup.zero_mem _⟩
  | some x y p => exact (value_one_iff hs (equation.mp p.1)).trans (some_mem_iff _ p).symm

end
end BSDMordellSplitKummer

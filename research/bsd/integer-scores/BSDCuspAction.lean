import BSDExplicitCusps
import BSDPeriodMatrices

/-! The period action on rational cusps, including infinity, of the two generators of Γ₀(2)
in the scaled level-32 coordinate. -/
namespace BSDCuspAction
noncomputable section
open BSDPeriodMatrices OMABL Complex Filter
open scoped Topology

def Good (r : ℝ) (z : ℂ) := leadB_Good leadB_c leadB_omega0 r z
def At (x y : ℤ) (z : ℂ) := if y=0 then z=0 else Good ((x:ℝ)/y/4) z

theorem unique {r : ℝ} {z w : ℂ} (h : Good r z) (h' : Good r w) : z=w :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr leadB_omega0_pos.ne') (tendsto_nhds_unique h.1 h'.1)

theorem at_unique {x y : ℤ} {z w : ℂ} (h : At x y z) (h' : At x y w) : z=w := by
  by_cases hy : y=0
  · simp [At,hy] at h h'; exact h.trans h'.symm
  · exact unique (by simpa [At,hy] using h : Good _ z) (by simpa [At,hy] using h' : Good _ w)

theorem origin : At 0 1 1 := by simpa [At,Good] using leadB_good_zero0

private theorem scaled {x y k : ℤ} {z : ℂ} (hk : k≠0) : At (k*x) (k*y) z ↔ At x y z := by
  by_cases hy : y=0
  · simp [At,hy]
  · have hR : (k:ℝ)≠0 := by exact_mod_cast hk
    simp [At,hy,hk,hR,mul_div_mul_left]

private theorem plus {x y : ℤ} {z : ℂ} (h : At x y z) : At (x+y) y (I*z) := by
  by_cases hy : y=0
  · simp [At,hy] at h ⊢; simp [h]
  · simp only [At,hy,if_false] at h ⊢
    have H := leadB_good_add_quarter leadB_c_supp h
    rw [show (((x+y:ℤ):ℝ)/y/4)=(x:ℝ)/y/4+1/4 by
      push_cast; field_simp [show (y:ℝ)≠0 by exact_mod_cast hy]]
    exact H

private theorem minus {x y : ℤ} {z : ℂ} (h : At x y z) : At (x-y) y (-I*z) := by
  by_cases hy : y=0
  · simp [At,hy] at h ⊢; simp [h]
  · simp only [At,hy,if_false] at h ⊢
    have H := leadB_good_sub_quarter leadB_c_supp h
    rw [show (((x-y:ℤ):ℝ)/y/4)=(x:ℝ)/y/4-1/4 by
      push_cast; field_simp [show (y:ℝ)≠0 by exact_mod_cast hy]]
    exact H

private theorem fricke {x y : ℤ} {z : ℂ} (hxy : x≠0 ∨ y≠0) (h : At x y z) :
    At (-y) (2*x) (1-z) := by
  by_cases hy : y=0
  · have hz : z=0 := by simpa [At,hy] using h
    have hx := hxy.resolve_right (by simp [hy])
    simpa [At,hy,hx,hz,Good] using leadB_good_zero0
  by_cases hx : x=0
  · have hzero : Good 0 z := by simpa [At,hx,hy] using h
    have hz := unique hzero (show Good 0 1 from leadB_good_zero0)
    simp [At,hx,hz]
  have hx' : (x:ℝ)≠0 := by exact_mod_cast hx
  have hy' : (y:ℝ)≠0 := by exact_mod_cast hy
  simp only [At,hy,if_false] at h
  simp only [At,mul_ne_zero (by decide : (2:ℤ)≠0) hx,if_false,Int.cast_neg,Int.cast_mul,Int.cast_ofNat]
  have hr : -(y:ℝ)/(2*x)/4 ≠ 0 := div_ne_zero (div_ne_zero (neg_ne_zero.mpr hy') (mul_ne_zero (by norm_num) hx')) (by norm_num)
  apply leadB_good_inv leadB_c_bound leadB_kappa_pos leadB_kappa_sq leadB_c_FE hr
  rw [show -1 / (32 * (-(y:ℝ)/(2*x)/4)) = (x:ℝ)/y/4 by field_simp; ring]
  exact h

def Op.act (g : BSDPeriodMatrices.Op) (z : ℂ) :=
  match g with
  | .t => I*z
  | .ti => -I*z
  | .u => (1+I)-I*z
  | .ui => (1-I)+I*z
  | .neg => z

private theorem action_step (g : BSDPeriodMatrices.Op) {x y : ℤ} {z : ℂ} (hxy : x≠0 ∨ y≠0)
    (h : At x y z) : At (g.mat.a*x+g.mat.b*y) (2*g.mat.c*x+g.mat.d*y) (Op.act g z) := by
  cases g with
  | neg => simpa [BSDPeriodMatrices.Op.mat,Op.act] using
      (scaled (k:= -1) (by decide)).mpr h
  | t => simpa [BSDPeriodMatrices.Op.mat,Op.act] using plus h
  | ti => simpa [BSDPeriodMatrices.Op.mat,Op.act,sub_eq_add_neg] using minus h
  | u =>
    have h1 := minus (fricke hxy h)
    have h2 := fricke (x:= -y-2*x) (y:=2*x) (by omega) h1
    convert (scaled (k:= -2) (x:=x) (y:=2*x+y) (by decide)).mp (by
      convert h2 using 1 <;> ring) using 1 <;> simp [BSDPeriodMatrices.Op.mat,Op.act] <;> ring
  | ui =>
    have h1 := plus (fricke hxy h)
    have h2 := fricke (x:= -y+2*x) (y:=2*x) (by omega) h1
    convert (scaled (k:= -2) (x:=x) (y:= -2*x+y) (by decide)).mp (by
      convert h2 using 1 <;> ring) using 1 <;> simp [BSDPeriodMatrices.Op.mat,Op.act] <;> ring

def act : List BSDPeriodMatrices.Op → ℂ → ℂ
  | [],z => z
  | g::w,z => Op.act g (act w z)

theorem at_matrix (w : List BSDPeriodMatrices.Op) {x y : ℤ} {z : ℂ}
    (nz : x≠0 ∨ y≠0) (h : At x y z) :
    At ((matrix w).a*x+(matrix w).b*y) (2*(matrix w).c*x+(matrix w).d*y) (act w z) := by
  induction w with
  | nil => simpa [matrix,unit,act] using h
  | cons g w ih =>
    let m := matrix w
    have hd : m.a*m.d-2*m.b*m.c=1 := matrix_det w
    have nz' : m.a*x+m.b*y≠0 ∨ 2*m.c*x+m.d*y≠0 := by
      by_contra! hh
      have h0 : x=0 := by linear_combination m.d*hh.1-m.b*hh.2-x*hd
      have h1 : y=0 := by linear_combination m.a*hh.2-2*m.c*hh.1-y*hd
      tauto
    have H := action_step g nz' ih
    convert H using 1 <;> simp only [matrix,act,mul,m] <;> ring

theorem at_origin (w : List BSDPeriodMatrices.Op) : At (matrix w).b (matrix w).d (act w 1) := by
  simpa using at_matrix w (x:=0) (y:=1) (by decide) origin

theorem act_append (v w : List BSDPeriodMatrices.Op) (z : ℂ) : act (v++w) z=act v (act w z) := by
  induction v with
  | nil => rfl
  | cons g v ih => simp only [List.cons_append,act,ih]

theorem adj_action (w : List BSDPeriodMatrices.Op) (z : ℂ) :
    act w (1-act (w.reverse.map BSDPeriodMatrices.Op.transpose) z)=1-z := by
  induction w generalizing z with
  | nil => simp [act]
  | cons g w ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,act_append,act,ih]
    cases g <;> simp only [BSDPeriodMatrices.Op.transpose,Op.act] <;>
      ring_nf <;> simp [I_sq] <;> ring

end
end BSDCuspAction

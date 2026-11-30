import BSDPrimeFamilyExtension

/-! Exact evaluation of rational cusp values for the conductor-32 Fourier primitive,
using the quarter translation and Fricke inversion proved by rorcores. -/

namespace BSDExplicitCusps
open OMABL Complex Filter
open scoped Topology

inductive Move where | plus | minus | fricke
deriving Inhabited

structure Cusp where
  point : ℚ
  re : ℤ
  im : ℤ
deriving Inhabited

def step (op : Move) (s : Cusp) : Cusp :=
  match op with
  | .plus => ⟨s.point + 1/4,-s.im,s.re⟩
  | .minus => ⟨s.point - 1/4,s.im,-s.re⟩
  | .fricke => if s.point=0 then s else ⟨-1/(32*s.point),1-s.re,-s.im⟩

def atWord : List Move → Cusp
  | [] => ⟨0,1,0⟩
  | op :: rest => step op (atWord rest)

noncomputable def value (s : Cusp) : ℂ := (s.re:ℂ)+(s.im:ℂ)*I
def Good (s : Cusp) := leadB_Good leadB_c leadB_omega0 (s.point:ℝ) (value s)

private lemma step_good (op : Move) (s : Cusp) (hs : Good s) : Good (step op s) := by
  cases op with
  | plus =>
    have h := leadB_good_add_quarter leadB_c_supp hs
    unfold Good value step at *
    push_cast
    convert h using 2
    linear_combination (-(s.im:ℂ))*I_mul_I
  | minus =>
    have h := leadB_good_sub_quarter leadB_c_supp hs
    unfold Good value step at *
    push_cast
    convert h using 2
    linear_combination (s.im:ℂ)*I_mul_I
  | fricke =>
    by_cases h0 : s.point=0
    · simpa [step,h0] using hs
    · have hn : (s.point:ℝ)≠0 := by exact_mod_cast h0
      have hR : -1/(32*(s.point:ℝ))≠0 := by positivity
      have he : (-1:ℝ)/(32*(-1/(32*(s.point:ℝ))))=s.point := by field_simp
      have H := leadB_good_inv leadB_c_bound leadB_kappa_pos leadB_kappa_sq leadB_c_FE hR (by rw [he]; exact hs)
      simp only [step,h0,if_false,Good,value,Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_mul,
        Rat.cast_ofNat,Int.cast_sub,Int.cast_neg,Int.cast_one]
      convert H using 2 <;> first | rfl | (simp only [value]; ring)

theorem word_good (w : List Move) : Good (atWord w) := by
  induction w with
  | nil => simpa [Good,atWord,value] using leadB_good_zero0
  | cons op w ih => exact step_good op _ ih

end BSDExplicitCusps

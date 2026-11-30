import BSDFermatEisensteinSymbol

/-! Residues of the normalized conductor-27 cusp periods modulo three. -/
namespace BSDFermatCuspModThree
open BSDFermatThirdPeriods BSDFermatEisensteinSymbol BSDFermatCuspEvaluator
private abbrev F := ZMod 3
private abbrev V := F × F
private def red (s : State) : V := ((s.a:F)-s.c,(s.b:F)-s.c)
private def phase (v : F) : V := if v=0 then (1,0) else if v=1 then (0,1) else (-1,-1)
private def flip (v : V) : V := (1-v.1,-v.2)
private def rotate (neg : Bool) (v : V) : V := if neg then (v.2-v.1,-v.1) else (-v.2,v.1-v.2)
private def factor (large : Bool) : ℤ := if large then 3 else 1
private def residue (large : Bool) (x y : F) : V :=
  if large then flip (phase (-y/x)) else phase (x/y)
private abbrev unit (large : Bool) (x y : F) := (if large then x else y)≠0
private def sign (neg : Bool) : ℤ := if neg then -1 else 1
private def trans (neg : Bool) : Move := if neg then .minus else .plus

private theorem shift_residue : ∀ (large neg : Bool) (x y : F), unit large x y →
    rotate neg (residue large x y)=residue large (x+(sign neg:F)*(factor large:F)*y) y := by decide +kernel
private theorem flip_residue : ∀ (large : Bool) (x y : F),
    flip (residue large x y)=residue (!large) (-y) x := by decide +kernel

private def Represents (s : State) (large : Bool) (x y : ℤ) :=
  y≠0 ∧ unit large (x:F) (y:F) ∧ (3*(factor large:ℚ)*y)*s.point=x ∧ red s=residue large (x:F) (y:F)

private theorem translate_rep {s : State} {large : Bool} {x y : ℤ} (h : Represents s large x y) (neg : Bool) :
    Represents (move (trans neg) s) large (x+sign neg*factor large*y) y := by
  obtain ⟨hy,hu,hp,hr⟩ := h
  refine ⟨hy,?_,?_,?_⟩
  · cases large <;> simpa [unit,factor,show (3:F)=0 by decide] using hu
  · cases neg <;> simp only [trans,sign,Bool.false_eq_true,if_false,if_true,move] <;> push_cast <;> linear_combination hp
  · have e : red (move (trans neg) s)=rotate neg (red s) := by
      cases neg <;> apply Prod.ext <;> simp [trans,move,red,rotate]
    rw [e,hr,shift_residue _ _ _ _ hu]; push_cast; rfl

private theorem invert_rep {s : State} {large : Bool} {x y : ℤ} (h : Represents s large x y) (hn : s.point≠0) :
    Represents (move .inv s) (!large) (-y) x := by
  obtain ⟨hy,hu,hp,hr⟩ := h
  have hf : (factor large:ℚ)≠0 := by cases large <;> norm_num [factor]
  have hx : x≠0 := by
    intro hz; rw [hz,Int.cast_zero] at hp
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hf) (by exact_mod_cast hy)) hn) hp
  refine ⟨hx,?_,?_,?_⟩
  · cases large <;> simpa [unit] using hu
  · simp only [move,if_neg hn]; push_cast
    cases large <;> norm_num [factor] at hp ⊢ <;> field_simp [hn] <;> first | linear_combination 9*hp | linear_combination 3*hp
  · have e : red (move .inv s)=flip (red s) := by
      apply Prod.ext <;> simp [move,hn,red,flip] <;> ring
    rw [e,hr,flip_residue]; push_cast; rfl

private theorem represented (ms : List Move) : ∃ large x y, Represents (run ms) large x y := by
  induction ms with
  | nil => exact ⟨false,0,1,by simp [Represents,unit,factor,run,red,residue,phase]⟩
  | cons m ms ih =>
    obtain ⟨large,x,y,h⟩ := ih
    cases m with
    | plus => exact ⟨_,_,_,translate_rep h false⟩
    | minus => exact ⟨_,_,_,translate_rep h true⟩
    | inv =>
      by_cases hz : (run ms).point=0
      · exact ⟨large,x,y,by simpa only [run,move,if_pos hz] using h⟩
      · exact ⟨_,_,_,invert_rep h hz⟩

/-- At any cusp representable with denominator prime to three, the two Eisenstein
coordinates are congruent to one and zero, respectively. -/
theorem coordinates (a b : ℤ) (hb : (b:ZMod 3)≠0) :
    ((cusp ((a:ℚ)/b)).re : ZMod 3)=1 ∧ ((cusp ((a:ℚ)/b)).im : ZMod 3)=0 := by
  let r : ℚ := (a:ℚ)/b
  obtain ⟨ms,hr⟩ : ∃ ms, run ms=evaluate r := ⟨_,rfl⟩
  obtain ⟨large,x,y,hy,hu,hp,he⟩ := represented ms
  rw [hr,point] at hp
  have hb0 : b≠0 := fun h ↦ hb (by simp [h])
  dsimp [r] at hp; field_simp [show (b:ℚ)≠0 by exact_mod_cast hb0] at hp
  have hi : 3*factor large*y*a=b*x := by exact_mod_cast hp
  have hm := congrArg (Int.cast : ℤ → F) hi
  push_cast at hm; rw [show (3:F)=0 by decide] at hm; simp only [zero_mul] at hm
  have hx : (x:F)=0 := (mul_eq_zero.mp hm.symm).resolve_left hb
  cases large with
  | true => exact (hu hx).elim
  | false =>
    rw [hr,hx] at he
    simp [residue,phase] at he
    have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he
    simpa [cusp,red,r] using And.intro h1 h2

end BSDFermatCuspModThree

import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Exact cancellation of the quadratic twist by −31 in the level 27 modular-symbol space.
The certificate gives equivalent oriented modular edges. Its boundary is the twisted cusp sum. -/
namespace BSDFermatMinus31Symbols

abbrev Cusp := WithTop ℚ

def cusp (x y : ℤ) : Cusp := if y=0 then ⊤ else ↑((x:ℚ)/(y:ℚ))

/-- Invariance of cusp differences under integral matrices of determinant one in Γ₀(27). -/
def Invariant (P : Cusp → ℂ) : Prop := ∀ a b c d : ℤ, a*d-b*c=1 → 27∣c →
    ∀ x y u v : ℤ, P (cusp (a*x+b*y) (c*x+d*y)) - P (cusp (a*u+b*v) (c*u+d*v)) =
      P (cusp x y) - P (cusp u v)

private structure Frame where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def Frame.src (g : Frame) := cusp g.a g.c
private def Frame.dst (g : Frame) := cusp g.b g.d
private def Frame.det (g : Frame) := g.a*g.d-g.b*g.c
private def Frame.edge (g : Frame) (P : Cusp → ℂ) := P g.src-P g.dst

private theorem same_edge {P : Cusp → ℂ} (hP : Invariant P) {g h : Frame}
    (hg : g.det=1) (hh : h.det=1) (hc : 27 ∣ g.c*h.d-g.d*h.c) : g.edge P=h.edge P := by
  unfold Frame.det at hg hh
  have e := hP (g.a*h.d-g.b*h.c) (g.b*h.a-g.a*h.b) (g.c*h.d-g.d*h.c) (g.d*h.a-g.c*h.b)
    (by linear_combination (h.a*h.d-h.b*h.c)*hg + hh) hc h.a h.c h.b h.d
  unfold Frame.edge Frame.src Frame.dst
  convert e using 5 <;> first | linear_combination -g.a*hh | linear_combination -g.b*hh |
    linear_combination -g.c*hh | linear_combination -g.d*hh

private abbrev Term := ℤ × Cusp
private abbrev Move := ℤ × Frame × Frame
private def terms (m : Move) : List Term :=
  [(m.1,m.2.1.src),(-m.1,m.2.1.dst),(-m.1,m.2.2.src),(m.1,m.2.2.dst)]
private def valid (m : Move) : Bool := decide (m.2.1.det=1 ∧ m.2.2.det=1 ∧ 27 ∣ m.2.1.c*m.2.2.d-m.2.1.d*m.2.2.c)
private def eval (P : Cusp → ℂ) (l : List Term) : ℂ := (l.map fun z ↦ (z.1:ℂ)*P z.2).sum
private def coeff (l : List Term) (x : Cusp) : ℤ := (l.map fun z ↦ if z.2=x then z.1 else 0).sum

private theorem eval_sum (P : Cusp → ℂ) (l : List Term) (s : Finset Cusp) (hs : ∀ z∈l, z.2∈s) :
    eval P l = ∑ x ∈ s, (coeff l x:ℂ)*P x := by
  induction l with
  | nil => simp [eval,coeff]
  | cons z l ih =>
    have hz := hs z (by simp)
    specialize ih (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
    simp only [eval,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [coeff,List.map_cons,List.sum_cons,Int.cast_add,add_mul,Finset.sum_add_distrib]
    congr 1
    simp [ite_mul,apply_ite,eq_comm,hz]

private theorem eval_append (P : Cusp → ℂ) (l r : List Term) : eval P (l++r)=eval P l+eval P r := by
  simp [eval]

private theorem moves_zero {P : Cusp → ℂ} (hP : Invariant P) (ms : List Move) (h : ms.all valid) :
    eval P (ms.flatMap terms)=0 := by
  induction ms with
  | nil => simp [eval]
  | cons m ms ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hg,hh,hc⟩ := of_decide_eq_true h.1
    rw [List.flatMap_cons,eval_append,ih h.2,add_zero]
    have he := same_edge hP hg hh hc
    simp only [terms,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_neg]
    unfold Frame.edge at he
    linear_combination (m.1:ℂ)*he

private def moves : List Move :=
  [(1,⟨0,-1,1,-31⟩,⟨0,1,-1,4⟩),
   (1,⟨0,-1,1,-15⟩,⟨-1,2,-2,3⟩),
   (1,⟨1,2,15,31⟩,⟨2,-1,3,-1⟩),
   (-1,⟨0,-1,1,-10⟩,⟨1,3,2,7⟩),
   (-1,⟨1,3,10,31⟩,⟨0,-1,1,-5⟩),
   (1,⟨0,-1,1,-7⟩,⟨3,-1,4,-1⟩),
   (1,⟨1,1,7,8⟩,⟨-2,1,-5,2⟩),
   (1,⟨1,-4,8,-31⟩,⟨1,-1,2,-1⟩),
   (1,⟨0,-1,1,-6⟩,⟨-3,2,-5,3⟩),
   (1,⟨1,5,6,31⟩,⟨2,1,3,2⟩),
   (-1,⟨1,6,5,31⟩,⟨1,3,2,7⟩),
   (1,⟨0,-1,1,-4⟩,⟨0,1,-1,4⟩),
   (1,⟨1,2,4,9⟩,⟨1,-2,5,-9⟩),
   (1,⟨2,-7,9,-31⟩,⟨-2,-1,-9,-5⟩),
   (1,⟨1,1,3,4⟩,⟨1,-2,3,-5⟩),
   (1,⟨1,-8,4,-31⟩,⟨0,-1,1,-1⟩),
   (1,⟨1,2,3,7⟩,⟨-1,1,-3,2⟩),
   (1,⟨2,-9,7,-31⟩,⟨1,-3,2,-5⟩),
   (1,⟨1,10,3,31⟩,⟨1,-2,3,-5⟩),
   (-3,⟨0,-1,1,-2⟩,⟨0,1,-1,2⟩),
   (-1,⟨1,-5,3,-14⟩,⟨1,-2,3,-5⟩),
   (-1,⟨5,11,14,31⟩,⟨1,1,4,5⟩),
   (-1,⟨2,5,5,13⟩,⟨1,1,4,5⟩),
   (-1,⟨5,-12,13,-31⟩,⟨1,1,4,5⟩),
   (-1,⟨3,5,7,12⟩,⟨-3,2,-5,3⟩),
   (-1,⟨5,-13,12,-31⟩,⟨2,-1,3,-1⟩),
   (1,⟨1,4,2,9⟩,⟨3,-4,7,-9⟩),
   (1,⟨4,-5,9,-11⟩,⟨-4,-3,-9,-7⟩),
   (1,⟨5,14,11,31⟩,⟨3,-1,4,-1⟩),
   (-1,⟨1,15,2,31⟩,⟨-1,-1,-1,-2⟩),
   (3,⟨1,1,1,2⟩,⟨-1,-1,-1,-2⟩),
   (1,⟨1,-16,2,-31⟩,⟨0,1,-1,2⟩),
   (-1,⟨1,-5,2,-9⟩,⟨1,-2,5,-9⟩),
   (-1,⟨5,6,9,11⟩,⟨-2,-1,-9,-5⟩),
   (-1,⟨6,-17,11,-31⟩,⟨1,0,4,1⟩),
   (1,⟨3,4,5,7⟩,⟨0,1,-1,4⟩),
   (1,⟨4,-7,7,-12⟩,⟨1,-1,4,-3⟩),
   (1,⟨7,18,12,31⟩,⟨-1,0,-3,-1⟩),
   (2,⟨1,-2,2,-3⟩,⟨-1,2,-2,3⟩),
   (11,⟨2,3,3,5⟩,⟨-2,3,-3,4⟩),
   (1,⟨3,-8,5,-13⟩,⟨-3,1,-7,2⟩),
   (1,⟨8,19,13,31⟩,⟨-3,1,-7,2⟩),
   (1,⟨2,9,3,14⟩,⟨-2,3,-3,4⟩),
   (1,⟨9,-20,14,-31⟩,⟨-3,1,-7,2⟩),
   (-3,⟨1,2,1,3⟩,⟨-1,-2,-1,-3⟩),
   (-1,⟨2,-21,3,-31⟩,⟨-2,3,-3,4⟩),
   (-1,⟨2,-5,3,-7⟩,⟨2,1,3,2⟩),
   (-1,⟨5,22,7,31⟩,⟨1,2,2,5⟩),
   (-1,⟨2,-3,3,-4⟩,⟨-2,3,-3,4⟩),
   (-1,⟨3,23,4,31⟩,⟨-1,0,-1,-1⟩),
   (-1,⟨1,3,1,4⟩,⟨2,-3,5,-7⟩),
   (-1,⟨3,-7,4,-9⟩,⟨3,-4,7,-9⟩),
   (-1,⟨7,24,9,31⟩,⟨-4,-3,-9,-7⟩),
   (1,⟨1,4,1,5⟩,⟨-2,1,-5,2⟩),
   (1,⟨4,-25,5,-31⟩,⟨-1,1,-5,4⟩),
   (-1,⟨1,5,1,6⟩,⟨1,-1,4,-3⟩),
   (-1,⟨5,-26,6,-31⟩,⟨-1,1,-3,2⟩),
   (-1,⟨1,6,1,7⟩,⟨1,0,4,1⟩),
   (-1,⟨6,-7,7,-8⟩,⟨0,-1,1,-5⟩),
   (-1,⟨7,27,8,31⟩,⟨1,0,2,1⟩),
   (1,⟨1,9,1,10⟩,⟨-1,1,-5,4⟩),
   (1,⟨9,-28,10,-31⟩,⟨-2,1,-5,2⟩),
   (-1,⟨1,14,1,15⟩,⟨1,1,2,3⟩),
   (-1,⟨14,-29,15,-31⟩,⟨-1,0,-3,-1⟩),
   (-1,⟨1,30,1,31⟩,⟨2,-3,5,-7⟩),
   (-11,⟨-1,1,-1,0⟩,⟨0,-1,1,0⟩),
   (10,⟨-1,-1,-3,-4⟩,⟨1,-2,3,-5⟩),
   (8,⟨-3,-1,-5,-2⟩,⟨0,-1,1,-5⟩),
   (8,⟨-1,-3,-1,-4⟩,⟨2,-3,5,-7⟩)]

private def twist : List Term := List.ofFn fun a : Fin 31 ↦ (jacobiSym (a:ℕ) 31,cusp (a:ℕ) 31)
private def boundary := twist ++ moves.flatMap terms

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
private theorem cancels : boundary.all (fun z ↦ decide (coeff boundary z.2=0)) := by decide +kernel

/-- The quadratic character sum of the cusp values at denominator 31 vanishes exactly. -/
theorem twisted_cusp_sum {P : Cusp → ℂ} (hP : Invariant P) :
    ∑ a : Fin 31, (jacobiSym (a:ℕ) 31:ℂ)*P (cusp (a:ℕ) 31) = 0 := by
  have h := eval_sum P boundary (boundary.map Prod.snd).toFinset (by intro z hz; simp [List.mem_map_of_mem hz])
  have hb : eval P boundary=0 := h.trans (Finset.sum_eq_zero (by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    simp [of_decide_eq_true ((List.all_eq_true.mp cancels) z hz)]))
  rw [boundary,eval_append,moves_zero hP moves (by decide +kernel),add_zero] at hb
  simpa only [eval,twist,List.map_ofFn,Function.comp_apply,List.sum_ofFn] using hb

end BSDFermatMinus31Symbols

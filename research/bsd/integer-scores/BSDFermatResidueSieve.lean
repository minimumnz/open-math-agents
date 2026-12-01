import BSDFermatSplitTable
import BSDPureCubicSquareFactor

/-! Necessary quadratic-residue tests for the two-descent classes of a
squarefree odd twist. -/
namespace BSDFermatResidueSieve
open BSDFermatSplitTable BSDPureCubicSquareFactor BSDPureCubicEvaluation
open BSDPureCubicField BSDPureCubicIntegers BSDPureCubicIdealParity BSDPureCubicUnits

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Row (A : ι → Table) := ((t : ι) → Fin ((A t).width+1)) × Bool × Bool

def mass (p : ι → ℕ) {A : ι → Table} (h : Row A) := ∏ t, weight (p t) (h.1 t)

noncomputable def factors (A : ι → Table) (h : Row A) : R := ∏ t, ((A t).gen (h.1 t)).elem
noncomputable def representative (p : ι → ℕ) (A : ι → Table) (h : Row A) : R :=
  (mass p h:R)*factors A h*unitFactor h.2.1 h.2.2

def multiplier {q : ℕ} (A : ι → Table) (h : Row A) (r : ZMod q) :=
  (∏ t, ((A t).gen (h.1 t)).atRoot r)*
    ((if h.2.1 then -1 else 1)*(if h.2.2 then r-1 else 1))

/-- Binary powering makes the Euler test practical during kernel reduction. -/
theorem binary_power {q : ℕ} (u : ZMod q) (n : ℕ) : npowBinRec n u=u^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

def localTest (D : ℤ) (g q : ℕ) (A : ι → Table) (h : Row A) (t : ι) (j : Fin ((A t).width+1)) : Prop :=
  let i := h.1 t
  let r : ZMod q := (A t).root j
  let r₀ : ZMod q := (A t).root i
  let l : ZMod q := if i=0 then (g:ZMod q) else 2*((D/(g:ℤ):ℤ):ZMod q)*(r-r₀)
  let u := multiplier A h r*l
  j=0 ∨ (i≠0 ∧ r=r₀) ∨ u=0 ∨ npowBinRec (q/2) u=1

instance (D : ℤ) (g q : ℕ) (A : ι → Table) (h : Row A) (t : ι) (j : Fin ((A t).width+1)) :
    Decidable (localTest D g q A h t j) := by unfold localTest; infer_instance

def passes (D : ℤ) (p : ι → ℕ) (A : ι → Table) (h : Row A) : Prop := h.2.1=false ∧ ∀ t : ι, ∀ j,
  localTest D (mass p h) (p t) A h t j

instance (D : ℤ) (p : ι → ℕ) (A : ι → Table) (h : Row A) : Decidable (passes D p A h) := by
  unfold passes; infer_instance

def rows (D : ℤ) (p : ι → ℕ) (A : ι → Table) := Finset.univ.filter (passes D p A)

private theorem residue_square {p : ℕ} [Fact p.Prime] {u : ZMod p} (h : IsSquare u) :
    u=0 ∨ npowBinRec (p/2) u=1 := by
  rw [binary_power]
  exact (eq_or_ne u 0).imp_right fun ne ↦ (ZMod.euler_criterion p ne).mp h

omit [DecidableEq ι] in
private theorem at_root {p : ℕ} {r : ZMod p} (hr : r^3=2) (A : ι → Table) (h : Row A) {w : R}
    {k s : ℤ} (eqn : element k s 0=factors A h*unitFactor h.2.1 h.2.2*w^2) :
    (k:ZMod p)+s*r=multiplier A h r*(reduction r hr w)^2 := by
  have H := congrArg (reduction r hr) eqn
  rw [reduce_linear] at H
  cases n : h.2.1 <;> cases e : h.2.2 <;>
    simpa [multiplier,factors,unitFactor,n,e,reduce_elem,epsilon,reduce_root] using H

omit [DecidableEq ι] in
theorem local_sound {p : ℕ} [hp : Fact p.Prime] {D k s m y : ℤ} {n g : ℕ}
    {A : ι → Table} (t : ι) (acc : Accurate p (A t)) (hp2 : p≠2) (h : Row A) (j : Fin ((A t).width+1))
    (dp : (p:ℤ)∣D) (picks : h.1 t≠0 ↔ p∣g) (prim : Primitive k s)
    (mval : m=(g:ℤ)*k) (sval : s=2*(D/(g:ℤ))*n^2) (gs : (g:ℤ)*s=2*D*n^2)
    (curve : y^2=m^3+2*(2*D*(n:ℤ)^2)^3)
    (zero : h.1 t≠0 → (k:ZMod p)+s*((A t).root (h.1 t):ZMod p)=0) {w : R}
    (eqn : element k s 0=factors A h*unitFactor h.2.1 h.2.2*w^2) :
    localTest D g p A h t j := by
  by_cases hj : j=0
  · exact Or.inl hj
  apply Or.inr
  let r : ZMod p := (A t).root j
  let r₀ : ZMod p := (A t).root (h.1 t)
  let u := multiplier A h r
  let W := reduction r (acc.cube j hj) w
  have ev : (k:ZMod p)+s*r=u*W^2 := at_root (acc.cube j hj) A h eqn
  have d0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dp
  by_cases hi : h.1 t=0
  · apply Or.inr
    simp only [hi,if_true]
    apply residue_square
    have g0 : (g:ZMod p)≠0 := fun E ↦ (picks.mpr ((ZMod.natCast_eq_zero_iff ..).mp E)) hi
    have hh := congrArg (fun z : ℤ ↦ (z:ZMod p)) gs
    push_cast at hh
    rw [d0] at hh
    have s0 : (s:ZMod p)=0 := (mul_eq_zero.mp (by simpa using hh)).resolve_left g0
    have k0 := (prim p hp.out hp2).resolve_right (not_not_intro s0)
    rw [s0,zero_mul,add_zero] at ev
    have w0 : W≠0 := by intro e; simp [e] at ev; exact k0 ev
    have mm := congrArg (fun z : ℤ ↦ (z:ZMod p)) mval
    have yy := congrArg (fun z : ℤ ↦ (z:ZMod p)) curve
    push_cast at mm yy
    simp [d0] at yy
    have mn : (m:ZMod p)≠0 := mm ▸ mul_ne_zero g0 k0
    refine ⟨(y:ZMod p)/(m*W),?_⟩
    change u*(g:ZMod p)=_
    field_simp [mn,w0]
    linear_combination -yy - (m:ZMod p)^2*(mm+(g:ZMod p)*ev)
  · by_cases er : r=r₀
    · exact Or.inl ⟨hi,er⟩
    apply Or.inr
    simp only [if_neg hi]
    apply residue_square
    have sn := congrArg (fun z : ℤ ↦ (z:ZMod p)) sval
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at sn
    have zr := zero hi
    change (k:ZMod p)+s*r₀=0 at zr
    have n0 : (n:ZMod p)≠0 := by
      intro e; simp [e] at sn; rw [sn,zero_mul,add_zero] at zr
      exact (prim p hp.out hp2).elim (· zr) (· sn)
    let L : ZMod p := 2*((D/(g:ℤ):ℤ):ZMod p)*(r-r₀)
    have eq : L*(n:ZMod p)^2=u*W^2 := by dsimp [L]; linear_combination ev-zr-(r-r₀)*sn
    refine ⟨u*W/(n:ZMod p),?_⟩
    change u*L=_
    field_simp [n0]
    linear_combination u*eq

end BSDFermatResidueSieve

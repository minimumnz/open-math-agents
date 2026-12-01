import BSDFermatTwistParity
import BSDMordellRankFamily
import Mathlib.NumberTheory.PrimesCongruentOne

/-! A polynomial family of quadratic twists of the Fermat curve with
nontrivial three-isogeny descent witnesses on both sides. -/
namespace BSDFermatPolynomialTwists
open BSDMordellScaling BSDMordellRankWitness BSDFermatTwistParity

def s {R : Type*} [CommRing R] (v : R) := 12*v-1
def F {R : Type*} [CommRing R] (v : R) := (s v^3+243*v^3)^3-2*243^3*v^9
def D {R : Type*} [CommRing R] (v : R) := 2*v*F v
def factor {R : Type*} [CommRing R] (v : R) := 9*s v*v
def B {R : Type*} [CommRing R] (v : R) := 16*(factor v^2*D v)^3

private def x {R : Type*} [CommRing R] (v : R) := 36*v^2*F v*(s v^3-243*v^3)
private def X {R : Type*} [CommRing R] (v : R) := 4*s v^2*F v*(s v^3+243*v^3)

private theorem points (v : ℤ) :
    (216*v^3*F v^2)^2=x v^3+B v ∧ (8*s v^3*F v^2)^2=X v^3-27*B v := by
  unfold x X B factor D F
  constructor <;> ring

theorem F_pos {v : ℤ} (hv : 0<v) : 0<F v := by
  have hs : 11*v≤ s v := by unfold s; omega
  have e := pow_le_pow_left₀ (by positivity : 0≤11*v) hs 3
  have base : 486*v^3≤ s v^3+243*v^3 := by nlinarith only [e,pow_nonneg hv.le 3]
  have big := pow_le_pow_left₀ (by positivity : 0≤486*v^3) base 3
  unfold F
  nlinarith only [big,pow_pos hv 9]

/-- The two polynomial points give rational rank at least two on the twist D(v). -/
theorem rank_ge_two {v : ℕ} (hv : 0<v) (h7 : v ≡ 1 [MOD 7]) (h13 : v ≡ 1 [MOD 13]) :
    2 ≤ Module.finrank ℤ (E (D (v:ℤ))).Point := by
  have eq7 : (v:ZMod 7)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h7
  have eq13 : (v:ZMod 13)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h13
  have b7 : ((B (v:ℤ):ℤ):ZMod 7)=2 := by unfold B factor D F s; push_cast; rw [eq7]; decide
  have b13 : ((B (v:ℤ):ℤ):ZMod 13)=11 := by unfold B factor D F s; push_cast; rw [eq13]; decide
  have x7 : ((x (v:ℤ):ℤ):ZMod 7)=3 := by unfold x F s; push_cast; rw [eq7]; decide
  have X7 : ((X (v:ℤ):ℤ):ZMod 7)=6 := by unfold X F s; push_cast; rw [eq7]; decide
  have vpos : (0:ℤ)<v := by exact_mod_cast hv
  have sp : 0<s (v:ℤ) := by unfold s; omega
  have fp : 0<factor (v:ℤ) := by unfold factor; positivity
  have dp : 0<D (v:ℤ) := by unfold D; exact mul_pos (by positivity) (F_pos vpos)
  have bp : 0<B (v:ℤ) := by unfold B; positivity
  let := elliptic (b:=((B (v:ℤ):ℤ):ℚ)) (by exact_mod_cast bp.ne')
  have eq := scale (b:=((16*D (v:ℤ)^3:ℤ):ℚ)) (c:=((B (v:ℤ):ℤ):ℚ)) (u:=((factor (v:ℤ):ℤ):ℚ))
    (by exact_mod_cast fp.ne') (by unfold B; push_cast; ring)
  change 2 ≤ Module.finrank ℤ (curve ((16*D (v:ℤ)^3:ℤ):ℚ)).toAffine.Point
  rw [eq.toIntLinearEquiv.finrank_eq]
  apply integral_rank_two (b:=B (v:ℤ)) (x:=x (v:ℤ)) (X:=X (v:ℤ))
    (y:=216*(v:ℤ)^3*F (v:ℤ)^2) (Y:=8*s (v:ℤ)^3*F (v:ℤ)^2) (p:=7) (q:=7)
  · apply BSDMordellRankFamily.nonsquare (q:=13); rw [b13]; decide
  · have hh : ¬IsSquare (((-27*B (v:ℤ)):ℤ):ℚ) := by
      apply BSDMordellRankFamily.nonsquare (q:=13); push_cast; rw [b13]; decide
    simpa using hh
  · exact (points _).1
  · simpa only [sub_eq_add_neg,neg_mul] using (points (v:ℤ)).2
  · rw [b7,x7]; decide
  · rw [b7,X7]; decide

/-- Every prime of the cofactor away from 3v supplies both a cube root
of two and a prescribed cubic residue of that root. -/
theorem cofactor_residues {v : ℤ} {q : ℕ} [hq : Fact q.Prime] (hq3 : q≠3)
    (hv : ¬(q:ℤ)∣v) (hf : (q:ℤ)∣F v) : ∃ z w : ZMod q, z^3=2 ∧ w^3=9*(z-1) := by
  have h3 : (3:ZMod q)≠0 := by
    change ((3:ℕ):ZMod q)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h; exact hq3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd q h).resolve_left hq.out.ne_one)
  have h243 : (243:ZMod q)≠0 := by
    rw [show (243:ZMod q)=3^5 by norm_num]; exact pow_ne_zero 5 h3
  have v0 : (v:ZMod q)≠0 := fun he ↦ hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf
  unfold F at h; push_cast at h
  refine ⟨(((s v:ℤ):ZMod q)^3+243*(v:ZMod q)^3)/(243*(v:ZMod q)^3),
    ((s v:ℤ):ZMod q)/(3*(v:ZMod q)),?_,?_⟩
  · rw [div_pow,div_eq_iff (pow_ne_zero 3 (mul_ne_zero h243 (pow_ne_zero 3 v0)))]
    linear_combination h
  · field_simp [h3,h243,v0]
    ring

/-- The fresh prime occurs to odd order in the twisting parameter. -/
theorem valuation {p : ℕ} [hp : Fact p.Prime] (h : 2<p) :
    padicValRat p ((D (p:ℤ):ℤ):ℚ)=1 := by
  have eq : ((2*F (p:ℤ):ℤ):ZMod p) = -2 := by
    unfold F s; push_cast; simp; ring
  have ne : (-2:ZMod p)≠0 := neg_ne_zero.mpr (by
    change ((2:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h)
  have nd : ¬(p:ℤ)∣2*F (p:ℤ) := fun dvd ↦ ne (eq ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd)
  have nz : 2*F (p:ℤ)≠0 := fun z ↦ nd (z ▸ dvd_zero _)
  rw [show D (p:ℤ)=(p:ℤ)*(2*F (p:ℤ)) by unfold D; ring,Int.cast_mul,Int.cast_natCast,
    padicValRat.mul (by exact_mod_cast hp.out.ne_zero) (by exact_mod_cast nz),padicValRat.self hp.out.one_lt,
    padicValRat.of_int,padicValInt.eq_zero_of_not_dvd nd]
  norm_num

end BSDFermatPolynomialTwists

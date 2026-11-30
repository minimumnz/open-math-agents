import BSDMordellRankWitness
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! A one-parameter family of Mordell curves with rational rank at least two,
using a nontrivial three-descent class on each of the partner curves. -/
namespace BSDMordellRankFamily
open BSDMordellScaling BSDMordellRankWitness
def d {R : Type*} [CommRing R] (t : R) := t^2+27
def a {R : Type*} [CommRing R] (t : R) := 4*t^2-36*t-108
def v {R : Type*} [CommRing R] (t : R) := 18*d t-t*(36*t+216)
def b {R : Type*} [CommRing R] (t : R) := (a t^2-d t^2)*d t^4

theorem factor {R : Type*} [CommRing R] (t : R) :
    b t=3*(t-15)*(t+3)*(5*t+9)*(t-9)*d t^4 := by unfold b a d; ring

private theorem nonsquare {n : ℤ} {q : ℕ} [NeZero q] (h : ∀ x : ZMod q, x^2≠(n:ZMod q)) :
    ¬IsSquare (n:ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨x,hx⟩
  apply h x
  rw [hx,Int.cast_mul,pow_two]

theorem rank_ge_two (k : ℤ) : 2≤Module.finrank ℤ (curve ((b (175*k):ℤ):ℚ)).toAffine.Point := by
  let t := 175*k
  have h7 : (t:ZMod 7)=0 := by dsimp [t]; push_cast; rw [show (175:ZMod 7)=0 by decide,zero_mul]
  have h25 : (t:ZMod 25)=0 := by dsimp [t]; push_cast; rw [show (175:ZMod 25)=0 by decide,zero_mul]
  have hb7 : ((b t:ℤ):ZMod 7)=1 := by unfold b a d; push_cast; rw [h7]; decide
  have hx7 : (((d t)^2:ℤ):ZMod 7)=1 := by unfold d; push_cast; rw [h7]; decide
  have hX7 : (((9*(d t)^2):ℤ):ZMod 7)=2 := by unfold d; push_cast; rw [h7]; decide
  have hb25 : ((b t:ℤ):ZMod 25)=10 := by unfold b a d; push_cast; rw [h25]; decide
  apply integral_rank_two (b:=b t) (x:=(d t)^2) (y:=a t*d t^2) (X:=9*d t^2) (Y:=v t*d t^2) (p:=7) (q:=7)
  · apply nonsquare (q:=25); rw [hb25]; decide
  · have e : ¬IsSquare (((-27*b t):ℤ):ℚ) := by
      apply nonsquare (q:=25); push_cast; rw [hb25]; decide
    simpa using e
  · unfold b; ring
  · unfold b v a d; ring
  · rw [hb7,hx7]; decide
  · rw [hb7,hX7]; decide


private def remFactor {R : Type*} [CommRing R] (t : R) := 3*(t+3)*(5*t+9)*(t-9)*d t^4
private theorem split_factor (t : ℤ) : b t=(t-15)*remFactor t := by rw [factor]; unfold remFactor; ring

private theorem large_prime {p : ℕ} [hp : Fact p.Prime] (h175 : 175<p)
    (hrem : (remFactor (15:ℤ)).natAbs<p) :
    ∃ k : ℕ, padicValRat p ((b (175*(k:ℤ)):ℤ):ℚ)=1 := by
  have h175' : 175<(p:ℤ) := by exact_mod_cast h175
  have hden : (175:ZMod p)≠0 := by
    change ((175:ℕ):ZMod p)≠0
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) h175
  let k := ((15:ZMod p)/175).val
  let t : ℤ := 175*(k:ℤ)
  have hk : k<p := ZMod.val_lt _
  have hki : (k:ℤ)<(p:ℤ) := by exact_mod_cast hk
  have ht : (t:ZMod p)=15 := by
    dsimp [t,k]; push_cast; rw [ZMod.natCast_zmod_val]
    field_simp [hden]
  have ht0 : t-15≠0 := by dsimp [t]; omega
  have pd : (p:ℤ) ∣ t-15 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; rw [ht,sub_self]
  have ps : ¬(p:ℤ)^2 ∣ t-15 := by
    rintro ⟨w,hw⟩
    have hpp : (0:ℤ)<(p:ℤ)^2 := by positivity
    have htlt : t-15<(p:ℤ)^2 := by dsimp [t]; nlinarith [mul_pos (sub_pos.mpr h175') (show 0<(p:ℤ) by omega)]
    have htgt : -((p:ℤ)^2)<t-15 := by dsimp [t]; nlinarith [sq_nonneg ((p:ℤ)-1)]
    rcases lt_trichotomy w 0 with h|h|h
    · have h' : w≤ -1 := by omega
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpp.le (show w+1≤0 by omega)]
    · exact ht0 (by rw [hw,h,mul_zero])
    · nlinarith [mul_nonneg hpp.le (show 0≤w-1 by omega)]
  have h1 : padicValInt p (t-15)=1 := by
    have lo := (padicValInt_dvd_iff (p:=p) 1 (t-15)).mp (by simpa using pd)
    have hi := mt (padicValInt_dvd_iff (p:=p) 2 (t-15)).mpr ps
    omega
  have hr : ¬(p:ℤ)∣remFactor t := by
    intro h
    have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    have eq : ((remFactor t:ℤ):ZMod p)=((remFactor (15:ℤ):ℤ):ZMod p) := by
      unfold remFactor d; push_cast; rw [ht]; ring
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq ▸ hm)
    have hnat : p ∣ (remFactor (15:ℤ)).natAbs := (Int.ofNat_dvd_left).mp hd
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<(remFactor (15:ℤ)).natAbs) hrem) hnat
  have hn : remFactor t≠0 := fun h ↦ hr (h ▸ dvd_zero _)
  refine ⟨k,?_⟩
  change padicValRat p ((b t:ℤ):ℚ)=1
  rw [split_factor,Int.cast_mul,padicValRat.mul (by exact_mod_cast ht0) (by exact_mod_cast hn),
    padicValRat.of_int,padicValRat.of_int,h1,padicValInt.eq_zero_of_not_dvd hr]
  norm_num

/-- Every finite set of integral coefficients misses the rational sixth-power
class of some member of the family. Thus the rank lower bound holds in
infinitely many distinct rational twist classes. -/
theorem escapes (S : Finset ℤ) : ∃ k : ℕ, ∀ c∈S, ∀ u : ℚ, ((b (175*(k:ℤ)):ℤ):ℚ)≠u^6*c := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (176+(remFactor (15:ℤ)).natAbs+∑ c∈S,c.natAbs)
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨k,hk⟩ := large_prime (p:=p) (by omega) (by omega)
  refine ⟨k,?_⟩
  intro c hc u he
  have hval : padicValRat p (u^6*c)=1 := he ▸ hk
  by_cases h0 : c=0
  · simp [h0] at hval
  by_cases hu : u=0
  · simp [hu] at hval
  have hl : c.natAbs≤∑ x∈S,x.natAbs := Finset.single_le_sum (fun i _ ↦ Nat.zero_le i.natAbs) hc
  have hdiv : ¬(p:ℤ)∣c := fun h ↦ (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr h0) (by omega)) (Int.ofNat_dvd_left.mp h)
  rw [padicValRat.mul (pow_ne_zero 6 hu) (by exact_mod_cast h0),padicValRat.pow,padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd hdiv] at hval
  norm_num at hval
  omega


/-- Every finite list of rational Mordell models misses a rational isomorphism
class in this family of curves of rank at least two. -/
theorem distinct_models (S : Finset ℚ) : ∃ k : ℕ,
    2≤Module.finrank ℤ (curve ((b (175*(k:ℤ)):ℤ):ℚ)).toAffine.Point ∧
    ∀ c∈S, ∀ W : WeierstrassCurve.VariableChange ℚ,
      W • curve c ≠ curve ((b (175*(k:ℤ)):ℤ):ℚ) := by
  let integral (q : ℚ) : ℤ := q.num*(q.den:ℤ)^5
  obtain ⟨k,hk⟩ := escapes (S.image integral)
  refine ⟨k,rank_ge_two k,?_⟩
  intro c hc W h
  have eq := congrArg WeierstrassCurve.c₆ h
  rw [WeierstrassCurve.variableChange_c₆] at eq
  have he : ((b (175*(k:ℤ)):ℤ):ℚ)=((W.u⁻¹:ℚˣ):ℚ)^6*c := by
    simp [curve,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆] at eq
    rw [Units.val_inv_eq_inv_val,inv_pow]; linarith only [eq]
  have hd : (c.den:ℚ)≠0 := by exact_mod_cast c.den_ne_zero
  have hi : (integral c:ℚ)=(c.den:ℚ)^6*c := by
    dsimp [integral]; push_cast; rw [←Rat.mul_den_eq_num]; ring
  apply hk _ (Finset.mem_image_of_mem _ hc) (((W.u⁻¹:ℚˣ):ℚ)/c.den)
  rw [he,hi]; field_simp [hd]

end BSDMordellRankFamily

import BSDCoordinateHasse
import BSDLevel92Away

/-! An explicit identity over the integer theta series suffices to identify
the proposed differential modulo every odd good prime of y² = x³ − x + 1. -/
namespace BSDLevel92Coordinate
open PowerSeries BSDOddThetaCoefficients BSDRankZeroIsogenyClass BSDLevel92Theta BSDBinaryDissection
open scoped PowerSeries
noncomputable section

/-- Half the sum of the two binary series at q². -/
def numerator : ℤ⟦X⟧ := mk fun n ↦ (r (twice V) n+r (twice U) n)/2
/-- Half their difference divided by q². -/
def denominator : ℤ⟦X⟧ := mk fun n ↦ (r (twice V) (n+2)-r (twice U) (n+2))/2
/-- The level-92 candidate divided by q. -/
def differential : ℤ⟦X⟧ := mk fun n ↦ coefficient (n+1)

def Identity : Prop :=
  let N := numerator
  let B := denominator
  (2*N*B-X*(B*derivative ℤ N-N*derivative ℤ B))^2 =
    4*differential^2*B*(N^3-N*B^2*X^4+B^3*X^6)

/-- The cleared identity is the equation verified by the integer computation,
with the common q-powers and constant factors removed. -/
theorem raw_identity_iff :
    (let N := 2*numerator
     let D := 2*X^2*denominator
     let F := X*differential
     (D*(X*derivative ℤ N)-N*(X*derivative ℤ D))^2 =
       4*F^2*D*(N^3-N*D^2+D^3)) ↔ Identity := by
  let N := numerator
  let B := denominator
  let F := differential
  let a := (2*N*B-X*(B*derivative ℤ N-N*derivative ℤ B))^2
  let b := 4*F^2*B*(N^3-N*B^2*X^4+B^3*X^6)
  have l : (2*X^2*B*(X*derivative ℤ (2*N))-(2*N)*(X*derivative ℤ (2*X^2*B)))^2=16*X^4*a := by
    dsimp only [a]; simp [Derivation.leibniz,smul_eq_mul]; ring
  have r : 4*(X*F)^2*(2*X^2*B)*((2*N)^3-(2*N)*(2*X^2*B)^2+(2*X^2*B)^3)=16*X^4*b := by dsimp only [b]; ring
  change (_ = _) ↔ a=b
  rw [l,r]; exact mul_right_inj' (mul_ne_zero (by intro e; have h := congrArg (constantCoeff (R:=ℤ)) e; norm_num [map_ofNat] at h) (pow_ne_zero 4 X_ne_zero))

private theorem constants : constantCoeff numerator=1 ∧ constantCoeff denominator=1 ∧ constantCoeff differential=1 := by
  simp only [numerator,denominator,differential,constantCoeff_mk]
  decide +kernel

private theorem change_ring (p : ℕ) (T : ℤ⟦X⟧) : map (Int.castRingHom (ZMod p)) (derivative ℤ T)
    =derivative (ZMod p) (map (Int.castRingHom (ZMod p)) T) := by
  ext n; simp [coeff_map,coeff_derivative]

private instance : (short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]; norm_num [short,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

private theorem good (p : ℕ) [Fact p.Prime] (h23 : p≠23) : (BSDShortCubicIntegers.delta (-1) 1:ZMod p)≠0 := by
    have u : (23:ZMod p)≠0 := fun e ↦ h23 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 23)).mp ((ZMod.natCast_eq_zero_iff 23 p).mp e))
    norm_num [BSDShortCubicIntegers.delta]; exact u

theorem prime_congruence (h : Identity) (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) :
    (coefficient p:ZMod p)=((short (-1) 1).LFunction p:ZMod p) := by
  let f := Int.castRingHom (ZMod p)
  let N := map f numerator
  let B := map f denominator
  let F := map f differential
  let Z := N*B⁻¹
  have cn : constantCoeff N=1 := by change f (constantCoeff numerator)=1; rw [constants.1,map_one]
  have cb : constantCoeff B=1 := by change f (constantCoeff denominator)=1; rw [constants.2.1,map_one]
  have cf : constantCoeff F=1 := by change f (constantCoeff differential)=1; rw [constants.2.2,map_one]
  have cz : constantCoeff Z=1 := by simp [Z,constantCoeff_inv,cn,cb]
  have nz : B≠0 := by intro e; rw [e,map_zero] at cb; exact zero_ne_one cb
  have n : N=Z*B := by
    dsimp [Z]; rw [mul_assoc,(inv_eq_iff_mul_eq_one (cb ▸ one_ne_zero)).mp rfl,mul_one]
  have K := congrArg (map f) h
  change (map f) ((2*numerator*denominator-X*(denominator*derivative ℤ numerator-numerator*derivative ℤ denominator))^2)=_ at K
  simp only [map_pow,map_sub,map_add,map_mul,map_ofNat,map_X,change_ring,f] at K
  change (2*N*B-X*(B*derivative (ZMod p) N-N*derivative (ZMod p) B))^2 =
    4*F^2*B*(N^3-N*B^2*X^4+B^3*X^6) at K
  have metric : (2*Z-X*derivative (ZMod p) Z)^2 =
      4*F^2*(Z^3+C ((-1:ℤ):ZMod p)*Z*X^4+C ((1:ℤ):ZMod p)*X^6) := by
    rw [n,Derivation.leibniz] at K
    simp only [smul_eq_mul] at K
    apply mul_left_cancel₀ (pow_ne_zero 4 nz)
    push_cast; simp only [map_neg,map_one,neg_one_mul,one_mul]
    linear_combination K
  have found := BSDCoordinateHasse.normalized (-1) 1 p h2 Z F cz cf metric
  have index : p-1+1=p := by have := (Fact.out : p.Prime).pos; omega
  simp only [F,differential,coeff_map,coeff_mk] at found
  rw [index] at found
  exact found.trans (BSDHasseInvariant.trace_mod (-1) 1 p h2 (good p h23)).symm

theorem exact_prime (h : Identity) (p : ℕ) [Fact p.Prime] (hp : 16<p) (h23 : p≠23)
    (small : 2*|coefficient p| < (p:ℤ)) : coefficient p=(short (-1) 1).LFunction p := by
  have cong := prime_congruence h p (by omega) h23
  let z : ZMod p := (short (-1) 1).LFunction p
  have centered : z.valMinAbs=coefficient p := (ZMod.valMinAbs_spec z _).mpr ⟨cong.symm,by
    have h1 := le_abs_self (coefficient p); have h2 := neg_le_abs (coefficient p); constructor <;> omega⟩
  have equ := BSDHasseInvariant.recover (-1) 1 p hp (good p h23)
  rw [←BSDHasseInvariant.trace_mod (-1) 1 p (by omega) (good p h23)] at equ
  exact centered.symm.trans equ.symm

end
end BSDLevel92Coordinate

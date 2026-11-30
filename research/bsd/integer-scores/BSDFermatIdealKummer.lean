import BSDFermatTwoDescent
import BSDPureCubicHalving
import BSDShortCubicKummer
import BSDMordellCubicIdeals
import BSDPureCubicIdealParity

/-! Prime ideal valuations modulo two detect the coset of a rational point
modulo doubling on odd squarefree twists of the Fermat cubic. -/
namespace BSDFermatIdealKummer
open BSDPureCubicField BSDPureCubicIntegers BSDShortCubicKummer BSDPureCubicIdealParity
open BSDMordellScaling WeierstrassCurve WeierstrassCurve.Affine
open scoped NumberField
noncomputable section

abbrev model (D : ℤ) := (curve (16*(D:ℚ)^3)).toAffine
def numerator (D : ℤ) : (model D).Point → R
  | .zero => 1
  | .some x _ _ => element x.num (2*D*x.den) 0

theorem denominator {D : ℤ} {x y : ℚ} (h : (model D).Nonsingular x y) :
    ∃ n : ℕ, n≠0 ∧ x.den=n^2 ∧ x.num.natAbs.Coprime n ∧ x*(n:ℚ)^2=x.num ∧
      y.num^2=x.num^3+2*(2*D*(n:ℤ)^2)^3 := by
  have eq := equation.mp h.1
  obtain ⟨n,hn,hx,hy,_⟩ := BSDMordellCubicIdeals.denominators (b:=16*D^3) (by exact_mod_cast eq : y^2=x^3+((16*D^3:ℤ):ℚ))
  have cop := x.reduced
  rw [hx] at cop
  have xnum : x*(n:ℚ)^2=x.num := by simpa [hx] using Rat.mul_den_eq_num x
  have ynum : y*(n:ℚ)^3=y.num := by simpa [hy] using Rat.mul_den_eq_num y
  refine ⟨n,hn.ne',hx,cop.of_dvd_right (dvd_pow_self n (by decide : 2≠0)),xnum,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast; rw [←xnum,←ynum]; linear_combination (n:ℚ)^6*eq

theorem ne {D : ℤ} (hD : D≠0) (P : (model D).Point) : numerator D P≠0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    intro e
    have h0 : element x.num (2*D*x.den) 0=element 0 0 0 := by simpa only [numerator,element,Int.cast_zero,zero_mul,add_zero] using e
    exact (mul_ne_zero (mul_ne_zero (by decide) hD) (by exact_mod_cast x.den_ne_zero)) (unique h0).2.1

private def theta (D : ℤ) : K := -(2*(D:K)*α)
private theorem irrational {D : ℤ} (hD : D≠0) (x : ℚ) : (x:K)-theta D≠0 := by
  intro h
  have H : elt x (2*D) 0=elt 0 0 0 := by simpa [elt,theta] using h
  have e := (injective H).2.1
  exact hD (by exact_mod_cast (by linarith : (D:ℚ)=0))

private theorem root_eq (D : ℤ) : (theta D)^3+(0:ℚ)*(theta D)+(16*(D:ℚ)^3:ℚ)=0 := by
  unfold theta; push_cast; linear_combination -(2*(D:K))^3*cube

private def cls {D : ℤ} (hD : D≠0) (P : (model D).Point) : Classes K :=
  proj K (Units.mk0 (numerator D P:K) (by exact_mod_cast ne hD P))

private theorem cls_eq {D : ℤ} (hD : D≠0) (P : (model D).Point) :
    cls hD P=pointClass (a:=0) (b:=16*(D:ℚ)^3) (irrational hD) P := by
  cases P with
  | zero => change proj K _=1; rw [trivial_iff]; exact ⟨1,by simp [numerator]⟩
  | some x y h =>
    obtain ⟨n,hn,hx,_,H,_⟩ := denominator h
    have hne : (n:K)≠0 := by exact_mod_cast hn
    let v := Units.mk0 (n:K) hne
    have xy := congrArg (algebraMap ℚ K) H
    simp only [map_mul,map_pow,map_natCast,map_intCast,eq_ratCast] at xy
    have e : (Units.mk0 (numerator D (.some x y h):K) (by exact_mod_cast ne hD (.some x y h)))=
        v^2*Units.mk0 ((x:K)-theta D) (irrational hD x) := by
      apply Units.ext
      change (element x.num (2*D*x.den) 0:K)=(n:K)^2*((x:K)-theta D)
      rw [coe_element,hx]; unfold elt theta; push_cast; linear_combination -xy
    change proj K _=proj K _
    rw [e,map_mul,map_pow,BSDShortCubicKummer.exponent K (proj K v),one_mul]

theorem triple {D : ℤ} (hD : D≠0) (P Q : (model D).Point) :
    ∃ w : R, numerator D P*numerator D Q*numerator D (P-Q)=w^2 := by
  let A := cls hD P
  let B := cls hD Q
  let C := cls hD (P-Q)
  have H : A=C*B := by
    dsimp [A,B,C]
    simp only [cls_eq]
    have e := BSDShortCubicKummer.add (a:=0) (b:=16*(D:ℚ)^3) (irrational hD) (root_eq D) (P-Q) Q
    exact (congrArg (fun T : (model D).Point ↦ pointClass (a:=0) (b:=16*(D:ℚ)^3) (irrational hD) T)
      (sub_add_cancel P Q)).symm.trans e
  have prod : A*B*C=1 := by rw [H,show C*B*B*C=(C*B)^2 by rw [pow_two]; ac_rfl, BSDShortCubicKummer.exponent]
  change proj K _*proj K _*proj K _=1 at prod
  rw [←map_mul,←map_mul,trivial_iff] at prod
  obtain ⟨w,hw⟩ := prod
  let z := numerator D P*numerator D Q*numerator D (P-Q)
  have eq : w^2=(z:K) := by exact hw
  have hint : _root_.IsIntegral ℤ (w^2) := eq ▸ z.property
  let W : R := ⟨w,IsIntegral.of_pow (by decide : 0<2) hint⟩
  exact ⟨W,Subtype.ext eq.symm⟩

theorem half_of_square {D : ℤ} (hD : Odd D) (hs : Squarefree D.natAbs) (P : (model D).Point)
    {J : Ideal R} (hJ : J^2=Ideal.span {numerator D P}) : ∃ Q : (model D).Point, 2 • Q=P := by
  have hd : D≠0 := fun e ↦ hs.ne_zero (by simp [e])
  cases P with
  | zero => exact ⟨0,nsmul_zero _⟩
  | some x y h =>
    obtain ⟨n,hn,hx,hc,H,e⟩ := denominator h
    have hz := ne hd (.some x y h)
    simp only [numerator,hx,Nat.cast_pow] at hz hJ
    have normsq : Algebra.norm ℤ (element x.num (2*D*n^2) 0)=y.num^2 := by rw [e,norm_int]; simp [normForm]
    obtain ⟨v,hv⟩ := BSDFermatTwoDescent.square_of_ideal hD hc hz normsq hJ
    apply BSDPureCubicHalving.half (by exact_mod_cast hd) h
    refine ⟨(v:K)/(n:K),?_⟩
    have Hv := congrArg (fun w : R ↦ (w:K)) hv
    change (element _ _ _:K)=(algebraMap R K) (v^2) at Hv
    rw [coe_element,map_pow] at Hv
    rw [div_pow,←Hv]
    apply (div_eq_iff (pow_ne_zero _ (by exact_mod_cast hn : (n:K)≠0))).mpr
    have xx := congrArg (algebraMap ℚ K) H
    simp only [map_mul,map_pow,map_natCast,map_intCast,eq_ratCast] at xx
    unfold elt; push_cast; linear_combination -xx

theorem same_coset {D : ℤ} (hD : Odd D) (hs : Squarefree D.natAbs) (P Q : (model D).Point)
    (h : ∀ A : Ideal R, BSDPureCubicIdealParity.exponent (Ideal.span {numerator D P}) A%2=
      BSDPureCubicIdealParity.exponent (Ideal.span {numerator D Q}) A%2) :
    ∃ T : (model D).Point, 2 • T=P-Q := by
  have hd : D≠0 := fun e ↦ hs.ne_zero (by simp [e])
  have nz (T : (model D).Point) : Ideal.span {numerator D T}≠0 := by simpa using ne hd T
  obtain ⟨w,hw⟩ := triple hd P Q
  have I := congrArg (fun z : R ↦ Ideal.span {z}) hw
  simp only [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow] at I
  obtain ⟨J,hJ⟩ := square_of_even (nz (P-Q)) (by
    intro A
    have e := congrArg (fun L : Ideal R ↦ BSDPureCubicIdealParity.exponent L A) I
    simp only [exponent_mul (mul_ne_zero (nz P) (nz Q)) (nz (P-Q)),exponent_mul (nz P) (nz Q),exponent_square] at e
    have H := h A
    omega)
  exact half_of_square hD hs _ hJ

end
end BSDFermatIdealKummer

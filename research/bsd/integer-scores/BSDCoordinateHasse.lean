import BSDReciprocalCubic

/-! An elliptic differential identity in a local coordinate determines the
elliptic trace modulo every odd good prime, in arbitrary normalized parameter. -/
namespace BSDCoordinateHasse
open PowerSeries
open scoped Polynomial PowerSeries
noncomputable section

private theorem two_ne (p : ℕ) [Fact p.Prime] (h2 : p≠2) : (2:ZMod p)≠0 := by
  intro e; exact h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp e))

private theorem root {K : Type*} [Field K] (two : (2:K)≠0) (Z : K⟦X⟧) (c : constantCoeff Z=1) :
    ∃ u : K⟦X⟧, constantCoeff u=1 ∧ u^2*Z=1 := by
  let I : Ideal K⟦X⟧ := Ideal.span {X}
  let P : (K⟦X⟧)[X] := Polynomial.X^2-Polynomial.C Z⁻¹
  have root0 : P.eval 1 ∈ I := by
    rw [Ideal.mem_span_singleton,X_dvd_iff]; simp [P,c,constantCoeff_inv]
  have un : IsUnit (Ideal.Quotient.mk I (P.derivative.eval 1)) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]; simpa [P,←one_add_one_eq_two] using two.isUnit
  obtain ⟨u,hu,du⟩ := HenselianRing.is_henselian (R:=K⟦X⟧) (I:=I) P
    (Polynomial.monic_X_pow_sub_C _ (by decide : 2≠0)) 1 root0 un
  rw [Ideal.mem_span_singleton,X_dvd_iff,map_sub,map_one,sub_eq_zero] at du
  have eq : u^2=Z⁻¹ := by simpa [P,Polynomial.IsRoot,sub_eq_zero] using hu
  exact ⟨u,du,(eq_inv_iff_mul_eq_one (c ▸ one_ne_zero)).mp eq⟩

theorem in_parameter (a b : ℤ) (p : ℕ) [Fact p.Prime] (h2 : p≠2)
    (u H : (ZMod p)⟦X⟧) (cu : constantCoeff u=1) (ch : constantCoeff H=1)
    (eq : H^2 * Polynomial.aeval (X*u) (BSDReciprocalCubic.reciprocal (a:ZMod p) b)=1) :
    coeff (p-1) (H*derivative (ZMod p) (X*u)) =
      ((BSDHasseInvariant.polynomial a b p)^(p/2)).coeff (p-1) := by
  let m := p/2
  let s := X*u
  let P := BSDReciprocalCubic.reciprocal (a:ZMod p) b
  let d := derivative (ZMod p) s
  have hpm : p=2*m+1 := by have ⟨k,h⟩ := (Fact.out : p.Prime).odd_of_ne_two h2; dsimp [m]; omega
  have split : H=H^p * Polynomial.aeval s (P^m) := by
    change H^2*Polynomial.aeval s P=1 at eq
    calc
      H = H*(H^2*Polynomial.aeval s P)^m := by simp [eq]
      _ = _ := by rw [mul_pow,map_pow,congrArg (fun n : ℕ ↦ H^n) hpm,pow_succ H (2*m),pow_mul H 2 m]; ring
  change coeff _ (H*d)=_
  conv_lhs => rw [split,mul_assoc]
  rw [BSDPrimeDifferential.ignore_pth_power p H _ ch,BSDPrimeDifferential.change_parameter p u cu (P^m)]
  have hm : p-1=2*m := by omega
  rw [hm]; exact BSDReciprocalCubic.coefficient (a:ZMod p) b m

/-- Z is q² times the x coordinate, and F is the proposed differential divided
by q. The squared equation is entirely inside the ordinary power-series ring. -/
theorem normalized (a b : ℤ) (p : ℕ) [Fact p.Prime] (h2 : p≠2) (Z F : (ZMod p)⟦X⟧)
    (cz : constantCoeff Z=1) (cf : constantCoeff F=1)
    (eq : (2*Z-X*derivative (ZMod p) Z)^2 =
      4*F^2*(Z^3+C (a:ZMod p)*Z*X^4+C (b:ZMod p)*X^6)) :
    coeff (p-1) F=((BSDHasseInvariant.polynomial a b p)^(p/2)).coeff (p-1) := by
  let K := ZMod p
  obtain ⟨u,cu,uz⟩ := root (two_ne p h2) Z cz
  let s := X*u
  let d := derivative K s
  let G := Polynomial.aeval s (BSDReciprocalCubic.reciprocal (a:ZMod p) b)
  have g : G=1+C (a:ZMod p)*s^4+C (b:ZMod p)*s^6 := by simp [G,BSDReciprocalCubic.reciprocal]
  obtain ⟨H,ch,hg⟩ := root (two_ne p h2) G (by simp [g,s])
  have tangent : 2*derivative K u + u^3*derivative K Z=0 := by
    have e := congrArg (derivative K) uz
    simp [Derivation.leibniz,smul_eq_mul] at e
    linear_combination u*e - 2*derivative K u*uz
  have ds : 2*d=u^3*(2*Z-X*derivative K Z) := by
    dsimp [d,s]; rw [Derivation.leibniz,derivative_X]; simp only [smul_eq_mul,mul_one]
    linear_combination X*tangent - 2*u*uz
  have GZ : u^6*(Z^3+C (a:ZMod p)*Z*X^4+C (b:ZMod p)*X^6)=G := by
    rw [g]; dsimp [s]
    linear_combination (u^4*Z^2+u^2*Z+1+C (a:ZMod p)*X^4*u^4)*uz
  have ds2 : d^2=F^2*G := by
    have four : (4:K⟦X⟧)≠0 := by
      have z := two_ne p h2
      intro e; have h := congrArg (constantCoeff (R:=ZMod p)) e
      change constantCoeff (4:(ZMod p)⟦X⟧)=constantCoeff 0 at h
      rw [map_ofNat,map_zero] at h
      have h' : (2:ZMod p)^2=0 := by rw [show (2:ZMod p)^2=4 by norm_num,h]
      exact z (sq_eq_zero_iff.mp h')
    apply mul_left_cancel₀ four
    calc
      4*d^2 = (2*d)^2 := by ring
      _ = u^6*(2*Z-X*derivative K Z)^2 := by rw [ds]; ring
      _ = _ := by rw [eq,←GZ]; ring
  have sq : (H*d)^2=F^2 := by rw [mul_pow,ds2]; linear_combination F^2*hg
  have same : H*d=F := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · exact e
    · have zero := congrArg (constantCoeff (R:=ZMod p)) e
      have dc : constantCoeff d=1 := by dsimp [d,s]; rw [Derivation.leibniz]; simp [cu]
      rw [map_mul,ch,dc,one_mul,map_neg,cf] at zero
      exact ((two_ne p h2) (by linear_combination zero)).elim
  rw [←same]; exact in_parameter a b p h2 u H cu ch hg

end
end BSDCoordinateHasse

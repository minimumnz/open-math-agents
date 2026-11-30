import BSDHasseInvariant

/-! In characteristic p the (p−1)st coefficient of a normalized differential
is invariant under strict changes of parameter. -/
namespace BSDPrimeDifferential
open PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

private theorem monomial (p : ℕ) [Fact p.Prime] (u : (ZMod p)⟦X⟧) (unit : constantCoeff u=1) (k : ℕ) :
    coeff (p-1) ((X*u)^k*derivative (ZMod p) (X*u)) = if k=p-1 then 1 else 0 := by
  let s := X*u
  let d := derivative (ZMod p) s
  have hp := (Fact.out : p.Prime).two_le
  rcases lt_trichotomy k (p-1) with small|eq|large
  · rw [if_neg small.ne]
    have H := congrArg (coeff (R:=ZMod p) (p-1)) (derivative_pow s (k+1))
    have nz : ((k+1:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]; intro h
      have := Nat.le_of_dvd (by omega : 0<k+1) h; omega
    have e : ((k+1:ℕ):(ZMod p)⟦X⟧)=C ((k+1:ℕ):ZMod p) := (map_natCast (C : ZMod p →+* (ZMod p)⟦X⟧) (k+1)).symm
    rw [coeff_derivative,show p-1+1=p by omega,e,mul_assoc,coeff_C_mul] at H
    simp only [Nat.add_sub_cancel] at H
    have z : (p-1:ℕ)+1=p := by omega
    have z' : ((p-1:ℕ):ZMod p)+1=0 := by rw [←Nat.cast_one (R:=ZMod p),←Nat.cast_add,z,ZMod.natCast_self]
    rw [z',mul_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left nz
  · subst k
    have d0 : constantCoeff d=1 := by
      dsimp [d,s]; rw [Derivation.leibniz]; simp [unit]
    change coeff (p-1) ((X*u)^(p-1)*d)=_
    rw [mul_pow,mul_assoc,coeff_X_pow_mul']; simp [coeff_zero_eq_constantCoeff,d0,unit]
  · rw [if_neg large.ne',mul_pow,mul_assoc,coeff_X_pow_mul',if_neg (by omega)]

theorem change_parameter (p : ℕ) [Fact p.Prime] (u : (ZMod p)⟦X⟧) (unit : constantCoeff u=1)
    (P : (ZMod p)[X]) :
    coeff (p-1) (Polynomial.aeval (X*u) P * derivative (ZMod p) (X*u))=P.coeff (p-1) := by
  induction P using Polynomial.induction_on' with
  | add P Q h1 h2 => rw [map_add,add_mul,map_add,h1,h2,Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial]; change coeff _ ((C a*(X*u)^k)*_)=_
    rw [mul_assoc,coeff_C_mul,monomial p u unit,Polynomial.coeff_monomial]
    split_ifs <;> simp_all

theorem ignore_pth_power (p : ℕ) [Fact p.Prime] (H T : (ZMod p)⟦X⟧) (unit : constantCoeff H=1) :
    coeff (p-1) (H^p*T)=coeff (p-1) T := by
  let : CharP (ZMod p)⟦X⟧ p := charP_of_injective_ringHom (C_injective (R:=ZMod p)) p
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨V,hV⟩ := X_dvd_iff.mpr (show constantCoeff (H-1)=0 by simp [unit])
  have eq : H^p-1=X^p*V^p := by
    rw [←mul_pow,←hV,sub_pow_char,one_pow]
  have e : H^p*T=T+X^p*(V^p*T) := by linear_combination T*eq
  rw [e,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero]

end
end BSDPrimeDifferential

import BSDGoodTraces
import BSDShortCubicIntegers
import BSDShortTwoDivision

/-! Hasse–Weil coefficients of an arbitrary quadratic twist at indices
coprime to two, the twisting parameter, and the cubic discriminant. -/
namespace BSDShortTwistCoefficients
open WeierstrassCurve BSDRankZeroIsogenyClass BSDShortCubicIntegers
noncomputable section

private def model {T : Type*} [Ring T] (a b : T) : WeierstrassCurve T := ⟨0,0,0,a,b⟩

private theorem count (p : ℕ) [Fact p.Prime] (hp : p≠2) (a b : ZMod p) [(model a b).IsElliptic] :
    (Nat.card (model a b).toAffine.Point:ℤ)=p+1+∑ x : ZMod p, quadraticChar (ZMod p) (x^3+a*x+b) := by
  let W := model a b
  have eq (x y : ZMod p) : W.toAffine.Nonsingular x y ↔ y^2=x^3+a*x+b := by
    rw [←Affine.equation_iff_nonsingular,Affine.equation_iff]; simp [W,model]
  let e := W.toAffine.nonsingularPointEquiv.trans
    (Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy ↦ eq xy.1 xy.2)))
  rw [Nat.card_congr e,Finite.card_option,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Nat.cast_add,Nat.cast_one,Finset.natCast_card_filter,Fintype.sum_prod_type]
  simp_rw [OMACM2.cm2C_sum_ite_sq_eq (OMACM2.cm2C_ringChar_ne_two p hp)]
  rw [Finset.sum_add_distrib]; simp [ZMod.card]; ring

private theorem twist_sum (p : ℕ) [Fact p.Prime] (a b d : ZMod p) (hd : d≠0) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x^3+(d^2*a)*x+d^3*b))=
      quadraticChar (ZMod p) d*(∑ x : ZMod p, quadraticChar (ZMod p) (x^3+a*x+b)) := by
  let χ := quadraticChar (ZMod p)
  let g (x : ZMod p) := χ (x^3+(d^2*a)*x+d^3*b)
  have e := Equiv.sum_comp (Equiv.mulLeft₀ d hd) g
  change (∑ x, g x)=_
  rw [←e,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  change χ ((d*i)^3+d^2*a*(d*i)+d^3*b)=χ d*χ (i^3+a*i+b)
  rw [show (d*i)^3+d^2*a*(d*i)+d^3*b=d^2*d*(i^3+a*i+b) by ring,map_mul,map_mul,quadraticChar_sq_one' hd,one_mul]

private theorem prime_data (A B : ℤ) [(short A B).IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : p≠2) (good : (delta A B:ZMod p)≠0) :
    (short A B).LFunction p= -(∑ x : ZMod p, quadraticChar (ZMod p) (x^3+A*x+B)) ∧
    ∀ k, (short A B).LFunction (p^(k+2))=(short A B).LFunction p*(short A B).LFunction (p^(k+1))-p*(short A B).LFunction (p^k) := by
  have two : (2:ZMod p)≠0 := by
    intro h; have hh : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hh)
  have disc : (model A B).Δ=16*delta A B := by simp [model,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,delta]; ring
  have D : ¬(p:ℤ)∣(model A B).Δ := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,disc,Int.cast_mul,Int.cast_ofNat]
    exact mul_ne_zero (by convert pow_ne_zero 4 two using 1; norm_num) good
  have base : (1:VariableChange ℚ) • short A B=(model A B).map (Int.castRingHom ℚ) := by
    rw [one_smul]; rfl
  obtain ⟨h,rec⟩ := OMABridge.LFunction_of_not_dvd_disc (short A B) (model A B) 1 base p Fact.out D
  have sm : ((model A B).map (Int.castRingHom (ZMod p))).IsElliptic := by
    rw [isElliptic_iff,map_Δ,isUnit_iff_ne_zero]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr D
  have model_eq : (model A B).map (Int.castRingHom (ZMod p))=model (A:ZMod p) (B:ZMod p) := by ext <;> simp [model]
  rw [model_eq] at sm h
  let : (model (A:ZMod p) (B:ZMod p)).IsElliptic := sm
  change (short A B).LFunction p=_+1-(Nat.card (model (A:ZMod p) (B:ZMod p)).toAffine.Point:ℤ) at h
  rw [count p hp] at h
  exact ⟨by linarith,rec⟩

private theorem prime_power (A B d : ℤ) [(short A B).IsElliptic] [(short (d^2*A:ℤ) (d^3*B:ℤ)).IsElliptic]
    (p : ℕ) [Fact p.Prime] (good : ¬(p:ℤ)∣2*d*delta A B) (k : ℕ) :
    (short (d^2*A:ℤ) (d^3*B:ℤ)).LFunction (p^k)=jacobiSym d p^k*(short A B).LFunction (p^k) := by
  have hp : p≠2 := by rintro rfl; exact good (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have nz := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr good
  simp only [Int.cast_mul,Int.cast_ofNat] at nz
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have hg := right_ne_zero_of_mul nz
  have eq : delta (d^2*A) (d^3*B)=d^6*delta A B := by unfold delta; ring
  have hg' : (delta (d^2*A) (d^3*B):ZMod p)≠0 := by
    rw [eq,Int.cast_mul,Int.cast_pow]; exact mul_ne_zero (pow_ne_zero _ hd) hg
  obtain ⟨h,r⟩ := prime_data A B p hp hg
  obtain ⟨h',r'⟩ := prime_data (d^2*A) (d^3*B) p hp hg'
  have e : (short (d^2*A:ℤ) (d^3*B:ℤ)).LFunction p=jacobiSym d p*(short A B).LFunction p := by
    rw [h,h',←jacobiSym.legendreSym.to_jacobiSym]; push_cast
    rw [twist_sum p _ _ _ hd,legendreSym,mul_neg]
  have sq : jacobiSym d p^2=1 := by rw [←jacobiSym.legendreSym.to_jacobiSym]; exact quadraticChar_sq_one hd
  induction k using Nat.twoStepInduction with
  | zero => simp [(OMAHecke.isMultiplicative_LFunction _).map_one]
  | one => simpa using e
  | more n h0 h1 =>
    rw [r',r,e,h1,h0]
    linear_combination (jacobiSym d p)^n*(p:ℤ)*(short A B).LFunction (p^n)* (sq)

theorem coefficient (A B d : ℤ) [(short A B).IsElliptic] [(short (d^2*A:ℤ) (d^3*B:ℤ)).IsElliptic]
    (n : ℕ) (cop : n.Coprime (2*d*delta A B).natAbs) :
    (short (d^2*A:ℤ) (d^3*B:ℤ)).LFunction n=jacobiSym d n*(short A B).LFunction n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(OMAHecke.isMultiplicative_LFunction _).map_one]
  | prime_pow p k hp hk =>
    let : Fact p.Prime := ⟨hp⟩
    rw [jacobiSym.pow_right]
    apply prime_power
    intro h
    have pd : p∣(2*d*delta A B).natAbs := Int.natCast_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,dvd_pow_self p hk.ne',pd⟩) cop
  | coprime a b ha hb hab ia ib =>
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    rw [(OMAHecke.isMultiplicative_LFunction _).map_mul_of_coprime hab,
      (OMAHecke.isMultiplicative_LFunction _).map_mul_of_coprime hab,jacobiSym.mul_right,ia (Nat.coprime_mul_iff_left.mp cop).1,ib (Nat.coprime_mul_iff_left.mp cop).2]; ring

end
end BSDShortTwistCoefficients

import BSDFiniteEuler
import BSDGoodTraces

/-! Deleting a finite set of rational Euler factors retains exactly the
Dirichlet coefficients supported away from those primes. -/
namespace BSDDeletedEuler
open ArithmeticFunction BSDFiniteEuler WeierstrassCurve
open scoped Classical
noncomputable section
abbrev prime (v : Place ℚ) := Rat.HeightOneSpectrum.primesEquiv v

def Away (S : Finset (Place ℚ)) (n : ℕ) := ∀ v∈S, ¬(prime v).val∣n

private theorem away_mul (S : Finset (Place ℚ)) (x y : ℕ) :
    Away S (x*y) ↔ Away S x ∧ Away S y := by
  constructor
  · intro h
    exact ⟨fun v hv d ↦ h v hv (dvd_mul_of_dvd_left d _),fun v hv d ↦ h v hv (dvd_mul_of_dvd_right d _)⟩
  · rintro ⟨a,b⟩ v hv d
    exact ((prime v).prop.dvd_mul.mp d).elim (a v hv) (b v hv)

private def cut (S : Finset (Place ℚ)) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ := by
  classical
  exact ⟨fun n ↦ if Away S n then f n else 0,by simp⟩

private theorem mult_cut (S : Finset (Place ℚ)) (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative) :
    (cut S f).IsMultiplicative := by
  classical
  have h1 : Away S 1 := fun v _ ↦ (prime v).prop.not_dvd_one
  refine ⟨by simpa [cut,h1] using hf.map_one,?_⟩
  intro x y xy
  by_cases hx : Away S x <;> by_cases hy : Away S y <;> simp [cut,away_mul,hx,hy,hf.map_mul_of_coprime xy]

private def single (E : WeierstrassCurve ℚ) (v : Place ℚ) :=
  ofPowerSeries (prime v).val (localPoly E v : PowerSeries ℤ)

private theorem constant (E : WeierstrassCurve ℚ) (v : Place ℚ) :
    PowerSeries.constantCoeff (localPoly E v : PowerSeries ℤ)=1 := by
  unfold localPoly localPolynomial; split_ifs <;> simp

private theorem norm_eq (v : Place ℚ) : v.asIdeal.absNorm=(prime v).val := by
  rw [←BSDResearch.local_card_eq_norm]; exact OMAHecke.card_residueField v

private theorem den_prod (E : WeierstrassCurve ℚ) (S : Finset (Place ℚ)) :
    denominator E S=∏ v∈S,single E v := by
  unfold denominator
  apply Finset.prod_congr rfl; intro v _
  change ofPowerSeries v.asIdeal.absNorm _=_
  rw [norm_eq]; rfl

private theorem prod_mult (E : WeierstrassCurve ℚ) (S : Finset (Place ℚ)) :
    (∏ v∈S,single E v).IsMultiplicative := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S h ih =>
    rw [Finset.prod_insert h]
    exact (isMultiplicative_ofPowerSeries_of_isPrimePow _ (prime v).prop.isPrimePow _ (constant E v)).mul ih

private theorem off (E : WeierstrassCurve ℚ) (S : Finset (Place ℚ)) (v : Place ℚ) (h : v∉S) (k : ℕ) :
    (∏ w∈S,single E w) ((prime v).val^k) = if k=0 then 1 else 0 := by
  apply OMAHecke.prod_apply_prime_pow_of_trivial _ (prime v).prop S _ k
  intro w hw
  apply OMAHecke.ofPowerSeries_apply_prime_pow_of_ne (prime v).prop (prime w).prop _ _ (constant E w)
  intro eq; exact h (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext eq) ▸ hw)

private theorem cancel_local (E : WeierstrassCurve ℚ) (v : Place ℚ) (k : ℕ) :
    (E.LFunction*single E v) ((prime v).val^k)=if k=0 then 1 else 0 := by
  let U := (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let f := ofPowerSeries (prime v).val U
  have eq (j : ℕ) : E.LFunction ((prime v).val^j)=f ((prime v).val^j) := by
    rw [OMAHecke.LFunction_prime_pow E (prime v),Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply,
      ofPowerSeries_apply_pow (prime v).prop.one_lt]
  have prod : f*single E v=1 := by
    unfold f single; rw [←map_mul]
    change ofPowerSeries _ (PowerSeries.invOfUnit (localPoly E v) 1*(localPoly E v:PowerSeries ℤ))=1
    rw [PowerSeries.invOfUnit_mul _ 1 (constant E v),map_one]
  rw [←OMAHecke.one_apply_prime_pow (R:=ℤ) (prime v).prop,←prod]
  simp only [OMAHecke.mul_apply_prime_pow _ _ (prime v).prop,eq]

theorem coefficient (E : WeierstrassCurve ℚ) (S : Finset (Place ℚ)) (n : ℕ) :
    (E.LFunction*denominator E S) n=if Away S n then E.LFunction n else 0 := by
  classical
  suffices H : E.LFunction*denominator E S=cut S E.LFunction from congrArg (fun f : ArithmeticFunction ℤ ↦ f n) H
  rw [den_prod,IsMultiplicative.eq_iff_eq_on_prime_powers _ ((OMAHecke.isMultiplicative_LFunction E).mul (prod_mult E S)) _
    (mult_cut S _ (OMAHecke.isMultiplicative_LFunction E))]
  intro p k hp
  let v : Place ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  have pv : (prime v).val=p := congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)
  by_cases hv : v∈S
  · rw [←Finset.mul_prod_erase S (single E) hv,←mul_assoc]
    rw [OMAHecke.mul_apply_prime_pow_of_trivial _ _ hp (fun j ↦ pv ▸ off E (S.erase v) v (by simp) j)]
    rw [←pv,cancel_local,pv]
    cases k with
    | zero => simp [cut,Away,(fun w : Place ℚ ↦ (prime w).prop.not_dvd_one), (OMAHecke.isMultiplicative_LFunction E).map_one]
    | succ k =>
      have ha : ¬Away S (p^(k+1)) := fun h ↦ h v hv (pv ▸ dvd_pow_self p (Nat.succ_ne_zero k))
      simp [cut,ha]
  · have ha : Away S (p^k) := by
      intro w hw h
      have e := (Nat.prime_dvd_prime_iff_eq (prime w).prop hp).mp ((prime w).prop.dvd_of_dvd_pow h)
      exact hv (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (e.trans pv.symm)) ▸ hw)
    rw [OMAHecke.mul_apply_prime_pow_of_trivial _ _ hp (fun j ↦ pv ▸ off E S v hv j)]
    simp [cut,ha]

end
end BSDDeletedEuler

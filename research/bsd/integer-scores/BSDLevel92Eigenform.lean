import BSDHeckeExpansion
import BSDLevel92HeckeCertificate

/-! Good-prime Hecke eigenrelations for the level-92 theta differential.
Only a good-prime coefficient bound remains in the size-based route to weak BSD. -/
namespace BSDLevel92Eigenform
open BSDLevel92HeckeTest BSDOddThetaCoefficients BSDLevel92Inputs BSDLevel92ThetaForms
open UpperHalfPlane PowerSeries
open scoped PowerSeries ModularForm MatrixGroups
noncomputable section

theorem coprime (p : ℕ) (hp : p.Prime) (h2 : p≠2) (h23 : p≠23) : Nat.Coprime 92 p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro dv
  have dv' : p∣2*2*23 := dv
  rcases hp.dvd_mul.mp dv' with h|h
  · rcases hp.dvd_mul.mp h with h|h <;> exact h2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  · exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)

private theorem F_coeff (n : ℕ) : coeff n F=coefficient n := by
  cases n with
  | zero => rw [F,coeff_zero_X_mul,even_zero (by decide : 2∣0)]
  | succ n => rw [F,coeff_succ_X_mul,BSDLevel92Coordinate.differential,coeff_mk]

theorem modular (p : ℕ) (hp : p.Prime) (h2 : p≠2) (h23 : p≠23) : ModularTranslate p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,_,_,f,_,_,_,hf⟩ := BSDLevel92DifferentialIdentity.weight_two
  let f' : ModularForm (BSDHeckeModularForm.group 92) 2 := f
  have c (n : ℕ) : (qExpansion 1 f').coeff n=(coefficient n:ℂ) := by
    change (qExpansion 1 f).coeff n=_
    rw [hf,coeff_map,F_coeff]; rfl
  have cp := coprime p hp h2 h23
  refine ⟨BSDHeckeModularForm.operator p cp 2 f',fun n ↦ ?_⟩
  apply (BSDHeckeExpansion.coefficient p cp f' n).trans
  rw [c,c,transform]
  split_ifs <;> push_cast <;> ring

theorem relations : BSDLevel92Hecke.Relations := BSDLevel92HeckeCertificate.relations modular

/-- The Hecke identity also holds at even indices and multiples of the bad prime 23. -/
theorem eigen (p n : ℕ) (hp : p.Prime) (h2 : p≠2) (h23 : p≠23) :
    transform p n=coefficient p*coefficient n := by
  apply of_initial (modular p hp h2 h23) _ n
  intro m hm
  unfold transform
  by_cases ev : 2∣m
  · rw [even_zero (dvd_mul_of_dvd_right ev p),even_zero ev,mul_zero,zero_add]
    split_ifs with d
    · have dv : 2∣p*(m/p) := by rw [Nat.mul_div_cancel' d]; exact ev
      have nd : ¬2∣p := by intro z; exact h2 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp z).symm
      rw [even_zero (((by decide : Nat.Prime 2).dvd_mul.mp dv).resolve_left nd),mul_zero]
    · rfl
  by_cases bad : 23∣m
  · have eq : m=23 := by omega
    subst m
    have nd : ¬p∣23 := fun d ↦ h23 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d)
    have one : coefficient 1=1 := by decide +kernel
    have u : coefficient 23=1 := by simpa using (BSDRamifiedTheta.coefficient_23 1).trans one
    rw [if_neg nd,add_zero,mul_comm p 23,BSDRamifiedTheta.coefficient_23,u,mul_one]
  · have h := relations p m hp h2 h23 (by exact Nat.odd_iff.mpr (by omega)) bad
    omega

theorem weakBSD
    (bound : ∀ p : ℕ, p.Prime → 16<p → p≠23 → 2*|coefficient p|<(p:ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankZeroIsogenyClass.short (-1) 1) :=
  BSDLevel92DifferentialIdentity.weakBSD relations bound

end
end BSDLevel92Eigenform

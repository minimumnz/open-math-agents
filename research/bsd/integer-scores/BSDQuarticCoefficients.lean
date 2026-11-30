import BSDFastGaussianTrace
import BSDSignedMellinModel

/-! Integer coefficients for the rank-four even congruent twist. -/
namespace BSDQuarticCoefficients
open BSDRankSampling BSDCentralCertificate BSDSignedMellinModel

def coeff (m : ℕ) : ℤ :=
  if m%4=1 then
    let c := primeCharacter 3 m * primeCharacter 7 m * primeCharacter 17 m * primeCharacter 41 m
    if c=0 then 0 else c*BSDFastGaussianTrace.trace m
  else 0

theorem twist (m : ℕ) : coeff m=OMATW.twCoeff 4 14637 m := by
  by_cases hm : m%4=1
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    let : Fact (Nat.Prime 41) := ⟨by decide⟩
    have hχ : jacobiSym (14637:ℤ) m = primeCharacter 3 m * primeCharacter 7 m * primeCharacter 17 m * primeCharacter 41 m := by
      rw [show (14637:ℤ)=((14637:ℕ):ℤ) by norm_num,
        jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 14637) hm,
        show (14637:ℕ)=((3*7)*17)*41 by decide,jacobiSym.mul_right,jacobiSym.mul_right,jacobiSym.mul_right]
      rw [primeCharacter_eq (by decide : Nat.Prime 3),primeCharacter_eq (by decide : Nat.Prime 7),
        primeCharacter_eq (by decide : Nat.Prime 17),primeCharacter_eq (by decide : Nat.Prime 41)]
      simp only [jacobiSym.legendreSym.to_jacobiSym]
    by_cases hz : primeCharacter 3 m * primeCharacter 7 m * primeCharacter 17 m * primeCharacter 41 m=0
    all_goals simp [coeff,hz,hm,OMATW.twCoeff,OMATW.tw4A2_baseCoeff_four,hχ,BSDFastGaussianTrace.trace_eq,gaussianCoeff_eq]
  · rw [coeff,if_neg hm]
    exact_mod_cast (OMARN.leadN_twCoeff_supp 4 (Or.inr rfl) 14637 hm).symm

theorem actual (m : ℕ) : coefficient (congruentCurve 29274) m=(coeff m:ℝ) := by
  have hs : Squarefree (14637:ℤ) := Int.squarefree_natCast.mpr (by decide +kernel : Squarefree 14637)
  have he : OMATW.ETw 4 14637=congruentCurve 29274 := by
    unfold OMATW.ETw congruentCurve; norm_num
  unfold coefficient
  rw [←he,OMATW.LFunction_ETw 4 (by decide) 14637 hs (by decide) m,twist]

/-- A block sum of the magnitudes of the negative coefficients. -/
noncomputable def mass (s b : ℕ) : ℕ := ∑ i ∈ Finset.range b, (-(coeff (s+i))).toNat

end BSDQuarticCoefficients

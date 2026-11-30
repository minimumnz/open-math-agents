import BSDFastGaussianTrace
import BSDSignedMellinModel

/-! Integer coefficients for the rank-three even congruent twist. -/
namespace BSDEvenGaussianCoefficients
open BSDRankSampling BSDCentralCertificate BSDSignedMellinModel

def coeff (m : ℕ) : ℤ :=
  if m%4=1 then primeCharacter 3 m * primeCharacter 11 m * primeCharacter 19 m *
    BSDFastGaussianTrace.trace m else 0

theorem twist (m : ℕ) : coeff m=OMATW.twCoeff 4 627 m := by
  by_cases hm : m%4=1
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    let : Fact (Nat.Prime 19) := ⟨by decide⟩
    have hχ : jacobiSym (627:ℤ) m = primeCharacter 3 m * primeCharacter 11 m * primeCharacter 19 m := by
      rw [show (627:ℤ)=((627:ℕ):ℤ) by norm_num,
        jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 627) hm,
        show (627:ℕ)=(3*11)*19 by decide,jacobiSym.mul_right,jacobiSym.mul_right]
      rw [primeCharacter_eq (by decide : Nat.Prime 3),primeCharacter_eq (by decide : Nat.Prime 11),
        primeCharacter_eq (by decide : Nat.Prime 19)]
      simp only [jacobiSym.legendreSym.to_jacobiSym]
    simp [coeff,hm,OMATW.twCoeff,OMATW.tw4A2_baseCoeff_four,hχ,BSDFastGaussianTrace.trace_eq,gaussianCoeff_eq]
  · rw [coeff,if_neg hm]
    exact_mod_cast (OMARN.leadN_twCoeff_supp 4 (Or.inr rfl) 627 hm).symm

theorem actual (m : ℕ) : coefficient (congruentCurve 1254) m=(coeff m:ℝ) := by
  have hs : Squarefree (627:ℤ) := Int.squarefree_natCast.mpr (by decide +kernel : Squarefree 627)
  have he : OMATW.ETw 4 627=congruentCurve 1254 := by
    unfold OMATW.ETw congruentCurve; norm_num
  unfold coefficient
  rw [←he,OMATW.LFunction_ETw 4 (by decide) 627 hs (by decide) m,twist]

end BSDEvenGaussianCoefficients

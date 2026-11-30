import BSDMordellCompanions

/-! The Hasse–Weil coefficients of the Fermat cubic's three-isogenous model. -/
namespace BSDFermatCubicCoefficients
open WeierstrassCurve BSDMordellScaling BSDMordellPrior BSDMordellPrior.OMAJ0

private theorem trivial_good : leadE_Good 1 (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ _ _ _ _ ↦ (one_mul 1).symm, fun _ _ _ ↦ (star_one _).symm,
    ⟨1, one_pos, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · intro p hp _ _
    exact ⟨fun h ↦ (leadE_not_dvd_one hp h).elim, fun _ ↦ rfl⟩
  · intro p hp _ u v _ _ _
    refine ⟨fun h ↦ (leadE_not_dvd_one hp h).elim, fun _ ↦ ⟨by simp, ?_⟩⟩
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem free16 (p : ℕ) (hp : p.Prime) : ¬(p : ℤ)^6 ∣ 16 := by
  intro h
  have hl := Int.le_of_dvd (by decide : (0 : ℤ) < 16) h
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h2 6
  norm_num at hh
  omega

/-- Each primary Eisenstein integer of norm m contributes its first coordinate. -/
theorem coeff (m : ℕ) : (curve (16 : ℚ)).LFunction m =
    ∑ w ∈ leadE_fiber m, if w.1 % 3 = 1 ∧ w.2 % 3 = 0 then w.1 else 0 := by
  have := elliptic (b := (16 : ℚ)) (by norm_num)
  have hh := leadE_LFunction_eq (curve (16 : ℚ)) 1 16 free16 (by rw [one_smul]; rfl)
    1 2 (Or.inr rfl) (by norm_num) trivial_good (Or.inr ⟨rfl, 1, by norm_num, rfl⟩) m
  rw [hh, leadE_coeff_eq_latticeCoeff, leadE_latticeCoeff_eq]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : w.1 % 3 = 1 ∧ w.2 % 3 = 0 <;>
    simp only [leadE_phiA, leadE_phiB, h, true_and, ↓reduceIte, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, neg_zero, zero_mul, one_mul, add_zero]

theorem coeff_zero {m : ℕ} (hm : m % 3 ≠ 1) : (curve (16 : ℚ)).LFunction m = 0 := by
  rw [coeff]
  apply Finset.sum_eq_zero
  intro w hw
  refine if_neg (fun h ↦ hm ?_)
  obtain ⟨h₁, h₂⟩ := h
  have hu : w.1 ≡ 1 [ZMOD 3] := h₁
  have hv : w.2 ≡ 0 [ZMOD 3] := h₂
  have he := ((hu.pow 2).sub (hu.mul hv)).add (hv.pow 2)
  rw [leadE_mem_fiber.mp hw] at he
  change (m : ℤ) % 3 = 1 at he
  omega

end BSDFermatCubicCoefficients

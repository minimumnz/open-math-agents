import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1

/-!
Use the quadratic rank decomposition proved by @ancientastronauttheorist
in R3.H3.R3. The degree-two field supplied by this step admits the
nonidentity automorphism sending its chosen square root to its negative.
-/

open WeierstrassCurve
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro E _ d K _ _ _ hd hdeg ⟨r, hr⟩
  let _ : Algebra.IsQuadraticExtension ℚ K := ⟨hdeg⟩
  obtain ⟨σ, hmove⟩ : ∃ σ : K ≃ₐ[ℚ] K, σ r ≠ r := by
    by_contra! hfixed
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).2 hfixed
    exact qd_not_rat d hd r hr q hq
  have hsquare : (σ r) ^ 2 = r ^ 2 := by
    rw [← map_pow, hr, map_intCast]
  exact rank_quadratic_extension E d hd hdeg r hr σ.toAlgHom
    ((sq_eq_sq_iff_eq_or_eq_neg.mp hsquare).resolve_left hmove)

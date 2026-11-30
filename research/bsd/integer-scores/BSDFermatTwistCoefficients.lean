import BSDFermatCubicDual

/-! Quadratic twists of the conductor-27 Fermat cubic by odd fundamental discriminants prime to three. -/
namespace BSDFermatTwistCoefficients
open WeierstrassCurve BSDMordellScaling BSDMordellPrior OMAJ0 OMAF36
noncomputable section

variable {D : ℤ}

def Away (d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p

theorem residue (hD : D%4=1) : (16*D^3)%64=16 := by
  have h : D ≡ 1 [ZMOD 4] := hD
  have h3 := h.pow 3
  change D^3%4=1 at h3
  omega

theorem free (hD : D%4=1) (hs : Squarefree D.natAbs) (q : ℕ) (hp : q.Prime) :
    ¬(q:ℤ)^6 ∣ 16*D^3 := by
  intro h
  by_cases h2 : q=2
  · subst q
    change (64:ℤ) ∣ _ at h
    have hm := Int.emod_eq_zero_of_dvd h
    rw [residue hD] at hm
    contradiction
  · have hnat := Int.natAbs_dvd_natAbs.mpr h
    simp only [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] at hnat
    change q^6 ∣ 2^4*D.natAbs^3 at hnat
    have hc := ((hp.coprime_iff_not_dvd.mpr (fun (v : q∣2) ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp v))).pow_left 6).pow_right 4
    have ht := hc.dvd_of_dvd_mul_left hnat
    apply leadF2_sixth hs q hp
    exact_mod_cast ht

theorem character (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs) (α : leadE_Eis) :
    leadE_eps (16*D^3) α = ((jacobiSym (leadE_nm α) D.natAbs : ℤ):leadE_Eis) := by
  have hn := hs.ne_zero
  have : NeZero D.natAbs := ⟨hn⟩
  simp only [leadE_eps,residue hD,if_true,Int.mul_ediv_cancel_left _ (by decide : (16:ℤ)≠0),
    leadE_kappaB,leadE_cubicOfInt,Int.natAbs_pow,jacobiSym.pow_right,leadF_jacobi_pow_three]
  by_cases h : jacobiSym (leadE_nm α) D.natAbs = 0
  · simp [h]
  have hg : (leadE_nm α).gcd D.natAbs = 1 := by
    by_contra v
    exact h (jacobiSym.eq_zero_iff_not_coprime.mpr v)
  have hc := leadF2_cubicOfNat_pow_three α D.natAbs hn (by
    intro p hp hd
    refine ⟨by have := ha p hp hd; omega,?_⟩
    intro hv
    have hg' : p ∣ (leadE_nm α).gcd D.natAbs := by
      exact Nat.dvd_gcd (by simpa using Int.natAbs_dvd_natAbs.mpr hv) hd
    exact hp.not_dvd_one (hg ▸ hg'))
  rw [pow_succ, sq,leadF2_cubicOfNat_mul (mul_ne_zero hn hn) hn,
    leadF2_cubicOfNat_mul hn hn]
  linear_combination ((jacobiSym (leadE_nm α) D.natAbs : ℤ):leadE_Eis) * hc

theorem coeff (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs) (m : ℕ) :
    (curve ((16*D^3:ℤ):ℚ)).LFunction m =
      jacobiSym m D.natAbs * (curve (16:ℚ)).LFunction m := by
  have hc : (curve ((16*D^3:ℤ):ℚ)).LFunction m = _ := leadE_LFunction_mordell_explicit _ (free hD hs) m
  rw [hc,leadE_coeff_eq_latticeCoeff,
    leadE_latticeCoeff_eq,BSDFermatCubicCoefficients.coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hn : leadE_nm ⟨w.1,w.2⟩=m := leadE_mem_fiber.mp hw
  by_cases h : w.1%3=1 ∧ w.2%3=0
  · simp [leadE_phiA,leadE_phiB,h,character hD hs ha,hn,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
  · simp only [leadE_phiA,leadE_phiB,if_neg h,zero_mul,add_zero,mul_zero]

end
end BSDFermatTwistCoefficients

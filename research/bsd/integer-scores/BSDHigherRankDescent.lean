import BSDRamifiedQuartics
import BSDWitnesses1254
import BSDWitnesses29274

/-! Exact rational ranks at two higher-rank congruent twists. -/
namespace BSDHigherRankDescent
open BSDRankSampling BSDQuarticDescent BSDInertPrimeDescent BSDCongruentDescent BSDRamifiedQuartics

private theorem sf1254 : Squarefree 1254 := by decide +kernel
private theorem sf29274 : Squarefree 29274 := by decide +kernel

theorem rank_1254 : Module.finrank ℤ (congruentCurve 1254).Point=3 := by
  have h := rank_bound_squarefree sf1254 (by decide)
  rw [show (1254:ℕ).primeFactors.card+(allowed 1254).card=4 by decide +kernel] at h
  exact le_antisymm (by omega) BSDWitnesses1254.lower

private theorem cover29274 : CoversDual 29274 {1,697} := by
  refine ⟨by decide,?_⟩
  intro x y hx hy
  obtain ⟨d,hs,hd,hq,t,_,ht⟩ := dual_x_cover 29274 (by decide) hx hy
  have h := class_mem sf29274 hs hd hq
  rw [show dualClasses 29274=({1,17,41,697}:Finset ℕ) by decide +kernel] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,t,ht⟩
  · have H := dual_test (p:=17) (a:=1) (b:=(2*29274/17)^2) (by decide) (by convert hq using 1; decide)
    exact (show ¬ Pass 17 1 (((2*29274/17:ℕ)^2:ℕ):ℤ) by decide +kernel).elim H
  · have H := dual_test (p:=41) (a:=1) (b:=(2*29274/41)^2) (by decide) (by convert hq using 1; decide)
    exact (show ¬ Pass 41 1 (((2*29274/41:ℕ)^2:ℕ):ℤ) by decide +kernel).elim H
  · exact ⟨697,by decide,t,ht⟩

private theorem primal29274 (x y : ℚ) (hx : x≠0) (he : y^2=x^3-(29274:ℚ)^2*x) :
    ∃ d∈(signedDivisors 29274).erase 17, ∃ t : ℚ, x=d*t^2 := by
  obtain ⟨d,hs,hd,t,_,ht⟩ := x_class_supported (y:=y) (C:= -(29274:ℤ)^2) hx (by push_cast; linear_combination he)
  have hd' := (hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp (dvd_neg.mp hd)
  refine ⟨d,Finset.mem_erase.mpr ⟨?_,signed_mem (by decide) hd'⟩,t,ht⟩
  rintro rfl
  have H := primal_test (N:=29274) (p:=17) (a:=1) (b:= -((29274/17:ℤ)^2))
    (by decide) (by decide) hx he (by simpa using ht)
  exact (show ¬Pass 17 1 (-((29274/17:ℤ)^2)) by decide +kernel) H

theorem rank_29274 : Module.finrank ℤ (congruentCurve 29274).Point=4 := by
  let A := signedDivisors 29274
  have one : (1:ℤ)∈A := signed_mem (by decide) (one_dvd _)
  have neg : (-1:ℤ)∈A := signed_mem (by decide) (by simp)
  have h17 : (17:ℤ)∈A := signed_mem (by decide) (by decide)
  have h := rank_bound_of_classes 29274 (by norm_num) cover29274 (A.erase 17)
    (Finset.mem_erase.mpr ⟨by decide,one⟩) (Finset.mem_erase.mpr ⟨by decide,neg⟩) primal29274
  rw [Finset.card_erase_of_mem h17,Finset.card_pair (by decide)] at h
  have ha : A.card≤64 := by
    have hh := signed_card 29274
    rw [divisor_count sf29274,show (29274:ℕ).primeFactors.card=5 by decide +kernel] at hh
    exact hh
  apply le_antisymm _ BSDWitnesses29274.lower
  by_contra! hh
  have hp := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤ Module.finrank ℤ (congruentCurve 29274).Point by omega)
  omega

end BSDHigherRankDescent

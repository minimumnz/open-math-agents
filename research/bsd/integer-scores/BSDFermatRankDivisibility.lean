import BSDFermatTwistPowers
import BSDFermatCentralCoordinate
import BSDFermatLocalRankBound

/-! Local cubic splitting controls both rational rank and the smallest possible
nonzero normalized central value in the squarefree Fermat twist family. -/
namespace BSDFermatRankDivisibility
open BSDFermatTwistPowers BSDFermatLocalRankBound BSDFermatDescentLabels
open BSDFermatTwistCoefficients BSDFermatTwistParity BSDFermatThirdPeriods BSDFermatCentralTest
open BSDFermatEisensteinSymbol

private theorem root_card (p : BSDTwistDivisibility.Prime) :
    rootCount p.val = Fintype.card (Roots p.val) := by
  obtain ⟨p,hp⟩ := p
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ p => rfl

private theorem local_bound (p : BSDTwistDivisibility.Prime) :
    rootCount p.val+1 ≤ if hasCube p then 4 else 1 := by
  rw [root_card]
  split_ifs with h
  · let roots := (Polynomial.nthRoots 3 (2:ZMod p.val)).toFinset
    let f (x : Roots p.val) : roots := ⟨x.val,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_nthRoots (by decide : 0<3)).mpr x.property)⟩
    have inj : Function.Injective f := fun _ _ e ↦ Subtype.ext (congrArg (fun z : roots ↦ z.val) e)
    have h₁ := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe] at h₁
    have h₂ := (Polynomial.nthRoots 3 (2:ZMod p.val)).toFinset_card_le
    have h₃ := Polynomial.card_nthRoots 3 (2:ZMod p.val)
    dsimp [roots] at h₁
    omega
  · have empty : IsEmpty (Roots p.val) := ⟨fun x ↦ h (decide_eq_true ⟨x.val,x.property⟩)⟩
    rw [Fintype.card_eq_zero_iff.mpr empty]

private theorem list_bound (ps : List BSDTwistDivisibility.Prime) :
    (ps.map (fun p ↦ rootCount p.val+1)).prod ≤ 4^(ps.filter hasCube).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := local_bound p
    simp only [List.map_cons,List.prod_cons,List.filter_cons]
    cases he : hasCube p
    · simp only [Bool.false_eq_true,if_false] at hp ⊢
      have hz : rootCount p.val=0 := by simpa [he] using hp
      rw [hz,zero_add,one_mul]; exact ih
    · simp only [he,if_true] at hp
      simp only [if_true,List.length_cons,pow_succ]
      rw [mul_comm _ 4]; exact Nat.mul_le_mul hp ih

theorem rank_bound {D : ℤ} (hD : Odd D) (hs : Squarefree D.natAbs) :
    Module.finrank ℤ (E D).Point ≤ 2*count D.natAbs := by
  have hr := BSDFermatLocalRankBound.rank_bound hD hs
  have eq : E D=BSDFermatIdealKummer.model D := by simp [E,BSDFermatIdealKummer.model]
  rw [←eq] at hr
  have H := list_bound (BSDCertificateDivisibility.primes D.natAbs)
  rw [BSDFermatLocalRankBound.bound,←Nat.toFinset_factors,List.prod_toFinset _ hs.nodup_primeFactorsList,
    ←BSDCertificateDivisibility.primes_map,List.map_map] at hr
  apply (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp
  rw [pow_mul]
  exact le_trans hr H

/-- The normalized central square is an explicit positive factor times an integer square. -/
theorem score_factor {d : ℕ} (hs : Squarefree d) (ha : Away d) (hn : 1<d) :
    ∃ k : ℤ, score d = (if d%4=1 then 1 else 3)*(3*2^count d*k)^2 := by
  by_cases h3 : d%3=1
  · have hd := Nat.odd_iff.mpr (BSDMordellPrior.OMAF36.leadF2_mod ha).1
    have cop : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
    have copPow : IsCoprime (3:ℤ) (2^count d) := cop.pow_right
    obtain ⟨k,hk⟩ := copPow.mul_dvd (BSDFermatSymbolDivisibility.div_three ha hn).1
      (coordinate_dvd hs ha)
    exact ⟨k,by rw [BSDFermatCentralCoordinate.score_square hd h3,hk]⟩
  · exact ⟨0,by simp [score,h3]⟩

def latticeFactor (d : ℕ) : ℤ := if d%4=1 then 1 else 3

/-- Every nonzero score is a multiple of the stated function of the algebraic rank. -/
theorem rank_dvd_score {D : ℤ} (hD : Odd D) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (hn : 1<D.natAbs) :
    latticeFactor D.natAbs*9*2^Module.finrank ℤ (E D).Point ∣ score D.natAbs := by
  obtain ⟨k,hk⟩ := score_factor hs ha hn
  obtain ⟨t,ht⟩ := pow_dvd_pow (2:ℤ) (rank_bound hD hs)
  refine ⟨t*k^2,?_⟩
  rw [hk]; unfold latticeFactor
  have h : ((2:ℤ)^count D.natAbs)^2=2^Module.finrank ℤ (E D).Point*t := by
    rw [←pow_mul,Nat.mul_comm]; exact ht
  linear_combination (if D.natAbs%4=1 then (1:ℤ) else 3)*9*k^2*h

/-- An upper bound below the first lattice multiple proves exact vanishing. -/
theorem rank_gap {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (hn : 1<D.natAbs) {r : ℕ} (hr : r ≤ Module.finrank ℤ (E D).Point)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) (hc : ContinuousAt L 1) :
    L 1=0 ↔ (D.natAbs:ℝ)*‖L 1‖^2 < ((latticeFactor D.natAbs:ℝ)*9*2^r)*ω^2 := by
  have odd : Odd D := Int.odd_iff.mpr (by omega)
  let T := latticeFactor D.natAbs*9*2^r
  have dT : T∣score D.natAbs :=
    (mul_dvd_mul_left _ (pow_dvd_pow (2:ℤ) hr)).trans (rank_dvd_score odd hs ha hn)
  have fpos : 0<latticeFactor D.natAbs := by unfold latticeFactor; split <;> decide
  have tpos : 0<T := by dsimp [T]; positivity
  have hp := sq_pos_of_pos omega_pos
  have mag := magnitude hD hs ha hL hc
  have cast : (T:ℝ)=(latticeFactor D.natAbs:ℝ)*9*2^r := by simp [T]
  rw [←cast]
  constructor
  · intro e; simp only [e,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact mul_pos (by exact_mod_cast tpos) hp
  · intro small
    rw [mag,mul_comm] at small
    have lt : score D.natAbs<T := by exact_mod_cast (lt_of_mul_lt_mul_right small hp.le)
    have hz : score D.natAbs=0 := by
      by_contra nz
      have pos := lt_of_le_of_ne (nonneg D.natAbs) (Ne.symm nz)
      exact (not_le_of_gt lt) (Int.le_of_dvd pos dT)
    apply (gap hD hs ha hL hc).mpr
    rw [mag,hz,Int.cast_zero,mul_zero]; exact hp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The twists by −31 and −127 agree modulo 24, and their twist primes
both split the descent cubic completely. Their central scores differ. -/
theorem split_prime_controls :
    (-31:ℤ)%24=(-127:ℤ)%24 ∧ rootCount 31=3 ∧ rootCount 127=3 ∧
      count 31=1 ∧ count 127=1 ∧ score 31=0 ∧ score 127=432 := by
  decide +kernel

end BSDFermatRankDivisibility

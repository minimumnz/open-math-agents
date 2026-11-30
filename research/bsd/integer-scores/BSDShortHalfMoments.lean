import BSDHalfMomentCertificate
import BSDHalfMomentFrequency
import BSDShortFourierCoefficients

/-! Positive half-Mellin sums for three rank-one curves and their rank-zero twists. -/
namespace BSDShortHalfMoments
open BSDRankZeroIsogenyClass BSDHalfMomentCertificate BSDHalfMomentFrequency

private theorem certify (A B : ℤ) (N : ℕ) (j : Bool) (lo hi ql qu : ℚ) (v : Fin 8 → ℤ)
    (hN : 0<N) (hl : 0<lo) (hh : 0<hi) (hu : hi≤1) (hq : 0≤ql) (hq1 : qu<1)
    (a : lo^2*N ≤ (2*(314159/100000:ℚ))^2) (b : (2*(314160/100000:ℚ))^2 ≤ hi^2*N)
    (e : ql ≤ (1-hi/64)^64) (f : 1 ≤ qu*(1+lo/64)^64)
    (co : ∀ i : Fin 8, (short A B).LFunction (i.val+1)=v i)
    (test : 0 < margin j lo hi ql qu v) : 0 < moment (short A B) j (frequency N) := by
  obtain ⟨lc,ch⟩ := frequency_bounds N lo hi hN hl hh a b
  obtain ⟨qlo,qhi⟩ := q_bounds lo hi ql qu hl hu lc ch e f
  exact positive _ j _ _ _ _ v hl lc ch hq qlo qhi hq1 co test

theorem positive_m1 :
    0 < moment (short (-1) 1) true (frequency 92) ∧
    0 < moment (short (-1) (-1)) false (frequency 368) := by
  constructor
  · exact certify (-1) 1 92 true (655/1000) (656/1000) (517/1000) (522/1000)
      ![1,0,-3,0,-2,0,-4,0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) BSDShortFourierCoefficients.prefix_m1.1 (by decide +kernel)
  · exact certify (-1) (-1) 368 false (327/1000) (328/1000) (719/1000) (722/1000)
      ![1,0,3,0,-2,0,4,0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) BSDShortFourierCoefficients.prefix_m1.2 (by decide +kernel)

theorem positive_m17 :
    0 < moment (short (-17) 27) true (frequency 496) ∧
    0 < moment (short (-17) (-27)) false (frequency 124) := by
  constructor
  · exact certify (-17) 27 496 true (282/1000) (283/1000) (753/1000) (755/1000)
      ![1,0,0,0,1,0,-3,0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) BSDShortFourierCoefficients.prefix_m17.1 (by decide +kernel)
  · exact certify (-17) (-27) 124 false (564/1000) (565/1000) (566/1000) (571/1000)
      ![1,0,0,0,1,0,3,0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) BSDShortFourierCoefficients.prefix_m17.2 (by decide +kernel)

theorem positive_m55 :
    0 < moment (short (-55) 157) true (frequency 368) ∧
    0 < moment (short (-55) (-157)) false (frequency 184) := by
  constructor
  · exact certify (-55) 157 368 true (327/1000) (328/1000) (719/1000) (722/1000)
      ![1,0,-3,0,0,0,2,0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) BSDShortFourierCoefficients.prefix_m55.1 (by decide +kernel)
  · exact certify (-55) (-157) 184 false (463/1000) (464/1000) (627/1000) (631/1000)
      ![1,0,3,0,0,0,-2,0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) BSDShortFourierCoefficients.prefix_m55.2 (by decide +kernel)

end BSDShortHalfMoments

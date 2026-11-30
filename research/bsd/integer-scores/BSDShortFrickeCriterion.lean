import BSDShortHalfMoments
import BSDUnitSieveExamples

/-! For these three pairs of curves, the signed Fricke identities suffice for weak BSD. -/
namespace BSDShortFrickeCriterion
open WeierstrassCurve BSDRankZeroIsogenyClass BSDHalfMomentFrequency BSDHalfMomentCertificate
open BSDShortHalfMoments BSDUnitSieveExamples
noncomputable section

def Fricke (E : Affine ℚ) (oddSign : Bool) (N : ℕ) :=
  ∀ t : ℝ, 0 < t →
    (∑' n : ℕ, (E.LFunction n:ℝ)*Real.exp (-frequency N*n/t)) =
      (if oddSign then -1 else 1) *
        (t^2 * ∑' n : ℕ, (E.LFunction n:ℝ)*Real.exp (-frequency N*n*t))

theorem of_fricke (E : Affine ℚ) (j : Bool) (N : ℕ) (hN : 0<N)
    (rank : Module.finrank ℤ E.Point = if j then 1 else 0)
    (pos : 0 < moment E j (frequency N)) (fe : Fricke E j N) : Affine.NumberField.WeakBSD E := by
  let c := frequency N
  have hc : 0<c := by dsimp [c,frequency]; positivity
  have hb (n : ℕ) : |E.LFunction n| ≤ 3*(n:ℤ) := by linarith [BSDHasseCoefficients.linear E n]
  have hs (s : ℂ) (h : 3/2<s.re) : LSeriesSummable (fun n ↦ (E.LFunction n:ℂ)) s :=
    BSDResearch.LSeriesSummable_of_three_halves_lt_re E h
  cases j with
  | false =>
    have val : 0 < ∑' n : ℕ, (E.LFunction n:ℝ)*Real.exp (-c*n)/n := by
      convert pos using 1
      apply tsum_congr; intro n
      simp only [kernel,Bool.false_eq_true,if_false,mul_div_assoc,←Real.exp_nat_mul]
      congr 3; ring
    obtain ⟨L,_,hl,_,ord⟩ := BSDMordellPrior.OMAF36.leadF2_order_zero_of_fe E E.LFunction
      (fun _ ↦ rfl) hb c hc (by simpa [Fricke,c] using fe) hs val.ne'
    exact ⟨L,hl,by simpa [rank] using ord⟩
  | true =>
    have he : moment E true c = c^2 * ∑' n : ℕ, (E.LFunction n:ℝ)*BSDMordellPrior.OMARN.leadN_I (c*n) := by
      rw [moment,←tsum_mul_left]; apply tsum_congr; intro n
      simp only [kernel,ite_true,BSDFermatFirstMomentBound.J_eq]; ring
    change 0 < moment E true c at pos
    rw [he] at pos
    obtain ⟨L,_,hl,ord⟩ := BSDMordellPrior.OMAF36.leadF2_order_one_of_fe E E.LFunction
      (fun _ ↦ rfl) hb c hc (by simpa [Fricke,c] using fe) hs (pos_of_mul_pos_right pos (sq_nonneg _))
    exact ⟨L,hl,by simpa [rank] using ord⟩

private theorem pair (A B : ℚ) (P M : ℕ) (hp : 0<P) (hm : 0<M)
    (rank : Module.finrank ℤ (short A (-B)).Point=0 ∧ Module.finrank ℤ (short A B).Point=1)
    (pos : 0 < moment (short A B) true (frequency P) ∧ 0 < moment (short A (-B)) false (frequency M))
    (plus : Fricke (short A B) true P) (minus : Fricke (short A (-B)) false M) :
    Affine.NumberField.WeakBSD (short A B) ∧ Affine.NumberField.WeakBSD (short A (-B)) :=
  ⟨of_fricke _ true P hp rank.2 pos.1 plus,of_fricke _ false M hm rank.1 pos.2 minus⟩

theorem pair_m1 (plus : Fricke (short (-1) 1) true 92)
    (minus : Fricke (short (-1) (-1)) false 368) :
    Affine.NumberField.WeakBSD (short (-1) 1) ∧ Affine.NumberField.WeakBSD (short (-1) (-1)) :=
  pair (-1) 1 92 368 (by decide) (by decide) ranks_m1 positive_m1 plus minus

theorem pair_m17 (plus : Fricke (short (-17) 27) true 496)
    (minus : Fricke (short (-17) (-27)) false 124) :
    Affine.NumberField.WeakBSD (short (-17) 27) ∧ Affine.NumberField.WeakBSD (short (-17) (-27)) :=
  pair (-17) 27 496 124 (by decide) (by decide) ranks_m17 positive_m17 plus minus

theorem pair_m55 (plus : Fricke (short (-55) 157) true 368)
    (minus : Fricke (short (-55) (-157)) false 184) :
    Affine.NumberField.WeakBSD (short (-55) 157) ∧ Affine.NumberField.WeakBSD (short (-55) (-157)) :=
  pair (-55) 157 368 184 (by decide) (by decide) ranks_m55 positive_m55 plus minus

end
end BSDShortFrickeCriterion

import BSDQuarticInfinite8
import BSDEvenSemiprimeChecks

/-! Arithmetic part of the shared reduction on every rank-zero congruent-number curve.
The quartic infinitude theorem is by @theopavlove. The two even rank families are by
@rorcores. The same argument applies to any further rank-zero parameter. -/
namespace BSDTriangleRankZero
open WeierstrassCurve.Affine BSDRankSampling BSDQuarticInfinite8

theorem no_triangle {n : ℕ} (hn : n ≠ 0)
    (rankZero : Module.finrank ℤ (congruentCurve n).Point = 0)
    {r s w : ℤ} (hs : 0 < s) (hr : s < r) (hodd : Odd (r-s)) :
    r*s*(r-s)*(r+s) ≠ (n:ℤ)*w^2 := by
  intro he
  let E := curve (n:ℚ)
  have hE : E.IsElliptic := elliptic (by exact_mod_cast hn)
  have hcurve : E = congruentCurve n := by unfold E curve congruentCurve; push_cast; rfl
  have hfg : Module.Finite ℤ E.Point := Module.Finite.iff_addGroup_fg.mpr fg_point_of_numberField
  rw [← hcurve] at rankZero
  have hfin : Finite E.Point := Module.finite_of_fg_torsion _
    (Module.finrank_eq_zero_iff_isTorsion.mp rankZero)
  exact (not_finite_iff_infinite.mpr (infinite_of_quartic hn hs hr hodd he)) hfin

theorem no_triangle_even_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (classes : (p%8=3 ∧ q%8=3) ∨ (p%8=5 ∧ q%8=5))
    {r s w : ℤ} (hs : 0 < s) (hr : s < r) (hodd : Odd (r-s)) :
    r*s*(r-s)*(r+s) ≠ ((2*p*q:ℕ):ℤ)*w^2 := by
  apply no_triangle (mul_ne_zero (mul_ne_zero two_ne_zero hp.ne_zero) hq.ne_zero) _ hs hr hodd
  have hcurve : congruentCurve (2*p*q) =
      (⟨0,0,0,-(2*(p:ℚ)*q)^2,0⟩ : WeierstrassCurve.Affine ℚ) := by
    unfold congruentCurve; push_cast; rfl
  rw [hcurve]
  rcases classes with h | h
  · exact OMARS.leadS_finrank_two_pq_three_three hp hq h.1 h.2 hne
  · exact OMARS.leadS_finrank_two_pq hp hq h.1 h.2 hne
end BSDTriangleRankZero

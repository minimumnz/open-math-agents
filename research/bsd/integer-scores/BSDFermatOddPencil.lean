import BSDFermatShiftedPencil
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! An unbounded opposite-sign progression in the same two-point pencil.
The final implication uses precisely the analytic-rank-one comparison. -/
namespace BSDFermatOddPencil
open BSDFermatShiftedPencil BSDFermatTwistParity BSDFermatTwistCoefficients
open WeierstrassCurve WeierstrassCurve.Affine

theorem of_prime {p : ℕ} (hp : p.Prime) (gt : 7<p) (cong : p ≡ 1205 [MOD 3612]) :
    ∃ d n : ℕ, p∣d ∧ Squarefree d ∧ d%12=5 ∧
      D (p:ℤ)=(n:ℤ)^2*d ∧ 2≤Module.finrank ℤ (E (d:ℤ)).Point := by
  exact of_prime_residue hp gt ((cong.of_dvd (by decide : 301∣3612)).trans (by decide))
    (Or.inr rfl) ((cong.of_dvd (by decide : 12∣3612)).trans (by decide))

private theorem away {d : ℕ} (dm : d%12=5) : Away d := by
  intro p hp hd; by_contra! small
  have h := hp.two_le
  have h4 : p≠4 := fun e ↦ (by decide : ¬Nat.Prime 4) (e ▸ hp)
  rcases (show p=2 ∨ p=3 by omega) with rfl|rfl <;> omega

theorem unbounded (H : ℕ) : ∃ d : ℕ, H<d ∧ Squarefree d ∧ d%12=5 ∧
    2≤Module.finrank ℤ (E (d:ℤ)).Point ∧
    ∃ (L : ℂ → ℂ) (k : ℕ), Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (E (d:ℤ)) L ∧
      meromorphicOrderAt L 1=k ∧ Odd k := by
  obtain ⟨p,hp,pr,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (q:=3612) (a:=1205) (H+7) (by decide) (by decide)
  obtain ⟨d,_,pd,sf,dm,_,low⟩ := of_prime pr (by omega) cong
  have h4 : (d:ℤ)%4=1 := by omega
  have ha := away dm
  obtain ⟨L,ent,cont,_⟩ := BSDFermatCentralTest.exists_magnitude (D:=(d:ℤ)) h4 sf ha
  obtain ⟨k,ord,par⟩ := order h4 sf ha cont
  exact ⟨d,(show H<p by omega).trans_le (Nat.le_of_dvd sf.ne_zero.bot_lt pd),sf,dm,low,
    L,k,ent,cont,ord,par.mpr (show d%3=2 by omega)⟩

/-- Under the classical analytic-rank-one theorem on these twists, the
unbounded family has odd analytic order at least three. -/
theorem odd_order_ge_three
    (one : ∀ (d : ℕ) (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation (E (d:ℤ)) L →
      meromorphicOrderAt L 1=1 → Module.finrank ℤ (E (d:ℤ)).Point=1)
    (H : ℕ) : ∃ (d : ℕ) (L : ℂ → ℂ) (k : ℕ), H<d ∧ Squarefree d ∧ d%12=5 ∧
      2≤Module.finrank ℤ (E (d:ℤ)).Point ∧ Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation (E (d:ℤ)) L ∧ meromorphicOrderAt L 1=k ∧ Odd k ∧ 3≤k := by
  obtain ⟨d,gt,sf,dm,low,L,k,ent,cont,ord,odd⟩ := unbounded H
  refine ⟨d,L,k,gt,sf,dm,low,ent,cont,ord,odd,?_⟩
  have ne : k≠1 := by
    rintro rfl
    have small := one d L cont (by simpa using ord)
    omega
  obtain ⟨j,hj⟩ := odd
  omega

end BSDFermatOddPencil

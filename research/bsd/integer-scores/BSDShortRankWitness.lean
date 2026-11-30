import BSDShortCubicRank
import BSDShortHalvingTest

/-! Positive-rank certificates for short elliptic curves from a single
rational point and modular tests for the cubic and the halving quartic. -/
namespace BSDShortRankWitness
open Polynomial BSDShortHalvingTest BSDRankZeroIsogenyClass WeierstrassCurve
noncomputable section

theorem no_root_mod {a b : ℤ} (q : ℕ)
    (h : ∀ t : ZMod q, t^3+a*t+b≠0) : ∀ x : ℚ, x^3+a*x+b≠0 := by
  intro x hx
  let P : ℤ[X] := X^3+(C a*X+C b)
  have hm : P.Monic := by apply monic_X_pow_add; compute_degree; norm_num
  have he : aeval x P=0 := by simpa [P,add_assoc] using hx
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic hm he
  change x=(z:ℚ) at hz; rw [hz] at hx
  have hi : z^3+a*z+b=0 := by exact_mod_cast hx
  exact h z (by simpa using congrArg (Int.castRingHom (ZMod q)) hi)

theorem rank_pos {a b x y : ℚ} [(short a b).IsElliptic]
    (hn : ∀ t : ℚ, t^3+a*t+b≠0) (h : (short a b).Nonsingular x y)
    (notHalf : ¬∃ Q : (short a b).Point, 2 • Q=.some x y h) :
    0<Module.finrank ℤ (short a b).Point := by
  let : Fact (Irreducible (BSDShortCubicField.f a b)) := ⟨BSDShortCubicField.irreducible hn⟩
  let : AddGroup.FG (short a b).Point := Affine.fg_point_of_numberField
  let : Module.Finite ℤ (short a b).Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have H := AddSubgroup.index_range_nsmul_of_fg (short a b).Point (by decide : (2:ℕ)≠0)
  rw [BSDShortCubicRank.double_kernel a b] at H
  by_contra! hr
  have hi : (nsmulAddMonoidHom (α:=(short a b).Point) 2).range.index=1 := by simpa [show Module.finrank ℤ (short a b).Point=0 by omega] using H
  exact notHalf (AddMonoidHom.range_eq_top.mp (AddSubgroup.index_eq_one.mp hi) _)

end
end BSDShortRankWitness

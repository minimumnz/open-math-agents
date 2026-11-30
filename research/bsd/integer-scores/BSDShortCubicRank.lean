import BSDShortCubicKummer
import BSDShortCubicHalving
import BSDMordellTripling

/-! On any rational short elliptic curve without rational two-torsion,
the cubic square classes represented by its rational points count the rank. -/
namespace BSDShortCubicRank
open BSDShortTwoDivision BSDShortCubicField BSDShortCubicKummer BSDShortCubicHalving BSDRankZeroIsogenyClass
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

variable (a b : ℚ) [Fact (Irreducible (BSDShortCubicField.f a b))] [(short a b).IsElliptic]

def descent := hom (diff_ne_zero a b) (root_eq a b)

theorem kernel : (descent a b).ker=(nsmulAddMonoidHom (α:=(short a b).Point) 2).range := by
  ext P
  constructor
  · cases P with
    | zero => intro _; exact (nsmulAddMonoidHom (α:=(short a b).Point) 2).range.zero_mem
    | some x y h =>
      intro H
      change value (diff_ne_zero a b) x=1 at H
      exact half h ((value_iff _ _).mp H)
  · rintro ⟨Q,rfl⟩
    change descent a b (2 • Q)=0
    rw [map_nsmul]
    change (pointClass (diff_ne_zero a b) Q)^2=1
    exact exponent _ _

omit [(short a b).IsElliptic] in
theorem double_kernel : (nsmulAddMonoidHom (α:=(short a b).Point) 2).ker=⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro P h
  change 2 • P=0 at h
  rw [two_nsmul,←neg_eq_iff_add_eq_zero] at h
  cases P with
  | zero => rfl
  | some x y H =>
    rw [Point.neg_some,Point.some.injEq] at h
    have hy : y=0 := by have e := h.2; simp [Affine.negY,short] at e; linarith
    exact False.elim (no_root (a:=a) (b:=b) x (by simpa [hy] using (equation.mp H.1).symm))

theorem image_card : Nat.card (descent a b).range=2^Module.finrank ℤ (short a b).Point := by
  let : AddGroup.FG (short a b).Point := Affine.fg_point_of_numberField
  let : Module.Finite ℤ (short a b).Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have H := AddSubgroup.index_range_nsmul_of_fg (short a b).Point (by decide : (2:ℕ)≠0)
  rw [double_kernel a b] at H
  rw [←AddSubgroup.index_ker,kernel]
  simpa using H

theorem finite_image : Finite (descent a b).range := Nat.finite_of_card_ne_zero (by rw [image_card]; positivity)

theorem weakBSD_iff : NumberField.WeakBSD (short a b) ↔ ∃ L,
    HasseWeil.HasMeromorphicContinuation (short a b) L ∧
    ∃ r : ℕ, meromorphicOrderAt L 1=r ∧ Nat.card (descent a b).range=2^r := by
  rw [image_card]
  constructor
  · rintro ⟨L,hL,hr⟩; exact ⟨L,hL,_,hr,rfl⟩
  · rintro ⟨L,hL,r,hr,he⟩
    exact ⟨L,hL,by rwa [Nat.pow_right_injective (by decide : 1<(2:ℕ)) he]⟩

end
end BSDShortCubicRank

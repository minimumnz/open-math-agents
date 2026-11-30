import BSDMordellSplitKummer
import BSDMordellRankAndOrders

/-! An exact criterion for weak BSD on every rational Mordell curve in terms of
the two groups of rational cube classes and the analytic order. -/
namespace BSDMordellRankByCubes
open BSDMordellScaling BSDMordellCubicLift WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

private def root {b : ℚ} (h : IsSquare b) := Classical.choose h
private theorem root_eq {b : ℚ} (h : IsSquare b) : (root h)^2=b := by
  rw [pow_two]; exact (Classical.choose_spec h).symm
private theorem root_ne_zero {b : ℚ} (hb : b≠0) (h : IsSquare b) : root h≠0 :=
  fun e ↦ hb (by rw [←root_eq h,e]; norm_num)

def count (b : ℚ) (hb : b≠0) : ℕ :=
  if h : IsSquare b then Nat.card (BSDMordellSplitKummer.hom (root_ne_zero hb h)).range
  else Nat.card (BSDMordellKummer.hom h).range

theorem count_eq_index {b : ℚ} (hb : b≠0) : count b hb=(dualHom b hb).range.index := by
  unfold count
  split_ifs with h
  · rw [←AddSubgroup.index_ker,BSDMordellSplitKummer.kernel]
    have congrIndex {x y : ℚ} (e : x=y) (hx : x≠0) (hy : y≠0) :
        (dualHom x hx).range.index=(dualHom y hy).range.index := by subst y; rfl
    exact congrIndex (root_eq h) _ _
  · exact BSDMordellKummer.image_size h hb

private theorem scale_square (b : ℚ) : IsSquare (-27*(-27*b)) ↔ IsSquare b := by
  constructor
  · rintro ⟨s,hs⟩; exact ⟨s/27,by linarith only [hs]⟩
  · rintro ⟨s,hs⟩; exact ⟨27*s,by rw [hs]; ring⟩

def torsionFactor (b : ℚ) : ℕ := if IsSquare b ∨ IsSquare (-27*b) then 3 else 1

theorem rank_formula {b : ℚ} (hb : b≠0) (hB : -27*b≠0) :
    count b hb*count (-27*b) hB=3^Module.finrank ℤ (curve b).toAffine.Point*torsionFactor b := by
  let B := -27*b
  have := elliptic (b:=B) hB
  have := elliptic (b:= -27*B) (mul_ne_zero (by norm_num) hB)
  have he : (dualHom b hb).range.index=(BSDMordellThreeIsogeny.hom B hB).range.index := by
    change (((tripleScale b hb).symm.toAddMonoidHom.comp (BSDMordellThreeIsogeny.hom B hB)).range).index=_
    rw [AddMonoidHom.range_comp]
    exact AddSubgroup.index_map_of_bijective (tripleScale b hb).symm.bijective _
  rw [count_eq_index,count_eq_index,he,BSDMordellDescentIndex.rank_formula hB, BSDMordellThreeIsogeny.rank_eq b hb]
  simp only [torsionFactor,scale_square,or_comm]

theorem rank_iff {b : ℚ} (hb : b≠0) (hB : -27*b≠0) (r : ℕ) :
    Module.finrank ℤ (curve b).toAffine.Point=r ↔ count b hb*count (-27*b) hB=3^r*torsionFactor b := by
  rw [rank_formula hb hB]
  have ht : 0<torsionFactor b := by unfold torsionFactor; split <;> decide
  exact ⟨fun e ↦ by rw [e],fun e ↦ Nat.pow_right_injective (by decide : 2≤3) (Nat.mul_right_cancel ht e)⟩

theorem weakBSD_iff {b : ℚ} (hb : b≠0) (hB : -27*b≠0) :
    NumberField.WeakBSD (curve b) ↔
      ∃ (L : ℂ → ℂ) (r : ℕ), HasseWeil.HasMeromorphicContinuation (curve b) L ∧
        meromorphicOrderAt L 1=r ∧ count b hb*count (-27*b) hB=3^r*torsionFactor b := by
  constructor
  · rintro ⟨L,hL,hr⟩
    exact ⟨L,_,hL,hr,(rank_iff hb hB _).mp rfl⟩
  · rintro ⟨L,r,hL,ho,hr⟩
    exact ⟨L,hL,by rw [(rank_iff hb hB r).mpr hr]; exact ho⟩

/-- The j-invariant-zero branch of weak BSD over ℚ is equivalent to the
cube-class count and central order identity on positive sixth-power-free models. -/
theorem j_zero_iff :
    (∀ (E : Affine ℚ) [E.IsElliptic], E.j=0 → NumberField.WeakBSD E) ↔
    ∀ (n : ℤ) (hn : 0<n), (∀ p : ℕ, p.Prime → ¬ (p:ℤ)^6 ∣ n) →
      ∃ (L : ℂ → ℂ) (r : ℕ), HasseWeil.HasMeromorphicContinuation (curve (n:ℚ)) L ∧
        meromorphicOrderAt L 1=r ∧
        count n (by exact_mod_cast hn.ne') *
          count (-27*(n:ℚ)) (mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne')) =
          3^r*torsionFactor n := by
  rw [BSDMordellRankAndOrders.j_zero_weakBSD_iff]
  exact ⟨fun H n hn hP ↦ (weakBSD_iff _ _).mp (H n hn hP),
    fun H n hn hP ↦ (weakBSD_iff _ _).mpr (H n hn hP)⟩

end
end BSDMordellRankByCubes

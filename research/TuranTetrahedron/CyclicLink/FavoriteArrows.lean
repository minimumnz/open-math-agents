import Mathlib

namespace CyclicLinkBound.Arrows
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def noCycle (F : V → Option V) : Prop :=
  ∀ a b d, F a = some b → F b = some d → F d ≠ some a

def fits (next : V → V → Prop) (F : V → Option V) : Prop :=
  ∀ s x, F s = some x → next s x

def score (w : V → ℕ) (F : V → Option V) := ∑ s, w s * (F s).elim 0 w

def favored (fav : V → V) (F : V → Option V) :=
  ∑ s, if F s = some (fav s) then 1 else 0

omit [Fintype V] in
/-- Redirecting s to a distinct vertex y can create a directed triangle
only if there is already a two-step return path from y to s. -/
theorem redirect_safe {F : V → Option V} (safe : noCycle F) {s y : V} (ne : y ≠ s)
    (noReturn : ¬ ∃ z, F y = some z ∧ F z = some s) :
    noCycle (Function.update F s (some y)) := by
  let G := Function.update F s (some y)
  have hit : G s = some y := Function.update_self ..
  have off (v : V) (hv : v ≠ s) : G v = F v := Function.update_of_ne hv ..
  have blocked (z : V) (h : G y = some z) (k : G z = some s) : False := by
    by_cases zs : z = s
    · subst z
      exact ne (Option.some.inj (hit.symm.trans k))
    · exact noReturn ⟨z, (off y ne).symm.trans h, (off z zs).symm.trans k⟩
  intro a b d ab bd da
  change G a = some b at ab
  change G b = some d at bd
  change G d = some a at da
  by_cases ha : a = s
  · subst a
    exact blocked d ((Option.some.inj (hit.symm.trans ab)) ▸ bd) da
  by_cases hb : b = s
  · subst b
    exact blocked a ((Option.some.inj (hit.symm.trans bd)) ▸ da) ab
  by_cases hd : d = s
  · subst d
    exact blocked b ((Option.some.inj (hit.symm.trans da)) ▸ ab) bd
  exact safe a b d ((off a ha).symm.trans ab) ((off b hb).symm.trans bd) ((off d hd).symm.trans da)

/-- An optimal partial arrow map can be chosen so that every exceptional
source lies two steps downstream from its favorite target. -/
theorem optimal_favorites (next : V → V → Prop) (w : V → ℕ) (fav : V → V)
    (legal : ∀ s, next s (fav s)) (ne : ∀ s, fav s ≠ s)
    (heavy : ∀ s t, next s t → w t ≤ w (fav s)) :
    ∃ F : V → Option V, fits next F ∧ noCycle F ∧
      (∀ J, fits next J → noCycle J → score w J ≤ score w F) ∧
      ∀ s, F s ≠ some (fav s) → ∃ z, F (fav s) = some z ∧ F z = some s := by
  classical
  let pool := univ.filter (fun F => fits next F ∧ noCycle F)
  have mem (F) : F ∈ pool ↔ fits next F ∧ noCycle F := by simp [pool]
  have h0 : (fun _ => none) ∈ pool := (mem _).mpr (by simp [fits, noCycle])
  obtain ⟨M, hm, top⟩ := exists_max_image pool (score w) ⟨_,h0⟩
  let best := pool.filter (fun F => score w F = score w M)
  have bm (F) : F ∈ best ↔ (fits next F ∧ noCycle F) ∧ score w F = score w M := by simp [best, mem]
  obtain ⟨F, hF, prefer⟩ := exists_max_image best (favored fav) ⟨M,(bm M).mpr ⟨(mem M).mp hm,rfl⟩⟩
  obtain ⟨⟨hf, safe⟩, eq⟩ := (bm F).mp hF
  refine ⟨F, hf, safe, fun J hj sj => (top J ((mem J).mpr ⟨hj,sj⟩)).trans_eq eq.symm, ?_⟩
  intro s ex
  by_contra noReturn
  let J := Function.update F s (some (fav s))
  have hit : J s = some (fav s) := Function.update_self ..
  have off (v : V) (hv : v ≠ s) : J v = F v := Function.update_of_ne hv ..
  have hj : fits next J := by
    intro a b h
    by_cases ha : a = s
    · subst a
      simpa [← Option.some.inj (hit.symm.trans h)] using legal s
    · exact hf a b ((off a ha).symm.trans h)
  have sj := redirect_safe safe (ne s) noReturn
  have inc : score w F ≤ score w J := by
    apply sum_le_sum
    intro v _
    by_cases hv : v = s
    · subst v
      rw [hit]
      apply Nat.mul_le_mul_left
      cases hs : F s with
      | none => exact Nat.zero_le _
      | some t => exact heavy s t (hf s t hs)
    · rw [off v hv]
  have tied := le_antisymm (top J ((mem J).mpr ⟨hj,sj⟩)) (eq ▸ inc)
  have better := prefer J ((bm J).mpr ⟨⟨hj,sj⟩,tied⟩)
  unfold favored at better
  rw [← sum_erase_add _ _ (mem_univ s), ← sum_erase_add _ (fun v => if F v = some (fav v) then 1 else 0) (mem_univ s)] at better
  have same : ∀ v ∈ univ.erase s, J v = F v := fun v hv => off v (mem_erase.mp hv).1
  have rest : (∑ v ∈ univ.erase s, if J v = some (fav v) then 1 else 0) =
      ∑ v ∈ univ.erase s, if F v = some (fav v) then 1 else 0 := by
    apply sum_congr rfl
    intro v hv
    rw [same v hv]
  rw [rest] at better
  simp [hit,ex] at better

omit [Fintype V] [DecidableEq V] in
/-- If the favorite is constant on a colour class, at most one source in
that class can fail to choose it. -/
theorem unique_exception {F : V → Option V} {fav : V → V}
    (blocked : ∀ s, F s ≠ some (fav s) → ∃ z, F (fav s) = some z ∧ F z = some s)
    {s t : V} (same : fav s = fav t) (hs : F s ≠ some (fav s))
    (ht : F t ≠ some (fav t)) : s = t := by
  obtain ⟨a,fa,as'⟩ := blocked s hs
  obtain ⟨b,fb,bt⟩ := blocked t ht
  rw [same] at fa
  obtain rfl : a = b := Option.some.inj (fa.symm.trans fb)
  exact Option.some.inj (as'.symm.trans bt)

#print axioms optimal_favorites
#print axioms unique_exception
end CyclicLinkBound.Arrows

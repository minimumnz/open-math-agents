import ArrowPatterns
import PatternBound

namespace CyclicLinkBound.Arrows
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def optionalWeight (m : V → ℤ) (v : Option V) := v.elim 0 m

/-- Accounting for the optimized arrow map within one source colour. The
difference from giving every group its favorite target comes entirely from
the two distinguished groups, including a zero-sized absent alternative. -/
theorem color_loss {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (colors : ∀ i, c (top i) = i)
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    (m : V → ℤ) (i : Fin 3) (p : Fin 5)
    (enc : ∀ s, action p s = code F top (alt F c top) i s) :
    let A := alt F c top
    let b := m (top (i+1))
    let v := optionalWeight m (A (i+1))
    (∑ x ∈ univ.filter (fun x => c x = i), m x * (b - optionalWeight m (F x))) =
      localLoss p (m (top i)) (optionalWeight m (A i)) b v := by
  classical
  intro A b v
  let S := univ.filter (fun x => c x = i)
  let loss (x : V) := m x * (b - optionalWeight m (F x))
  have ht : top i ∈ S := by simp [S,colors]
  have readWeight {s x} (hx : rep top A i s = some x) (cx : c x = i) :
      value b v (action p s) = optionalWeight m (F x) := by
    rw [enc s]
    unfold code
    change value b v (match rep top A i s with
      | none => some false
      | some u => (F u).map (fun z => decide (z ≠ top (i+1)))) = _
    rw [hx]
    change value b v ((F x).map (fun z => decide (z ≠ top (i+1)))) = optionalWeight m (F x)
    cases h : F x with
    | none => rfl
    | some z =>
      have cz : c z = i+1 := (fitsColor x z h).trans (by rw [cx])
      by_cases eq : z = top (i+1)
      · simp [eq,value,optionalWeight,b]
      · have ha := hits_alt fitsColor blocked h (by simpa [cz] using eq)
        rw [cz] at ha
        simp [eq,value,v,A,ha,optionalWeight]
  have fav := readWeight (s := false) (x := top i) rfl (colors i)
  have outside {x : V} (hx : x ∈ S) (nt : x ≠ top i) (na : A i ≠ some x) : loss x = 0 := by
    have cx := (mem_filter.mp hx).2
    have fx := (outside_groups fitsColor blocked (a := x) (by rwa [cx]) (by rwa [cx])).2
    simp [loss,fx,cx,optionalWeight,b]
  change (∑ x ∈ S, loss x) = _
  rw [← sum_erase_add _ _ ht]
  cases ha : A i with
  | none =>
    have rest : ∑ x ∈ S.erase (top i), loss x = 0 := sum_eq_zero fun x hx =>
      outside (mem_erase.mp hx).2 (mem_erase.mp hx).1 (by simp [ha])
    rw [rest]
    simp [localLoss,optionalWeight,fav,loss]
  | some y =>
    have data := alt_spec ha
    have hy : y ∈ S.erase (top i) := mem_erase.mpr ⟨data.2.1,by simp [S,data.1]⟩
    have other := readWeight (s := true) (x := y) ha data.1
    rw [← sum_erase_add _ _ hy]
    have rest : ∑ x ∈ (S.erase (top i)).erase y, loss x = 0 := by
      apply sum_eq_zero
      intro x hx
      obtain ⟨xy,hx⟩ := mem_erase.mp hx
      exact outside (mem_erase.mp hx).2 (mem_erase.mp hx).1 (by simpa [ha] using xy.symm)
    rw [rest]
    simp [localLoss,optionalWeight,fav,other,loss,add_comm]

def mass (c : V → Fin 3) (m : V → ℤ) (i : Fin 3) :=
  ∑ x ∈ univ.filter (fun x => c x = i), m x

/-- Twice the edges within a colour: all pairs of vertices are joined
except those in the same group. -/
def internal (c : V → Fin 3) (m : V → ℤ) (i : Fin 3) :=
  mass c m i * (mass c m i - 1) - mass c (fun x => m x * (m x - 1)) i

def cross (c : V → Fin 3) (m : V → ℤ) (F : V → Option V) (i : Fin 3) :=
  mass c (fun x => m x * optionalWeight m (F x)) i

private theorem pair_mass {c : V → Fin 3} {top : Fin 3 → V} {F : V → Option V}
    (colors : ∀ i, c (top i) = i) (m : V → ℤ) (hm : ∀ x, 0 ≤ m x) (i : Fin 3) :
    m (top i) + optionalWeight m (alt F c top i) ≤ mass c m i := by
  classical
  let S := univ.filter (fun x => c x = i)
  have ht : top i ∈ S := by simp [S,colors]
  change _ ≤ ∑ x ∈ S, m x
  rw [← sum_erase_add _ _ ht, add_comm]
  apply add_le_add_left
  cases h : alt F c top i with
  | none => exact sum_nonneg fun x _ => hm x
  | some y =>
    obtain ⟨hy,ne,_⟩ := alt_spec h
    exact single_le_sum (fun x _ => hm x) (mem_erase.mpr ⟨ne,by simp [S,hy]⟩)

/-- Sharp bound on the full weighted expression of an optimized arrow
assignment. No singleton assumption on the remaining groups is needed. -/
theorem weighted_link_bound {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (colors : ∀ i, c (top i) = i)
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    (safe : noCycle F) (m : V → ℤ) (hm : ∀ x, 0 ≤ m x)
    (heaviest : ∀ x, m x ≤ m (top (c x))) {k : ℤ}
    (equal : ∀ i, mass c m i = k) (hk : 2 ≤ k) :
    (∑ i, (internal c m i + 2 * cross c m F i)) ≤ 5*k^2-k := by
  classical
  obtain ⟨p,q,r,acts,acyclic,_⟩ := compressed_patterns colors fitsColor blocked safe
  let P : Fin 3 → Fin 5 := ![p,q,r]
  let a (i : Fin 3) := m (top i)
  let u (i : Fin 3) := optionalWeight m (alt F c top i)
  have sizes' (i : Fin 3) : sizes k (a i) (u i) := by
    refine ⟨?_,?_,(pair_mass (F := F) colors m hm i).trans_eq (equal i)⟩
    · unfold u
      cases alt F c top i with
      | none => rfl
      | some y => exact hm y
    · unfold u
      cases h : alt F c top i with
      | none => exact hm _
      | some y => simpa [optionalWeight,a,(alt_spec h).1] using heaviest y
  have inside (i : Fin 3) : internal c m i ≤
      k*(k-1) - (a i*(a i-1) + u i*(u i-1)) := by
    let f (x : V) := m x*(m x-1)
    have nonneg (x : V) : 0 ≤ f x := by
      by_cases h : m x = 0
      · simp [f,h]
      · exact mul_nonneg (hm x) (by have := hm x; omega)
    have h := pair_mass (F := F) colors f nonneg i
    have val : optionalWeight f (alt F c top i) = u i*(u i-1) := by
      unfold u
      cases alt F c top i <;> simp [optionalWeight,f]
    rw [val] at h
    unfold internal
    rw [equal]
    exact sub_le_sub_left h _
  have across (i : Fin 3) : cross c m F i =
      k*a (i+1) - localLoss (P i) (a i) (u i) (a (i+1)) (u (i+1)) := by
    have h := color_loss colors fitsColor blocked m i (P i) (acts i)
    change (∑ x ∈ univ.filter (fun x => c x = i),
      m x*(a (i+1)-optionalWeight m (F x))) = _ at h
    simp_rw [mul_sub] at h
    rw [sum_sub_distrib, ← sum_mul] at h
    change mass c m i * a (i+1) - cross c m F i = _ at h
    rw [equal] at h
    change k * a (i+1) - cross c m F i = localLoss (P i) (a i) (u i) (a (i+1)) (u (i+1)) at h
    linarith
  have bound := pattern_gap acyclic k (a 0) (a 1) (a 2) (u 0) (u 1) (u 2)
    hk (sizes' 0) (sizes' 1) (sizes' 2)
  have h0 := inside 0
  have h1 := inside 1
  have h2 := inside 2
  rw [Fin.sum_univ_three]
  simp_rw [across]
  unfold gap totalLoss at bound
  change _ + 2*(k*a 1 - localLoss p (a 0) (u 0) (a 1) (u 1)) +
    (_ + 2*(k*a 2 - localLoss q (a 1) (u 1) (a 2) (u 2))) +
    (_ + 2*(k*a 0 - localLoss r (a 2) (u 2) (a 0) (u 0))) ≤ _
  linarith

omit [DecidableEq V] in
private theorem score_eq (c : V → Fin 3) (w : V → ℕ) (F : V → Option V) :
    ∑ i, cross c (fun x => (w x : ℤ)) F i = (score w F : ℤ) := by
  classical
  unfold cross mass
  rw [sum_fiberwise_eq_sum_filter]
  simp only [mem_univ, filter_true, score, Nat.cast_sum, Nat.cast_mul]
  apply sum_congr rfl
  intro x _
  cases F x <;> simp [optionalWeight]

/-- The sharp weighted bound for every triangle-free cyclic partial assignment,
with any number of groups and no optimality assumption on its arrows. -/
theorem all_assignments {J : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (colors : ∀ i, c (top i) = i)
    (fitsColor : ∀ v z, J v = some z → c z = c v + 1)
    (safe : noCycle J) (w : V → ℕ) (heaviest : ∀ x, w x ≤ w (top (c x)))
    {k : ℤ} (equal : ∀ i, mass c (fun x => (w x : ℤ)) i = k) (hk : 2 ≤ k) :
    let m (x : V) := (w x : ℤ)
    (∑ i, (internal c m i + 2 * cross c m J i)) ≤ 5*k^2-k := by
  classical
  intro m
  have distinct (s : V) : top (c s+1) ≠ s := by
    intro eq
    have h := colors (c s+1)
    rw [eq] at h
    generalize c s = i at h
    fin_cases i <;> contradiction
  obtain ⟨F,hf,hc,best,blocked⟩ := optimal_favorites
    (fun s z => c z = c s+1) w (fun s => top (c s+1))
    (fun s => colors _) distinct (fun s t h => by simpa [← h] using heaviest t)
  have bound := weighted_link_bound colors hf blocked hc m
    (fun x => Int.natCast_nonneg _) (fun x => by dsimp [m]; exact_mod_cast heaviest x) equal hk
  have cmp : (score w J : ℤ) ≤ (score w F : ℤ) := by exact_mod_cast best J fitsColor safe
  rw [sum_add_distrib, ← mul_sum, score_eq] at bound ⊢
  linarith

#print axioms all_assignments
#print axioms color_loss
#print axioms weighted_link_bound
end CyclicLinkBound.Arrows

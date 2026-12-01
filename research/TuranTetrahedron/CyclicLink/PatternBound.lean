import CyclicLinkBound

namespace CyclicLinkBound

def value (b v : ℤ) : Option Bool → ℤ
  | none => 0
  | some false => b
  | some true => v

def localLoss (i : Fin 5) (a u b v : ℤ) :=
  a * (b - value b v (action i false)) + u * (b - value b v (action i true))

def totalLoss (p : Pattern) (a b c u v w : ℤ) :=
  localLoss p.1 a u b v + localLoss p.2.1 b v c w + localLoss p.2.2 c w a u

def sizes (k a u : ℤ) := 0 ≤ u ∧ u ≤ a ∧ a+u ≤ k

private theorem value_mono {b v : ℤ} (h : 0 ≤ v) (hb : v ≤ b) (x y : Option Bool)
    (le : rank x ≤ rank y) : value b v x ≤ value b v y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some z => cases z <;> simp [value] <;> omega
  | some t => cases t <;> cases y with
    | none => simp [rank] at le
    | some z => cases z <;> simp_all [rank,value]

private theorem local_mono {k a u b v : ℤ} (ha : sizes k a u) (hb : sizes k b v)
    {x y : Fin 5} (le : ∀ s, rank (action x s) ≤ rank (action y s)) :
    localLoss y a u b v ≤ localLoss x a u b v := by
  have h0 := value_mono hb.1 hb.2.1 _ _ (le false)
  have h1 := value_mono hb.1 hb.2.1 _ _ (le true)
  unfold localLoss
  exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (ha.1.trans ha.2.1))
    (mul_le_mul_of_nonneg_left (by omega) ha.1)

def good (p : Pattern) := ∀ (k a b c u v w : ℤ), 2 ≤ k →
  sizes k a u → sizes k b v → sizes k c w →
  0 ≤ gap k a b c u v w (totalLoss p a b c u v w)

private theorem goodness_mono {p q : Pattern} (h : dominates p q = true) (hg : good p) :
    good q := by
  intro k a b c u v w hk ha hb hc
  have order (s : Bool) : rank (action q.1 s) ≤ rank (action p.1 s) ∧
      rank (action q.2.1 s) ≤ rank (action p.2.1 s) ∧ rank (action q.2.2 s) ≤ rank (action p.2.2 s) := by
    have hh := List.all_eq_true.mp h s (by cases s <;> simp)
    exact of_decide_eq_true hh
  have l1 := local_mono ha hb (fun s => (order s).1)
  have l2 := local_mono hb hc (fun s => (order s).2.1)
  have l3 := local_mono hc ha (fun s => (order s).2.2)
  have base := hg k a b c u v w hk ha hb hc
  unfold gap totalLoss at *
  linarith

private theorem good_rotate {p : Pattern} (h : good p) : good (rotate p) := by
  intro k a b c u v w hk ha hb hc
  have base := h k c a b w u v hk hc ha hb
  unfold gap totalLoss rotate at *
  linarith

private theorem listed_good {p : Pattern} (h : p ∈ patterns) : good p := by
  simp [patterns] at h
  rcases h with rfl | rfl | rfl | rfl <;> intro k a b c u v w hk ha hb hc
  all_goals obtain ⟨hu,hua,hau⟩ := ha; obtain ⟨hv,hvb,hbv⟩ := hb; obtain ⟨hw,hwc,hcw⟩ := hc
  all_goals simp [totalLoss,localLoss,action,value]
  · exact case_one ..
  · exact case_two _ _ _ _ _ _ _ hu (by omega)
  · exact case_three _ _ _ _ _ _ _ hu hv hwc (by omega) (by omega) (by omega)
  · exact case_four _ _ _ _ _ _ _ hk hua hvb hwc hau hbv hcw

/-- All triangle-free compressed patterns obey the sharp equal-class bound. -/
theorem pattern_gap {p : Pattern} (h : noTriangle p = true) : good p := by
  have dom := four_cases p.1 p.2.1 p.2.2 h
  obtain ⟨q,hq,comp⟩ := List.any_eq_true.mp dom
  have base := listed_good hq
  simp only [Bool.or_eq_true] at comp
  rcases comp with (h|h)|h
  · exact goodness_mono h base
  · exact goodness_mono h (good_rotate base)
  · exact goodness_mono h (good_rotate (good_rotate base))

#print axioms pattern_gap
end CyclicLinkBound

import GraphProbability

/-! # Even-order margins suffice for the strict friendly-bisection limit -/

namespace FriendlyGraph
open Green91 Filter MeasureTheory Real
open scoped Topology

def strictlyFriendly {n : ℕ} (G : SimpleGraph (Fin n)) :=
  ∃ s : Finset (Fin n), s.card=n/2 ∧ ∀ v, 0<friendliness G s v

private theorem strict_of_equip {n : ℕ} {G : SimpleGraph (Fin n)} {H : ℝ} (pos : 0<H)
    (h : hasEquipartition G H) : strictlyFriendly G := by
  obtain ⟨s,hs,m⟩ := (equipartition_iff _ _).mp h
  exact ⟨s,hs,fun v => by exact_mod_cast pos.trans_le (m v)⟩

theorem odd_prob_ge (k : ℕ) :
    prob (2*(k+1)) (fun G => hasEquipartition G 2) ≤ prob (2*k+1) strictlyFriendly := by
  rw [← prob_restriction (2*k+1)]
  change prob ((2*k+1)+1) _ ≤ _
  apply measure_mono
  intro G h
  exact strict_of_equip (by norm_num : (0:ℝ)<2-1) (delete_balanced h)

theorem all_friendly_of_even_two
    (h : Tendsto (fun k : ℕ => prob (2*k) fun G => hasEquipartition G 2) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => prob n strictlyFriendly) atTop (𝓝 1) := by
  let a (k : ℕ) := prob (2*k) (fun G => hasEquipartition G 2)
  have idx : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have next : Tendsto (fun n : ℕ => n/2+1) atTop atTop := by
    apply tendsto_atTop.mpr; intro b
    filter_upwards [idx.eventually_ge_atTop b] with n hn
    change b≤n/2 at hn; omega
  have low : Tendsto (fun n : ℕ => min (a (n/2)) (a (n/2+1))) atTop (𝓝 1) := by
    simpa using (h.comp idx).min (h.comp next)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low (tendsto_const_nhds (x := (1:ENNReal)))
  · intro n
    by_cases even : n=2*(n/2)
    · apply (min_le_left _ _).trans
      conv_rhs => rw [even]
      apply measure_mono
      intro G hg
      exact strict_of_equip (by norm_num : (0:ℝ)<2) hg
    · apply (min_le_right _ _).trans
      have odd : n=2*(n/2)+1 := by omega
      conv_rhs => rw [odd]
      exact odd_prob_ge _
  · intro n; unfold prob; exact prob_le_one

theorem all_friendly_of_even_margin {c : ℝ} (hc : 0<c)
    (h : Tendsto (fun k : ℕ => prob (2*k) (fun G => hasEquipartition G (c*sqrt (2*k:ℕ)))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => prob n strictlyFriendly) atTop (𝓝 1) := by
  apply all_friendly_of_even_two
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h (tendsto_const_nhds (x := (1:ENNReal)))
  · have double : Tendsto (fun k : ℕ => (2*k:ℕ)) atTop atTop := by
      apply tendsto_atTop.mpr; intro b
      filter_upwards [eventually_ge_atTop b] with k hk
      omega
    have grow := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp double)).eventually_ge_atTop (2/c)
    filter_upwards [grow] with k hk
    have big : (2:ℝ) ≤ c*sqrt (2*k:ℕ) := by
      change 2/c ≤ sqrt (2*k:ℕ) at hk
      simpa [mul_comm] using (div_le_iff₀ hc).mp hk
    apply measure_mono
    intro G hg
    obtain ⟨s,hs,m⟩ := (equipartition_iff _ _).mp hg
    exact (equipartition_iff _ _).mpr ⟨s,hs,fun v => big.trans (m v)⟩
  · exact Filter.Eventually.of_forall fun k => by unfold prob; exact prob_le_one

#print axioms all_friendly_of_even_margin
end FriendlyGraph

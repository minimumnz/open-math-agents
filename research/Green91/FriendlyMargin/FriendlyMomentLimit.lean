import BisectionMoments

/-! # Even-order friendly partitions from two moment bounds and graph isoperimetry -/

namespace FriendlyGraph
open Green91 Filter MeasureTheory Real Set
open scoped Topology

noncomputable def targetMargin (c : ℝ) (k : ℕ) : ℝ := c*√(2*k:ℕ)

/-- A first moment and a bounded relative second moment for the half-size
subsets witnessing a positive square-root margin. -/
def momentInput : Prop := ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ k : ℕ in atTop,
    0<uniformMean (n := 2*k) (fun G => (witnessCount (targetMargin c k) G : ℝ)) ∧
    uniformMean (n := 2*k) (fun G => (witnessCount (targetMargin c k) G : ℝ)^2) ≤
      C*(uniformMean (n := 2*k) (fun G => (witnessCount (targetMargin c k) G : ℝ)))^2

/-- The fixed-fraction corollary of Proposition 2.3: an edit radius below
any fixed multiple of sqrt(n) eventually doubles all invariant families up to
mass one half. -/
def expansionInput : Prop := ∀ δ : ℝ, 0<δ → ∀ᶠ k : ℕ in atTop,
    ∃ r : ℕ, 1≤r ∧ (r:ℝ) ≤ δ*√(2*k:ℕ) ∧ doublesInvariant (2*k) r

theorem even_mass_two (mom : momentInput) (expansion : expansionInput) :
    Tendsto (fun k : ℕ => graphMass {G : SimpleGraph (Fin (2*k)) | hasEquipartition G 2}) atTop (𝓝 1) := by
  obtain ⟨c,C,posC0,posC,moments⟩ := mom
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε := min ((1-a)/2) (1/C)
    have ep : 0<ε := lt_min (by linarith) (by positivity)
    obtain ⟨j,power⟩ := pow_unbounded_of_one_lt ((1/2:ℝ)/ε) (by norm_num : (1:ℝ)<2)
    have size := ((div_lt_iff₀ ep).mp power).le
    let L : ℕ := 2*j+1
    have lp : 0 < (L:ℝ) := by dsimp [L]; positivity
    let δ : ℝ := c/(2*L)
    have dp : 0<δ := by dsimp [δ]; positivity
    have doubleN : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
      apply tendsto_atTop.mpr; intro b
      filter_upwards [eventually_ge_atTop b] with k hk
      omega
    have growing := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp doubleN)).eventually_ge_atTop (4/c)
    filter_upwards [moments,expansion δ dp,growing] with k mk radii hk
    change 4/c ≤ √(2*k:ℕ) at hk
    obtain ⟨r,hr,small,growth⟩ := radii
    have p := moment_probability posC mk.1 mk.2
    have amp := margin_boost hr growth size ((min_le_right _ _).trans p)
    have rad : (L:ℝ)*r ≤ c*√(2*k:ℕ)/2 := by
      calc _ ≤ (L:ℝ)*(δ*√(2*k:ℕ)) := mul_le_mul_of_nonneg_left small lp.le
           _ = _ := by dsimp [δ]; field_simp
    have big := (div_le_iff₀ posC0).mp hk
    have lower : 2 ≤ targetMargin c k-(L:ℝ)*r := by unfold targetMargin; nlinarith
    have incl : {G : SimpleGraph (Fin (2*k)) | hasEquipartition G (targetMargin c k-(L:ℝ)*r)}
          ⊆ {G | hasEquipartition G 2} := by
      intro G h
      obtain ⟨s,card,hm⟩ := (equipartition_iff _ _).mp h
      exact (equipartition_iff _ _).mpr ⟨s,card,fun v => lower.trans (hm v)⟩
    have final := amp.trans (graphMass_strict.monotone incl)
    have e : ε≤(1-a)/2 := min_le_left _ _
    linarith
  · intro b hb
    apply Eventually.of_forall
    intro k
    exact ((graphMass_strict.monotone (subset_univ _)).trans_eq (graphMass_univ _)).trans_lt hb

theorem even_friendly_two (mom : momentInput) (expansion : expansionInput) :
    Tendsto (fun k : ℕ => prob (2*k) fun G => ∃ s : Finset (Fin (2*k)),
      s.card=k ∧ ∀ v, 2≤friendliness G s v) atTop (𝓝 1) := by
  have h := even_mass_two mom expansion
  have eq (k : ℕ) (G : SimpleGraph (Fin (2*k))) : hasEquipartition G 2 ↔
      ∃ s : Finset (Fin (2*k)), s.card=k ∧ ∀ v, 2≤friendliness G s v := by
    rw [equipartition_iff]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    constructor <;> rintro ⟨s,card,good⟩ <;> exact ⟨s,card,fun v => by exact_mod_cast good v⟩
  have h' : Tendsto (fun k : ℕ => prob (2*k) fun G => hasEquipartition G 2) atTop (𝓝 1) := by
    rw [← ENNReal.tendsto_toReal_iff (fun k => (show prob (2*k) _ ≠ ⊤ from measure_ne_top _ _)) ENNReal.one_ne_top]
    simpa only [ENNReal.toReal_one,graphMass,Set.mem_ofPred_eq] using h
  simpa only [eq] using h'

#print axioms even_friendly_two
end FriendlyGraph

import FormalConjectures.GreensOpenProblems.«91»

/-!
# Friendly graph bisections from the variational, moment and expansion estimates

This reduction follows Sections 2 and 3 of Minzer, Sah and Sawhney. It keeps
the scalar and overlap Gaussian optimizations, the two graph moment estimates,
and permutation-invariant graph expansion visible as separately checkable
statements. The normalized expectation below counts a partition by its
distinguished side. Counting unordered partitions changes only absolute constants.

The proof rounds thresholds onto the integer lattice, absorbs the diagonal
term in the second moment, applies Cauchy-Schwarz, doubles graph neighborhoods
and handles odd orders by deletion of the last vertex.
https://www.mit.edu/~asah/papers/2305.03543.pdf
-/

namespace OMA.R_Green91_green_91_variants_all_friendly_R2
open scoped Classical

namespace FriendlyGraph

open Green91 Filter MeasureTheory
open scoped Topology
open scoped Classical

/-- Number of neighbors in a given side of the partition. -/
private noncomputable def degreeInto {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w ∧ w∈s).card

/-- Definition 1.1 in Minzer, Sah and Sawhney, with the second side represented by the complement. -/
private def hasEquipartition {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℝ) : Prop :=
  ∃ s : Finset (Fin n), s.card ≤ sᶜ.card+1 ∧ sᶜ.card ≤ s.card+1 ∧
    (∀ v∈s, H + degreeInto G sᶜ v ≤ degreeInto G s v) ∧
    (∀ v∈sᶜ, H + degreeInto G s v ≤ degreeInto G sᶜ v)

theorem friendliness_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    friendliness G sᶜ v = friendliness G s v := by
  classical
  by_cases hv : v∈s <;> simp [friendliness,hv]

theorem friendliness_side {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    friendliness G s v = if v∈s then (degreeInto G s v : ℤ)-degreeInto G sᶜ v
      else (degreeInto G sᶜ v : ℤ)-degreeInto G s v := by
  classical
  by_cases h : v∈s <;> simp [friendliness,degreeInto,h]

theorem equipartition_iff {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℝ) :
    hasEquipartition G H ↔ ∃ s : Finset (Fin n), s.card = n/2 ∧ ∀ v, H ≤ (friendliness G s v : ℝ) := by
  classical
  constructor
  · rintro ⟨s,a,b,hs,hc⟩
    have f (v : Fin n) : H ≤ (friendliness G s v : ℝ) := by
      rw [friendliness_side]
      by_cases hv : v∈s
      · rw [if_pos hv]; push_cast; linarith [hs v hv]
      · rw [if_neg hv]; push_cast; linarith [hc v (Finset.mem_compl.mpr hv)]
    have eqn := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at eqn
    by_cases small : s.card ≤ sᶜ.card
    · exact ⟨s,by omega,f⟩
    · exact ⟨sᶜ,by omega,fun v => by simpa only [friendliness_compl] using f v⟩
  · rintro ⟨s,h,f⟩
    have eqn := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at eqn
    refine ⟨s,by omega,by omega,?_,?_⟩
    · intro v hv
      have e := f v
      rw [friendliness_side,if_pos hv] at e
      push_cast at e; linarith
    · intro v hv
      have e := f v
      rw [friendliness_side,if_neg (Finset.mem_compl.mp hv)] at e
      push_cast at e; linarith

end FriendlyGraph

namespace FriendlyGraph

open Green91 Finset
open scoped Classical

private def restrictSide {n : ℕ} (s : Finset (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun v => v.castSucc ∈ s

@[simp] theorem mem_restrictSide {n : ℕ} {s : Finset (Fin (n+1))} {v : Fin n} :
    v∈restrictSide s ↔ v.castSucc∈s := by simp [restrictSide]

private theorem split_count {n : ℕ} (p : Fin (n+1) → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun i : Fin n => p i.castSucc).card +
      (if p (Fin.last n) then 1 else 0) := by
  simp only [card_filter]
  rw [Fin.sum_univ_castSucc]

theorem restrict_card {n : ℕ} (s : Finset (Fin (n+1))) :
    s.card = (restrictSide s).card + (if Fin.last n∈s then 1 else 0) := by
  simpa [restrictSide] using split_count (fun i => i∈s)

theorem friendliness_delete {n : ℕ} (G : SimpleGraph (Fin (n+1))) (s : Finset (Fin (n+1)))
    (v : Fin n) :
    let diff := friendliness G s v.castSucc - friendliness (G.comap Fin.castSucc) (restrictSide s) v
    diff = if G.Adj v.castSucc (Fin.last n) then
      (if Fin.last n∈s ↔ v.castSucc∈s then 1 else -1) else 0 := by
  classical
  dsimp only
  unfold friendliness
  rw [split_count (fun w => G.Adj v.castSucc w ∧ (w∈s ↔ v.castSucc∈s)),
      split_count (fun w => G.Adj v.castSucc w ∧ ¬ (w∈s ↔ v.castSucc∈s))]
  simp only [SimpleGraph.comap_adj,mem_restrictSide,Nat.cast_add]
  by_cases adj : G.Adj v.castSucc (Fin.last n) <;>
    by_cases same : (Fin.last n∈s ↔ v.castSucc∈s) <;> simp [adj,same]

/-- On 2k+2 vertices both sides have k+1 vertices. After deletion the two sides
have k and k+1 vertices, and every surviving margin decreases by at most one. -/
theorem delete_balanced {k : ℕ} {G : SimpleGraph (Fin ((2*k+1)+1))} {H : ℝ}
    (h : hasEquipartition G H) : hasEquipartition (G.comap Fin.castSucc) (H-1) := by
  classical
  obtain ⟨s,card,margin⟩ := (equipartition_iff G H).mp h
  let t := restrictSide s
  have size := restrict_card s
  have tc : t.card=k ∨ t.card=k+1 := by
    dsimp [t]; split_ifs at size <;> omega
  have bound (v : Fin (2*k+1)) : H-1 ≤ (friendliness (G.comap Fin.castSucc) t v : ℝ) := by
    have difference := friendliness_delete G s v
    dsimp only at difference
    have le : friendliness G s v.castSucc - friendliness (G.comap Fin.castSucc) t v ≤ 1 := by
      change _ - friendliness _ (restrictSide s) _ ≤ _
      rw [difference]; split_ifs <;> norm_num
    have e : (friendliness G s v.castSucc : ℝ) - (friendliness (G.comap Fin.castSucc) t v : ℝ) ≤ 1 := by
      exact_mod_cast le
    linarith [margin v.castSucc]
  apply (equipartition_iff _ _).mpr
  rcases tc with sm | big
  · exact ⟨t,by omega,bound⟩
  · exact ⟨tᶜ,by rw [card_compl,Fintype.card_fin]; omega,
      fun v => by simpa only [friendliness_compl] using bound v⟩

end FriendlyGraph

namespace FriendlyGraph

open Finset
open scoped Classical

private def extendRel {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Fin (n+1) → Fin (n+1) → Prop :=
  Fin.lastCases (Fin.lastCases False (fun j => j∈S))
    (fun i => Fin.lastCases (i∈S) (fun j => G.Adj i j))

private def extendGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin (n+1)) where
  Adj := extendRel G S
  symm := by
    constructor
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [extendRel,SimpleGraph.adj_comm]
  loopless := by
    constructor
    intro i
    induction i using Fin.lastCases <;> simp [extendRel]

private noncomputable def lastNeighbors {n : ℕ} (G : SimpleGraph (Fin (n+1))) :=
  univ.filter fun i : Fin n => G.Adj i.castSucc (Fin.last n)

private noncomputable def splitGraph (n : ℕ) : SimpleGraph (Fin (n+1)) ≃ SimpleGraph (Fin n) × Finset (Fin n) where
  toFun G := (G.comap Fin.castSucc,lastNeighbors G)
  invFun pair := extendGraph pair.1 pair.2
  left_inv G := by
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [extendGraph,extendRel,lastNeighbors,SimpleGraph.adj_comm,SimpleGraph.comap_adj]
  right_inv pair := by
    rcases pair with ⟨G,S⟩
    apply Prod.ext
    · ext i j
      simp [extendGraph,extendRel,SimpleGraph.comap_adj]
    · ext i
      simp [lastNeighbors,extendGraph,extendRel]

end FriendlyGraph

namespace FriendlyGraph

open Green91 Finset MeasureTheory ProbabilityTheory unitInterval
open scoped Classical

private noncomputable def halfParam : Set.Icc (0:ℝ) 1 := ⟨1/2,by norm_num⟩

private theorem fair_atom {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) halfParam {G} = (2:ENNReal)⁻¹ ^ n.choose 2 := by
  classical
  rw [SimpleGraph.binomialRandom_singleton]
  have h : toNNReal halfParam = (2:NNReal)⁻¹ := by ext; norm_num [halfParam]
  have h' : toNNReal (unitInterval.symm halfParam) = (2:NNReal)⁻¹ := by
    ext; norm_num [halfParam,unitInterval.symm]
  rw [h,h']
  have hn : G.edgeSet.ncard ≤ n.choose 2 := by
    simpa only [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← G.edgeFinset_card,Fintype.card_fin] using
      (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  simp only [ENNReal.coe_inv (by norm_num : (2:NNReal)≠0),ENNReal.coe_ofNat,←pow_add,Nat.card_fin,
    Nat.add_sub_of_le hn]

theorem prob_count (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = (Nat.card {G // P G} : ENNReal) * (2:ENNReal)⁻¹ ^ n.choose 2 := by
  classical
  let _ : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => by
    have e := SimpleGraph.measurable_edgeSet (V := Fin n) (measurableSet_singleton G.edgeSet)
    convert e using 1
    ext K
    exact SimpleGraph.edgeSet_injective.eq_iff.symm⟩
  let s := univ.filter P
  have hs : (s : Set (SimpleGraph (Fin n))) = {G | P G} := by ext; simp [s]
  change SimpleGraph.binomialRandom (Fin n) halfParam _ = _
  rw [← hs,←sum_measure_singleton]
  simp only [fair_atom,sum_const,nsmul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

private noncomputable def eventExtension (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    {G : SimpleGraph (Fin (n+1)) // P (G.comap Fin.castSucc)} ≃ {G // P G} × Finset (Fin n) where
  toFun G := (⟨_,G.2⟩,lastNeighbors G.1)
  invFun p := ⟨(splitGraph n).symm (p.1.1,p.2),by
    have h := congrArg Prod.fst ((splitGraph n).apply_symm_apply (p.1.1,p.2))
    change ((splitGraph n).symm (p.1.1,p.2)).comap Fin.castSucc = p.1.1 at h
    rw [h]; exact p.1.2⟩
  left_inv G := by apply Subtype.ext; exact (splitGraph n).symm_apply_apply G.1
  right_inv p := by
    have h := (splitGraph n).apply_symm_apply (p.1.1,p.2)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : SimpleGraph (Fin n) × Finset (Fin n) => q.2) h)

theorem prob_restriction (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob (n+1) (fun G => P (G.comap Fin.castSucc)) = prob n P := by
  rw [prob_count,prob_count,Nat.card_congr (eventExtension n P),Nat.card_prod]
  have hc : Nat.card (Finset (Fin n)) = 2^n := by simp [Nat.card_eq_fintype_card]
  rw [hc,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
  push_cast
  have cancel : (2:ENNReal)^n * ((2:ENNReal)⁻¹)^n = 1 := by rw [←mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow]
  calc _ = (Nat.card {G // P G} : ENNReal) * ((2:ENNReal)^n * ((2:ENNReal)⁻¹)^n) * ((2:ENNReal)⁻¹)^n.choose 2 := by ring
       _ = _ := by rw [cancel,mul_one]

end FriendlyGraph

namespace FriendlyGraph

open Green91 Filter MeasureTheory Real
open scoped Topology

private def strictlyFriendly {n : ℕ} (G : SimpleGraph (Fin n)) :=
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

end FriendlyGraph

namespace FriendlyGraph

open Green91 Finset
open scoped Classical symmDiff

private noncomputable def edgeSign {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v w : Fin n) : ℤ :=
  if G.Adj v w then (if w∈s ↔ v∈s then 1 else -1) else 0

theorem signed_sum {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    friendliness G s v = ∑ w, edgeSign G s v w := by
  classical
  unfold friendliness
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,←sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold edgeSign
  by_cases h : G.Adj v w <;> by_cases k : (w∈s ↔ v∈s) <;> simp [h,k]

end FriendlyGraph

namespace FriendlyExpansion

open Set Function

variable {Ω : Type*}

/-- Closed one-step neighborhood in a symmetric relation. -/
private def expand (R : Ω → Ω → Prop) (A : Set Ω) : Set Ω := {y | ∃ x∈A, R x y}

private theorem separated {R : Ω → Ω → Prop} (symm : ∀ x y, R x y → R y x)
    {A B : Set Ω} (k : ℕ) (h : B ⊆ ((expand R)^[k] A)ᶜ) : (expand R)^[k] B ⊆ Aᶜ := by
  induction k generalizing A B with
  | zero => exact fun _ hb ha => h hb ha
  | succ k ih =>
    rw [iterate_succ_apply] at h
    have mid := ih (A := expand R A) (B := B) h
    rw [iterate_succ_apply']
    rintro x ⟨y,hy,hyx⟩ hx
    exact mid hy ⟨x,hx,symm _ _ hyx⟩

/-- The lower bound after k iterations is the smaller of one half and 2^k times
the initial mass. Only the families on which the expansion estimate applies need
belong to the admissible class. -/
theorem iterated_lower {N : Set Ω → Set Ω} {mass : Set Ω → ℝ}
    {ok : Set Ω → Prop} (closed : ∀ A, ok A → ok (N A))
    (double : ∀ A, ok A → min (1/2) (2*mass A) ≤ mass (N A))
    {A : Set Ω} (ha : ok A) (k : ℕ) :
    ok (N^[k] A) ∧ min (1/2) (2^k*mass A) ≤ mass (N^[k] A) := by
  induction k with
  | zero => simpa using And.intro ha (min_le_right (1/2:ℝ) (mass A))
  | succ k ih =>
    rw [iterate_succ_apply']
    refine ⟨closed _ ih.1,?_⟩
    apply le_trans _ (double _ ih.1)
    apply le_min (min_le_left _ _)
    rw [pow_succ]
    rcases le_total (1/2:ℝ) (2^k*mass A) with cut|cut
    · rw [min_eq_left cut] at ih
      exact (min_le_left _ _).trans (by linarith [ih.2])
    · rw [min_eq_right cut] at ih
      exact (min_le_right _ _).trans (by linarith [ih.2])

theorem boost {R : Ω → Ω → Prop} {mass : Set Ω → ℝ} {ok : Set Ω → Prop}
    (symm : ∀ x y, R x y → R y x) (mono : Monotone mass)
    (comp : ∀ A, mass Aᶜ=1-mass A)
    (closed : ∀ A, ok A → ok (expand R A)) (compl : ∀ A, ok A → ok Aᶜ)
    (double : ∀ A, ok A → min (1/2) (2*mass A) ≤ mass (expand R A))
    (cross : ∀ A, ok A → 1/2 ≤ mass A → 1/2 < mass (expand R A))
    {A : Set Ω} (ha : ok A) (k : ℕ) {ε : ℝ} (size : 1/2 ≤ 2^k*ε) (start : ε ≤ mass A) :
    1-ε ≤ mass ((expand R)^[k+(k+1)] A) := by
  let N := expand R
  let B := (N^[k+(k+1)] A)ᶜ
  have left := iterated_lower closed double ha k
  have half : 1/2 ≤ mass (N^[k] A) := by
    apply le_trans _ left.2
    exact le_min le_rfl (size.trans (mul_le_mul_of_nonneg_left start (by positivity)))
  have more := cross _ left.1 half
  have full := iterated_lower closed double ha (k+(k+1))
  have right := iterated_lower closed double (compl _ full.1) k
  by_contra! tooSmall
  have far : ε ≤ mass B := by unfold B; rw [comp]; linarith
  have bhalf : 1/2 ≤ mass (N^[k] B) := by
    apply le_trans _ right.2
    exact le_min le_rfl (size.trans (mul_le_mul_of_nonneg_left far (by positivity)))
  have sep : N^[k] B ⊆ (N^[k+1] A)ᶜ := by
    apply separated symm
    unfold B
    rw [iterate_add_apply]
  have upper := mono sep
  rw [comp,iterate_succ_apply'] at upper
  linarith

end FriendlyExpansion

namespace FriendlyGraph

open Green91 Finset FriendlyExpansion
open scoped Classical

private noncomputable def editedNeighbors {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n) :=
  univ.filter fun w => ¬ (G.Adj v w ↔ H.Adj v w)

/-- The closed ball relation for the maximum degree of the edge symmetric difference. -/
private def editWithin {n : ℕ} (r : ℕ) (G H : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (editedNeighbors G H v).card ≤ r

theorem edit_refl {n r : ℕ} (G : SimpleGraph (Fin n)) : editWithin r G G := by
  intro v; simp [editedNeighbors]

theorem edit_symm {n r : ℕ} {G H : SimpleGraph (Fin n)} (h : editWithin r G H) : editWithin r H G := by
  intro v; simpa [editedNeighbors,iff_comm] using h v

theorem edit_triangle {n a b : ℕ} {G H K : SimpleGraph (Fin n)}
    (left : editWithin a G H) (right : editWithin b H K) : editWithin (a+b) G K := by
  intro v
  have sub : editedNeighbors G K v ⊆ editedNeighbors G H v ∪ editedNeighbors H K v := by
    intro w hw
    simp only [editedNeighbors,mem_union,mem_filter,mem_univ,true_and] at hw ⊢
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (left v) (right v)))

theorem margin_edit_bound {n : ℕ} (G H : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    |friendliness G s v-friendliness H s v| ≤ ((editedNeighbors G H v).card : ℤ) := by
  classical
  have edge (w : Fin n) : |edgeSign G s v w-edgeSign H s v w| ≤
      if ¬ (G.Adj v w ↔ H.Adj v w) then (1:ℤ) else 0 := by
    unfold edgeSign
    by_cases e : G.Adj v w <;> by_cases f : H.Adj v w <;>
      by_cases same : (w∈s ↔ v∈s) <;> norm_num [e,f,same]
  simp only [signed_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have e := sum_le_sum (s := univ) (fun w _ => edge w)
  simpa [editedNeighbors,sum_ite] using e

theorem equipartition_under_edits {n r : ℕ} {G H : SimpleGraph (Fin n)} {margin : ℝ}
    (dist : editWithin r G H) (h : hasEquipartition G margin) : hasEquipartition H (margin-r) := by
  obtain ⟨s,card,good⟩ := (equipartition_iff G _).mp h
  refine (equipartition_iff H _).mpr ⟨s,card,fun v => ?_⟩
  have bound := (abs_le.mp (margin_edit_bound G H s v)).2
  have e : (friendliness G s v : ℝ) - (friendliness H s v : ℝ) ≤ r := by
    exact_mod_cast bound.trans (Int.ofNat_le.mpr (dist v))
  linarith [good v]

theorem iterated_margin {n r : ℕ} (margin : ℝ) (k : ℕ) :
    (expand (editWithin (n := n) r))^[k] {G | hasEquipartition G margin} ⊆
      {G | hasEquipartition G (margin-(k:ℝ)*r)} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rintro H ⟨G,hG,hGH⟩
    have h := equipartition_under_edits hGH (ih hG)
    change hasEquipartition H _
    convert h using 1 <;> push_cast <;> ring

end FriendlyGraph

namespace FriendlyGraph

open Green91 Finset MeasureTheory Set FriendlyExpansion
open scoped Classical

private theorem one_edge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    editWithin 1 G (G.deleteEdges {e}) := by
  intro v
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have eq {w : Fin n} (h : w∈editedNeighbors G (G.deleteEdges {e}) v) : s(v,w)=e := by
    simp only [editedNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff] at h
    tauto
  have p := (eq ha).trans (eq hb).symm
  simp at p; rcases p with h|⟨h,k⟩; exact h; exact k.trans h

private theorem no_boundary_constant {n : ℕ} {A : Set (SimpleGraph (Fin n))}
    (h : ∀ G H, editWithin 1 G H → (G∈A ↔ H∈A)) (G : SimpleGraph (Fin n)) :
    G∈A ↔ (⊥ : SimpleGraph (Fin n))∈A := by
  classical
  by_cases empty : G.edgeFinset=∅
  · rw [G.edgeFinset_eq_empty.mp empty]
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let H := G.deleteEdges (↑({e} : Finset _) : Set _)
  have smaller : H.edgeFinset.card < G.edgeFinset.card := by
    simp only [H,SimpleGraph.edgeFinset_deleteEdges,Finset.sdiff_singleton_eq_erase]
    exact Finset.card_erase_lt_of_mem he
  exact (h G H (by simpa [H] using one_edge G e)).trans (no_boundary_constant h H)
termination_by G.edgeFinset.card
decreasing_by
  classical
  simp only [SimpleGraph.edgeFinset_deleteEdges,Finset.sdiff_singleton_eq_erase]
  exact Finset.card_erase_lt_of_mem he

theorem proper_family_growth {n r : ℕ} (hr : 1≤r) {A : Set (SimpleGraph (Fin n))}
    (nonempty : A.Nonempty) (proper : A ≠ univ) : A ⊂ expand (editWithin r) A := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun G h => ⟨G,h,edit_refl G⟩,?_⟩
  intro eqn
  have step {G H : SimpleGraph (Fin n)} (dist : editWithin 1 G H) (mem : G∈A) : H∈A := by
    rw [eqn]; exact ⟨G,mem,fun v => (dist v).trans hr⟩
  have constant := no_boundary_constant (A := A) (fun _ _ dist => ⟨step dist,step (edit_symm dist)⟩)
  obtain ⟨G,hG⟩ := nonempty
  exact proper (Set.eq_univ_of_forall (fun H => (constant H).mpr ((constant G).mp hG)))

private noncomputable def graphMass {n : ℕ} (A : Set (SimpleGraph (Fin n))) : ℝ := (prob n (· ∈ A)).toReal

theorem graphMass_count {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    graphMass A = A.ncard * (2:ℝ)⁻¹^n.choose 2 := by
  unfold graphMass
  rw [prob_count,←Nat.card_coe_set_eq]
  simp

theorem graphMass_strict {n : ℕ} : StrictMono (@graphMass n) := by
  intro A B sub
  rw [graphMass_count,graphMass_count]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Set.ncard_lt_ncard sub) (by positivity)

theorem graphMass_univ (n : ℕ) : graphMass (univ : Set (SimpleGraph (Fin n)))=1 := by
  simp [graphMass,prob]

theorem graphMass_compl {n : ℕ} (A : Set (SimpleGraph (Fin n))) : graphMass Aᶜ=1-graphMass A := by
  have sum := graphMass_univ n
  rw [graphMass_count] at sum
  rw [graphMass_count,graphMass_count]
  have hc := Set.ncard_add_ncard_compl A
  rw [Set.ncard_univ] at sum
  have cast : (A.ncard:ℝ)+(Aᶜ.ncard:ℝ)=Nat.card (SimpleGraph (Fin n)) := by exact_mod_cast hc
  rw [←cast,add_mul] at sum
  linarith

theorem graphMass_cross {n r : ℕ} (hr : 1≤r) (A : Set (SimpleGraph (Fin n)))
    (half : 1/2 ≤ graphMass A) : 1/2 < graphMass (expand (editWithin r) A) := by
  by_cases full : A=univ
  · have h := graphMass_strict.monotone (show A⊆expand (editWithin r) A from fun G m => ⟨G,m,edit_refl G⟩)
    rw [full,graphMass_univ] at h; rw [full]; linarith
  have ne : A.Nonempty := by
    by_contra! empty
    rw [empty,graphMass_count] at half
    simp at half
    norm_num at half
  exact half.trans_lt (graphMass_strict (proper_family_growth hr ne full))

end FriendlyGraph

namespace FriendlyGraph

open Green91 Finset FriendlyExpansion Set
open scoped Classical

private def permInvariant {n : ℕ} (A : Set (SimpleGraph (Fin n))) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) G, G∈A ↔ G.comap e∈A

private theorem edit_relabel {n r : ℕ} (e : Equiv.Perm (Fin n)) {G H : SimpleGraph (Fin n)}
    (h : editWithin r G H) : editWithin r (G.comap e) (H.comap e) := by
  intro v
  have eq : (editedNeighbors (G.comap e) (H.comap e) v).card = (editedNeighbors G H (e v)).card :=
    Finset.card_equiv e (fun i => by simp [editedNeighbors,SimpleGraph.comap_adj])
  exact eq.trans_le (h _)

private theorem invariant_of_forward {n : ℕ} {A : Set (SimpleGraph (Fin n))}
    (h : ∀ (e : Equiv.Perm (Fin n)) G, G∈A → G.comap e∈A) : permInvariant A := by
  intro e G
  refine ⟨h e G,fun m => ?_⟩
  have eq : (G.comap e).comap e.symm = G := by ext; simp
  exact eq ▸ h e.symm _ m

private theorem invariant_expand {n r : ℕ} (A : Set (SimpleGraph (Fin n))) (h : permInvariant A) :
    permInvariant (expand (editWithin r) A) := by
  apply invariant_of_forward
  rintro e H ⟨G,m,d⟩
  exact ⟨G.comap e,(h e G).mp m,edit_relabel e d⟩

theorem invariant_margin {n : ℕ} (m : ℝ) : permInvariant {G : SimpleGraph (Fin n) | hasEquipartition G m} := by
  apply invariant_of_forward
  intro e G h
  obtain ⟨s,card,good⟩ := (equipartition_iff G m).mp h
  let t := s.map e.symm.toEmbedding
  have mem (i : Fin n) : i∈t ↔ e i∈s := by simp [t]
  refine (equipartition_iff _ _).mpr ⟨t,by simpa [t] using card,fun v => ?_⟩
  have eq : friendliness (G.comap e) t v = friendliness G s (e v) := by
    unfold friendliness
    congr 1 <;> congr 1 <;> apply Finset.card_equiv e <;> intro i <;> simp [mem,SimpleGraph.comap_adj]
  rw [eq]; exact good _

/-- Proposition 2.3 written at one fixed graph order and edit radius. -/
private def doublesInvariant (n r : ℕ) : Prop :=
  ∀ A : Set (SimpleGraph (Fin n)), permInvariant A → ∀ ε : ℝ, 0<ε → ε≤1/4 → ε≤graphMass A →
    2*ε ≤ graphMass (expand (editWithin r) A)

theorem invariant_boost {n r k : ℕ} (hr : 1≤r) (growth : doublesInvariant n r)
    {A : Set (SimpleGraph (Fin n))} (invariant : permInvariant A)
    {ε : ℝ} (size : 1/2 ≤ 2^k*ε) (start : ε ≤ graphMass A) :
    1-ε ≤ graphMass ((expand (editWithin r))^[2*k+1] A) := by
  have double (A : Set (SimpleGraph (Fin n))) (h : permInvariant A) :
      min (1/2) (2*graphMass A) ≤ graphMass (expand (editWithin r) A) := by
    by_cases pos : 0<graphMass A
    · by_cases small : graphMass A ≤ 1/4
      · exact (min_le_right _ _).trans (growth A h _ pos small le_rfl)
      · have g := growth A h (1/4) (by norm_num) le_rfl (le_of_not_ge small)
        exact (min_le_left _ _).trans (by linarith)
    · have g : 0 ≤ graphMass (expand (editWithin r) A) := ENNReal.toReal_nonneg
      exact (min_le_right _ _).trans (by linarith)
  have e := boost (R := editWithin (n := n) r) (ok := permInvariant)
    (fun _ _ d => edit_symm d) graphMass_strict.monotone graphMass_compl invariant_expand
    (fun _ h e G => not_congr (h e G)) double (fun A _ => graphMass_cross hr A)
    invariant k size start
  have count : k+(k+1)=2*k+1 := by omega
  rwa [count] at e

theorem margin_boost {n r k : ℕ} (hr : 1≤r) (growth : doublesInvariant n r)
    {m ε : ℝ} (size : 1/2 ≤ 2^k*ε) (start : ε ≤ graphMass {G : SimpleGraph (Fin n) | hasEquipartition G m}) :
    1-ε ≤ graphMass {G : SimpleGraph (Fin n) | hasEquipartition G (m-((2*k+1:ℕ):ℝ)*r)} := by
  have e := invariant_boost hr growth (invariant_margin m) size start
  exact e.trans (graphMass_strict.monotone (iterated_margin m _))

end FriendlyGraph

namespace FriendlyGraph

open Green91 Finset
open scoped Classical

private noncomputable def witnessCount {n : ℕ} (m : ℝ) (G : SimpleGraph (Fin n)) : ℕ :=
  (univ.filter fun s : Finset (Fin n) => s.card=n/2 ∧ ∀ v, m≤(friendliness G s v:ℝ)).card

theorem witness_pos {n : ℕ} (m : ℝ) (G : SimpleGraph (Fin n)) :
    0<witnessCount m G ↔ hasEquipartition G m := by
  classical
  rw [equipartition_iff]
  simp [witnessCount,Finset.card_pos,Finset.Nonempty]

private noncomputable def uniformMean {n : ℕ} (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ((2:ℝ)⁻¹^n.choose 2) * ∑ G, f G

/-- Cauchy-Schwarz on the support of the counting variable. The normalizing
constant is the exact atom mass of the fair labeled graph law. -/
theorem moment_support (n : ℕ) (m : ℝ) :
    (uniformMean (n := n) (fun G => (witnessCount m G : ℝ)))^2 ≤
      graphMass {G : SimpleGraph (Fin n) | hasEquipartition G m} *
      uniformMean (fun G : SimpleGraph (Fin n) => (witnessCount m G : ℝ)^2) := by
  classical
  let X (G : SimpleGraph (Fin n)) : ℝ := witnessCount m G
  let S := univ.filter (fun G : SimpleGraph (Fin n) => hasEquipartition G m)
  have vanish {G : SimpleGraph (Fin n)} (h : ¬hasEquipartition G m) : X G=0 := by
    have e := fun p => h ((witness_pos m G).mp p)
    simp [X,Nat.eq_zero_of_not_pos e]
  have s1 : ∑ G ∈ S, X G = ∑ G, X G := by
    rw [sum_filter]; apply sum_congr rfl; intro G _
    split_ifs with h <;> simp [*]
  have s2 : ∑ G ∈ S, (X G)^2 = ∑ G, (X G)^2 := by
    rw [sum_filter]; apply sum_congr rfl; intro G _
    split_ifs with h <;> simp [*]
  have cauchy := sq_sum_le_card_mul_sum_sq (s := S) (f := X)
  rw [s1,s2] at cauchy
  have card : ({G : SimpleGraph (Fin n) | hasEquipartition G m} : Set _).ncard=S.card := by
    have same : (S : Set (SimpleGraph (Fin n))) = {G | hasEquipartition G m} := by ext; simp [S]
    rw [←same,Set.ncard_coe_finset]
  rw [graphMass_count,card]
  unfold uniformMean
  change (_ * ∑ G, X G)^2 ≤ _ * (_ * ∑ G, (X G)^2)
  calc _ = ((2:ℝ)⁻¹^n.choose 2)^2*(∑ G, X G)^2 := mul_pow _ _ _
       _ ≤ _ := by
         have e := mul_le_mul_of_nonneg_left cauchy (sq_nonneg ((2:ℝ)⁻¹^n.choose 2))
         convert e using 1 <;> first | rfl | ring

theorem moment_probability {n : ℕ} {m C : ℝ} (hC : 0<C)
    (first : 0<uniformMean (n := n) (fun G => (witnessCount m G : ℝ)))
    (second : uniformMean (n := n) (fun G => (witnessCount m G : ℝ)^2) ≤
      C*(uniformMean (n := n) (fun G => (witnessCount m G : ℝ)))^2) :
    1/C ≤ graphMass {G : SimpleGraph (Fin n) | hasEquipartition G m} := by
  have p := moment_support n m
  have pos : 0 ≤ graphMass {G : SimpleGraph (Fin n) | hasEquipartition G m} := ENNReal.toReal_nonneg
  have bound := p.trans (mul_le_mul_of_nonneg_left second pos)
  apply (div_le_iff₀ hC).mpr
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos first)).mp
  simpa only [one_mul,mul_assoc] using bound

end FriendlyGraph

namespace FriendlyGraph

open Green91 Filter MeasureTheory Real Set
open scoped Topology

private noncomputable def targetMargin (c : ℝ) (k : ℕ) : ℝ := c*√(2*k:ℕ)

/-- A first moment and a bounded relative second moment for the half-size
subsets witnessing a positive square-root margin. -/
private def momentInput : Prop := ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ k : ℕ in atTop,
    0<uniformMean (n := 2*k) (fun G => (witnessCount (targetMargin c k) G : ℝ)) ∧
    uniformMean (n := 2*k) (fun G => (witnessCount (targetMargin c k) G : ℝ)^2) ≤
      C*(uniformMean (n := 2*k) (fun G => (witnessCount (targetMargin c k) G : ℝ)))^2

/-- The fixed-fraction corollary of Proposition 2.3: an edit radius below
any fixed multiple of sqrt(n) eventually doubles all invariant families up to
mass one half. -/
private def expansionInput : Prop := ∀ δ : ℝ, 0<δ → ∀ᶠ k : ℕ in atTop,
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

end FriendlyGraph

namespace FriendlyGaussian

open Real Set

private noncomputable def Q (z : ℝ) := 1/2 - (∫ v in (0:ℝ)..z, exp (-v^2))/√π

private noncomputable def kernel (z t : ℝ) := exp (-(z^2)*(1+t^2))/(1+t^2)

private noncomputable def F (a z : ℝ) := Q z - (∫ t in (0:ℝ)..a, kernel z t)/π

private noncomputable def aspect (b : ℝ) := √((1-b)/b)

private noncomputable def overlap (b z : ℝ) := F (aspect b) z

private noncomputable def scoreTerm (γ s w x : ℝ) :=
  -2*x^2 + 2*w*log (overlap s (γ+x))

private noncomputable def score (γ b x y : ℝ) :=
  2*log 2 + 2*binEntropy b + scoreTerm γ b b x + scoreTerm γ (1-b) (1-b) y

private noncomputable def firstScore (γ x : ℝ) := -x^2 + log 2 + log (Q (γ+x))

private noncomputable def firstPeak (γ : ℝ) := ⨆ x : ℝ, firstScore γ x

private def scoreValues (γ l u : ℝ) : Set ℝ := {s | ∃ b∈Icc l u, ∃ x y, score γ b x y=s}

private noncomputable def fullPeak (γ : ℝ) := sSup (scoreValues γ 0 1)

end FriendlyGaussian

namespace FriendlyGraph

open Real Set Filter FriendlyGaussian

open scoped Topology

private noncomputable def centralWeight (k : ℕ) : ℝ := (k.centralBinom:ℝ)/4^k
private noncomputable def momentScale (k : ℕ) (f : ℝ) : ℝ := centralWeight k * exp (2*k*f)

/-- For every fixed positive lower bound on the first-moment exponent, the
exponential term beats the polynomial loss from choosing a bisection. -/
theorem diagonal_absorption {p : ℝ} (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, ∀ f : ℝ, p≤f → (exp p)^k ≤ momentScale k f := by
  have decay := tendsto_self_mul_const_pow_of_lt_one (exp_pos (-p)).le
    (show exp (-p)<1 by simpa using neg_lt_zero.mpr hp)
  filter_upwards [decay.eventually_lt_const (by norm_num : (0:ℝ)<1), eventually_ge_atTop (4:ℕ)] with k small hk
  intro f hf
  have scale : 1 ≤ (k:ℝ)*centralWeight k := by
    unfold centralWeight; rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]; exact_mod_cast (Nat.four_pow_lt_mul_centralBinom k hk).le
  have power : (k:ℝ) ≤ (exp p)^k := by
    change (k:ℝ)*(exp (-p))^k < 1 at small
    rw [exp_neg,inv_pow,←div_eq_mul_inv] at small
    exact le_of_lt (by simpa using (div_lt_iff₀ (by positivity)).mp small)
  have w : 0 ≤ centralWeight k := by unfold centralWeight; positivity
  have lower : 1 ≤ (exp p)^k*centralWeight k :=
    scale.trans (mul_le_mul_of_nonneg_right power w)
  have posPow : 0≤(exp p)^k := by positivity
  calc (exp p)^k = (exp p)^k*1 := by ring
       _ ≤ (exp p)^k*((exp p)^k*centralWeight k) := mul_le_mul_of_nonneg_left lower posPow
       _ = centralWeight k*exp (2*k*p) := by
         rw [←Real.exp_nat_mul,←mul_assoc,←Real.exp_add,mul_comm _ (centralWeight k)]
         congr 2 <;> ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf (by positivity))) w

/-- Cancellation after the two exponent estimates have been applied. -/
theorem relative_moment_bound {a b M Q W D : ℝ}
    (a0 : 0<a) (b0 : 0≤b) (positive : 0<M) (w0 : 0≤W)
    (first : a*W≤M) (diagonal : D≤W) (second : Q≤b*(D*M+W^2)) :
    Q ≤ (b*(1/a+1/a^2))*M^2 := by
  have bound : W≤M/a := (le_div_iff₀ a0).mpr (by linarith)
  have d := mul_le_mul_of_nonneg_right (diagonal.trans bound) positive.le
  have sq := pow_le_pow_left₀ w0 bound 2
  apply second.trans
  calc _ ≤ b*((M/a)*M+(M/a)^2) := mul_le_mul_of_nonneg_left (add_le_add d sq) b0
       _ = _ := by field_simp

theorem ceil_witness_count {n : ℕ} (t : ℝ) (G : SimpleGraph (Fin n)) :
    witnessCount (⌈t⌉ : ℤ) G = witnessCount t G := by
  unfold witnessCount
  congr 1
  apply Finset.filter_congr
  intro s _
  have e (v : Fin n) : (↑⌈t⌉ : ℝ) ≤ (Green91.friendliness G s v : ℝ) ↔ t ≤ (Green91.friendliness G s v : ℝ) := by
    rw [Int.cast_le,Int.ceil_le]
  simp only [e]

/-- Eventually the rounded parameter stays between the two chosen near-critical
parameters, uniformly separated from the critical point. -/
theorem rounded_window {a b : ℝ} (ab : a<b) : ∀ᶠ n : ℕ in atTop,
    0<√(n:ℝ) ∧ a ≤ (⌈a*√(n:ℝ)⌉:ℝ)/√(n:ℝ) ∧ (⌈a*√(n:ℝ)⌉:ℝ)/√(n:ℝ) ≤ b := by
  have pos : 0<b-a := by linarith
  have grow := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1/(b-a))
  filter_upwards [grow,eventually_gt_atTop (0:ℕ)] with n hn nz
  change 1/(b-a) ≤ √(n:ℝ) at hn
  have root := sqrt_pos.mpr (Nat.cast_pos.mpr nz : 0<(n:ℝ))
  refine ⟨root,(le_div_iff₀ root).mpr (Int.le_ceil _),(div_le_iff₀ root).mpr ?_⟩
  nlinarith [(div_le_iff₀ pos).mp hn,Int.ceil_lt_add_one (a*√(n:ℝ))]

private noncomputable def momentOne (k : ℕ) (t : ℝ) := uniformMean (n := 2*k) (fun G => (witnessCount t G : ℝ))
private noncomputable def momentTwo (k : ℕ) (t : ℝ) := uniformMean (n := 2*k) (fun G => (witnessCount t G : ℝ)^2)

/-- The lower half of the first-moment estimate and upper half of the second-moment
estimate on the integer lattice. Constants may depend on the window and on η;
they are uniform in the graph order and in the threshold on that window. -/
private def latticeEstimates (center width : ℝ) : Prop :=
  (∃ A : ℝ, 0<A ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℤ,
    let γ := (j:ℝ)/√(k:ℝ)
    γ∈Icc (center-width) (center+width) → A*momentScale k (firstPeak γ) ≤ momentOne k j) ∧
  (∀ η : ℝ, 0<η → ∃ B : ℝ, 0<B ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℤ,
    let γ := (j:ℝ)/√(k:ℝ)
    γ∈Icc (center-width) (center+width) → momentTwo k j ≤
      B*((1+η)^k*momentOne k j+(centralWeight k)^2*exp ((k:ℝ)*fullPeak γ)))

theorem moments_from_lattice {center width : ℝ} (root : firstPeak center=0) (hw : 0<width)
    (hc : width<center) (anti : StrictAnti firstPeak)
    (var : ∀ γ∈Icc (center-width) (center+width), 0≤firstPeak γ → fullPeak γ=4*firstPeak γ)
    (est : latticeEstimates center width) : momentInput := by
  let a := center-width/2
  let b := center-width/4
  have ab : a<b := by dsimp [a,b]; linarith
  have ap : 0<a := by dsimp [a]; linarith
  have bc : b<center := by dsimp [b]; linarith
  let p := firstPeak b
  have pp : 0<p := by dsimp [p]; simpa [root] using anti bc
  obtain ⟨A,Apos,first⟩ := est.1
  obtain ⟨B,Bpos,second⟩ := est.2 (exp p-1) (by linarith [one_lt_exp_iff.mpr pp])
  refine ⟨a/√2,B*(1/A+1/A^2),by positivity,by positivity,?_⟩
  filter_upwards [first,second,rounded_window ab,diagonal_absorption pp] with k low up bounds absorb
  let j : ℤ := ⌈a*√(k:ℝ)⌉
  let γ := (j:ℝ)/√(k:ℝ)
  have win : γ∈Icc (center-width) (center+width) := by
    change _ ≤ γ ∧ γ ≤ _
    have left : a≤γ := bounds.2.1
    have right : γ≤b := bounds.2.2
    dsimp [a,b] at left right; constructor <;> linarith
  have fp : p ≤ firstPeak γ := anti.antitone bounds.2.2
  have z := var γ win (pp.le.trans fp)
  have Wpos : 0 < momentScale k (firstPeak γ) := by
    unfold momentScale centralWeight
    exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos _)) (by positivity)) (exp_pos _)
  have one := low j win
  have two := up j win
  change momentTwo k j ≤ B*((1+(exp p-1))^k*momentOne k j+centralWeight k^2*exp ((k:ℝ)*fullPeak γ)) at two
  rw [show 1+(exp p-1)=exp p by ring,z] at two
  have eq : centralWeight k^2*exp ((k:ℝ)*(4*firstPeak γ)) = momentScale k (firstPeak γ)^2 := by
    unfold momentScale; rw [mul_pow,←Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [eq] at two
  have Mpos := (mul_pos Apos Wpos).trans_le one
  have ratio := relative_moment_bound Apos Bpos.le Mpos Wpos.le one (absorb _ fp) two
  have t : targetMargin (a/√2) k = a*√(k:ℝ) := by
    unfold targetMargin; push_cast; rw [sqrt_mul (by norm_num : 0≤(2:ℝ))]
    field_simp
  have count (G : SimpleGraph (Fin (2*k))) : witnessCount j G=witnessCount (targetMargin (a/√2) k) G := by
    rw [t]; exact ceil_witness_count _ _
  simpa only [momentOne,momentTwo,count] using And.intro Mpos ratio

end FriendlyGraph

open FriendlyGaussian FriendlyGraph Real Set Filter Green91 MeasureTheory

open scoped Topology


/-- The Gaussian rate at subcritical parameters in the critical window. -/
def H1 : Prop :=
  let Q (z : ℝ) := 1/2-(∫ v in (0:ℝ)..z, exp (-v^2))/√π
  let firstPeak (γ : ℝ) := ⨆ x : ℝ, -x^2+log 2+log (Q (γ+x))
  let overlap (b z : ℝ) := Q z -
    (∫ t in (0:ℝ)..√((1-b)/b), exp (-(z^2)*(1+t^2))/(1+t^2))/π
  let term (γ b w x : ℝ) := -2*x^2+2*w*log (overlap b (γ+x))
  let fullPeak (γ : ℝ) := sSup {s : ℝ | ∃ b∈Icc (0:ℝ) 1, ∃ x y : ℝ,
    2*log 2+2*binEntropy b+term γ b b x+term γ (1-b) (1-b) y=s}
  StrictAnti firstPeak ∧ ∃ c : ℝ, (10:ℝ)^(-25:ℤ)<c ∧ firstPeak c=0 ∧
    ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), 0≤firstPeak γ → fullPeak γ=4*firstPeak γ

/-- The lower first-moment estimate at the integer thresholds. -/
def H2 : Prop :=
  let Q (z : ℝ) := 1/2-(∫ v in (0:ℝ)..z, exp (-v^2))/√π
  let firstPeak (γ : ℝ) := ⨆ x : ℝ, -x^2+log 2+log (Q (γ+x))
  let X (k : ℕ) (j : ℤ) (G : SimpleGraph (Fin (2*k))) : ℝ :=
    ((Finset.univ.filter fun s : Finset (Fin (2*k)) =>
      s.card=(2*k)/2 ∧ ∀ v, (j:ℝ)≤(friendliness G s v:ℝ)).card:ℝ)
  let mean (k : ℕ) (f : SimpleGraph (Fin (2*k)) → ℝ) := (2:ℝ)⁻¹^((2*k).choose 2) * ∑ G, f G
  let w (k : ℕ) := (k.centralBinom:ℝ)/4^k
  ∀ c : ℝ, firstPeak c=0 → ∃ A : ℝ, 0<A ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℤ,
    let γ := (j:ℝ)/√(k:ℝ)
    γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)) →
      A*(w k*exp (2*k*firstPeak γ)) ≤ mean k (X k j)

/-- The upper second-moment estimate, including the diagonal term. -/
def H3 : Prop :=
  let Q (z : ℝ) := 1/2-(∫ v in (0:ℝ)..z, exp (-v^2))/√π
  let firstPeak (γ : ℝ) := ⨆ x : ℝ, -x^2+log 2+log (Q (γ+x))
  let overlap (b z : ℝ) := Q z -
    (∫ t in (0:ℝ)..√((1-b)/b), exp (-(z^2)*(1+t^2))/(1+t^2))/π
  let term (γ b w x : ℝ) := -2*x^2+2*w*log (overlap b (γ+x))
  let fullPeak (γ : ℝ) := sSup {s : ℝ | ∃ b∈Icc (0:ℝ) 1, ∃ x y : ℝ,
    2*log 2+2*binEntropy b+term γ b b x+term γ (1-b) (1-b) y=s}
  let X (k : ℕ) (j : ℤ) (G : SimpleGraph (Fin (2*k))) : ℝ :=
    ((Finset.univ.filter fun s : Finset (Fin (2*k)) =>
      s.card=(2*k)/2 ∧ ∀ v, (j:ℝ)≤(friendliness G s v:ℝ)).card:ℝ)
  let mean (k : ℕ) (f : SimpleGraph (Fin (2*k)) → ℝ) := (2:ℝ)⁻¹^((2*k).choose 2) * ∑ G, f G
  let w (k : ℕ) := (k.centralBinom:ℝ)/4^k
  ∀ c : ℝ, firstPeak c=0 → ∀ η : ℝ, 0<η → ∃ B : ℝ, 0<B ∧
    ∀ᶠ k : ℕ in atTop, ∀ j : ℤ,
      let γ := (j:ℝ)/√(k:ℝ)
      γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)) →
        mean k (fun G => X k j G ^ 2) ≤ B*((1+η)^k*mean k (X k j)+w k^2*exp (k*fullPeak γ))

/-- Sub-square-root edit neighborhoods double invariant graph families. -/
def H4 : Prop :=
  ∀ δ : ℝ, 0<δ → ∀ᶠ k : ℕ in atTop,
    ∃ r : ℕ, 1≤r ∧ (r:ℝ) ≤ δ*√(2*k:ℕ) ∧
    ∀ A : Set (SimpleGraph (Fin (2*k))),
      (∀ (e : Equiv.Perm (Fin (2*k))) G, G∈A ↔ G.comap e∈A) →
      ∀ ε : ℝ, 0<ε → ε≤1/4 → ε≤(prob (2*k) (·∈A)).toReal →
        2*ε ≤ (prob (2*k) (fun H => ∃ G∈A, ∀ v,
          (Finset.univ.filter fun w => ¬ (G.Adj v w ↔ H.Adj v w)).card ≤ r)).toReal

theorem main : H1 → H2 → H3 → H4 → type_of% @Green91.green_91.variants.all_friendly := by
  rintro ⟨anti,c,large,root,var⟩ first second grow
  have mom := moments_from_lattice root (by positivity) large anti var ⟨first c root,second c root⟩
  apply all_friendly_of_even_two
  have h := even_mass_two mom grow
  rw [← ENNReal.tendsto_toReal_iff (fun k => (show prob (2*k) _ ≠ ⊤ from measure_ne_top _ _)) ENNReal.one_ne_top]
  simpa only [graphMass,Set.mem_ofPred_eq,ENNReal.toReal_one] using h


end OMA.R_Green91_green_91_variants_all_friendly_R2

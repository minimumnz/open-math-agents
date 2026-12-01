import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1

/-! Averaging all three-colorings gives the finite Turán lower bound without an error term. -/
namespace TetrahedronColoring
open Finset Filter

private def edge {V : Type*} (c : V → Fin 3) (t : Finset V) : Prop :=
  (∀ i : Fin 3, (t.filter (fun x => c x=i)).card=1) ∨
  ∃ i : Fin 3, (t.filter (fun x => c x=i)).card=2 ∧ (t.filter (fun x => c x=i+1)).card=1

private instance {V : Type*} (c : V → Fin 3) (t : Finset V) : Decidable (edge c t) := by
  unfold edge; infer_instance

private theorem map_edge {U V : Type*} (f : U ↪ V) (c : V → Fin 3) (t : Finset U) :
    edge c (t.map f) ↔ edge (c ∘ f) t := by simp [edge,filter_map]

private noncomputable def label {V : Type*} {k : ℕ} (t : Finset V) (size : t.card=k) :
    Fin k ↪ V := (t.equivFinOfCardEq size).symm.toEmbedding.trans (Function.Embedding.subtype (·∈t))

private theorem label_range {V : Type*} {k : ℕ} (t : Finset V) (size : t.card=k) :
    univ.map (label t size) = t := by
  ext y
  constructor
  · intro hy; obtain ⟨x,_,rfl⟩ := mem_map.mp hy; exact ((t.equivFinOfCardEq size).symm x).property
  · intro hy
    exact mem_map.mpr ⟨t.equivFinOfCardEq size ⟨y,hy⟩,mem_univ _,by simp [label]⟩

private theorem admissible {n : ℕ} (c : Fin n → Fin 3) :
    (((univ : Finset (Fin n)).powersetCard 3).filter (edge c)).card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply le_sup (f:=Finset.card)
  simp only [mem_filter,mem_powerset]
  refine ⟨filter_subset _ _,?_⟩
  rintro ⟨K,hk,full⟩
  let f := label K hk
  have obstruction : ∀ d : Fin 4 → Fin 3,
      ∃ p∈(univ : Finset (Fin 4)).powersetCard 3, ¬ edge d p := by decide
  obtain ⟨p,hp,bad⟩ := obstruction (c ∘ f)
  have inside : p.map f ⊆ K := label_range K hk ▸ map_subset_map.mpr (subset_univ p)
  have sz : (p.map f).card=3 := by rw [card_map]; exact (mem_powersetCard.mp hp).2
  exact bad ((map_edge f c p).mp (mem_filter.mp (full (mem_powersetCard.mpr ⟨inside,sz⟩))).2)

private theorem color_count {n : ℕ} (t : Finset (Fin n)) (ht : t.card=3) :
    9*(univ.filter (fun c : Fin n → Fin 3 => edge c t)).card = 5*Fintype.card (Fin n → Fin 3) := by
  let U := {x : Fin n // x∉t} → Fin 3
  let e : (Fin n → Fin 3) ≃ (Fin 3 → Fin 3) × U :=
    (Equiv.piEquivPiSubtypeProd (·∈t) (fun _ => Fin 3)).trans
      (Equiv.prodCongr (Equiv.arrowCongr (t.equivFinOfCardEq ht) (Equiv.refl _)) (Equiv.refl _))
  let A := univ.filter (fun d : Fin 3 → Fin 3 => edge d univ)
  have identify (c : Fin n → Fin 3) : edge c t ↔ edge (e c).1 univ := by
    have coords : (e c).1 = c ∘ label t ht := by funext x; simp [e,Equiv.piEquivPiSubtypeProd,Equiv.arrowCongr,label]
    rw [coords]
    simpa only [label_range] using (map_edge (label t ht) c univ)
  have eq : (univ.filter (fun c : Fin n → Fin 3 => edge c t)).map e.toEmbedding = A ×ˢ univ := by
    ext p
    simp only [mem_map_equiv,mem_filter,mem_univ,true_and,mem_product,and_true,A]
    simpa only [e.apply_symm_apply] using identify (e.symm p)
  have z := congrArg Finset.card eq
  rw [card_map,card_product,show A.card=15 by decide,card_univ] at z
  rw [z,Fintype.card_congr e,Fintype.card_prod,show Fintype.card (Fin 3 → Fin 3)=27 by decide]
  ring

theorem finite_lower (n : ℕ) : 5*n.choose 3 ≤ 9*Hypergraph.cliqueExtremalNumber n 3 4 := by
  let T := (univ : Finset (Fin n)).powersetCard 3
  let C := (univ : Finset (Fin n → Fin 3))
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=T) (t:=C)
    (fun t c => edge c t)
  have exactCount : 9*(∑ t∈T, (C.bipartiteAbove (fun t c => edge c t) t).card) =
      (5*n.choose 3)*C.card := by
    rw [mul_sum]
    calc
      _ = ∑ _t∈T, 5*C.card := sum_congr rfl fun t ht => color_count t (mem_powersetCard.mp ht).2
      _ = _ := by simp [T,C]; ring
  have upper := sum_le_sum (s:=C) (fun c _ => admissible c)
  change (∑ c∈C, (T.bipartiteBelow (fun t c => edge c t) c).card) ≤ _ at upper
  rw [count] at exactCount
  have mult := Nat.mul_le_mul_left 9 upper
  rw [exactCount] at mult
  simp only [sum_const,nsmul_eq_mul] at mult
  apply Nat.le_of_mul_le_mul_right (c:=C.card) _ (by simp [C])
  simpa [mul_comm,mul_left_comm,mul_assoc] using mult
end TetrahedronColoring

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1.H1 := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro n
  have h : 5*(n.choose 3 : ℝ) ≤ 9*(Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    exact_mod_cast TetrahedronColoring.finite_lower n
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) (n.choose 3))]

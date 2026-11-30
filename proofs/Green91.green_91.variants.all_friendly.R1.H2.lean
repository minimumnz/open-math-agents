import OMAReductions.R_Green91_green_91_variants_all_friendly_R1

/-! Deleting a fixed vertex preserves the fair graph law. Splitting off its
neighborhood gives an equivalence on each event and counts all its fibers. -/

namespace OMA.FairRestriction
open Green91 Finset MeasureTheory ProbabilityTheory unitInterval
open scoped Classical

def extendRel {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Fin (n+1) → Fin (n+1) → Prop :=
  Fin.lastCases (Fin.lastCases False (fun j => j∈S))
    (fun i => Fin.lastCases (i∈S) (fun j => G.Adj i j))

def extendGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin (n+1)) where
  Adj := extendRel G S
  symm := by
    constructor
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [extendRel,SimpleGraph.adj_comm]
  loopless := by
    constructor
    intro i
    induction i using Fin.lastCases <;> simp [extendRel]

noncomputable def lastNeighbors {n : ℕ} (G : SimpleGraph (Fin (n+1))) :=
  univ.filter fun i : Fin n => G.Adj i.castSucc (Fin.last n)

noncomputable def splitGraph (n : ℕ) : SimpleGraph (Fin (n+1)) ≃ SimpleGraph (Fin n) × Finset (Fin n) where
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

private theorem prob_count (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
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

end OMA.FairRestriction

open OMA.FairRestriction Green91 in
theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1.H2 := by
  intro n P
  rw [prob_count,prob_count,Nat.card_congr (eventExtension n P),Nat.card_prod]
  have hc : Nat.card (Finset (Fin n)) = 2^n := by simp [Nat.card_eq_fintype_card]
  rw [hc,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
  push_cast
  have cancel : (2:ENNReal)^n * ((2:ENNReal)⁻¹)^n = 1 := by rw [←mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow]
  calc _ = (Nat.card {G // P G} : ENNReal) * ((2:ENNReal)^n * ((2:ENNReal)⁻¹)^n) * ((2:ENNReal)⁻¹)^n.choose 2 := by ring
       _ = _ := by rw [cancel,mul_one]


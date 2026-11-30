import GraphDeletion

/-! # Splitting a graph into a restricted graph and the last vertex's neighborhood -/

namespace FriendlyGraph
open Finset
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

#print axioms splitGraph
end FriendlyGraph

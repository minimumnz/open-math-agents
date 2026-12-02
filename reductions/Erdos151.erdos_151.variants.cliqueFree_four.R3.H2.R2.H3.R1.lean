import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

-- Credit: @minimumnz
/-! The finite link bound is the one-edge-bipartization form of Bikov's
seven-vertex extension criterion (Small minimal (3,3)-Ramsey graphs, Theorem 8.2).
The comparison with the transversal target comes from the merged parent by
@econman-aristotle, which credits @FelixDou and @dk8827. The residual graph
now contains a non-five-colorable subgraph in which each edge has at least
two internal triangle supports, every nonisolated vertex has degree at least
eight, and every separator between nonisolated vertices has two internal edges. -/

open Finset SimpleGraph Erdos151
open OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2_H3_R1

def H1 : Prop := ∀ {m : ℕ} (L : SimpleGraph (Fin m)), m ≤ 7 → L.CliqueFree 3 →
  ∃ s : Fin m → Bool, ∀ x y a b, L.Adj x y → L.Adj a b → s x = s y → s a = s b →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (G.neighborFinset v).card < H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      let L := G.induce (↑(S.filter (G.Adj v)) : Set (Fin n))
      ∃ C : L.ConnectedComponent, ¬ ∃ (side : ↥(S.filter (G.Adj v)) → Bool)
        (a b : ↥(S.filter (G.Adj v))), ∀ x y, L.Adj x y →
          L.connectedComponentMk x = C → side x = side y →
            (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ P Q : Finset (Fin n), P.Nonempty → Q.Nonempty → Disjoint P Q →
      (∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) →
      let s := (P ∪ Q)ᶜ.card
      min (H P.card) (H Q.card)+2 ≤ s ∧ n ≤ s*H n ∧
      4*(P.card*Q.card) ≤ s*(H n-1)^2 ∧ (7 ≤ H n → 4 ≤ s)) →
    (∀ u v : Fin n, G.Adj u v → (∃ z, G.Adj u z ∧ G.Adj v z) →
      ∃ W : Finset (Fin n), W.card=H n ∧ u∈W ∧ v∈W ∧
        (∃ z ∈ W, G.Adj u z ∧ G.Adj v z) ∧ (G \ edge u v).IsCliqueTransversal Wᶜ ∧
        G.IsCliqueTransversal (W.erase u)ᶜ ∧ G.IsCliqueTransversal (W.erase v)ᶜ) →
    (∃ D ≤ G, ¬ D.Colorable 5 ∧
      (∀ u v, D.Adj u v → ∃ a b, a ≠ b ∧ D.Adj u a ∧ D.Adj v a ∧ D.Adj u b ∧ D.Adj v b) ∧
      (∀ v, (∃ w, D.Adj v w) → 8 ≤ D.degree v) ∧
      ∀ A B : Set (Fin n), Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ D.Adj a b) →
        (∃ a ∈ A, ∃ b, D.Adj a b) → (∃ a ∈ B, ∃ b, D.Adj a b) →
        ∃ x y u v, D.Adj x y ∧ D.Adj u v ∧ x ∉ A ∪ B ∧ y ∉ A ∪ B ∧ u ∉ A ∪ B ∧
          v ∉ A ∪ B ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) →
    ∃ W : Finset (Fin n), G.IsCliqueTransversal Wᶜ ∧ H n ≤ W.card

section Proof

private theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  classical
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s,hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnonempty.csSup_mem hfinite
  exact hmem F hF

private theorem transversal_of_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    ∃ W : Finset (Fin n), G.IsCliqueTransversal Wᶜ ∧ Erdos151.H n ≤ W.card := by
  classical
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun h => Or.inl ((hs _ _).trans h))
      (fun h => Or.inr (fun ⟨w,hw,hw'⟩ => h ⟨w,hw',hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x,y,z,hxy,hxz,hyz,-⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.resolve_right (fun h => h ⟨z,hxz.1,hyz.1⟩),
        hxz.2.resolve_right (fun h => h ⟨y,hxy.1,hyz.1.symm⟩),
        hyz.2.resolve_right (fun h => h ⟨x,hxy.1.symm,hxz.1.symm⟩)⟩
  obtain ⟨I,hI⟩ := H_attained F hF
  have hhit : G.IsCliqueTransversal Iᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ I := by simpa using h x hx
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIn hx) (hIn hy) hxy.ne ⟨hxy,Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u,hu,huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy,huC⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z hxy hxz hyz false ⟨hNo hx hy hxy,hNo hx hz hxz,hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x,y,hxy,htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w,hwx,hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIn hx) (hIn hy) hxy ⟨hAdj,Or.inr hN⟩
  exact ⟨I, hhit, hI.card_eq.ge⟩

private theorem bool_complement_of_ne : ∀ a b : Bool, a ≠ b → a = !b := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2.H3 := by
  classical
  intro small residual n G four degree block link diameter cuts witness

  let Heavy {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
    ∃ a b, a ≠ b ∧ G.Adj u a ∧ G.Adj v a ∧ G.Adj u b ∧ G.Adj v b

  let TriangleColorable {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ c : V → V → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)


  have add_edge_of_at_most_one_triangle {V : Type} {G : SimpleGraph V} {u v : V}
      (uv : G.Adj u v) (light : ¬ Heavy G u v)
      (colored : TriangleColorable (G \ edge u v)) : TriangleColorable G := by
    classical
    let D := G \ edge u v
    obtain ⟨c, cs, cg⟩ := colored
    let value := if h : ∃ w, G.Adj u w ∧ G.Adj v w then !(c u h.choose && c v h.choose) else false
    let d (x y : V) := if (edge u v).Adj x y then value else c x y
    have ds (x y : V) : d x y = d y x := by
      by_cases added : (edge u v).Adj x y
      · simp [d, added, added.symm]
      · have other : ¬ (edge u v).Adj y x := fun h => added h.symm
        simp [d, added, other, cs]
    have atEdge {w : V} (uw : G.Adj u w) (vw : G.Adj v w) (b : Bool) :
        ¬ (d u v = b ∧ d u w = b ∧ d v w = b) := by
      have exists_common : ∃ a, G.Adj u a ∧ G.Adj v a := ⟨w, uw, vw⟩
      have unique : exists_common.choose = w := by
        by_contra ne
        exact light ⟨_, _, ne, exists_common.choose_spec.1, exists_common.choose_spec.2, uw, vw⟩
      have auv : (edge u v).Adj u v := (edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, uv.ne⟩
      have auw : ¬ (edge u v).Adj u w := by
        intro h
        rcases ((edge_adj _ _ _ _).mp h).1 with ⟨_, eq⟩ | ⟨eq, _⟩
        · exact vw.ne eq.symm
        · exact uv.ne eq
      have avw : ¬ (edge u v).Adj v w := by
        intro h
        rcases ((edge_adj _ _ _ _).mp h).1 with ⟨eq, _⟩ | ⟨_, eq⟩
        · exact uv.ne eq.symm
        · exact uw.ne eq.symm
      simp only [d, auv, auw, avw, if_true, if_false, value, dif_pos exists_common, unique]
      rintro ⟨h, h₁, h₂⟩
      cases b <;> simp_all
    refine ⟨d, ds, ?_⟩
    have useEdge {x y z : V} (added : (edge u v).Adj x y)
        (xz : G.Adj x z) (yz : G.Adj y z) (b : Bool) :
        ¬ (d x y = b ∧ d x z = b ∧ d y z = b) := by
      rcases ((edge_adj _ _ _ _).mp added).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact atEdge xz yz b
      · exact fun ⟨e, h₁, h₂⟩ => atEdge yz xz b ⟨(ds _ _).trans e, h₂, h₁⟩
    intro x y z xy xz yz b ⟨hxy, hxz, hyz⟩
    by_cases axy : (edge u v).Adj x y
    · exact useEdge axy xz yz b ⟨hxy, hxz, hyz⟩
    by_cases axz : (edge u v).Adj x z
    · exact useEdge axz xy yz.symm b ⟨hxz, hxy, (ds z y).trans hyz⟩
    by_cases ayz : (edge u v).Adj y z
    · exact useEdge ayz xy.symm xz.symm b ⟨hyz, (ds y x).trans hxy, (ds z x).trans hxz⟩
    exact cg x y z ⟨xy, axy⟩ ⟨xz, axz⟩ ⟨yz, ayz⟩ b
      ⟨by simpa [d, axy] using hxy, by simpa [d, axz] using hxz, by simpa [d, ayz] using hyz⟩


  have edgeMinimal_noncolorable {V : Type} [Finite V] {G : SimpleGraph V}
      (bad : ¬ TriangleColorable G) :
      ∃ D ≤ G, ¬ TriangleColorable D ∧
        (∀ J < D, TriangleColorable J) ∧ ∀ u v, D.Adj u v → Heavy D u v := by
    classical
    let candidates : Set (SimpleGraph V) := {D | D ≤ G ∧ ¬ TriangleColorable D}
    obtain ⟨D, hd⟩ := candidates.toFinite.exists_minimal ⟨G, le_rfl, bad⟩
    have minimal (J : SimpleGraph V) (lt : J < D) : TriangleColorable J := by
      by_contra no
      exact lt.not_ge (hd.2 (show J ∈ candidates from ⟨lt.le.trans hd.1.1, no⟩) lt.le)
    refine ⟨D, hd.1.1, hd.1.2, minimal, ?_⟩
    intro u v uv
    by_contra light
    have less : D \ edge u v < D := by
      apply lt_of_le_not_ge
      · exact fun _ _ h => h.1
      · intro rev
        exact (rev uv).2 ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, uv.ne⟩)
    exact hd.1.2 (add_edge_of_at_most_one_triangle uv light (minimal _ less))

  have color_of_adapted_link {V : Type} (G : SimpleGraph V) (v : V)
      (c : V → V → Bool) (cs : ∀ x y, c x y = c y x)
      (cg : ∀ x y z, (G.deleteIncidenceSet v).Adj x y → (G.deleteIncidenceSet v).Adj x z →
        (G.deleteIncidenceSet v).Adj y z → ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b))
      (side : (G.neighborSet v) → Bool)
      (adapted : ∀ x y : (G.neighborSet v), G.Adj x.val y.val →
        ¬ (side x = c x.val y.val ∧ side y = c x.val y.val)) : TriangleColorable G := by
    classical
    let stub (x : V) : Bool := if hx : G.Adj v x then side ⟨x, hx⟩ else false
    let d (x y : V) : Bool := if x = v then stub y else if y = v then stub x else c x y
    have ds (x y : V) : d x y = d y x := by
      by_cases hx : x = v <;> by_cases hy : y = v <;> simp [d, hx, hy, cs]
    have at_v {x y : V} (vx : G.Adj v x) (vy : G.Adj v y) (xy : G.Adj x y) (b : Bool) :
        ¬ (d v x = b ∧ d v y = b ∧ d x y = b) := by
      intro ⟨h₁, h₂, h₃⟩
      have h := adapted ⟨x, vx⟩ ⟨y, vy⟩ xy
      simp only [d, if_pos rfl, if_neg vx.ne.symm, if_neg vy.ne.symm, stub,
        dif_pos vx, dif_pos vy] at h₁ h₂ h₃
      exact h ⟨h₁.trans h₃.symm, h₂.trans h₃.symm⟩
    refine ⟨d, ds, ?_⟩
    intro x y z xy xz yz b h
    by_cases hx : x = v
    · subst x
      exact at_v xy xz yz b h
    by_cases hy : y = v
    · subst y
      exact at_v xy.symm yz xz b ⟨(ds _ _).trans h.1, h.2.2, h.2.1⟩
    by_cases hz : z = v
    · subst z
      exact at_v xz.symm yz.symm xy b ⟨(ds _ _).trans h.2.1, (ds _ _).trans h.2.2, h.1⟩
    exact cg x y z (deleteIncidenceSet_adj.mpr ⟨xy, hx, hy⟩)
      (deleteIncidenceSet_adj.mpr ⟨xz, hx, hz⟩) (deleteIncidenceSet_adj.mpr ⟨yz, hy, hz⟩) b
      (by simpa only [d, if_neg hx, if_neg hy, if_neg hz] using h)


  have critical_link_bad_labeling {V : Type} (G : SimpleGraph V)
      (bad : ¬ TriangleColorable G) (minimal : ∀ J < G, TriangleColorable J)
      {v : V} (hasNeighbor : ∃ w, G.Adj v w) :
      ∃ c : V → V → Bool, (∀ x y, c x y = c y x) ∧
        (∀ x y z, (G.deleteIncidenceSet v).Adj x y → (G.deleteIncidenceSet v).Adj x z →
          (G.deleteIncidenceSet v).Adj y z → ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) ∧
        ¬ ∃ side : (G.neighborSet v) → Bool, ∀ x y : (G.neighborSet v), G.Adj x.val y.val →
          ¬ (side x = c x.val y.val ∧ side y = c x.val y.val) := by
    obtain ⟨w, vw⟩ := hasNeighbor
    have less : G.deleteIncidenceSet v < G := by
      apply lt_of_le_not_ge (G.deleteIncidenceSet_le v)
      intro reverse
      exact (deleteIncidenceSet_adj.mp (reverse vw)).2.1 rfl
    obtain ⟨c, cs, cg⟩ := minimal _ less
    exact ⟨c, cs, cg, fun ⟨side, hside⟩ => bad (color_of_adapted_link G v c cs cg side hside)⟩


  have critical_link_obstruction {V : Type} (G : SimpleGraph V)
      (bad : ¬ TriangleColorable G) (minimal : ∀ J < G, TriangleColorable J)
      {v : V} (hasNeighbor : ∃ w, G.Adj v w) :
      let L := G.induce (G.neighborSet v)
      ∃ C : L.ConnectedComponent, ¬ ∃ (side : (G.neighborSet v) → Bool) (a b : G.neighborSet v),
        ∀ x y, L.Adj x y → L.connectedComponentMk x = C → side x = side y →
          (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    classical
    let L := G.induce (G.neighborSet v)
    change ∃ C : L.ConnectedComponent, _
    obtain ⟨c, cs, _, no⟩ := critical_link_bad_labeling G bad minimal hasNeighbor
    apply Classical.byContradiction
    intro missing
    apply no
    exact component_coloring _ L (fun C => Classical.byContradiction (fun fail => missing ⟨C, fail⟩))
      (fun x y => c x.val y.val) (fun x y => cs x.val y.val)

  have degree_of_critical_vertex {n k : ℕ} (G : SimpleGraph (Fin n))
      (four : G.CliqueFree 4) (bad : ¬ TriangleColorable G)
      (minimal : ∀ J < G, TriangleColorable J)
      (smallLinks : ∀ {m : ℕ} (L : SimpleGraph (Fin m)), m ≤ k → L.CliqueFree 3 →
        ∃ side : Fin m → Bool, ∀ x y a b, L.Adj x y → L.Adj a b → side x = side y →
          side a = side b → (x = a ∧ y = b) ∨ (x = b ∧ y = a))
      {v : Fin n} (nonisolated : ∃ w, G.Adj v w) : k + 1 ≤ G.degree v := by
    classical
    let N := G.neighborSet v
    let L := G.induce N
    obtain ⟨C, obstructed⟩ := critical_link_obstruction G bad minimal nonisolated
    by_contra! small
    have triangleFree : L.CliqueFree 3 := by
      intro t ht
      obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp ht
      have triangle : G.IsNClique 3 {x.val, y.val, z.val} :=
        is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩
      apply four _ (triangle.insert (a := v) ?_)
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact x.property
      · exact y.property
      · exact z.property
    let e := Fintype.equivFin (↥N)
    let F := L.comap e.symm
    have hF : F.CliqueFree 3 := CliqueFree.comap
      (SimpleGraph.Embedding.comap e.symm.toEmbedding L).isContained triangleFree
    have bound : Fintype.card (↥N) ≤ k := by
      rw [show Fintype.card (↥N) = G.degree v from G.card_neighborSet_eq_degree v]
      omega
    obtain ⟨d, hd⟩ := smallLinks F bound hF
    let side : (↥N) → Bool := d ∘ e
    apply obstructed
    by_cases h : ∃ a b : (↥N), L.Adj a b ∧ side a = side b
    · obtain ⟨a, b, ab, eq⟩ := h
      refine ⟨side, a, b, ?_⟩
      intro x y xy _ same
      have wxy : F.Adj (e x) (e y) := by
        change L.Adj (e.symm (e x)) (e.symm (e y))
        simpa only [Equiv.symm_apply_apply] using xy
      have wab : F.Adj (e a) (e b) := by
        change L.Adj (e.symm (e a)) (e.symm (e b))
        simpa only [Equiv.symm_apply_apply] using ab
      simpa only [e.injective.eq_iff] using hd _ _ _ _ wxy wab same eq
    · obtain ⟨w, vw⟩ := nonisolated
      let a : ↥N := ⟨w, vw⟩
      exact ⟨side, a, a, fun x y xy _ same => (h ⟨x, y, xy, same⟩).elim⟩

  let palette (i j : Fin 5) : Bool :=
    decide ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)

  have palette_symm (i j : Fin 5) : palette i j = palette j i := by
    simp [palette, Bool.or_comm]

  have palette_bichromatic : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      ∀ b, ¬ (palette i j = b ∧ palette i k = b ∧ palette j k = b) := by
    dsimp [palette]
    decide +kernel


  have triangleColorable_of_fiveColorable {V : Type} {G : SimpleGraph V}
      (colorable : G.Colorable 5) : TriangleColorable G := by
    obtain ⟨c⟩ := colorable
    exact ⟨fun x y => palette (c x) (c y), fun _ _ => palette_symm _ _,
      fun _ _ _ xy xz yz => palette_bichromatic _ _ _ (c.valid xy) (c.valid xz) (c.valid yz)⟩

  let outside {V : Type} (G : SimpleGraph V) (X : Set V) : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ u ∉ X ∧ v ∉ X
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }



  let IsTriangleColoring {V : Type} (G : SimpleGraph V) (c : V → V → Bool) : Prop :=
    (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)


  have glue_triangle_colorings {V : Type} (G : SimpleGraph V)
      (A B : Set V) (disjoint : Disjoint A B)
      (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
      (cL right : V → V → Bool)
      (hl : IsTriangleColoring (outside G B) cL) (hr : IsTriangleColoring (outside G A) right)
      (agree : ∀ x y, (outside G B).Adj x y ∧ (outside G A).Adj x y → cL x y = right x y) :
      TriangleColorable G := by
    classical
    let L := outside G B
    let R := outside G A
    obtain ⟨sL, gL⟩ := hl
    obtain ⟨sRight, gRight⟩ := hr
    let d (x y : V) : Bool := if L.Adj x y then cL x y else right x y
    have ds (x y : V) : d x y = d y x := by
      by_cases h : L.Adj x y
      · simp [d, h, h.symm, sL]
      · have hn : ¬ L.Adj y x := fun h' => h h'.symm
        simp [d, h, hn, sRight]
    have dr {x y : V} (h : R.Adj x y) : d x y = right x y := by
      by_cases hl : L.Adj x y
      · simpa [d, hl] using agree x y ⟨hl, h⟩
      · simp [d, hl]
    have apart (x y : V) (hx : x ∈ A) (adj : G.Adj x y) : y ∉ B :=
      fun hy => cross x hx y hy adj
    have triInSide {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
        (L.Adj x y ∧ L.Adj x z ∧ L.Adj y z) ∨ (R.Adj x y ∧ R.Adj x z ∧ R.Adj y z) := by
      have left (hx : x ∉ B) (hy : y ∉ B) (hz : z ∉ B) :
          L.Adj x y ∧ L.Adj x z ∧ L.Adj y z := ⟨⟨xy, hx, hy⟩, ⟨xz, hx, hz⟩, ⟨yz, hy, hz⟩⟩
      by_cases hx : x ∈ A
      · exact Or.inl (left (Set.disjoint_left.mp disjoint hx) (apart x y hx xy) (apart x z hx xz))
      by_cases hy : y ∈ A
      · exact Or.inl (left (apart y x hy xy.symm) (Set.disjoint_left.mp disjoint hy) (apart y z hy yz))
      by_cases hz : z ∈ A
      · exact Or.inl (left (apart z x hz xz.symm) (apart z y hz yz.symm) (Set.disjoint_left.mp disjoint hz))
      exact Or.inr ⟨⟨xy, hx, hy⟩, ⟨xz, hx, hz⟩, ⟨yz, hy, hz⟩⟩
    refine ⟨d, ds, ?_⟩
    intro x y z xy xz yz b ⟨a, b₁, c⟩
    rcases triInSide xy xz yz with ⟨hxy, hxz, hyz⟩ | ⟨hxy, hxz, hyz⟩
    · exact gL x y z hxy hxz hyz b ⟨by simpa [d, hxy] using a, by simpa [d, hxz] using b₁,
        by simpa [d, hyz] using c⟩
    · exact gRight x y z hxy hxz hyz b ⟨(dr hxy).symm.trans a, (dr hxz).symm.trans b₁,
        (dr hyz).symm.trans c⟩


  have critical_separator_two_edges {V : Type} (G : SimpleGraph V)
      (bad : ¬ TriangleColorable G) (minimal : ∀ J < G, TriangleColorable J)
      (A B : Set V) (disjoint : Disjoint A B)
      (cross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
      (leftEdge : ∃ u ∈ A, ∃ v, G.Adj u v) (rightEdge : ∃ u ∈ B, ∃ v, G.Adj u v) :
      ∃ x y u v, G.Adj x y ∧ G.Adj u v ∧
        x ∉ A ∪ B ∧ y ∉ A ∪ B ∧ u ∉ A ∪ B ∧ v ∉ A ∪ B ∧
        ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
    classical
    by_contra! unique
    let L := outside G B
    let R := outside G A
    have proper (X : Set V) (edge : ∃ u ∈ X, ∃ v, G.Adj u v) : outside G X < G := by
      obtain ⟨u, hu, v, uv⟩ := edge
      exact lt_of_le_not_ge (fun _ _ h => h.1) (fun rev => (rev uv).2.1 hu)
    obtain ⟨cL, sL, gL⟩ := minimal L (proper B rightEdge)
    obtain ⟨cR, sR, gR⟩ := minimal R (proper A leftEdge)
    let both (x y : V) : Prop := L.Adj x y ∧ R.Adj x y
    obtain ⟨right, sRight, gRight, agree⟩ : ∃ right : V → V → Bool,
        (∀ x y, right x y = right y x) ∧
        (∀ x y z, R.Adj x y → R.Adj x z → R.Adj y z →
          ∀ b, ¬ (right x y = b ∧ right x z = b ∧ right y z = b)) ∧
        ∀ x y, both x y → cL x y = right x y := by
      by_cases existsShared : ∃ u v, both u v
      · obtain ⟨u, v, lu, ru⟩ := existsShared
        have one (x y : V) (h : both x y) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
          unique x y u v h.1.1 lu.1
            (fun m => m.elim h.2.2.1 h.1.2.1)
            (fun m => m.elim h.2.2.2 h.1.2.2)
            (fun m => m.elim ru.2.1 lu.2.1)
            (fun m => m.elim ru.2.2 lu.2.2)
        by_cases same : cL u v = cR u v
        · refine ⟨cR, sR, gR, fun x y h => ?_⟩
          rcases one x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact same
          · exact (sL _ _).trans (same.trans (sR _ _).symm)
        · have flip : cL u v = !cR u v := bool_complement_of_ne _ _ same
          refine ⟨fun x y => !cR x y, fun x y => congrArg Bool.not (sR x y), ?_, ?_⟩
          · intro x y z xy xz yz b ⟨a, b₁, c⟩
            exact gR x y z xy xz yz (!b)
              ⟨by simpa using congrArg Bool.not a, by simpa using congrArg Bool.not b₁,
                by simpa using congrArg Bool.not c⟩
          · intro x y h
            rcases one x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact flip
            · exact (sL _ _).trans (flip.trans (congrArg Bool.not (sR _ _)).symm)
      · exact ⟨cR, sR, gR, fun x y h => (existsShared ⟨x, y, h⟩).elim⟩
    exact bad (glue_triangle_colorings G A B disjoint cross cL right ⟨sL, gL⟩
      ⟨sRight, gRight⟩ agree)

  by_contra bad
  have noncolorable : ¬ TriangleColorable G := by
    rintro ⟨c, cs, cg⟩
    exact bad (transversal_of_edge_coloring G c cs cg)
  obtain ⟨D, sub, uncolored, minimal, supported⟩ := edgeMinimal_noncolorable noncolorable
  have fourD : D.CliqueFree 4 := fun t ht => four t (ht.mono sub)
  apply bad
  apply residual n G four degree block link diameter cuts witness
  exact ⟨D, sub, fun h => uncolored (triangleColorable_of_fiveColorable h), supported,
    fun _ hn => degree_of_critical_vertex D fourD uncolored minimal small hn,
    fun A B disjoint cross left right =>
      critical_separator_two_edges D uncolored minimal A B disjoint cross left right⟩

end Proof

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2_H3_R1

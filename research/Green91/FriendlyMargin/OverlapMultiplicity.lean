import PairMoment

/-! # The multiplicity of a fixed overlap in the bisection second moment -/

namespace FriendlyGraph
open Finset
open scoped Classical

def overlapFiber {k : ℕ} (s : Finset (Fin (2*k))) (j : ℕ) :=
  (halves k).filter fun t => (t∩s).card=j

theorem overlap_card {k : ℕ} (s : Finset (Fin (2*k))) (card : s.card=k) (j : ℕ) (hj : j≤k) :
    (overlapFiber s j).card = (k.choose j)^2 := by
  classical
  let B := (s.powersetCard j) ×ˢ (sᶜ.powersetCard (k-j))
  have represent (t : Finset (Fin (2*k))) : (t∩s) ∪ (t \ s) = t := by ext; simp; tauto
  have same : (overlapFiber s j).card = B.card := by
    apply card_bij (fun t _ => (t∩s,t \ s))
    · intro t ht
      obtain ⟨half,inter⟩ := (mem_filter.mp ht)
      have sz := (mem_powersetCard.mp half).2
      change t.card=k at sz
      change (t∩s).card=j at inter
      have split := card_sdiff_add_card_inter t s
      apply mem_product.mpr
      exact ⟨mem_powersetCard.mpr ⟨inter_subset_right,inter⟩,
        mem_powersetCard.mpr ⟨fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2,by change (t \ s).card=k-j; omega⟩⟩
    · intro t ht u hu eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      exact (represent t).symm.trans ((congrArg₂ (· ∪ ·) a b).trans (represent u))
    · rintro ⟨x,y⟩ mem
      obtain ⟨hx,hy⟩ := mem_product.mp mem
      obtain ⟨xs,xc⟩ := mem_powersetCard.mp hx
      obtain ⟨ys,yc⟩ := mem_powersetCard.mp hy
      change x.card=j at xc
      change y.card=k-j at yc
      have sep : Disjoint x y := Finset.disjoint_left.mpr fun v vx vy => (mem_compl.mp (ys vy)) (xs vx)
      have i : (x∪y)∩s=x := by
        ext v; simp only [mem_inter,mem_union]
        constructor
        · rintro ⟨vx|vy,vs⟩
          · exact vx
          · exact ((mem_compl.mp (ys vy)) vs).elim
        · exact fun vx => ⟨Or.inl vx,xs vx⟩
      have d : (x∪y) \ s=y := by
        ext v; simp only [mem_sdiff,mem_union]
        constructor
        · rintro ⟨vx|vy,vs⟩
          · exact (vs (xs vx)).elim
          · exact vy
        · exact fun vy => ⟨Or.inr vy,mem_compl.mp (ys vy)⟩
      refine ⟨x∪y,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,(congrArg Finset.card i).trans xc⟩,Prod.ext i d⟩
      rw [card_union_of_disjoint sep]; omega
  rw [same]
  unfold B
  rw [card_product,card_powersetCard,card_powersetCard,card_compl,Fintype.card_fin,card,
    show 2*k-k=k by omega,Nat.choose_symm hj,sq]

#print axioms overlap_card
end FriendlyGraph

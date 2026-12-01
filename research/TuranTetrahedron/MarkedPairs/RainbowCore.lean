import MixedDeficit

namespace Tetrahedron.MixedDeficit
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
/-- With every rainbow triple present, a same-colour pair can be extended
outside its class in at most one of the other two colours. -/
theorem one_target (H : Finset (Finset V)) (c : V → Fin 3)
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ H)
    (rain : ∀ a b d, c a≠c b → c b≠c d → c d≠c a → {a,b,d}∈H)
    {a b y z : V} (ab : a≠b) (same : c a=c b) (ny : c y≠c a) (nz : c z≠c a)
    (hy : insert y {a,b} ∈ H) (hz : insert z {a,b} ∈ H) : c y = c z := by
  by_contra yz
  have by' : c b ≠ c y := by rwa [← same,ne_comm]
  have bz : c b ≠ c z := by rwa [← same,ne_comm]
  rcases missing_rainbow H free ab (ne_of_apply_ne c ny.symm) (ne_of_apply_ne c nz.symm)
      (ne_of_apply_ne c by') (ne_of_apply_ne c bz) (ne_of_apply_ne c yz) hy hz with h|h
  · exact h (rain a y z ny.symm yz nz)
  · exact h (rain b y z by' yz bz.symm)

private theorem exhaust : ∀ i j l s : Fin 3, i ≠ j → j ≠ l → l ≠ i →
    i ≠ s → j ≠ s → l = s := by decide

/-- Count the rainbow and two-colour triples in an arbitrary tetrahedron-free
system retaining every rainbow triple. Monochromatic triples may be present. -/
theorem colored_triples_bound (H : Finset (Finset V)) (c : V → Fin 3) {k : ℕ}
    (bal : ∀ i, (univ.filter (fun v => c v = i)).card = k)
    (triples : ∀ t∈H, t.card=3)
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ H)
    (rain : ∀ a b d, c a≠c b → c b≠c d → c d≠c a → {a,b,d}∈H) :
    (H.filter (fun t => ∃ a∈t, ∃ b∈t, c a ≠ c b)).card ≤ k^3 + 3*k.choose 2*k := by
  classical
  let S (i : Fin 3) := univ.filter (fun v => c v=i)
  let R := (Fintype.piFinset S).image (fun f : Fin 3 → V => univ.image f)
  have rcount : R.card ≤ k^3 := by
    apply card_image_le.trans_eq
    simp [Fintype.card_piFinset,S,bal]
  have rainbow {a b d : V} (ab : c a≠c b) (bd : c b≠c d) (da : c d≠c a) :
      ({a,b,d} : Finset V) ∈ R := by
    let f (i : Fin 3) := if c a=i then a else if c b=i then b else d
    have sel (i) : c (f i)=i := by
      unfold f
      split_ifs with h g
      · exact h
      · exact g
      · exact exhaust _ _ _ _ ab bd da h g
    refine mem_image.mpr ⟨f,Fintype.mem_piFinset.mpr (fun i => by simp [S,sel]),?_⟩
    apply Subset.antisymm
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      unfold f
      split_ifs <;> simp
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_image.mpr ⟨c a,mem_univ _,by simp [f]⟩,
        mem_image.mpr ⟨c b,mem_univ _,by simp [f,ab]⟩,
        mem_image.mpr ⟨c d,mem_univ _,by simp [f,da.symm,bd]⟩⟩
  let N (i : Fin 3) (p : Finset V) := neighbors H p (univ.filter (fun v => c v≠i))
  let E (i : Fin 3) (p : Finset V) := (N i p).image (fun v => insert v p)
  let M (i : Fin 3) := ((S i).powersetCard 2).biUnion (E i)
  have mixed {a b z : V} (ab : a≠b) (same : c a=c b) (out : c z≠c a)
      (edge : insert z {a,b}∈H) : insert z {a,b} ∈ univ.biUnion M := by
    apply mem_biUnion.mpr
    refine ⟨c a,mem_univ _,mem_biUnion.mpr ⟨{a,b},mem_powersetCard.mpr ⟨?_,by simp [ab]⟩,?_⟩⟩
    · simp [insert_subset_iff,S,same]
    · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨by simp [out],edge⟩,rfl⟩
  have count (i) (p) (hp : p∈(S i).powersetCard 2) : (E i p).card ≤ k := by
    obtain ⟨sub,two⟩ := mem_powersetCard.mp hp
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
    by_cases hn : (N i {a,b}).Nonempty
    · obtain ⟨y,hy⟩ := hn
      obtain ⟨hy',ey⟩ := mem_filter.mp hy
      have ca : c a=i := (mem_filter.mp (sub (by simp : a∈({a,b} : Finset V)))).2
      have cb : c b=i := (mem_filter.mp (sub (by simp : b∈({a,b} : Finset V)))).2
      have inc : N i {a,b} ⊆ S (c y) := by
        intro z hz
        obtain ⟨hz',ez⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_univ _,one_target H c free rain ab (ca.trans cb.symm)
          (by rw [ca]; exact (mem_filter.mp hz').2) (by rw [ca]; exact (mem_filter.mp hy').2) ez ey⟩
      exact card_image_le.trans ((card_le_card inc).trans_eq (bal _))
    · simp [E,not_nonempty_iff_eq_empty.mp hn]
  have mcount (i) : (M i).card ≤ k.choose 2*k := by
    calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ (S i).powersetCard 2, k := sum_le_sum (count i)
      _ = _ := by simp [S,bal]
  have cover : H.filter (fun t => ∃ a∈t, ∃ b∈t, c a≠c b) ⊆ R ∪ univ.biUnion M := by
    intro t ht
    obtain ⟨edge,nonmono⟩ := mem_filter.mp ht
    obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp (triples t edge)
    by_cases u : c a=c b
    · by_cases v : c d=c a
      · obtain ⟨p,hp,q,hq,ne⟩ := nonmono
        simp only [mem_insert,mem_singleton] at hp hq
        rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> simp_all
      · have perm : ({a,b,d} : Finset V) = {d,a,b} := by ext; simp; tauto
        rw [perm] at edge ⊢
        exact mem_union_right _ (mixed ab u v edge)
    · by_cases v : c b=c d
      · exact mem_union_right _ (mixed bd v u edge)
      by_cases w : c d=c a
      · have perm : ({a,b,d} : Finset V) = {b,a,d} := insert_comm ..
        rw [perm] at edge ⊢
        exact mem_union_right _ (mixed ad w.symm (Ne.symm u) edge)
      · exact mem_union_left _ (rainbow u v w)
  have sumM : (univ.biUnion M).card ≤ 3*(k.choose 2*k) := by
    exact card_biUnion_le.trans ((sum_le_sum (fun i _ => mcount i)).trans_eq (by simp))
  exact (card_le_card cover).trans ((card_union_le ..).trans ((Nat.add_le_add rcount sumM).trans_eq (by ring)))

#print axioms one_target
#print axioms colored_triples_bound
end Tetrahedron.MixedDeficit

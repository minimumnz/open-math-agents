import OMAStatements.S_mo_448118
import Mathlib

/-! The powers of even cycles rule out a polynomial bound at treewidth two. -/
namespace CycleCounterexample
open SimpleGraph

private def circle (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x.val+1=y.val ∨ y.val+1=x.val ∨
    (1<n ∧ x.val=0 ∧ y.val+1=n) ∨ (1<n ∧ y.val=0 ∧ x.val+1=n)
  symm.symm := by intro x y h; rcases h with e|e|e|e <;> tauto
  loopless.irrefl := by intro x h; rcases h with e|e|e|e <;> omega

private lemma path_sub {n : ℕ} : pathGraph n ≤ circle n := by
  intro x y h
  rcases pathGraph_adj.mp h with e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)

private lemma connected {n : ℕ} (hn : 0 < n) : (circle n).Connected := by
  cases n with
  | zero => omega
  | succ n => exact (pathGraph_connected n).mono path_sub

private def arc {n : ℕ} (x y : Fin n) : ℕ :=
  let gap := (x.val-y.val)+(y.val-x.val)
  min gap (n-gap)

private lemma walk_lower {n : ℕ} (a : Fin n) {x y : Fin n} (p : (circle n).Walk x y) :
    arc a x ≤ arc a y + p.length := by
  induction p with
  | nil => simp
  | @cons x z y adj p ih =>
    have step : arc a x ≤ arc a z + 1 := by
      have := a.isLt; have := x.isLt; have := z.isLt
      change _ ∨ _ ∨ _ ∨ _ at adj
      simp only [arc, min_def]
      split_ifs <;> rcases adj with e|e|e|e <;> omega
    simp only [Walk.length_cons]; omega

private lemma line_upper {n : ℕ} (hn : 0 < n) (x y : Fin n) (xy : x.val ≤ y.val) :
    (circle n).dist x y ≤ y.val-x.val := by
  have aux : ∀ (j : ℕ) (h : j<n), x.val ≤ j → (circle n).dist x ⟨j,h⟩ ≤ j-x.val := by
    intro j
    induction j with
    | zero =>
      intro h le
      have eq : x = ⟨0,h⟩ := Fin.ext (by change x.val=0;omega)
      simp [eq]
    | succ j ih =>
      intro h le
      by_cases eq : x.val = j+1
      · have same : x = ⟨j+1,h⟩ := Fin.ext eq
        simp [same]
      let z : Fin n := ⟨j,by omega⟩
      have adj : (circle n).Adj z ⟨j+1,h⟩ := Or.inl rfl
      have tri := (connected hn).dist_triangle (u:=x) (v:=z) (w:=⟨j+1,h⟩)
      have prev := ih z.isLt (by omega)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr adj] at tri
      change (circle n).dist x z ≤ j-x.val at prev
      omega
  exact aux y.val y.isLt xy

private lemma dist_eq_arc {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) :
    (circle n).dist x y = arc x y := by
  have pos : 0<n := by omega
  have conn := connected pos
  have lower : ∀ u v : Fin n, arc u v ≤ (circle n).dist u v := by
    intro u v
    obtain ⟨p,len⟩ := conn.exists_walk_length_eq_dist v u
    have h := walk_lower u p
    simpa [arc,len,SimpleGraph.dist_comm] using h
  suffices upper : ∀ u v : Fin n, u.val ≤ v.val → (circle n).dist u v ≤ arc u v by
    rcases le_total x.val y.val with h|h
    · exact le_antisymm (upper x y h) (lower x y)
    · have sym : arc x y=arc y x := by simp [arc,Nat.add_comm]
      rw [SimpleGraph.dist_comm,sym]
      exact le_antisymm (upper y x h) (lower y x)
  intro u v uv
  let z : Fin n := ⟨0,pos⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have wrap : (circle n).Adj z last := by
    right;right;left;exact ⟨hn,rfl,by dsimp [last];omega⟩
  have hz := line_upper pos z u (Nat.zero_le _)
  have hl := line_upper pos v last (show v.val ≤ n-1 by have := v.isLt;omega)
  have t₁ := conn.dist_triangle (u:=u) (v:=z) (w:=v)
  have t₂ := conn.dist_triangle (u:=z) (v:=last) (w:=v)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr wrap] at t₂
  rw [SimpleGraph.dist_comm (u:=u) (v:=z)] at t₁
  rw [SimpleGraph.dist_comm (u:=last) (v:=v)] at t₂
  have lin := line_upper pos u v uv
  change (circle n).dist z u ≤ u.val-0 at hz
  change (circle n).dist v last ≤ (n-1)-v.val at hl
  have := v.isLt; have := u.isLt
  simp only [arc,min_def];split <;> omega

private lemma path_tree (k : ℕ) : (pathGraph (k+1)).IsTree := by
  let G := pathGraph (k+1)
  let edge (i : Fin k) : G.edgeSet :=
    ⟨s(i.castSucc,i.succ),pathGraph_adj.mpr (Or.inl rfl)⟩
  have sur : Function.Surjective edge := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h x y =>
      have adj := pathGraph_adj.mp ((G.mem_edgeSet).mp he)
      rcases adj with h|h
      · let i : Fin k := ⟨x.val,by have := y.isLt;omega⟩
        refine ⟨i,Subtype.ext ?_⟩
        change s(i.castSucc,i.succ)=s(x,y)
        have a : i.castSucc=x := Fin.ext rfl
        have b : i.succ=y := Fin.ext h
        rw [a,b]
      · let i : Fin k := ⟨y.val,by have := x.isLt;omega⟩
        refine ⟨i,Subtype.ext ?_⟩
        change s(i.castSucc,i.succ)=s(x,y)
        have a : i.castSucc=y := Fin.ext rfl
        have b : i.succ=x := Fin.ext h
        rw [a,b];exact Sym2.eq_swap
  have bound := Nat.card_le_card_of_surjective edge sur
  have conn := pathGraph_connected k
  have low := conn.card_vert_le_card_edgeSet_add_one
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  change _ ≤ _ at bound
  change Nat.card G.edgeSet+1=Nat.card (Fin (k+1))
  change Nat.card (Fin (k+1)) ≤ Nat.card G.edgeSet +1 at low
  simp only [Nat.card_fin] at bound low ⊢
  omega

private def Width {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)),
    T.IsTree ∧ (∀ t, (bag t).card ≤ k+1) ∧ (∀ v, ∃ t, v ∈ bag t) ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v, (T.induce {t | v ∈ bag t}).Connected)

private lemma width_two {n : ℕ} (hn : 0<n) : Width (circle n) 2 := by
  classical
  let z : Fin n := ⟨0,hn⟩
  let pred (i : Fin n) : Fin n := ⟨i.val-1,by have := i.isLt;omega⟩
  let bag (i : Fin n) : Finset (Fin n) := {z,i,pred i}
  have mem (i v : Fin n) : v ∈ bag i ↔ v=z ∨ v=i ∨ v.val+1=i.val := by
    simp only [bag,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
    change _=0 ∨ _ ∨ _=i.val-1 ↔ _=0 ∨ _ ∨ _
    omega
  refine ⟨n,pathGraph n,bag,?_,?_,?_,?_,?_⟩
  · cases n with | zero => omega | succ k => exact path_tree k
  · intro i
    have h := Finset.card_insert_le z ({i,pred i} : Finset _)
    have j := Finset.card_insert_le i ({pred i} : Finset _)
    simp only [Finset.card_singleton] at j
    dsimp [bag];omega
  · intro v;exact ⟨v,(mem v v).mpr (Or.inr (Or.inl rfl))⟩
  · intro u v edge
    rcases edge with h|h|⟨_,h,_⟩|⟨_,h,_⟩
    · exact ⟨v,(mem v u).mpr (by tauto),(mem v v).mpr (by tauto)⟩
    · exact ⟨u,(mem u u).mpr (by tauto),(mem u v).mpr (by tauto)⟩
    · exact ⟨v,(mem v u).mpr (Or.inl (Fin.ext h)),(mem v v).mpr (by tauto)⟩
    · exact ⟨u,(mem u u).mpr (by tauto),(mem u v).mpr (Or.inl (Fin.ext h))⟩
  · intro v
    let S := {i : Fin n | v ∈ bag i}
    have : Nonempty S := ⟨⟨v,(mem v v).mpr (by tauto)⟩⟩
    change ((pathGraph n).induce S).Connected
    refine ⟨fun i j => ?_⟩
    by_cases hz : v=z
    · let f : pathGraph n →g (pathGraph n).induce S :=
        ⟨fun t => ⟨t,(mem t v).mpr (Or.inl hz)⟩,fun {_ _} a => a⟩
      exact (pathGraph_preconnected n i.val j.val).map f
    have hi := (mem i.val v).mp i.property
    have hj := (mem j.val v).mp j.property
    by_cases eq : i=j
    · subst j;exact Reachable.refl _
    have ne : i.val.val ≠ j.val.val := fun h => eq (Subtype.ext (Fin.ext h))
    apply Adj.reachable
    apply induce_adj.mpr
    apply pathGraph_adj.mpr
    rcases hi with h|h|h <;> rcases hj with g|g|g <;> simp_all [Fin.ext_iff]

private noncomputable def powerGraph {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ r
  symm.symm := by intro u v h;exact ⟨h.1.symm,h.2.1.symm,by simpa [dist_comm] using h.2.2⟩
  loopless.irrefl := by intro v h;exact h.1 rfl

private def maximalFamily {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Finset (Fin n)) :=
  {s | G.IsClique (s : Set (Fin n)) ∧
    ∀ t : Finset (Fin n), s ⊆ t → G.IsClique (t : Set (Fin n)) → t = s}

private def pick {m : ℕ} (f : Fin m → Bool) (i : Fin m) : Fin (2*m) :=
  ⟨if f i then i.val+m else i.val,by have := i.isLt;split <;> omega⟩

private lemma coord {m : ℕ} {f g : Fin m → Bool} {i j : Fin m}
    (e : pick f i=pick g j) : i=j := by
  apply Fin.ext
  have h := congrArg Fin.val e
  change (if f i then _ else _)=(if g j then _ else _) at h
  have := i.isLt; have := j.isLt
  split at h <;> split at h <;> omega

private def selection {m : ℕ} (f : Fin m → Bool) := Finset.univ.image (pick f)

private lemma selection_injective (m : ℕ) : Function.Injective (selection (m:=m)) := by
  intro f g eq
  funext i
  have hi : pick f i ∈ selection g := eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp hi
  obtain rfl := coord e
  have same := congrArg Fin.val e
  change (if g j then _ else _)=(if f j then _ else _) at same
  have := j.isLt
  cases h : f j <;> cases k : g j <;> simp_all

private lemma between {m : ℕ} (f : Fin m → Bool) {i j : Fin m} (h : i ≠ j) :
    arc (pick f i) (pick f j) ≤ m-1 := by
  have hi := i.isLt;have hj := j.isLt
  have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
  simp only [arc,pick,min_def]
  split_ifs <;> omega

private lemma opposite {m : ℕ} (f : Fin m → Bool) (x : Fin (2*m)) :
    ∃ i : Fin m, x=pick f i ∨ arc x (pick f i)=m := by
  have hx := x.isLt
  obtain ⟨i,hi⟩ : ∃ i : Fin m, x.val=i.val ∨ x.val=i.val+m := by
    by_cases h : x.val < m
    · exact ⟨⟨x.val,h⟩,Or.inl rfl⟩
    · exact ⟨⟨x.val-m,by omega⟩,Or.inr (by dsimp;omega)⟩
  refine ⟨i,?_⟩
  by_cases e : x=pick f i
  · exact Or.inl e
  right
  have neq : x.val ≠ (pick f i).val := fun a => e (Fin.ext a)
  simp only [arc,pick,min_def] at neq ⊢
  split_ifs at * <;> omega

private theorem selections_maximal (m : ℕ) (hm : 2 ≤ m) :
    Set.range (selection (m:=m)) ⊆ maximalFamily (powerGraph (circle (2*m)) (m-1)) := by
  classical
  have conn := connected (n:=2*m) (by omega)
  have large : 2 ≤ 2*m := by omega
  rintro _ ⟨f,rfl⟩
  constructor
  · intro u hu v hv ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨ne,conn.preconnected _ _,?_⟩
    rw [dist_eq_arc large]
    exact between f (fun e => ne (congrArg (pick f) e))
  · intro t st clique
    apply Finset.Subset.antisymm _ st
    intro x hx
    obtain ⟨i,eq|anti⟩ := opposite f x
    · exact eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hi : pick f i ∈ selection f := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    by_contra missing
    have ne : x ≠ pick f i := fun e => missing (e ▸ hi)
    have adj := clique hx (st hi) ne
    have b : (circle (2*m)).dist x (pick f i) ≤ m-1 := adj.2.2
    rw [dist_eq_arc large,anti] at b
    omega
/-- The maximal cliques are exactly the transversals of the antipodal pairs. -/
theorem all_maximal_cliques (m : ℕ) (hm : 2 ≤ m) :
    maximalFamily (powerGraph (circle (2*m)) (m-1)) = Set.range (selection (m:=m)) := by
  classical
  apply Set.Subset.antisymm _ (selections_maximal m hm)
  intro s hs
  let f (i : Fin m) : Bool := decide (pick (fun _ => true) i ∈ s)
  have incl : s ⊆ selection f := by
    intro x hx
    obtain ⟨i,which⟩ : ∃ i : Fin m, x.val=i.val ∨ x.val=i.val+m := by
      have hx' := x.isLt
      by_cases l : x.val < m
      · exact ⟨⟨x.val,l⟩,Or.inl rfl⟩
      · exact ⟨⟨x.val-m,by omega⟩,Or.inr (by dsimp;omega)⟩
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    by_cases yes : pick (fun _ => true) i ∈ s
    · have out : (pick f i).val=i.val+m := by change (if decide (pick (fun _ => true) i ∈ s) then i.val+m else i.val) = _; simp [yes]
      apply Fin.ext
      rcases which with l|u
      · exfalso
        have ne : x ≠ pick (fun _ => true) i := by
          intro e; have h := congrArg Fin.val e
          simp [pick] at h; omega
        have adj := hs.1 hx yes ne
        have up : (circle (2*m)).dist x (pick (fun _ => true) i) ≤ m-1 := adj.2.2
        rw [dist_eq_arc (by omega)] at up
        simp only [arc,pick,ite_true, l,min_def] at up
        split at up <;> omega
      · omega
    · have out : (pick f i).val=i.val := by change (if decide (pick (fun _ => true) i ∈ s) then i.val+m else i.val) = _; simp [yes]
      apply Fin.ext
      rcases which with l|u
      · omega
      · exfalso
        apply yes
        have eq : pick (fun _ => true) i=x := Fin.ext (by simpa [pick] using u.symm)
        exact eq ▸ hx
  have good := selections_maximal m hm (Set.mem_range_self f)
  exact ⟨f,hs.2 _ incl good.1⟩

theorem exact_count (m : ℕ) (hm : 2 ≤ m) :
    (maximalFamily (powerGraph (circle (2*m)) (m-1))).ncard = 2^m := by
  rw [all_maximal_cliques m hm,Set.ncard_range_of_injective (selection_injective m),Nat.card_fun]
  simp

private theorem many_cliques (m : ℕ) (hm : 2 ≤ m) :
    2^m ≤ (maximalFamily (powerGraph (circle (2*m)) (m-1))).ncard :=
  (exact_count m hm).ge

end CycleCounterexample

open CycleCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448118.main) := by
  intro conjecture
  obtain ⟨C,d,_,bound⟩ := conjecture 2
  let A : ℝ := C * (3:ℝ)^d
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d (r:=2) (by norm_num)).const_mul A
  have small := lim.eventually_lt_const (by simp : A*0<1)
  obtain ⟨N,far⟩ := Filter.eventually_atTop.mp small
  let m := max N 2
  have hm : 2 ≤ m := le_max_right _ _
  have h := far m (le_max_left _ _)
  change A*((m:ℝ)^d/(2:ℝ)^m) < 1 at h
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  have high : C*(3*m)^d < 2^m := by
    dsimp [A] at h
    rw [mul_assoc,←mul_pow] at h
    exact_mod_cast h
  have tw := width_two (n:=2*m) (by omega)
  have up := bound (2*m) (circle (2*m)) tw (m-1)
  change (maximalFamily (powerGraph (circle (2*m)) (m-1))).ncard ≤ C*(2*m+1)^d at up
  have compare := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show 2*m+1 ≤ 3*m by omega) d)
  exact high.not_ge ((many_cliques m hm).trans (up.trans compare))

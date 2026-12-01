import ExactThroughNine

/-! Certified classification of extremal tetrahedron-free triple systems on nine vertices,
and the sharp bound on ten vertices. The certificate checker and every data table are included. -/


/-! A second vertex deletion turns deficits into weighted degrees of a loopless graph. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
def deleteAt (F : Finset (Finset V)) (x : V) := F.filter (fun e => x ∉ e)

theorem omit_valid {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) (x : V) :
    Valid (S.erase x) (deleteAt F x) := by
  constructor
  · intro e he
    obtain ⟨he,absent⟩ := mem_filter.mp he
    exact ⟨fun y hy => mem_erase.mpr ⟨fun eq => absent (eq ▸ hy),(h.1 e he).1 hy⟩,(h.1 e he).2⟩
  · intro K sub sz full
    exact h.2 K (sub.trans (erase_subset _ _)) sz (fun t ht => (mem_filter.mp (full ht)).1)

theorem omit_comm (F : Finset (Finset V)) (x y : V) : deleteAt (deleteAt F x) y = deleteAt (deleteAt F y) x := by
  ext; simp [deleteAt]; tauto

theorem omit_sum {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) :
    ∑ x ∈ S, (deleteAt F x).card = F.card * (S.card-3) := by
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=F) (t:=S)
    (fun (e : Finset V) (x : V) => x ∉ e)
  change _ = ∑ x ∈ S, (deleteAt F x).card at count
  rw [←count]
  calc
    _ = ∑ _e ∈ F, (S.card-3) := by
      apply sum_congr rfl; intro e he
      have eq : S.bipartiteAbove (fun (t : Finset V) (x : V) => x ∉ t) e = S \ e := by ext; simp
      rw [eq,card_sdiff_of_subset (h.1 e he).1,(h.1 e he).2]
    _ = _ := by simp

theorem row_deficit {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) (sz : S.card=10)
    {x : V} (hx : x ∈ S) :
    ∑ y ∈ S.erase x, (36-(deleteAt (deleteAt F x) y).card) = 6*(54-(deleteAt F x).card) := by
  have sx : (S.erase x).card=9 := by rw [card_erase_of_mem hx,sz]
  have upper : ∀ y ∈ S.erase x, (deleteAt (deleteAt F x) y).card ≤ 36 := by
    intro y hy
    exact eight_bound _ _ (by rw [card_erase_of_mem hy,sx]) (omit_valid (omit_valid h x) y)
  rw [sum_tsub_distrib _ upper,omit_sum (omit_valid h x)]
  simp [sx]
  omega

theorem total_deficit {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) (sz : S.card=10) :
    ∑ x ∈ S, (54-(deleteAt F x).card) = 540-7*F.card := by
  have upper : ∀ x ∈ S, (deleteAt F x).card ≤ 54 := by
    intro x hx; exact nine_bound _ _ (by rw [card_erase_of_mem hx,sz]) (omit_valid h x)
  rw [sum_tsub_distrib _ upper,omit_sum h]; simp [sz,Nat.mul_comm]

theorem deficit_twice_le {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) (sz : S.card=10)
    {x : V} (hx : x∈S) : 2*(54-(deleteAt F x).card) ≤ 540-7*F.card := by
  let D := fun y => 54-(deleteAt F y).card
  let E := fun y z => 36-(deleteAt (deleteAt F y) z).card
  have R (y) (hy : y∈S) : ∑ z ∈ S.erase y, E y z = 6*D y := row_deficit h sz hy
  have L : ∑ y ∈ S.erase x, E x y ≤ ∑ y ∈ S.erase x, 6*D y := by
    apply sum_le_sum
    intro y hy
    rw [←R y (mem_of_mem_erase hy)]
    have mem : x ∈ S.erase y := mem_erase.mpr ⟨(ne_of_mem_erase hy).symm,hx⟩
    have swap : E x y = E y x := by simp [E,omit_comm F x y]
    rw [swap]
    exact single_le_sum (fun _ _ => Nat.zero_le _) mem
  rw [R x hx,←mul_sum] at L
  have total : ∑ y ∈ S.erase x, D y + D x = 540-7*F.card := by
    rw [sum_erase_add _ _ hx]; exact total_deficit h sz
  change 2*D x ≤ _
  omega

theorem ten_bound : Bound V 10 76 := by
  intro S F sz h
  have init : F.card ≤ 77 := delete_bound nine_bound (by decide) S F sz h
  by_contra! large
  have eq : F.card = 77 := by omega
  have zero (x) (hx : x∈S) : 54-(deleteAt F x).card = 0 := by
    have := deficit_twice_le h sz hx
    rw [eq] at this; omega
  have bad := total_deficit h sz
  rw [sum_eq_zero zero,eq] at bad
  contradiction
theorem ten_density {n : ℕ} (hn : 10 ≤ n) : Bound V n (19*n.choose 3/30) :=
  propagate_density (s:=10) (by decide) (by decide) ten_bound hn
#print axioms ten_bound
#print axioms ten_density
end Tetrahedron


/-! Nested dense deletions in a hypothetical ten-vertex counterexample. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
theorem heavy_vertex {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) {b : ℕ}
    (threshold : S.card*b < F.card*(S.card-3)) : ∃ x ∈ S, b < (deleteAt F x).card := by
  by_contra! small
  have bound := sum_le_sum (s:=S) small
  rw [omit_sum h] at bound
  simp at bound
  omega

/-- Every ten-vertex family with at least 76 edges admits a deletion chain
attaining the sharp nine-, eight-, seven- and six-vertex bounds in order. -/
theorem saturated_chain {S : Finset V} {F : Finset (Finset V)} (h : Valid S F)
    (sz : S.card=10) (many : 76 ≤ F.card) :
    ∃ x ∈ S, ∃ y ∈ S.erase x, ∃ z ∈ (S.erase x).erase y, ∃ w ∈ ((S.erase x).erase y).erase z,
      let A := deleteAt F x
      let B := deleteAt A y
      let C := deleteAt B z
      A.card=54 ∧ B.card=36 ∧ C.card=23 ∧ (deleteAt C w).card=14 := by
  obtain ⟨x,hx,ax⟩ := heavy_vertex (b:=53) h (by rw [sz]; omega)
  have sx : (S.erase x).card=9 := by rw [card_erase_of_mem hx,sz]
  have ha := omit_valid h x
  have a := nine_bound _ _ sx ha
  obtain ⟨y,hy,by'⟩ := heavy_vertex (b:=35) ha (by rw [sx]; omega)
  have sy : ((S.erase x).erase y).card=8 := by rw [card_erase_of_mem hy,sx]
  have hb := omit_valid ha y
  have b := eight_bound _ _ sy hb
  obtain ⟨z,hz,cz⟩ := heavy_vertex (b:=22) hb (by rw [sy]; omega)
  have sz' : (((S.erase x).erase y).erase z).card=7 := by rw [card_erase_of_mem hz,sy]
  have hc := omit_valid hb z
  have c := seven_bound _ _ sz' hc
  obtain ⟨w,hw,dw⟩ := heavy_vertex (b:=13) hc (by rw [sz']; omega)
  have sw : ((((S.erase x).erase y).erase z).erase w).card=6 := by rw [card_erase_of_mem hw,sz']
  have d := six _ _ sw (omit_valid hc w)
  exact ⟨x,hx,y,hy,z,hz,w,hw,by omega,by omega,by omega,by omega⟩
#print axioms saturated_chain
end Tetrahedron


/-! Checked search certificates for enumeration of covers of a prescribed size. -/
namespace Tetrahedron.CoverProof
open Finset
abbrev Clause := Finset ℕ
def Hits (M : Finset ℕ) (cs : List Clause) := ∀ c ∈ cs, ∃ x ∈ M, x ∈ c
inductive Tree
  | leaf
  | pack (indices : List ℕ)
  | split (x : ℕ) (yes no : Tree)
deriving Inhabited

def accepts (good : List (Finset ℕ)) : Tree → ℕ → Finset ℕ → List Clause → Bool
  | .leaf, k, pref, cs => decide (∅ ∈ cs ∨ (k = 0 ∧ (cs ≠ [] ∨ pref ∈ good)))
  | .pack indices, k, _, cs =>
    let qs := indices.map (fun i => cs[i]?.getD ∅)
    decide (k < qs.length ∧ (∀ q ∈ qs, q ∈ cs) ∧ qs.Pairwise Disjoint)
  | .split x yes no, k, pref, cs =>
      (k == 0 || accepts good yes (k-1) (insert x pref) (cs.filter fun q => x ∉ q)) &&
      accepts good no k pref (cs.map fun q => q.erase x)

theorem pack_bound {M : Finset ℕ} {qs : List Clause} (h : Hits M qs) (dis : qs.Pairwise Disjoint) :
    qs.length ≤ M.card := by
  induction qs generalizing M with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨x,hx,xq⟩ := h q (by simp)
    have reduced : Hits (M.erase x) qs := by
      intro r hr
      obtain ⟨y,hy,yr⟩ := h r (by simp [hr])
      have ne : y ≠ x := by
        rintro rfl
        exact disjoint_left.mp ((List.pairwise_cons.mp dis).1 r hr) xq yr
      exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,yr⟩
    have := ih reduced (List.pairwise_cons.mp dis).2
    rw [card_erase_of_mem hx] at this
    simp only [List.length_cons]
    have := card_pos.mpr ⟨x,hx⟩
    omega

theorem sound (good : List (Finset ℕ)) (t : Tree) (k : ℕ) (pref M : Finset ℕ)
    (cs : List Clause) (ok : accepts good t k pref cs = true) (size : M.card=k) (h : Hits M cs) :
    pref ∪ M ∈ good := by
  induction t generalizing k pref M cs with
  | leaf =>
    simp only [accepts,decide_eq_true_eq] at ok
    rcases ok with empty|⟨zero,more|known⟩
    · obtain ⟨x,_,hx⟩ := h ∅ empty; simp at hx
    · have mzero := card_eq_zero.mp (size.trans zero)
      obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil more
      obtain ⟨x,hx,_⟩ := h q (by simp); simp [mzero] at hx
    · simpa [card_eq_zero.mp (size.trans zero)] using known
  | pack qs =>
    simp only [accepts,decide_eq_true_eq] at ok
    have := pack_bound (fun q hq => h q (ok.2.1 q hq)) ok.2.2
    omega
  | split x yes no pos neg =>
    simp only [accepts,Bool.and_eq_true] at ok
    by_cases hx : x∈M
    · have kp : 0<k := size ▸ card_pos.mpr ⟨x,hx⟩
      have pass := ok.1
      simp [Nat.ne_of_gt kp] at pass
      have result :=  pos (k-1) (insert x pref) (M.erase x) _ pass (by rw [card_erase_of_mem hx,size]) (by
        intro q hq
        obtain ⟨hq,avoid⟩ := List.mem_filter.mp hq
        obtain ⟨y,hy,yq⟩ := h q hq
        have ne : y ≠ x := by rintro rfl; simp [yq] at avoid
        exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,yq⟩)
      have eq : insert x pref ∪ M.erase x = pref ∪ M := by ext; simp; grind
      rwa [eq] at result
    · apply neg _ _ _ _ ok.2 size
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      obtain ⟨y,hy,yr⟩ := h r hr
      exact ⟨y,hy,mem_erase.mpr ⟨fun eq => hx (eq ▸ hy),yr⟩⟩
end Tetrahedron.CoverProof


/-! Recover an extension from its old triples and its missing link pairs. -/
namespace Tetrahedron
open Finset
abbrev Family := Finset (Finset ℕ)
def code (p : Finset ℕ) := ∑ i ∈ p, 2^i
theorem code_inj : Function.Injective code := geomSum_injective (by decide)
def pairsAt (n : ℕ) := (range n).powersetCard 2
def absentLink (n : ℕ) (F : Family) := (pairsAt n).filter (fun p => insert n p ∉ F)
def addLink (n : ℕ) (B : Family) (M : Finset ℕ) :=
  B ∪ (((pairsAt n).filter (fun p => code p ∉ M)).image (insert n))
def linkMask (n : ℕ) (F : Family) := (absentLink n F).image code

theorem link_partition {n : ℕ} {F : Family} (h : Valid (range (n+1)) F) :
    addLink n (deleteAt F n) (linkMask n F) = F := by
  ext t
  simp only [addLink,mem_union,deleteAt,mem_filter,mem_image]
  constructor
  · rintro (⟨ht,_⟩|⟨p,⟨hp,notabs⟩,rfl⟩)
    · exact ht
    · by_contra no
      exact notabs (mem_image_of_mem code (mem_filter.mpr ⟨hp,no⟩))
  · intro ht
    by_cases nt : n∈t
    · right
      have pair : t.erase n ∈ pairsAt n := mem_powersetCard.mpr ⟨fun i hi => mem_range.mpr (by
        have a := mem_range.mp ((h.1 t ht).1 (mem_of_mem_erase hi)); have b := ne_of_mem_erase hi; omega),
        by rw [card_erase_of_mem nt,(h.1 t ht).2]⟩
      refine ⟨t.erase n,⟨pair,?_⟩,insert_erase nt⟩
      intro bad
      obtain ⟨p,hp,eq⟩ := mem_image.mp bad
      have same := code_inj eq
      have out := (mem_filter.mp hp).2
      rw [same,insert_erase nt] at out
      exact out ht
    · exact Or.inl ⟨ht,nt⟩

theorem link_size {n : ℕ} {F : Family} (h : Valid (range (n+1)) F) :
    (linkMask n F).card + F.card = (deleteAt F n).card + n.choose 2 := by
  let M := linkMask n F
  let P := (pairsAt n).filter (fun p => code p ∉ M)
  have discr : Disjoint (deleteAt F n) (P.image (insert n)) := by
    apply disjoint_left.mpr
    intro t ht inimg
    obtain ⟨p,_,rfl⟩ := mem_image.mp inimg
    exact (mem_filter.mp ht).2 (mem_insert_self _ _)
  have inj : Set.InjOn (insert n) (↑P : Set (Finset ℕ)) := by
    intro p hp q hq eq
    have outside {s} (hs : s∈P) : n∉s := fun hn =>
      (Nat.lt_irrefl n) (mem_range.mp ((mem_powersetCard.mp (mem_filter.mp hs).1).1 hn))
    simpa [outside hp,outside hq] using congrArg (fun z : Finset ℕ => z.erase n) eq
  have eq : P = pairsAt n \ absentLink n F := by
    ext p; simp [P,M,linkMask,code_inj.eq_iff]
  have sz := congrArg Finset.card (link_partition h)
  change (deleteAt F n ∪ P.image (insert n)).card = F.card at sz
  rw [card_union_of_disjoint discr,card_image_of_injOn inj,eq,card_sdiff_of_subset (show absentLink n F ⊆ pairsAt n from filter_subset _ _)] at sz
  rw [linkMask,card_image_of_injective _ code_inj]
  have bound := card_le_card (filter_subset (fun p => insert n p ∉ F) (pairsAt n))
  change (absentLink n F).card ≤ (pairsAt n).card at bound
  have ps : (pairsAt n).card=n.choose 2 := by simp [pairsAt]
  omega

theorem link_hits {n : ℕ} {F : Family} (h : Valid (range (n+1)) F)
    (cs : List CoverProof.Clause)
    (face : ∀ c∈cs, ∃ t∈deleteAt F n, ∀ p∈t.powersetCard 2, code p∈c) :
    CoverProof.Hits (linkMask n F) cs := by
  intro c hc
  obtain ⟨t,ht,faces⟩ := face c hc
  obtain ⟨tf,nt⟩ := mem_filter.mp ht
  have loc := local_bound h tf (x:=n) (mem_range.mpr (by omega))
  rw [if_neg nt] at loc
  by_contra! none
  have all : (t.powersetCard 2).filter (fun p => completes F p n) = t.powersetCard 2 := by
    apply filter_eq_self.mpr
    intro p hp
    have sub := (mem_powersetCard.mp hp).1
    refine ⟨fun hn => nt (sub hn),?_⟩
    by_contra out
    have pin : p∈pairsAt n := mem_powersetCard.mpr ⟨fun i hi => mem_range.mpr (by
      have inside := sub hi
      have := mem_range.mp ((h.1 t tf).1 inside)
      have ne : i≠n := fun eq => nt (eq ▸ inside)
      omega),(mem_powersetCard.mp hp).2⟩
    exact none (code p) (mem_image_of_mem code (mem_filter.mpr ⟨pin,out⟩)) (faces p hp)
  rw [all,card_powersetCard,(h.1 t tf).2] at loc
  contradiction
end Tetrahedron


/-! Relabelling and lifting classified extremal deletions. -/
namespace Tetrahedron
open Finset
def relabel (g : Equiv.Perm ℕ) (F : Family) := F.map g.finsetCongr.toEmbedding
def fixes (n : ℕ) (g : Equiv.Perm ℕ) := ∀ i : ℕ, n ≤ i → g i = i
def isCopy (n : ℕ) (F G : Family) := ∃ g : Equiv.Perm ℕ, fixes n g ∧ relabel g F = G

theorem relabel_comp (g h : Equiv.Perm ℕ) (F : Family) :
    relabel h (relabel g F) = relabel (g.trans h) F := by
  unfold relabel; rw [map_map]; congr 1; apply Function.Embedding.ext; intro s; simp [map_map]

theorem matches_trans {n F G H} (a : isCopy n F G) (b : isCopy n G H) : isCopy n F H := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨k,hk,rfl⟩ := b
  exact ⟨g.trans k,fun i hi => by simp [hg i hi,hk i hi],(relabel_comp ..).symm⟩

theorem relabel_delete (g : Equiv.Perm ℕ) (F : Family) (x : ℕ) :
    deleteAt (relabel g F) (g x) = relabel g (deleteAt F x) := by
  unfold deleteAt relabel
  rw [filter_map]
  congr 1
  ext t
  simp [Function.comp_def]

theorem range_preserved {n : ℕ} {g : Equiv.Perm ℕ} (hg : fixes n g) :
    (range n).map g.toEmbedding = range n := by
  ext y
  simp only [mem_map,mem_range,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra! out
    have eq := g.injective (hg (g x) out)
    omega
  · intro hy
    refine ⟨g.symm y,?_,g.apply_symm_apply _⟩
    by_contra! out
    have eq := hg (g.symm y) out
    rw [g.apply_symm_apply] at eq; omega

theorem relabel_valid {n F} (h : Valid (range n) F) {g : Equiv.Perm ℕ} (hg : fixes n g) :
    Valid (range n) (relabel g F) := by
  have stable := range_preserved hg
  constructor
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ht
    exact ⟨stable ▸ map_subset_map.mpr (h.1 p hp).1,by simpa using (h.1 p hp).2⟩
  · intro K sub sz full
    have rev : (range n).map g.symm.toEmbedding = range n := by
      simpa [map_map] using congrArg (fun t => t.map g.symm.toEmbedding) stable.symm
    apply h.2 (K.map g.symm.toEmbedding) (rev ▸ map_subset_map.mpr sub) (by simpa using sz)
    intro t ht
    rw [powersetCard_map] at ht
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ht
    obtain ⟨t,ht,eq⟩ := mem_map.mp (full hp)
    change g.finsetCongr t = p at eq
    simpa [←eq,map_map] using ht

def swaps : List (ℕ × ℕ) → Equiv.Perm ℕ
  | [] => Equiv.refl _
  | (a,b)::l => (Equiv.swap a b).trans (swaps l)
theorem swaps_fix (n : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p∈l, p.1<n ∧ p.2<n) : fixes n (swaps l) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    have hp := hl (a,b) (by simp)
    intro i hi
    have na : i ≠ a := by omega
    have nb : i ≠ b := by omega
    simpa [swaps,Equiv.swap_apply_of_ne_of_ne na nb] using ih (fun p hp => hl p (by simp [hp])) i hi

def Classified (n m : ℕ) (templates : List Family) :=
  ∀ F : Family, Valid (range n) F → F.card=m → ∃ T∈templates, isCopy n F T

theorem lift_class {n b m : ℕ} {old new : List Family}
    (prior : Classified n b old) (upper : Bound ℕ n b)
    (avg : (n+1)*(b-1) < m*((n+1)-3)) (pos : 0<b)
    (test : ∀ (T : Family), T∈old → ∀ F : Family, Valid (range (n+1)) F → F.card=m →
      deleteAt F n = T → ∃ T'∈new, isCopy (n+1) F T') : Classified (n+1) m new := by
  intro F h size
  obtain ⟨x,hx,many⟩ := heavy_vertex (b:=b-1) h (by simpa [size] using avg)
  let s := Equiv.swap x n
  have hs : fixes (n+1) s := swaps_fix (n+1) [(x,n)] (by simpa using mem_range.mp hx)
  let R := relabel s F
  have hr := relabel_valid h hs
  have hsx : s x=n := Equiv.swap_apply_left _ _
  have cut : deleteAt R n = relabel s (deleteAt F x) := hsx ▸ relabel_delete s F x
  have cutvalid : Valid (range n) (deleteAt R n) := by
    simpa [range_add_one] using omit_valid hr n
  have le := upper _ _ (card_range n) cutvalid
  have eq : (deleteAt R n).card=b := by rw [cut] at le ⊢; simp [relabel] at le ⊢; omega
  obtain ⟨T,hT,g,hg,cg⟩ := prior _ cutvalid eq
  let A := relabel g R
  have hg' : fixes (n+1) g := fun i hi => hg i (by omega)
  have valid := relabel_valid hr hg'
  have cutA : deleteAt A n=T := by
    have z := relabel_delete g R n
    rwa [hg n le_rfl,cg] at z
  obtain ⟨T',hT',matchA⟩ := test T hT A valid (by simp [A,R,relabel,size]) cutA
  exact ⟨T',hT', matches_trans ⟨s,hs,rfl⟩ (matches_trans ⟨g,hg',rfl⟩ matchA)⟩
end Tetrahedron


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.SixRoot
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{7,11,13,14},{7,19,21,22},{7,35,37,38},{11,19,25,26},{11,35,41,42},{19,35,49,50},{13,21,25,28},{13,37,41,44},{21,37,49,52},{25,41,49,56},{14,22,26,28},{14,38,42,44},{22,38,50,52},{26,42,50,56},{28,44,52,56}]
def outcomes : List (Finset ℕ) := [{7,11,28,44,49,50},{7,13,26,42,49,52},{7,14,25,41,50,52},{7,19,28,41,42,52},{7,21,26,41,44,50},{7,22,25,42,44,49},{7,25,26,35,44,52},{7,25,28,37,42,50},{7,26,28,38,41,49},{11,13,22,38,49,56},{11,14,21,37,50,56},{11,19,28,37,38,56},{11,21,22,35,44,56},{11,21,26,38,44,49},{11,21,28,38,41,50},{11,22,25,37,44,50},{11,22,28,37,42,49},{13,14,19,35,52,56},{13,19,22,37,42,56},{13,19,26,38,41,52},{13,19,28,38,42,49},{13,21,26,35,38,56},{13,22,25,35,42,52},{13,22,26,35,44,49},{14,19,21,38,41,56},{14,19,25,37,42,52},{14,19,28,37,41,50},{14,21,25,35,44,50},{14,21,26,35,41,52},{14,22,25,35,37,56}]
private def tree : Tree := (.split 7 (.split 25 (.split 42 (.split 49 (.split 44 (.split 22 .leaf (.pack [0, 1])) (.split 13 (.split 28 .leaf (.pack [2, 0])) (.split 37 (.split 28 .leaf (.pack [2, 0])) (.split 41 (.split 28 .leaf (.pack [2, 0])) .leaf)))) (.split 50 (.split 37 (.split 28 .leaf (.pack [0, 1])) (.pack [1, 0, 2])) (.split 19 (.split 52 (.pack [0, 1]) (.pack [1, 3, 4])) (.split 35 (.split 52 (.pack [0, 1]) (.pack [1, 3, 4])) .leaf)))) (.split 35 (.split 44 (.split 26 (.split 52 .leaf (.pack [0, 1])) (.pack [3, 1, 0])) (.split 14 (.split 37 (.split 50 .leaf (.pack [1, 0])) (.pack [0, 1, 3])) (.split 38 (.split 37 (.split 26 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf))) (.split 41 (.split 50 (.split 14 (.split 52 .leaf (.pack [0, 1])) (.pack [2, 1, 0])) (.split 49 (.split 26 (.split 38 .leaf (.pack [0, 1])) (.split 56 (.split 14 .leaf (.pack [0, 1])) .leaf)) (.pack [0, 5, 1, 3]))) (.split 11 (.split 50 (.split 44 (.pack [0, 1]) (.pack [0, 3, 4])) (.pack [0, 6, 1, 5])) .leaf)))) (.split 26 (.split 13 (.split 49 (.split 42 (.split 52 .leaf (.pack [0, 1])) (.split 11 (.split 38 .leaf (.pack [0, 1])) (.split 35 (.split 38 .leaf (.pack [0, 1])) (.split 41 (.split 38 .leaf (.pack [0, 1])) .leaf)))) (.pack [3, 1, 2, 4])) (.split 21 (.split 41 (.split 50 (.split 44 .leaf (.pack [0, 1])) (.split 19 (.split 38 .leaf (.pack [1, 0])) (.split 35 (.split 38 .leaf (.pack [1, 0])) (.split 49 (.split 38 .leaf (.pack [1, 0])) .leaf)))) (.pack [2, 3, 0, 5])) (.split 28 (.split 41 (.split 49 (.split 38 .leaf (.pack [0, 1])) (.pack [1, 0, 2])) (.pack [2, 4, 0, 6])) .leaf))) (.split 11 (.split 28 (.split 49 (.split 42 (.pack [0, 1]) (.split 50 (.split 44 .leaf (.pack [1, 0])) (.split 56 (.split 38 .leaf (.pack [1, 2])) .leaf))) (.pack [3, 0, 2, 4])) (.split 13 (.split 14 (.split 49 (.split 50 .leaf (.pack [1, 0])) (.pack [2, 0, 1])) (.split 22 (.split 49 (.split 42 .leaf (.pack [0, 1])) (.pack [2, 0, 1])) .leaf)) (.split 21 (.split 14 (.split 41 (.split 50 .leaf (.pack [2, 0])) (.pack [1, 2, 3])) (.split 22 (.split 44 (.split 49 .leaf (.pack [1, 0])) (.pack [1, 3, 5])) .leaf)) .leaf))) (.split 19 (.split 41 (.split 28 (.split 42 (.split 52 .leaf (.pack [0, 1])) (.pack [3, 1, 0])) (.split 21 (.split 14 (.split 50 .leaf (.pack [1, 0])) (.split 22 (.split 42 .leaf (.pack [0, 1])) .leaf)) (.pack [0, 2, 1, 5]))) (.split 42 (.split 49 (.split 28 (.pack [0, 1]) (.pack [0, 2, 4])) (.split 56 (.split 13 (.pack [0, 1]) (.pack [0, 1, 4])) .leaf)) (.split 35 (.split 56 (.split 13 (.pack [1, 0]) (.pack [0, 1, 5])) (.pack [3, 7, 0, 5])) .leaf))) .leaf)))) (.split 11 (.split 21 (.split 38 (.split 49 (.split 44 (.split 26 .leaf (.pack [0, 1])) (.split 13 (.split 28 .leaf (.pack [2, 0])) (.split 37 (.split 28 .leaf (.pack [2, 0])) (.split 41 (.split 28 .leaf (.pack [2, 0])) .leaf)))) (.split 50 (.split 41 (.split 28 .leaf (.pack [0, 1])) (.pack [1, 0, 2])) (.split 19 (.split 56 (.pack [0, 1]) (.pack [1, 3, 4])) (.split 35 (.split 56 (.pack [0, 1]) (.pack [1, 3, 4])) .leaf)))) (.split 35 (.split 44 (.split 22 (.split 56 .leaf (.pack [0, 1])) (.pack [2, 1, 0])) (.split 14 (.split 41 (.split 50 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 42 (.split 41 (.split 22 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf))) (.split 37 (.split 50 (.split 14 (.split 56 .leaf (.pack [0, 1])) (.pack [2, 1, 0])) (.split 49 (.split 22 (.split 42 .leaf (.pack [0, 1])) (.split 52 (.split 14 .leaf (.pack [0, 1])) .leaf)) (.pack [0, 4, 1, 3]))) .leaf))) (.split 22 (.split 37 (.split 25 (.split 50 (.split 44 .leaf (.pack [0, 1])) (.split 19 (.split 42 .leaf (.pack [1, 0])) (.split 35 (.split 42 .leaf (.pack [1, 0])) (.split 49 (.split 42 .leaf (.pack [1, 0])) .leaf)))) (.split 28 (.split 49 (.split 42 .leaf (.pack [0, 1])) (.pack [1, 0, 2])) (.split 13 (.split 56 (.pack [0, 1]) (.pack [1, 4, 3])) .leaf))) (.split 35 (.split 49 (.split 13 (.split 42 .leaf (.pack [0, 1])) (.pack [0, 1, 3])) (.split 52 (.split 13 (.pack [0, 1]) (.pack [0, 1, 4])) .leaf)) (.split 38 (.split 49 (.split 13 (.split 56 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 52 (.split 50 (.split 13 .leaf (.pack [0, 1])) (.pack [0, 1, 4])) .leaf)) .leaf))) (.split 19 (.split 37 (.split 28 (.split 38 (.split 56 .leaf (.pack [0, 1])) (.pack [2, 1, 0])) (.split 25 (.split 14 (.split 50 .leaf (.pack [0, 1])) (.split 26 (.split 38 .leaf (.pack [0, 1])) .leaf)) (.pack [0, 2, 1, 4]))) (.split 38 (.split 49 (.split 28 (.pack [0, 1]) (.pack [0, 2, 4])) (.split 52 (.split 13 (.pack [0, 1]) (.pack [0, 1, 4])) .leaf)) (.split 35 (.split 52 (.split 13 (.pack [1, 0]) (.pack [0, 1, 5])) (.pack [2, 6, 0, 5])) .leaf))) .leaf))) (.split 13 (.split 19 (.split 38 (.split 41 (.split 52 (.split 26 .leaf (.pack [0, 1])) (.split 21 (.split 28 .leaf (.pack [2, 0])) (.split 37 (.split 28 .leaf (.pack [2, 0])) (.split 49 (.split 28 .leaf (.pack [2, 0])) .leaf)))) (.split 42 (.split 49 (.split 28 .leaf (.pack [0, 1])) (.pack [1, 0, 2])) (.split 35 (.split 56 (.pack [0, 1]) (.pack [1, 3, 4])) .leaf))) (.split 35 (.split 14 (.split 52 (.split 56 .leaf (.pack [0, 1])) (.pack [2, 0, 4])) (.split 42 (.split 22 (.split 49 .leaf (.pack [0, 1])) (.pack [2, 3, 1])) (.split 44 (.split 22 (.pack [2, 0]) (.pack [2, 3, 1])) .leaf))) (.split 37 (.split 42 (.split 22 (.split 56 .leaf (.pack [0, 1])) (.pack [2, 1, 0])) (.split 41 (.split 14 (.split 50 .leaf (.pack [0, 1])) (.split 44 (.split 22 .leaf (.pack [0, 1])) .leaf)) .leaf)) .leaf))) (.split 22 (.split 25 (.split 35 (.split 52 (.split 42 .leaf (.pack [0, 1])) (.split 21 (.split 44 .leaf (.pack [2, 0])) (.split 37 (.split 44 .leaf (.pack [2, 0])) (.split 49 (.split 44 .leaf (.pack [2, 0])) .leaf)))) (.pack [0, 1, 2, 6])) (.split 26 (.split 35 (.split 49 (.split 44 .leaf (.pack [0, 1])) (.pack [1, 0, 2])) (.pack [0, 1, 2, 6])) .leaf)) (.split 21 (.split 26 (.split 35 (.split 38 (.split 56 .leaf (.pack [0, 1])) (.pack [2, 1, 0])) (.pack [0, 1, 2, 6])) (.split 25 (.split 14 (.split 35 (.split 50 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 28 (.split 35 (.split 38 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf)) .leaf)) .leaf))) (.split 14 (.split 19 (.split 37 (.split 41 (.split 28 (.split 50 .leaf (.pack [0, 1])) (.split 21 (.split 52 .leaf (.pack [2, 0])) (.split 25 (.split 52 .leaf (.pack [2, 0])) .leaf))) (.split 42 (.split 25 (.split 52 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 35 (.split 25 (.split 50 .leaf (.pack [1, 0])) (.pack [0, 1, 2])) .leaf))) (.split 35 (.split 41 (.split 21 (.split 50 .leaf (.pack [0, 1])) (.pack [0, 1, 3])) (.split 44 (.split 21 (.pack [0, 1]) (.pack [0, 1, 4])) .leaf)) (.split 38 (.split 41 (.split 21 (.split 56 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 42 (.split 44 (.split 21 .leaf (.pack [0, 1])) .leaf) .leaf)) .leaf))) (.split 21 (.split 25 (.split 35 (.split 44 (.split 50 .leaf (.pack [0, 1])) (.split 37 (.split 52 .leaf (.pack [2, 0])) (.split 41 (.split 52 .leaf (.pack [2, 0])) .leaf))) (.pack [0, 1, 2, 6])) (.split 26 (.split 35 (.split 41 (.split 52 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.pack [0, 1, 2, 6])) .leaf)) (.split 22 (.split 25 (.split 35 (.split 37 (.split 56 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.pack [0, 1, 2, 6])) (.split 26 (.split 28 (.split 35 (.split 37 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf) .leaf)) .leaf))) .leaf))))
private theorem certified : accepts outcomes tree 6 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=6) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.SixRoot


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link6Type0
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{5,17,20},{5,33,36},{9,17,24},{17,33,48},{6,10,12},{6,18,20},{10,34,40},{18,34,48},{12,20,24},{12,36,40},{24,40,48}]
def outcomes : List (Finset ℕ) := [{3,5,6,24,40,48},{3,5,12,17,18,40},{3,6,17,24,34,36},{3,9,10,20,36,48},{3,10,17,18,24,36},{3,10,17,20,36,48},{3,10,20,24,36,48},{3,12,17,18,33,40},{3,12,17,18,36,40},{3,12,20,24,33,34},{5,6,9,12,34,48},{5,9,12,18,33,40},{5,9,12,18,34,48},{5,9,12,20,34,48},{5,10,12,18,24,33},{5,10,17,20,34,40},{5,10,18,24,33,36},{5,10,18,24,33,40},{6,9,17,24,34,36},{6,9,18,20,33,40},{6,9,20,33,34,40},{6,9,20,33,40,48},{6,9,20,34,36,48},{6,10,12,17,33,48},{6,10,17,24,34,36}]
private def tree : Tree := (.split 3 (.split 17 (.split 36 (.split 6 (.split 34 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 10 (.split 18 (.split 24 .leaf (.pack [0, 1])) (.split 20 (.split 48 .leaf (.pack [0, 1])) .leaf)) (.split 12 (.split 18 (.split 40 .leaf (.pack [0, 1])) (.split 20 (.split 34 .leaf (.pack [0, 1])) .leaf)) .leaf))) (.split 5 (.split 12 (.split 18 (.split 40 .leaf (.pack [0, 1])) (.split 6 (.split 34 .leaf (.pack [1, 0])) (.split 20 (.split 34 .leaf (.pack [1, 0])) .leaf))) (.pack [5, 0, 4, 3])) (.split 33 (.split 12 (.split 18 (.split 40 .leaf (.pack [0, 1])) (.split 6 (.split 34 .leaf (.pack [1, 0])) (.split 20 (.split 34 .leaf (.pack [1, 0])) .leaf))) (.pack [5, 0, 4, 3])) .leaf))) (.split 20 (.split 24 (.split 33 (.split 10 (.pack [0, 1]) (.split 12 (.split 34 .leaf (.pack [0, 1])) (.split 6 (.split 34 .leaf (.pack [0, 1])) .leaf))) (.split 48 (.split 36 (.split 10 .leaf (.pack [0, 1])) (.split 5 (.split 12 .leaf (.pack [2, 0])) .leaf)) .leaf)) (.split 9 (.split 48 (.split 36 (.split 10 .leaf (.pack [0, 1])) (.split 5 (.split 12 .leaf (.pack [2, 0])) (.split 33 (.split 12 .leaf (.pack [2, 0])) .leaf))) (.pack [1, 6, 4, 2])) .leaf)) (.split 5 (.split 24 (.split 48 (.split 6 (.split 40 .leaf (.pack [0, 1])) (.split 18 (.split 10 .leaf (.pack [0, 1])) .leaf)) (.split 33 (.split 6 (.pack [1, 2]) (.split 18 (.split 10 .leaf (.pack [0, 1])) .leaf)) .leaf)) (.pack [0, 6, 1, 3, 4])) .leaf))) (.split 5 (.split 10 (.split 33 (.split 24 (.split 18 (.split 12 .leaf (.split 36 .leaf (.split 40 .leaf .leaf))) (.pack [0, 1, 2])) (.split 9 (.split 12 (.pack [2, 0]) (.pack [2, 3, 1])) (.split 17 (.split 12 (.pack [2, 0]) (.pack [2, 3, 1])) .leaf))) (.split 34 (.split 17 (.split 20 (.split 40 .leaf (.pack [0, 1])) (.split 6 (.split 12 .leaf (.pack [0, 1])) (.split 18 (.split 12 .leaf (.pack [0, 1])) .leaf))) (.pack [1, 0, 2, 4])) .leaf)) (.split 9 (.split 34 (.split 12 (.split 48 (.split 6 .leaf (.split 18 .leaf (.split 20 .leaf .leaf))) (.pack [0, 2, 1])) (.pack [1, 3, 4, 0])) (.split 33 (.split 40 (.split 6 (.pack [0, 1]) (.split 12 (.split 18 .leaf (.pack [0, 1])) .leaf)) .leaf) .leaf)) .leaf)) (.split 6 (.split 9 (.split 33 (.split 20 (.split 40 (.split 18 .leaf (.split 34 .leaf (.split 48 .leaf .leaf))) (.pack [0, 2, 3])) (.split 17 (.split 12 (.split 34 .leaf (.pack [0, 1])) (.pack [2, 3, 1])) .leaf)) (.split 34 (.split 36 (.split 17 (.split 24 .leaf (.pack [0, 1])) (.split 20 (.split 48 .leaf .leaf) .leaf)) .leaf) .leaf)) (.split 10 (.split 33 (.split 17 (.split 48 (.split 12 .leaf (.pack [0, 1])) (.split 18 (.split 24 .leaf (.pack [2, 0])) (.split 34 (.split 24 .leaf (.pack [2, 0])) .leaf))) (.pack [0, 1, 2, 4])) (.split 34 (.split 36 (.split 17 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf) .leaf)) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 6 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=6) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link6Type0


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link7Type0
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{5,17,20},{5,33,36},{9,17,24},{17,33,48},{17,65,80},{33,65,96},{6,10,12},{6,18,20},{6,66,68},{10,34,40},{10,66,72},{18,34,48},{12,20,24},{12,36,40},{20,68,80},{36,68,96},{24,40,48},{24,72,80},{40,72,96}]
def outcomes : List (Finset ℕ) := [{3,10,17,18,24,33,40,68},{3,10,17,18,24,36,68,96},{3,12,17,18,33,40,68,72},{5,10,18,24,33,40,65,68},{6,9,20,34,36,48,65,72}]
private def tree : Tree := (.split 3 (.split 17 (.split 36 (.split 96 (.split 6 (.split 10 (.split 48 (.split 20 .leaf (.pack [0, 1])) (.pack [0, 3, 2])) (.split 34 (.split 72 (.split 20 .leaf (.pack [0, 1])) (.split 66 (.split 24 .leaf (.pack [3, 0])) .leaf)) (.pack [0, 1, 2, 3]))) (.split 10 (.split 20 (.pack [0, 1, 3]) (.split 18 (.split 68 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 2, 1])) .leaf)) (.pack [0, 1, 2, 3, 9]))) (.split 33 (.split 40 (.split 6 (.pack [0, 1, 2]) (.pack [0, 1, 2, 7])) (.split 72 (.split 10 (.split 24 (.split 6 .leaf (.pack [0, 1])) (.pack [5, 3, 1])) (.pack [3, 0, 7, 6])) .leaf)) (.split 65 (.split 40 (.split 6 (.pack [0, 1, 2]) (.pack [0, 1, 2, 7])) (.split 72 (.split 10 (.split 24 (.split 6 .leaf (.pack [0, 1])) (.pack [5, 3, 1])) (.pack [3, 0, 7, 6])) .leaf)) .leaf))) (.split 33 (.split 40 (.split 68 (.split 6 (.pack [0, 1, 2]) (.split 10 (.split 18 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 3])) (.split 12 (.split 18 (.split 72 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf))) (.split 96 (.split 6 (.pack [3, 0, 1]) (.pack [2, 0, 1, 7])) .leaf)) (.split 12 (.split 10 (.split 68 (.pack [2, 4, 0]) (.pack [4, 1, 3, 5])) (.pack [2, 3, 6, 7, 0])) .leaf)) (.split 5 (.split 96 (.split 12 (.split 6 (.split 10 (.pack [0, 1]) (.pack [0, 1, 3])) (.pack [0, 1, 2, 7])) (.split 40 (.split 6 (.pack [2, 0, 1]) (.pack [0, 1, 2, 7])) .leaf)) (.split 65 (.split 68 (.split 40 (.pack [0, 3, 5]) (.pack [6, 9, 2, 7])) .leaf) .leaf)) .leaf))) (.split 20 (.split 24 (.split 33 (.split 65 (.split 10 (.pack [0, 1, 2]) (.pack [0, 2, 3, 6])) (.split 80 (.split 10 (.pack [0, 1, 2]) (.pack [0, 2, 3, 6])) .leaf)) (.split 48 (.split 36 (.split 65 (.split 10 (.pack [0, 1]) (.pack [0, 2, 3])) (.split 80 (.split 96 (.split 10 .leaf (.pack [0, 2])) .leaf) .leaf)) (.pack [0, 1, 7, 8, 6])) .leaf)) (.split 9 (.split 33 (.split 80 (.split 40 (.pack [0, 3, 4]) (.pack [7, 2, 5, 8])) (.pack [0, 9, 8, 1, 7])) (.split 48 (.split 36 (.split 65 (.split 72 (.split 6 .leaf (.pack [0, 1])) (.pack [4, 3, 5])) (.split 80 (.split 96 (.split 10 .leaf (.pack [0, 2])) .leaf) .leaf)) (.pack [0, 1, 7, 8, 6])) .leaf)) .leaf)) (.split 5 (.split 24 (.split 33 (.split 80 (.split 6 (.split 40 (.pack [0, 1]) (.pack [0, 3, 5])) (.pack [1, 0, 2, 8])) (.split 65 (.split 68 (.split 6 (.split 40 .leaf (.pack [0, 3])) (.pack [1, 0, 6])) .leaf) .leaf)) (.split 48 (.split 65 (.split 6 (.split 68 (.split 40 .leaf (.pack [0, 2])) (.pack [3, 4, 0])) (.pack [1, 0, 2, 8])) (.split 80 (.split 96 (.split 6 (.split 10 .leaf (.pack [0, 1])) (.pack [1, 0, 2])) .leaf) .leaf)) .leaf)) (.pack [0, 10, 1, 2, 5, 7, 13])) .leaf))) (.split 6 (.split 10 (.split 33 (.split 65 (.split 20 (.split 24 (.split 18 (.split 36 .leaf (.pack [0, 1])) (.split 34 (.split 36 .leaf (.pack [0, 1])) (.split 48 (.split 36 .leaf (.pack [0, 1])) .leaf))) (.pack [0, 4, 5, 3])) (.pack [0, 3, 5, 2, 9])) (.split 66 (.split 17 (.split 48 (.split 12 (.pack [0, 3]) (.split 20 (.pack [0, 2]) (.pack [0, 1, 2]))) (.split 18 (.split 24 (.pack [0, 1]) (.pack [4, 0, 5])) (.split 34 (.split 24 (.pack [0, 1]) (.pack [4, 0, 5])) .leaf))) (.pack [2, 0, 1, 3, 5])) .leaf)) (.split 34 (.split 65 (.split 36 (.split 17 (.split 24 (.pack [0, 1]) (.pack [0, 2, 3])) (.pack [2, 0, 1, 7])) (.pack [1, 3, 5, 7, 9])) (.split 66 (.split 96 (.split 5 (.split 17 (.split 24 .leaf (.pack [0, 3])) (.pack [1, 2, 0])) (.split 36 (.split 17 (.split 24 .leaf (.pack [0, 2])) (.pack [0, 2, 3])) .leaf)) .leaf) .leaf)) .leaf)) (.split 9 (.split 33 (.split 65 (.split 40 (.pack [1, 0, 2, 5]) (.pack [1, 2, 5, 8, 0])) (.split 66 (.split 80 (.split 40 (.pack [0, 1, 3]) (.pack [1, 4, 6, 7])) (.split 17 (.split 40 (.pack [2, 4, 0]) (.pack [0, 3, 4, 6])) .leaf)) .leaf)) (.split 34 (.split 65 (.split 36 (.split 17 (.split 72 (.split 20 .leaf (.pack [0, 1])) (.pack [0, 4, 5])) (.split 48 (.split 20 (.split 72 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf)) (.pack [1, 2, 3, 5, 7])) (.split 66 (.split 96 (.split 5 (.split 17 (.split 24 .leaf (.pack [0, 3])) (.pack [0, 1, 2])) (.split 36 (.split 17 (.split 24 .leaf (.pack [0, 2])) (.pack [0, 1, 2])) .leaf)) .leaf) .leaf)) .leaf)) .leaf)) (.split 5 (.split 10 (.split 33 (.split 65 (.split 20 (.pack [1, 0, 2, 3]) (.split 18 (.split 68 (.split 24 (.split 40 .leaf (.pack [0, 1])) (.pack [1, 0, 3])) (.pack [1, 4, 2, 5])) .leaf)) (.split 66 (.split 80 (.split 18 (.split 24 (.split 36 .leaf (.pack [0, 1])) (.pack [0, 1, 4])) (.pack [1, 2, 0, 4])) (.split 17 (.split 20 (.pack [4, 0, 1]) (.pack [0, 4, 2, 8])) .leaf)) .leaf)) (.split 34 (.split 65 (.pack [1, 2, 3, 5, 9]) (.pack [0, 4, 2, 5, 8, 12])) .leaf)) (.split 9 (.split 12 (.split 33 (.pack [0, 2, 4, 8, 10]) (.pack [0, 1, 2, 5, 11, 13])) .leaf) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 8 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=8) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link7Type0


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link7Type1
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{5,17,20},{5,33,36},{9,17,24},{17,33,48},{17,65,80},{33,65,96},{6,10,12},{6,18,20},{6,66,68},{10,34,40},{10,66,72},{18,34,48},{18,66,80},{12,20,24},{12,36,40},{36,68,96},{24,40,48},{24,72,80},{40,72,96}]
def outcomes : List (Finset ℕ) := [{3,6,10,17,18,24,36,96},{3,6,17,24,34,36,66,96},{3,10,17,18,24,33,40,68},{3,10,17,18,24,36,66,96},{3,10,17,18,24,36,68,96},{3,12,17,18,33,40,68,72},{5,10,18,24,33,40,65,68},{6,9,17,24,34,36,66,96},{6,10,17,24,34,36,66,96}]
private def tree : Tree := (.split 3 (.split 17 (.split 36 (.split 96 (.split 6 (.split 10 (.split 18 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 34 (.split 66 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.pack [0, 1, 2, 4]))) (.split 10 (.split 18 (.split 66 (.split 24 .leaf (.pack [0, 1])) (.split 68 (.split 24 .leaf (.pack [0, 1])) .leaf)) (.pack [0, 1, 2, 6])) (.pack [0, 1, 2, 3, 9]))) (.split 33 (.split 40 (.split 6 (.pack [0, 1, 3]) (.pack [0, 1, 2, 7])) (.split 72 (.split 10 (.split 24 (.split 18 .leaf (.pack [0, 2])) (.pack [5, 4, 1])) (.pack [3, 0, 7, 5])) .leaf)) (.split 65 (.split 40 (.split 6 (.pack [0, 1, 3]) (.pack [0, 1, 2, 7])) (.split 72 (.split 10 (.split 24 (.split 18 .leaf (.pack [0, 2])) (.pack [5, 4, 1])) (.pack [3, 0, 7, 5])) .leaf)) .leaf))) (.split 33 (.split 40 (.split 68 (.split 6 (.pack [0, 1, 3]) (.split 10 (.split 18 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 12 (.split 18 (.split 72 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf))) (.split 96 (.split 6 (.pack [0, 1, 3]) (.pack [2, 0, 1, 7])) .leaf)) (.split 12 (.split 10 (.split 68 (.pack [3, 5, 0]) (.split 96 (.split 6 (.pack [2, 1]) (.pack [1, 0, 4])) .leaf)) (.pack [2, 3, 6, 7, 0])) .leaf)) (.split 5 (.split 96 (.split 12 (.split 18 (.pack [0, 1, 4]) (.split 6 (.split 34 (.pack [1, 2]) (.pack [2, 0, 3])) (.pack [0, 1, 4, 7]))) (.split 40 (.split 6 (.pack [3, 0, 1]) (.pack [0, 1, 2, 7])) .leaf)) (.split 65 (.split 68 (.split 40 (.pack [0, 3, 6]) (.pack [7, 10, 2, 8])) .leaf) .leaf)) .leaf))) (.split 20 (.split 24 (.split 33 (.split 80 (.split 10 (.pack [0, 1, 2]) (.pack [0, 2, 3, 6])) (.split 65 (.split 66 (.pack [0, 2, 4]) (.pack [5, 1, 3, 6])) .leaf)) (.split 48 (.split 36 (.split 65 (.pack [0, 4, 5]) (.split 80 (.split 96 (.split 10 .leaf (.pack [0, 2])) .leaf) .leaf)) (.pack [0, 1, 8, 9, 6])) .leaf)) (.split 9 (.split 33 (.split 80 (.split 40 (.pack [0, 3, 4]) (.pack [7, 2, 5, 8])) (.pack [0, 10, 6, 9, 1])) (.split 48 (.split 36 (.split 80 (.split 96 (.split 10 .leaf (.pack [0, 2])) (.pack [0, 5, 1])) (.pack [0, 7, 6, 2])) (.pack [0, 1, 8, 9, 6])) .leaf)) .leaf)) (.split 5 (.split 24 (.split 33 (.split 80 (.split 6 (.split 40 (.pack [0, 1]) (.pack [0, 3, 5])) (.pack [1, 0, 2, 8])) (.split 65 (.split 6 (.pack [3, 0, 5]) (.pack [1, 0, 2, 9])) .leaf)) (.split 48 (.split 65 (.split 6 (.pack [0, 2, 4]) (.pack [1, 0, 2, 8])) (.split 80 (.split 96 (.split 6 (.split 10 .leaf (.pack [0, 1])) (.pack [1, 0, 2])) .leaf) .leaf)) .leaf)) (.pack [0, 11, 1, 2, 5, 7, 13])) .leaf))) (.split 6 (.split 10 (.split 33 (.split 65 (.split 17 (.split 18 (.split 24 (.split 36 .leaf (.pack [0, 1])) (.pack [0, 3, 4])) (.pack [0, 1, 2, 4])) (.split 20 (.split 24 (.split 18 (.split 36 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.pack [0, 5, 6, 4])) (.split 5 (.split 24 (.split 18 (.split 36 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.pack [0, 3, 6, 7])) .leaf))) (.split 66 (.split 17 (.split 48 (.split 12 (.pack [0, 1]) (.split 24 (.split 36 .leaf (.pack [0, 1])) (.pack [0, 1, 3]))) (.split 18 (.split 24 (.split 36 .leaf (.pack [0, 1])) (.pack [3, 0, 4])) (.split 34 (.split 24 (.split 36 .leaf (.pack [0, 1])) (.pack [3, 0, 4])) .leaf))) (.pack [2, 0, 1, 3, 5])) .leaf)) (.split 34 (.split 65 (.pack [1, 3, 4, 5, 10]) (.split 66 (.split 96 (.split 5 (.split 17 (.split 24 .leaf (.pack [0, 2])) (.pack [1, 2, 0])) (.split 36 (.split 17 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) .leaf)) .leaf) .leaf)) .leaf)) (.split 9 (.split 33 (.split 66 (.split 40 (.pack [0, 2, 4, 5]) (.pack [2, 5, 7, 9, 0])) (.pack [0, 4, 3, 6, 1, 9])) (.split 34 (.split 65 (.split 36 (.split 17 (.split 72 (.pack [0, 1]) (.pack [0, 4, 5])) (.split 48 (.split 20 (.split 72 .leaf (.pack [0, 2])) (.pack [0, 1, 3])) .leaf)) (.pack [1, 2, 3, 6, 7])) (.split 66 (.split 96 (.split 5 (.split 17 (.split 24 .leaf (.pack [0, 2])) (.pack [0, 1, 2])) (.split 36 (.split 17 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) .leaf)) .leaf) .leaf)) .leaf)) .leaf)) (.split 5 (.split 10 (.split 33 (.split 66 (.split 18 (.split 24 (.split 17 (.split 36 .leaf (.pack [0, 1])) (.split 65 (.split 36 .leaf (.pack [0, 1])) (.split 80 (.split 36 .leaf (.pack [0, 1])) .leaf))) (.pack [0, 2, 5, 6])) (.split 20 (.split 48 (.split 17 (.pack [0, 2]) (.pack [0, 1, 2])) (.pack [2, 5, 1, 4])) .leaf)) (.split 65 (.split 68 (.split 18 (.split 24 (.split 40 .leaf (.pack [0, 1])) (.pack [0, 1, 3])) (.pack [1, 3, 2, 0])) .leaf) .leaf)) (.split 34 (.split 65 (.pack [1, 2, 3, 6, 9]) (.pack [0, 4, 2, 5, 9, 12])) .leaf)) (.split 9 (.split 12 (.split 33 (.pack [0, 2, 4, 8, 10]) (.pack [0, 1, 2, 5, 11, 13])) .leaf) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 8 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=8) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link7Type1


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link7Type2
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{5,17,20},{5,33,36},{5,65,68},{9,17,24},{9,65,72},{17,33,48},{17,65,80},{6,10,12},{6,18,20},{6,66,68},{10,34,40},{10,66,72},{18,34,48},{18,66,80},{12,20,24},{12,36,40},{36,68,96},{24,40,48},{40,72,96},{48,80,96}]
def outcomes : List (Finset ℕ) := []
private def tree : Tree := (.split 5 (.split 10 (.split 33 (.split 24 (.split 65 (.split 18 (.pack [0, 1, 4]) (.pack [0, 2, 3, 4])) (.split 72 (.split 80 (.split 6 (.pack [0, 1]) (.pack [0, 1, 3])) (.pack [0, 4, 7, 5])) (.split 9 (.split 80 (.split 40 (.pack [0, 3]) (.pack [5, 3, 0])) (.split 17 (.split 18 (.pack [3, 0]) (.pack [3, 0, 2])) .leaf)) .leaf))) (.split 9 (.split 12 (.pack [6, 0, 1, 5]) (.pack [5, 6, 0, 2, 3])) (.split 17 (.split 72 (.split 12 (.pack [5, 0, 4]) (.pack [4, 5, 1, 2])) (.split 65 (.split 12 (.pack [5, 0, 4]) (.pack [4, 5, 1, 2])) .leaf)) .leaf))) (.split 34 (.split 17 (.split 72 (.split 6 (.pack [0, 1, 3]) (.pack [0, 1, 4, 7])) (.split 9 (.split 40 (.split 6 (.pack [0, 1]) (.pack [0, 1, 5])) (.pack [7, 4, 6, 0])) (.split 65 (.split 40 (.split 6 (.pack [0, 1]) (.pack [0, 1, 5])) (.pack [7, 4, 6, 0])) .leaf))) (.split 48 (.split 9 (.split 80 (.split 6 (.pack [0, 2]) (.pack [0, 1, 3])) (.pack [0, 3, 4, 6])) (.split 24 (.split 65 (.split 6 (.pack [0, 1]) (.pack [0, 1, 3])) (.pack [0, 1, 2, 5])) .leaf)) .leaf)) (.split 3 (.split 48 (.split 9 (.split 80 (.split 6 (.pack [0, 2]) (.pack [0, 1, 3])) (.pack [0, 3, 4, 6])) (.split 17 (.split 72 (.split 6 (.pack [0, 1]) (.pack [0, 1, 4])) (.split 65 (.split 40 (.pack [0, 4]) (.pack [6, 4, 0])) .leaf)) (.split 24 (.split 65 (.split 6 (.pack [0, 1]) (.pack [0, 1, 3])) (.pack [0, 1, 2, 5])) .leaf))) (.pack [2, 6, 11, 13, 1, 5])) .leaf))) (.split 9 (.split 6 (.split 40 (.pack [3, 0, 2, 6, 7]) (.split 34 (.split 66 (.pack [3, 5, 6, 1]) (.split 72 (.split 80 (.split 12 (.pack [2, 1]) (.pack [2, 1, 0])) (.pack [2, 1, 4, 6])) .leaf)) .leaf)) (.split 12 (.split 18 (.split 66 (.split 40 (.pack [0, 2, 3]) (.pack [3, 5, 6, 2])) (.split 68 (.split 72 (.split 34 (.split 48 .leaf (.pack [0, 2])) (.pack [3, 0, 2])) .leaf) .leaf)) (.split 20 (.split 66 (.split 34 (.split 48 (.pack [0, 1]) (.pack [0, 3, 5])) (.pack [3, 4, 0, 2])) (.pack [3, 5, 7, 4, 1])) .leaf)) .leaf)) (.split 3 (.split 17 (.split 72 (.split 6 (.pack [0, 2, 3, 5]) (.pack [0, 1, 2, 3, 10])) (.split 65 (.split 66 (.split 12 (.pack [1, 0, 3]) (.pack [0, 2, 4, 6])) .leaf) .leaf)) (.pack [0, 1, 2, 4, 7, 10, 13])) .leaf))) (.split 6 (.split 17 (.split 36 (.split 65 (.split 10 (.pack [0, 2, 3, 5]) (.pack [0, 2, 3, 6, 9])) (.split 68 (.split 72 (.split 3 (.pack [0, 2, 3]) (.pack [0, 1, 4, 5])) (.pack [2, 4, 9, 1, 7])) .leaf)) (.split 33 (.split 65 (.split 40 (.pack [5, 0, 2, 4]) (.pack [6, 1, 7, 8, 4])) (.split 68 (.split 72 (.split 40 (.pack [0, 1, 3]) (.pack [5, 1, 6, 3])) (.split 9 (.split 10 (.split 40 (.pack [0, 2]) (.pack [3, 5, 4])) (.pack [1, 0, 4, 8])) .leaf)) .leaf)) .leaf)) (.split 20 (.split 33 (.split 65 (.split 9 (.split 40 (.pack [0, 1, 3]) (.pack [0, 4, 6, 7])) (.split 24 (.split 10 (.split 18 (.pack [0, 3]) (.pack [0, 1, 2])) (.pack [0, 1, 2, 6])) .leaf)) (.split 68 (.split 80 (.split 9 (.split 40 (.pack [0, 1]) (.pack [0, 3, 4])) (.pack [1, 2, 0, 5])) .leaf) .leaf)) (.split 36 (.split 48 (.split 3 (.pack [0, 1, 4, 6]) (.pack [1, 0, 2, 8, 9])) .leaf) .leaf)) .leaf)) (.split 3 (.split 17 (.split 36 (.split 65 (.split 10 (.split 18 (.pack [0, 1, 3]) (.pack [0, 1, 2, 6])) (.pack [0, 1, 2, 3, 10])) (.split 68 (.split 72 (.split 10 (.split 18 (.pack [0, 2]) (.pack [0, 1, 2])) (.pack [0, 1, 2, 7])) (.split 9 (.split 10 (.split 18 (.pack [2, 0]) (.pack [0, 1, 2])) (.pack [0, 3, 1, 2])) .leaf)) .leaf)) (.split 33 (.split 68 (.split 10 (.pack [1, 5, 0, 8]) (.pack [1, 2, 3, 4, 11])) (.pack [0, 4, 11, 2, 3, 12])) .leaf)) (.split 20 (.split 36 (.pack [0, 1, 3, 5, 10, 12]) (.split 33 (.split 65 (.pack [0, 1, 2, 5, 10]) (.pack [0, 3, 1, 4, 8, 13])) .leaf)) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 8 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=8) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link7Type2


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link7Type3
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{5,17,20},{5,33,36},{9,17,24},{17,33,48},{17,65,80},{6,10,12},{6,18,20},{6,66,68},{10,34,40},{10,66,72},{18,34,48},{34,66,96},{12,20,24},{12,36,40},{20,68,80},{36,68,96},{24,40,48},{24,72,80},{48,80,96}]
def outcomes : List (Finset ℕ) := [{3,6,10,17,24,34,36,80},{3,6,17,20,34,36,48,72},{3,6,17,24,34,36,66,80},{3,6,17,24,34,36,72,80},{3,9,10,20,36,48,66,80},{3,10,17,18,24,36,66,80},{3,10,17,18,24,36,68,96},{3,10,17,20,24,36,48,66},{3,10,17,20,36,48,66,72},{3,10,17,20,36,48,66,80},{3,10,20,24,36,48,65,66},{3,10,20,24,36,48,66,80},{3,12,17,18,36,40,66,80},{5,10,18,24,33,36,66,80},{6,9,17,24,34,36,66,80},{6,9,20,34,36,48,65,72},{6,9,20,34,36,48,66,80},{6,10,17,24,34,36,65,80},{6,10,17,24,34,36,66,80},{6,10,20,24,34,36,48,65}]
private def tree : Tree := (.split 3 (.split 17 (.split 36 (.split 6 (.split 34 (.split 72 (.split 20 (.split 48 .leaf (.pack [0, 1])) (.split 24 (.split 80 .leaf (.pack [0, 1])) (.pack [0, 1, 2]))) (.split 10 (.split 24 (.split 80 .leaf (.pack [0, 1])) (.pack [3, 0, 2])) (.split 66 (.split 24 (.split 80 .leaf (.pack [0, 1])) (.pack [3, 0, 2])) .leaf))) (.split 10 (.split 48 (.split 66 (.split 20 .leaf (.pack [0, 1])) (.split 96 (.split 20 .leaf (.pack [0, 1])) .leaf)) (.pack [0, 1, 4, 3])) (.split 40 (.split 66 (.split 48 (.split 20 .leaf (.pack [0, 1])) (.pack [0, 4, 1])) (.pack [0, 2, 1, 3])) .leaf))) (.split 10 (.split 20 (.split 66 (.split 48 (.split 24 .leaf (.split 72 .leaf (.split 80 .leaf .leaf))) (.pack [0, 1, 3])) (.split 68 (.split 34 (.split 24 .leaf (.pack [0, 1])) (.pack [1, 0, 3])) .leaf)) (.split 18 (.split 66 (.split 24 (.split 80 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.split 68 (.split 96 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 4])) .leaf)) .leaf)) (.split 12 (.split 18 (.split 66 (.split 40 (.split 80 .leaf (.pack [0, 1])) (.pack [0, 2, 1])) (.pack [0, 2, 1, 7])) (.split 20 (.split 66 (.split 34 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 3])) (.pack [0, 2, 1, 7])) .leaf)) .leaf))) (.split 5 (.split 12 (.split 68 (.split 18 (.split 10 (.pack [0, 1]) (.pack [0, 1, 5])) (.split 6 (.split 34 (.pack [0, 1]) (.pack [2, 0, 3])) (.split 20 (.split 34 (.pack [0, 1]) (.pack [2, 0, 3])) .leaf))) (.split 96 (.split 6 (.split 80 (.split 10 .leaf (.pack [0, 1])) (.pack [3, 5, 0])) (.pack [1, 0, 2, 7])) .leaf)) (.split 40 (.split 6 (.pack [3, 5, 0, 1]) (.split 10 (.split 20 (.pack [0, 1, 4]) (.pack [0, 4, 1, 8])) .leaf)) .leaf)) (.split 33 (.split 12 (.split 68 (.split 18 (.split 10 (.pack [0, 1]) (.pack [0, 1, 5])) (.split 6 (.split 34 (.pack [0, 1]) (.pack [2, 0, 3])) (.split 20 (.split 34 (.pack [0, 1]) (.pack [2, 0, 3])) .leaf))) (.split 96 (.split 6 (.split 80 (.split 10 .leaf (.pack [0, 1])) (.pack [3, 5, 0])) (.pack [1, 0, 2, 7])) .leaf)) (.split 40 (.split 6 (.pack [3, 5, 0, 1]) (.split 10 (.split 20 (.pack [0, 1, 4]) (.pack [0, 4, 1, 8])) .leaf)) .leaf)) .leaf))) (.split 20 (.split 24 (.split 48 (.split 65 (.split 36 (.split 10 (.split 66 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.pack [0, 6, 7, 4])) (.split 80 (.split 36 (.split 10 (.split 66 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.pack [0, 6, 7, 4])) .leaf)) (.split 33 (.split 80 (.split 34 (.split 6 (.pack [0, 1]) (.split 10 (.pack [0, 1]) (.split 12 (.split 66 .leaf (.pack [0, 1])) .leaf))) (.split 18 (.split 10 (.pack [1, 2]) (.pack [2, 0, 3])) .leaf)) (.split 65 (.split 96 (.split 34 (.split 6 .leaf (.pack [0, 1])) (.pack [4, 2, 1])) .leaf) .leaf)) .leaf)) (.split 9 (.split 48 (.split 80 (.split 36 (.split 10 (.split 66 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.pack [0, 6, 7, 4])) (.pack [1, 9, 0, 2, 6])) (.pack [1, 11, 2, 7, 3, 10])) .leaf)) (.split 5 (.split 24 (.split 48 (.split 80 (.split 6 (.split 10 (.pack [0, 1]) (.pack [0, 1, 4])) (.split 18 (.split 10 (.pack [0, 2]) (.pack [0, 1, 2])) .leaf)) (.split 65 (.split 68 (.split 6 (.split 10 .leaf (.pack [0, 1])) (.pack [1, 0, 4])) .leaf) .leaf)) (.split 33 (.split 80 (.split 6 (.pack [2, 1, 4]) (.split 18 (.split 10 (.pack [0, 2]) (.pack [0, 1, 2])) .leaf)) (.pack [0, 9, 11, 2, 4])) .leaf)) (.pack [0, 10, 1, 2, 4, 6, 13])) .leaf))) (.split 6 (.split 10 (.split 33 (.split 65 (.split 20 (.split 24 (.split 34 (.pack [0, 2]) (.pack [0, 1, 2])) (.pack [0, 5, 6, 2])) (.split 17 (.split 24 (.pack [3, 0, 2]) (.pack [2, 4, 6, 1])) (.pack [0, 1, 6, 2, 5]))) (.split 66 (.split 80 (.split 17 (.pack [0, 1, 3]) (.pack [0, 1, 2, 4])) (.pack [2, 6, 9, 10, 5])) .leaf)) (.split 34 (.split 65 (.split 36 (.split 17 (.split 24 (.split 80 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.split 48 (.split 20 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 1, 3])) .leaf)) (.pack [1, 3, 5, 7, 9])) (.split 66 (.split 36 (.split 17 (.split 24 (.split 80 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.pack [2, 3, 0, 1])) (.pack [1, 3, 6, 8, 10])) .leaf)) .leaf)) (.split 9 (.split 34 (.split 65 (.split 72 (.split 20 (.split 36 (.split 48 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.split 5 (.pack [1, 3, 0]) (.pack [0, 1, 3, 5]))) (.split 66 (.split 24 (.pack [0, 3, 6]) (.pack [8, 3, 7, 1])) .leaf)) (.split 66 (.split 80 (.split 5 (.pack [0, 1, 3]) (.split 17 (.split 36 (.split 24 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.split 20 (.split 36 (.split 48 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) .leaf))) (.pack [3, 6, 9, 10, 1])) .leaf)) (.pack [0, 6, 1, 8, 2, 13, 15])) .leaf)) (.split 5 (.split 10 (.split 34 (.split 65 (.pack [2, 3, 0, 5, 10]) (.split 66 (.split 80 (.split 20 (.split 17 (.split 36 .leaf (.pack [0, 1])) (.pack [0, 1, 2])) (.pack [2, 3, 1, 5])) (.pack [2, 3, 9, 10, 5])) .leaf)) (.split 33 (.split 66 (.split 20 (.split 48 (.split 17 (.pack [0, 2]) (.pack [0, 1, 2])) (.split 18 (.split 24 (.pack [3, 1]) (.pack [4, 0, 5])) .leaf)) (.split 18 (.split 24 (.split 80 (.split 36 .leaf (.pack [0, 1])) (.pack [2, 0, 4])) (.pack [2, 0, 4, 6])) .leaf)) (.pack [0, 4, 6, 3, 1, 8])) .leaf)) (.split 9 (.split 12 (.split 34 (.pack [0, 3, 1, 7, 9]) (.pack [0, 6, 1, 4, 11, 13])) .leaf) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 8 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=8) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link7Type3


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link8Type0
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{3,129,130},{5,17,20},{5,33,36},{5,129,132},{9,17,24},{17,33,48},{17,65,80},{17,129,144},{33,65,96},{33,129,160},{6,10,12},{6,18,20},{6,66,68},{10,34,40},{10,66,72},{10,130,136},{18,34,48},{18,130,144},{66,130,192},{12,20,24},{12,36,40},{12,132,136},{20,68,80},{36,68,96},{68,132,192},{24,40,48},{24,72,80},{24,136,144},{40,72,96},{40,136,160},{80,144,192},{96,160,192}]
def outcomes : List (Finset ℕ) := [{3,10,17,18,24,33,40,68,132,192}]
private def tree : Tree := (.split 3 (.split 17 (.split 33 (.split 132 (.split 10 (.split 18 (.split 68 (.split 192 (.split 24 (.split 40 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.pack [0, 8, 9, 1])) (.split 66 (.split 80 (.pack [2, 0, 6]) (.pack [2, 3, 5, 9])) (.pack [0, 1, 4, 5, 6]))) (.pack [0, 2, 3, 6, 10, 15])) (.split 6 (.pack [0, 1, 2, 6, 9, 15]) (.pack [0, 1, 2, 3, 5, 14, 19]))) (.split 5 (.split 12 (.split 68 (.split 18 (.split 40 (.pack [0, 4, 6]) (.pack [0, 4, 7, 8])) (.pack [0, 4, 5, 2, 11])) (.pack [10, 1, 8, 9, 2, 6])) (.split 136 (.split 6 (.pack [5, 6, 9, 1, 2]) (.pack [0, 1, 2, 9, 14, 17])) .leaf)) (.split 129 (.split 12 (.split 68 (.split 18 (.split 40 (.pack [0, 4, 6]) (.pack [0, 4, 7, 8])) (.pack [0, 4, 5, 2, 11])) (.pack [10, 1, 8, 9, 2, 6])) (.split 136 (.split 6 (.pack [5, 6, 9, 1, 2]) (.pack [0, 1, 2, 9, 14, 17])) .leaf)) .leaf))) (.split 36 (.split 96 (.split 129 (.split 10 (.split 18 (.pack [0, 2, 9, 10]) (.pack [0, 2, 3, 6, 10])) (.split 6 (.pack [0, 1, 2, 6, 9]) (.pack [0, 1, 2, 3, 5, 14]))) (.pack [1, 0, 2, 8, 10, 13, 17])) (.pack [1, 2, 19, 3, 9, 11, 14, 18])) (.split 5 (.split 96 (.split 160 (.split 12 (.split 18 (.split 66 (.pack [0, 2, 6]) (.pack [0, 2, 4, 7])) (.pack [0, 5, 6, 3, 9])) (.pack [10, 0, 9, 11, 6, 8])) (.split 129 (.split 12 (.split 40 (.pack [0, 2, 8, 10]) (.pack [13, 2, 10, 0, 7])) (.pack [10, 0, 9, 11, 6, 8])) .leaf)) (.split 65 (.split 68 (.split 160 (.split 12 (.pack [10, 0, 3, 11]) (.pack [9, 0, 8, 10, 5])) (.pack [0, 18, 10, 2, 4, 14])) .leaf) .leaf)) .leaf))) (.split 20 (.split 24 (.split 33 (.pack [1, 2, 3, 8, 10, 13, 16]) (.split 48 (.split 36 (.split 65 (.split 129 (.pack [0, 5, 8, 9]) (.pack [1, 2, 0, 3, 9])) (.pack [1, 3, 2, 5, 11, 15])) (.split 5 (.split 65 (.split 144 (.pack [0, 7, 9, 4]) (.pack [0, 7, 9, 11, 15])) (.pack [0, 2, 1, 11, 5, 8])) .leaf)) .leaf)) (.split 9 (.split 33 (.split 80 (.split 144 (.pack [12, 0, 1, 7, 10]) (.pack [1, 15, 8, 14, 2, 12])) (.pack [1, 16, 2, 15, 3, 10, 13])) (.split 48 (.split 36 (.split 80 (.pack [1, 2, 4, 10, 15]) (.pack [1, 14, 2, 5, 11, 17])) (.split 5 (.split 80 (.pack [0, 1, 10, 4, 7]) (.pack [0, 15, 1, 11, 13, 8])) .leaf)) .leaf)) .leaf)) (.pack [0, 3, 4, 5, 6, 10, 12, 17, 20, 22]))) (.split 5 (.split 10 (.split 33 (.split 66 (.split 129 (.split 24 (.split 80 (.split 18 (.split 40 (.pack [0, 1]) (.pack [0, 4, 5])) (.pack [0, 1, 2, 3])) (.pack [0, 6, 11, 2, 4])) (.pack [0, 5, 11, 12, 13, 9])) (.split 130 (.split 17 (.split 20 (.pack [0, 1, 4, 6]) (.split 18 (.split 24 (.pack [2, 0, 8]) (.pack [0, 3, 6, 8])) (.pack [0, 1, 2, 5, 11]))) (.pack [2, 0, 1, 3, 6, 10])) .leaf)) (.split 65 (.split 130 (.split 68 (.split 24 (.pack [0, 1, 3, 8]) (.pack [0, 4, 7, 8, 9])) (.pack [3, 8, 9, 10, 0, 4])) (.split 129 (.split 192 (.split 68 (.split 18 (.split 24 (.split 40 .leaf (.pack [0, 2])) (.pack [0, 1, 4])) (.pack [3, 1, 2, 0])) (.pack [2, 4, 8, 9, 0])) .leaf) .leaf)) .leaf)) (.split 34 (.split 65 (.split 129 (.split 17 (.split 20 (.pack [0, 1, 3, 8]) (.pack [0, 4, 7, 3, 13])) (.split 48 (.split 24 (.split 6 (.pack [0, 2, 4]) (.pack [0, 1, 4, 11])) (.pack [0, 5, 11, 12, 2])) .leaf)) (.pack [0, 4, 2, 5, 10, 14, 16])) (.pack [0, 6, 1, 3, 8, 13, 17, 19])) .leaf)) (.split 9 (.split 33 (.split 66 (.split 130 (.split 12 (.pack [3, 0, 2, 6, 10]) (.pack [2, 4, 6, 8, 0, 10])) (.pack [0, 6, 3, 5, 8, 1, 13])) (.pack [0, 8, 1, 4, 7, 16, 21, 25])) (.split 34 (.split 66 (.split 129 (.split 17 (.pack [0, 1, 3, 8, 11]) (.split 48 (.split 80 (.pack [0, 1, 3, 9]) (.pack [0, 2, 4, 9, 12])) .leaf)) (.pack [0, 5, 1, 4, 6, 13, 18])) (.pack [0, 10, 1, 2, 7, 17, 22, 26])) .leaf)) .leaf)) (.split 6 (.split 10 (.split 33 (.split 65 (.split 129 (.split 20 (.split 24 (.split 18 (.split 192 (.split 40 .leaf (.pack [0, 3])) (.pack [0, 4, 7])) (.pack [0, 1, 3, 6])) (.pack [0, 8, 9, 10, 3])) (.pack [0, 5, 8, 2, 4, 14])) (.pack [0, 2, 1, 5, 9, 15, 20])) (.split 66 (.split 129 (.split 17 (.pack [0, 2, 6, 12, 13]) (.pack [0, 2, 1, 3, 6, 10])) (.pack [0, 2, 1, 6, 9, 15, 20])) .leaf)) (.split 34 (.split 36 (.split 65 (.split 129 (.pack [0, 3, 6, 9, 15]) (.pack [0, 2, 6, 1, 13, 18])) (.pack [0, 8, 1, 2, 13, 16, 21])) .leaf) .leaf)) (.split 9 (.split 33 (.split 66 (.split 129 (.split 20 (.split 40 (.pack [1, 0, 2, 5]) (.pack [1, 2, 5, 9, 12])) (.pack [0, 2, 3, 6, 9, 18])) (.split 130 (.split 132 (.split 17 (.pack [0, 2, 5, 11]) (.pack [0, 2, 1, 3, 8])) .leaf) .leaf)) (.pack [0, 7, 1, 2, 6, 14, 16, 23])) (.split 34 (.split 36 (.split 65 (.pack [0, 1, 6, 11, 14, 19]) (.pack [0, 7, 1, 2, 14, 17, 22])) .leaf) .leaf)) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 10 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=10) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link8Type0


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link8Type1
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{5,17,20},{5,33,36},{5,129,132},{9,17,24},{9,129,136},{17,33,48},{17,65,80},{33,65,96},{65,129,192},{6,10,12},{6,18,20},{6,66,68},{6,130,132},{10,34,40},{10,66,72},{10,130,136},{18,34,48},{34,130,160},{66,130,192},{12,20,24},{12,36,40},{20,68,80},{20,132,144},{36,68,96},{36,132,160},{24,40,48},{24,72,80},{24,136,144},{40,72,96},{48,144,160},{80,144,192},{96,160,192}]
def outcomes : List (Finset ℕ) := []
private def tree : Tree := (.split 6 (.split 10 (.split 33 (.split 65 (.split 20 (.split 129 (.split 24 (.split 34 (.pack [0, 1, 5]) (.pack [0, 1, 3, 8])) (.pack [0, 7, 8, 9, 2])) (.pack [0, 2, 3, 5, 6, 10])) (.pack [0, 7, 9, 10, 3, 4, 6])) (.split 66 (.split 80 (.split 129 (.pack [0, 2, 5, 10, 13]) (.pack [4, 1, 3, 5, 7, 10])) (.split 17 (.split 129 (.pack [4, 9, 13, 0, 3]) (.pack [2, 0, 1, 7, 12, 3])) .leaf)) (.split 3 (.split 80 (.split 129 (.pack [4, 0, 2, 6, 11]) (.pack [4, 1, 3, 5, 8, 11])) (.split 17 (.split 192 (.pack [6, 11, 0, 2, 5]) (.pack [2, 5, 17, 8, 13, 18])) .leaf)) .leaf))) (.split 34 (.split 36 (.split 17 (.split 65 (.pack [0, 2, 3, 9, 10]) (.split 96 (.split 66 (.split 129 (.split 24 (.pack [0, 2]) (.pack [0, 3, 4])) (.pack [2, 0, 1, 3])) (.split 3 (.split 129 (.pack [0, 1, 7]) (.pack [2, 0, 1, 4])) .leaf)) .leaf)) (.split 48 (.split 20 (.pack [2, 4, 1, 7, 10]) (.pack [1, 3, 5, 11, 8, 14])) .leaf)) (.pack [2, 6, 8, 12, 16, 5, 10, 13])) (.split 3 (.split 36 (.split 17 (.pack [2, 4, 5, 0, 7, 15]) (.split 48 (.split 20 (.pack [1, 3, 6, 0, 10]) (.pack [0, 2, 4, 7, 11, 14])) .leaf)) (.split 5 (.split 48 (.split 96 (.pack [4, 7, 0, 3, 8]) (.pack [3, 11, 5, 8, 0, 10])) (.pack [2, 6, 4, 7, 10, 1, 11])) .leaf)) .leaf))) (.split 3 (.split 40 (.split 66 (.split 136 (.split 17 (.split 36 (.pack [0, 1, 3, 5]) (.pack [0, 9, 10, 3, 4])) (.pack [0, 3, 4, 5, 9, 13])) (.pack [9, 4, 18, 0, 7, 10, 16])) (.split 72 (.split 130 (.pack [0, 4, 7, 9, 14, 17]) (.split 136 (.split 192 (.split 160 (.split 17 (.pack [0, 3, 4]) (.pack [0, 3, 4, 5])) (.pack [8, 13, 14, 0, 6])) .leaf) .leaf)) .leaf)) (.split 34 (.split 72 (.split 136 (.split 36 (.split 24 (.pack [0, 4, 6, 9]) (.pack [11, 2, 8, 1, 5])) (.pack [10, 1, 13, 14, 15, 5])) (.pack [9, 4, 12, 17, 0, 7, 20])) (.split 66 (.split 96 (.split 136 (.split 36 (.split 24 (.pack [0, 4, 7]) (.pack [9, 10, 2, 6])) (.pack [8, 1, 11, 12, 5])) (.pack [8, 4, 10, 14, 0, 18])) .leaf) .leaf)) .leaf)) (.split 9 (.split 33 (.split 65 (.split 40 (.pack [2, 3, 0, 4, 10, 15]) (.pack [2, 3, 4, 9, 14, 0, 19])) (.pack [0, 3, 4, 5, 7, 11, 15, 21])) (.split 34 (.split 65 (.split 36 (.pack [2, 3, 4, 1, 6, 14]) (.pack [1, 3, 4, 5, 8, 11, 12])) (.split 66 (.split 96 (.split 5 (.pack [0, 2, 3, 4, 8]) (.pack [1, 0, 2, 6, 12, 16])) .leaf) .leaf)) .leaf)) .leaf))) (.split 3 (.split 10 (.split 20 (.split 66 (.split 132 (.split 33 (.split 24 (.pack [0, 1, 3, 5]) (.pack [0, 8, 9, 10, 3])) (.pack [0, 3, 5, 2, 8, 12])) (.pack [8, 1, 13, 2, 6, 9, 19])) (.split 68 (.split 130 (.split 33 (.pack [0, 1, 5, 6, 13]) (.split 36 (.split 48 (.pack [4, 0, 1, 9]) (.pack [3, 5, 7, 8, 12])) (.pack [0, 4, 6, 9, 10, 3]))) (.split 132 (.split 192 (.split 34 (.pack [0, 1, 10, 11]) (.pack [7, 6, 0, 1, 12])) .leaf) .leaf)) .leaf)) (.split 18 (.split 17 (.pack [5, 6, 9, 0, 2, 18, 19]) (.pack [0, 3, 5, 6, 9, 10, 14, 25])) .leaf)) (.split 12 (.split 20 (.split 66 (.split 130 (.split 40 (.split 33 (.pack [0, 1, 5, 6]) (.pack [0, 4, 6, 3, 11])) (.pack [8, 12, 15, 0, 3, 5])) (.pack [8, 10, 9, 0, 2, 7, 19])) (.pack [8, 11, 9, 10, 0, 2, 7, 22])) (.pack [9, 0, 10, 11, 12, 4, 7, 23, 26])) .leaf)) (.split 5 (.split 10 (.split 33 (.split 65 (.split 20 (.pack [2, 3, 0, 4, 7, 15]) (.pack [2, 3, 4, 8, 1, 17, 18])) (.split 66 (.split 80 (.pack [2, 3, 4, 0, 8, 15]) (.pack [2, 3, 4, 5, 15, 9, 18])) .leaf)) (.pack [0, 1, 4, 8, 10, 3, 15, 21, 26])) (.split 9 (.split 12 (.split 34 (.split 65 (.pack [1, 2, 3, 0, 12, 17]) (.pack [0, 2, 3, 4, 5, 7, 15])) (.pack [0, 9, 1, 6, 8, 17, 20, 23])) .leaf) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 10 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=10) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link8Type1


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link8Type2
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{5,17,20},{5,33,36},{5,129,132},{9,17,24},{9,129,136},{17,33,48},{17,65,80},{33,65,96},{33,129,160},{65,129,192},{6,10,12},{6,18,20},{6,66,68},{6,130,132},{10,34,40},{10,66,72},{18,34,48},{34,130,160},{66,130,192},{12,20,24},{12,36,40},{12,132,136},{20,68,80},{20,132,144},{36,68,96},{24,40,48},{24,72,80},{40,72,96},{40,136,160},{72,136,192},{48,144,160},{80,144,192}]
def outcomes : List (Finset ℕ) := []
private def tree : Tree := (.split 6 (.split 3 (.split 17 (.split 33 (.split 129 (.split 40 (.pack [0, 1, 4, 8, 12]) (.pack [0, 6, 11, 13, 14, 4])) (.pack [0, 1, 2, 3, 8, 13, 19])) (.split 36 (.split 65 (.split 160 (.split 132 (.pack [0, 1, 4, 5]) (.pack [0, 7, 9, 2, 5])) (.pack [2, 6, 15, 17, 4, 8])) (.split 96 (.split 129 (.split 34 (.pack [0, 2, 8, 11]) (.pack [0, 2, 3, 5, 12])) (.pack [2, 3, 0, 1, 4, 9])) .leaf)) (.split 5 (.split 96 (.split 160 (.pack [7, 0, 3, 4, 9]) (.pack [1, 6, 9, 17, 4, 11])) (.pack [1, 14, 2, 10, 5, 6, 13])) .leaf))) (.split 20 (.split 24 (.split 33 (.pack [2, 0, 4, 8, 11, 15]) (.pack [3, 0, 4, 6, 8, 12, 14])) (.split 9 (.split 33 (.pack [1, 11, 0, 4, 6, 10]) (.pack [2, 0, 3, 5, 7, 11, 13])) .leaf)) (.split 5 (.split 24 (.pack [1, 2, 14, 0, 6, 10, 15]) (.pack [0, 12, 2, 3, 16, 7, 11, 17])) .leaf))) (.split 9 (.split 33 (.split 65 (.pack [0, 2, 6, 9, 12, 14, 18]) (.split 66 (.split 80 (.pack [2, 0, 3, 8, 10, 15]) (.pack [2, 3, 10, 14, 4, 9, 18])) .leaf)) (.split 34 (.split 65 (.split 5 (.pack [0, 1, 2, 4, 9, 16]) (.split 36 (.split 20 (.pack [0, 1, 3, 9, 12]) (.pack [0, 1, 6, 8, 4, 13])) .leaf)) (.split 66 (.split 96 (.split 5 (.split 48 (.pack [0, 1, 3, 10]) (.pack [0, 2, 9, 6, 7])) (.split 36 (.split 20 (.pack [0, 1, 7, 8]) (.pack [0, 1, 6, 8, 12])) .leaf)) .leaf) .leaf)) .leaf)) (.split 10 (.split 33 (.split 65 (.split 24 (.split 136 (.split 20 (.pack [0, 1, 3, 4]) (.pack [0, 6, 7, 2, 4])) (.pack [2, 7, 12, 13, 0, 3])) (.pack [2, 3, 7, 13, 14, 5, 12])) (.split 66 (.split 24 (.split 136 (.pack [2, 3, 4, 6, 8]) (.pack [2, 3, 8, 13, 14, 5])) (.pack [2, 3, 8, 14, 15, 7, 13])) .leaf)) (.split 34 (.split 65 (.pack [1, 3, 4, 7, 11, 16, 19]) (.split 66 (.split 96 (.split 5 (.pack [0, 1, 7, 9, 15]) (.split 36 (.split 17 (.pack [0, 4, 10, 13]) (.pack [0, 2, 4, 5, 1])) .leaf)) .leaf) .leaf)) .leaf)) .leaf))) (.split 3 (.split 12 (.split 20 (.split 66 (.split 130 (.split 33 (.pack [0, 1, 5, 7, 12]) (.pack [0, 4, 6, 7, 9, 13])) (.split 132 (.split 160 (.split 33 (.pack [0, 3, 4, 6]) (.pack [0, 3, 5, 2, 7])) (.pack [10, 6, 15, 17, 1, 11])) .leaf)) (.pack [9, 10, 12, 0, 2, 8, 13, 20])) (.pack [10, 0, 11, 12, 4, 7, 13, 22, 26])) (.split 10 (.split 20 (.split 66 (.split 132 (.split 40 (.split 33 (.pack [0, 3, 4, 6]) (.pack [0, 3, 5, 6, 11])) (.split 36 (.split 48 (.pack [8, 9, 0, 5]) (.pack [9, 2, 7, 11, 12])) .leaf)) (.pack [9, 13, 1, 12, 2, 6, 10])) (.split 68 (.split 130 (.pack [10, 11, 2, 6, 9, 18]) (.split 132 (.split 192 (.split 160 (.pack [7, 1, 5, 6]) (.pack [8, 6, 9, 14, 1])) .leaf) .leaf)) .leaf)) (.pack [10, 16, 0, 11, 12, 17, 4, 7, 27])) .leaf)) (.split 5 (.split 10 (.split 33 (.split 65 (.pack [2, 3, 4, 0, 9, 18, 19]) (.split 66 (.split 80 (.pack [2, 3, 4, 0, 8, 16]) (.pack [2, 3, 4, 5, 15, 9, 19])) .leaf)) (.split 34 (.split 65 (.pack [2, 3, 4, 5, 6, 9, 15]) (.pack [0, 5, 3, 6, 8, 10, 13, 19])) .leaf)) (.split 9 (.split 12 (.split 33 (.pack [0, 3, 5, 6, 13, 15, 19]) (.pack [0, 1, 2, 5, 7, 9, 17, 19])) .leaf) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 10 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=10) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link8Type2


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link8Type3
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{5,17,20},{5,33,36},{5,129,132},{9,17,24},{9,129,136},{17,33,48},{17,65,80},{33,65,96},{65,129,192},{6,10,12},{6,18,20},{6,66,68},{6,130,132},{10,34,40},{10,66,72},{18,34,48},{34,130,160},{66,130,192},{12,20,24},{12,36,40},{12,132,136},{20,68,80},{20,132,144},{36,68,96},{36,132,160},{24,40,48},{24,72,80},{40,72,96},{72,136,192},{48,144,160},{80,144,192},{96,160,192}]
def outcomes : List (Finset ℕ) := [{6,9,20,34,36,48,65,72,132,192}]
private def tree : Tree := (.split 6 (.split 3 (.split 17 (.split 36 (.split 129 (.split 96 (.split 34 (.split 72 (.pack [0, 1, 6]) (.pack [0, 7, 8, 5])) (.pack [0, 2, 3, 5, 11])) (.split 33 (.split 72 (.split 160 (.pack [0, 2, 3]) (.pack [11, 2, 9, 4])) (.pack [11, 1, 10, 12, 2])) (.split 65 (.split 72 (.split 160 (.pack [0, 2, 3]) (.pack [11, 2, 9, 4])) (.pack [11, 1, 10, 12, 2])) .leaf))) (.split 132 (.split 136 (.split 192 (.pack [0, 1, 5, 10]) (.pack [1, 6, 13, 14, 2])) (.split 9 (.split 192 (.pack [0, 1, 5, 10]) (.pack [1, 12, 6, 14, 15])) .leaf)) (.split 5 (.split 136 (.split 192 (.pack [7, 0, 1, 9]) (.pack [1, 6, 9, 15, 2])) (.pack [0, 9, 2, 11, 3, 13])) .leaf))) (.pack [0, 11, 15, 16, 2, 6, 7, 22])) (.split 20 (.split 24 (.split 33 (.pack [2, 0, 4, 8, 11, 15]) (.split 48 (.split 36 (.split 65 (.split 129 (.pack [0, 3, 4]) (.pack [0, 1, 2, 5])) (.pack [2, 3, 4, 5, 9])) (.pack [0, 3, 10, 12, 13, 2])) .leaf)) (.split 9 (.split 48 (.split 65 (.pack [10, 0, 2, 5, 7]) (.split 80 (.split 96 (.pack [2, 0, 3, 8]) (.pack [2, 3, 10, 12, 6])) .leaf)) (.pack [2, 15, 3, 8, 19, 1, 7])) .leaf)) (.split 5 (.split 24 (.pack [1, 2, 13, 0, 5, 9, 14]) (.pack [0, 11, 2, 3, 15, 6, 10, 16])) .leaf))) (.split 9 (.split 33 (.split 65 (.pack [0, 2, 6, 9, 12, 15, 18]) (.split 66 (.split 80 (.pack [2, 0, 3, 8, 10, 15]) (.pack [2, 3, 10, 15, 4, 9, 18])) .leaf)) (.split 34 (.split 65 (.split 36 (.split 48 (.split 20 (.split 132 (.split 72 (.split 192 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.pack [0, 3, 1, 7])) (.pack [0, 4, 6, 7, 2])) (.pack [2, 9, 13, 1, 3, 7])) (.pack [1, 3, 7, 11, 12, 4, 18])) (.split 66 (.split 96 (.split 5 (.split 48 (.pack [0, 1, 2, 7]) (.pack [0, 2, 9, 12, 5])) (.split 36 (.split 20 (.split 129 (.pack [0, 2, 4]) (.pack [0, 3, 1, 6])) (.pack [0, 1, 5, 7, 11])) .leaf)) .leaf) .leaf)) .leaf)) (.split 10 (.split 33 (.split 65 (.split 24 (.split 136 (.split 20 (.pack [0, 1, 3, 4]) (.pack [0, 6, 7, 2, 4])) (.pack [2, 7, 13, 0, 3, 10])) (.pack [2, 3, 7, 14, 15, 5, 12])) (.split 66 (.split 24 (.pack [2, 3, 5, 7, 10, 17]) (.pack [2, 3, 8, 15, 16, 7, 13])) .leaf)) (.split 34 (.split 65 (.pack [1, 3, 4, 6, 10, 16, 18]) (.split 66 (.split 96 (.split 5 (.pack [0, 1, 6, 8, 14]) (.split 36 (.split 17 (.pack [0, 3, 9, 10]) (.pack [0, 2, 4, 5, 1])) .leaf)) .leaf) .leaf)) .leaf)) .leaf))) (.split 3 (.split 12 (.split 20 (.split 66 (.split 132 (.split 33 (.pack [0, 3, 4, 7, 12]) (.pack [0, 3, 5, 2, 7, 12])) (.pack [8, 1, 13, 2, 6, 9, 17])) (.split 68 (.split 130 (.split 72 (.pack [0, 2, 7, 8, 12]) (.pack [9, 13, 14, 15, 0, 10])) (.split 132 (.split 192 (.split 72 (.split 34 (.pack [0, 1, 7]) (.pack [8, 6, 7, 0])) (.pack [7, 9, 11, 12, 0])) .leaf) .leaf)) .leaf)) (.pack [9, 0, 10, 11, 4, 7, 12, 22, 25])) (.split 10 (.split 20 (.split 66 (.split 132 (.split 36 (.split 17 (.pack [0, 1, 3, 6]) (.pack [0, 2, 3, 7, 10])) (.pack [9, 0, 10, 1, 6, 7])) (.pack [8, 12, 1, 11, 2, 6, 9])) (.split 68 (.split 132 (.split 192 (.split 40 (.split 33 (.split 9 (.pack [0, 1]) (.pack [0, 1, 3])) (.pack [0, 3, 5, 2])) (.pack [8, 9, 11, 2, 4])) (.pack [9, 6, 10, 14, 16, 17])) (.pack [8, 13, 1, 12, 2, 6, 9])) .leaf)) (.pack [9, 15, 0, 10, 11, 16, 4, 7, 26])) .leaf)) (.split 5 (.split 10 (.split 33 (.split 65 (.pack [2, 3, 4, 0, 9, 18, 19]) (.split 66 (.split 80 (.pack [2, 3, 4, 0, 8, 16]) (.pack [2, 3, 4, 5, 16, 9, 19])) .leaf)) (.pack [0, 1, 4, 8, 10, 3, 15, 22, 27])) (.split 9 (.split 12 (.split 34 (.split 65 (.pack [1, 2, 3, 0, 11, 16]) (.pack [0, 2, 3, 4, 5, 7, 14])) (.pack [0, 9, 1, 6, 8, 16, 19, 22])) .leaf) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 10 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=10) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link8Type3


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link8Type4
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{5,17,20},{5,33,36},{5,129,132},{9,17,24},{9,129,136},{17,33,48},{17,65,80},{33,65,96},{33,129,160},{65,129,192},{6,10,12},{6,18,20},{6,66,68},{6,130,132},{10,34,40},{10,66,72},{18,34,48},{18,66,80},{34,130,160},{66,130,192},{12,20,24},{12,36,40},{12,132,136},{20,132,144},{36,68,96},{24,40,48},{24,72,80},{40,72,96},{40,136,160},{72,136,192},{48,144,160},{80,144,192}]
def outcomes : List (Finset ℕ) := []
private def tree : Tree := (.split 6 (.split 3 (.split 17 (.split 33 (.pack [0, 3, 6, 9, 13, 18, 19]) (.split 36 (.split 65 (.split 160 (.pack [0, 2, 5, 7, 13]) (.pack [2, 7, 15, 17, 4, 9])) (.split 96 (.split 129 (.pack [0, 3, 6, 12, 13]) (.pack [2, 3, 0, 1, 4, 7])) .leaf)) (.split 5 (.split 96 (.split 160 (.pack [8, 0, 3, 4, 10]) (.split 129 (.split 34 (.split 12 (.pack [6, 8, 0]) (.pack [4, 3, 5, 11])) (.pack [4, 0, 2, 6, 13])) .leaf)) (.pack [1, 14, 2, 11, 5, 6, 13])) .leaf))) (.split 5 (.split 24 (.pack [1, 2, 0, 6, 11, 14, 15]) (.split 9 (.split 48 (.pack [0, 9, 2, 4, 8, 13]) (.pack [0, 16, 1, 7, 11, 21, 6])) .leaf)) (.split 20 (.split 33 (.pack [0, 1, 3, 5, 10, 13, 19]) (.split 36 (.split 48 (.split 129 (.pack [0, 1, 3, 7, 8]) (.pack [0, 5, 1, 3, 7, 11])) .leaf) .leaf)) .leaf))) (.split 9 (.split 33 (.split 66 (.pack [0, 3, 4, 9, 11, 13, 17]) (.split 65 (.split 72 (.pack [4, 6, 0, 2, 9, 11]) (.pack [3, 5, 7, 15, 0, 10, 18])) .leaf)) (.split 34 (.split 65 (.split 5 (.pack [0, 1, 2, 5, 9, 16]) (.split 36 (.split 20 (.pack [0, 1, 3, 10, 13]) (.pack [0, 1, 7, 4, 13, 16])) .leaf)) (.split 66 (.split 96 (.split 5 (.split 48 (.pack [0, 1, 3, 9]) (.pack [0, 2, 8, 6, 13])) (.split 36 (.split 17 (.pack [0, 3, 8, 11]) (.pack [0, 2, 3, 1, 11])) .leaf)) .leaf) .leaf)) .leaf)) (.split 10 (.split 33 (.split 65 (.split 24 (.split 136 (.split 5 (.pack [0, 3, 4, 5]) (.pack [0, 1, 2, 5, 6])) (.pack [2, 8, 12, 13, 0, 3])) (.pack [2, 3, 8, 13, 14, 6, 12])) (.split 66 (.split 24 (.split 136 (.pack [2, 3, 4, 6, 7]) (.pack [2, 3, 8, 12, 13, 5])) (.pack [2, 3, 8, 13, 14, 7, 12])) .leaf)) (.split 34 (.split 65 (.split 5 (.split 24 (.pack [0, 1, 3, 5, 7]) (.pack [0, 1, 6, 11, 12, 5])) (.split 36 (.split 17 (.pack [0, 3, 5, 10, 13]) (.pack [0, 2, 4, 1, 6, 13])) .leaf)) (.split 66 (.split 96 (.split 5 (.split 24 (.pack [0, 1, 5, 7]) (.pack [0, 1, 6, 10, 11])) (.split 36 (.split 17 (.pack [0, 4, 9, 12]) (.pack [0, 2, 4, 5, 1])) .leaf)) .leaf) .leaf)) .leaf)) .leaf))) (.split 3 (.split 12 (.split 18 (.pack [10, 11, 0, 4, 7, 12, 19, 23]) (.split 20 (.split 66 (.split 130 (.split 48 (.split 33 (.pack [0, 1, 5, 6]) (.pack [0, 5, 6, 2, 8])) (.pack [10, 4, 12, 17, 1, 11])) (.split 132 (.split 48 (.pack [8, 0, 1, 6, 11]) (.pack [9, 3, 12, 17, 2, 11])) .leaf)) (.pack [9, 14, 10, 12, 13, 0, 2, 8])) .leaf)) (.split 10 (.split 20 (.split 66 (.split 132 (.split 40 (.split 33 (.pack [0, 3, 4, 6]) (.pack [0, 3, 5, 6, 11])) (.split 36 (.split 48 (.pack [8, 9, 0, 5]) (.pack [9, 2, 7, 11, 12])) .leaf)) (.pack [9, 13, 1, 12, 2, 6, 10])) (.pack [9, 10, 12, 15, 2, 6, 22, 23])) (.pack [10, 17, 0, 11, 12, 18, 4, 7, 27])) .leaf)) (.split 5 (.split 10 (.split 33 (.split 66 (.split 20 (.split 130 (.split 24 (.pack [0, 1, 3, 4]) (.pack [0, 8, 9, 3, 6])) (.split 132 (.split 160 (.pack [0, 3, 4, 5]) (.pack [5, 11, 13, 0, 3])) .leaf)) (.pack [4, 5, 8, 1, 2, 12, 18])) (.pack [0, 6, 5, 7, 1, 13, 21, 22])) (.split 34 (.split 65 (.pack [2, 3, 4, 5, 6, 10, 15]) (.pack [0, 5, 3, 6, 8, 10, 14, 19])) .leaf)) (.split 9 (.split 12 (.split 33 (.pack [0, 3, 5, 6, 13, 15, 19]) (.pack [0, 1, 2, 5, 7, 9, 17, 19])) .leaf) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 10 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=10) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link8Type4


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link8Type5
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{5,17,20},{5,33,36},{5,129,132},{9,17,24},{9,129,136},{17,33,48},{17,65,80},{33,129,160},{65,129,192},{6,10,12},{6,18,20},{6,66,68},{6,130,132},{10,34,40},{10,66,72},{18,34,48},{34,66,96},{34,130,160},{12,20,24},{12,36,40},{12,132,136},{20,68,80},{20,132,144},{36,68,96},{68,132,192},{24,40,48},{24,72,80},{40,136,160},{72,136,192},{48,80,96},{48,144,160},{96,160,192}]
def outcomes : List (Finset ℕ) := [{6,9,20,34,36,48,65,72,132,160}]
private def tree : Tree := (.split 6 (.split 3 (.split 17 (.split 36 (.split 129 (.split 34 (.pack [0, 1, 5, 8, 10]) (.pack [0, 2, 3, 4, 5, 9])) (.pack [0, 1, 2, 3, 4, 9, 18])) (.split 5 (.split 40 (.split 96 (.pack [0, 3, 4, 6, 10]) (.pack [11, 5, 15, 17, 0, 7])) (.pack [9, 3, 13, 15, 17, 2, 12])) (.split 33 (.split 132 (.split 40 (.pack [8, 0, 2, 3, 6]) (.pack [8, 2, 10, 11, 13, 1])) (.split 129 (.split 40 (.pack [5, 7, 8, 0, 1]) (.pack [6, 0, 9, 10, 12, 14])) .leaf)) .leaf))) (.split 20 (.split 24 (.split 48 (.split 65 (.split 36 (.split 129 (.pack [0, 4, 8]) (.pack [0, 1, 2, 3])) (.pack [0, 8, 10, 2, 5])) (.split 80 (.split 129 (.pack [0, 1, 6, 11]) (.pack [4, 1, 2, 3, 5])) .leaf)) (.pack [3, 4, 9, 19, 1, 8, 12])) (.split 9 (.split 48 (.split 65 (.pack [11, 0, 3, 8, 14]) (.split 80 (.split 192 (.split 36 (.split 129 (.pack [0, 4]) (.pack [0, 1, 2])) (.pack [0, 7, 9, 4])) (.pack [3, 11, 13, 14, 0])) .leaf)) (.pack [2, 15, 3, 8, 20, 1, 7])) .leaf)) (.split 5 (.split 24 (.split 48 (.split 65 (.pack [8, 9, 0, 2, 14]) (.split 80 (.split 192 (.pack [8, 0, 2, 9]) (.pack [2, 9, 13, 14, 3])) .leaf)) (.pack [1, 2, 7, 13, 0, 6, 10])) (.pack [0, 11, 2, 3, 15, 6, 16, 21])) .leaf))) (.split 9 (.split 34 (.split 65 (.split 20 (.split 33 (.split 132 (.split 72 (.split 40 (.pack [0, 2]) (.pack [0, 2, 3])) (.pack [0, 4, 6, 1])) (.pack [0, 3, 5, 1, 6])) (.split 36 (.split 48 (.split 160 (.split 132 (.split 72 .leaf (.pack [0, 1])) (.pack [0, 2, 3])) (.pack [1, 6, 8, 2])) (.pack [1, 2, 6, 10, 3])) (.pack [0, 2, 3, 5, 7, 4]))) (.split 5 (.pack [3, 6, 7, 0, 2, 12]) (.pack [0, 1, 2, 6, 9, 5, 15]))) (.split 66 (.split 80 (.split 192 (.split 5 (.pack [0, 2, 6, 8]) (.split 20 (.split 33 (.pack [0, 1, 6]) (.pack [0, 1, 2, 8])) (.pack [0, 1, 2, 5, 11]))) (.pack [5, 11, 14, 16, 0, 7])) (.pack [4, 6, 10, 15, 18, 1, 9])) .leaf)) (.pack [0, 1, 9, 11, 13, 2, 16, 19, 22])) (.split 10 (.split 33 (.split 65 (.split 24 (.split 136 (.split 20 (.pack [0, 1, 4, 9]) (.pack [0, 6, 7, 2, 5])) (.pack [2, 7, 12, 13, 0, 3])) (.pack [2, 3, 7, 14, 15, 5, 13])) (.split 66 (.split 24 (.pack [2, 3, 5, 7, 10, 17]) (.pack [2, 3, 8, 15, 16, 7, 13])) .leaf)) (.split 34 (.split 65 (.split 5 (.split 24 (.pack [0, 1, 3, 5, 13]) (.pack [0, 1, 4, 11, 12, 9])) (.split 36 (.split 20 (.split 129 (.split 24 (.pack [0, 1, 7]) (.pack [0, 4, 5, 2])) (.pack [0, 2, 4, 1, 11])) (.split 17 (.split 132 (.pack [0, 2, 3, 9]) (.pack [0, 6, 3, 5, 10])) .leaf)) .leaf)) (.split 66 (.split 5 (.split 24 (.pack [0, 1, 5, 7, 15]) (.pack [0, 1, 6, 13, 14, 11])) (.split 36 (.split 17 (.split 129 (.pack [0, 4, 7, 9]) (.pack [0, 1, 2, 3, 4])) (.pack [0, 2, 4, 5, 1, 15])) .leaf)) .leaf)) .leaf)) .leaf))) (.split 3 (.split 12 (.split 20 (.split 66 (.split 132 (.split 33 (.pack [0, 3, 4, 7, 13]) (.split 36 (.split 48 (.pack [3, 0, 5, 9]) (.pack [2, 4, 7, 9, 13])) (.pack [0, 3, 5, 10, 7, 12]))) (.split 130 (.split 129 (.pack [7, 0, 1, 4, 12]) (.pack [1, 3, 6, 7, 8, 10])) .leaf)) (.pack [8, 9, 11, 13, 0, 2, 7, 19])) (.split 18 (.split 17 (.pack [5, 6, 0, 2, 7, 16, 20]) (.pack [0, 3, 5, 6, 9, 10, 11, 22])) .leaf)) (.split 10 (.split 20 (.split 68 (.split 132 (.split 40 (.split 33 (.split 9 (.pack [0, 2, 6]) (.pack [0, 1, 4, 11])) (.pack [0, 3, 5, 8, 10])) (.split 36 (.split 48 (.pack [8, 0, 4, 5]) (.pack [9, 2, 6, 11, 13])) .leaf)) (.pack [8, 13, 1, 12, 2, 9, 20])) (.split 66 (.split 132 (.split 36 (.split 17 (.pack [0, 3, 6, 11]) (.pack [0, 2, 3, 7, 11])) (.pack [9, 10, 0, 1, 6, 7])) (.pack [8, 12, 14, 1, 11, 2, 9])) .leaf)) (.split 18 (.split 24 (.split 5 (.pack [5, 6, 9, 0, 1, 19]) (.pack [0, 1, 2, 8, 11, 19, 20])) .leaf) .leaf)) .leaf)) (.split 5 (.split 10 (.split 34 (.pack [0, 7, 9, 1, 5, 11, 20, 21]) (.split 33 (.split 65 (.pack [2, 3, 4, 0, 9, 18, 19]) (.split 66 (.split 80 (.pack [2, 3, 4, 0, 8, 16]) (.pack [2, 3, 4, 5, 16, 19, 9])) .leaf)) .leaf)) (.split 9 (.split 12 (.split 34 (.pack [0, 5, 7, 1, 11, 14, 15]) (.pack [0, 9, 1, 6, 8, 16, 19, 23])) .leaf) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 10 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=10) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link8Type5


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link9Type0
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{3,129,130},{5,17,20},{5,33,36},{5,129,132},{5,257,260},{9,17,24},{9,257,264},{17,33,48},{17,65,80},{17,129,144},{33,65,96},{33,129,160},{65,257,320},{129,257,384},{6,10,12},{6,18,20},{6,66,68},{6,258,260},{10,34,40},{10,66,72},{10,130,136},{18,34,48},{18,130,144},{34,258,288},{66,130,192},{66,258,320},{130,258,384},{12,20,24},{12,36,40},{12,132,136},{12,260,264},{20,68,80},{20,260,272},{36,68,96},{36,260,288},{68,132,192},{24,40,48},{24,72,80},{24,136,144},{40,72,96},{40,136,160},{72,264,320},{136,264,384},{48,272,288},{80,144,192},{80,272,320},{144,272,384},{96,160,192},{96,288,320},{160,288,384}]
def outcomes : List (Finset ℕ) := []
private def tree : Tree := (.split 3 (.split 17 (.split 36 (.split 129 (.split 260 (.split 264 (.split 96 (.split 320 (.split 10 (.pack [0, 4, 5, 8, 11, 17]) (.split 6 (.pack [0, 1, 2, 8, 11, 16]) (.pack [0, 1, 2, 3, 5, 16, 19]))) (.pack [0, 11, 23, 1, 7, 16, 19, 25])) (.pack [0, 21, 27, 28, 2, 8, 13, 16, 20])) (.split 257 (.split 72 (.split 136 (.split 96 (.split 6 (.pack [0, 2, 5, 7, 9]) (.pack [0, 1, 2, 6, 13, 15])) (.pack [0, 19, 20, 1, 5, 10, 12])) (.pack [19, 5, 13, 17, 18, 0, 2, 8])) (.split 320 (.split 10 (.split 24 (.split 96 (.split 384 (.pack [0, 4, 5, 6]) (.pack [11, 6, 14, 15, 0])) (.pack [11, 0, 13, 17, 1, 5])) (.pack [13, 8, 12, 14, 0, 2, 5])) (.pack [5, 1, 4, 6, 17, 0, 15, 22])) .leaf)) (.split 9 (.split 320 (.split 136 (.split 96 (.split 6 (.pack [0, 3, 7, 9, 12]) (.pack [0, 1, 2, 7, 13, 16])) (.pack [0, 16, 20, 1, 6, 10, 12])) (.pack [21, 6, 13, 18, 20, 0, 2, 9])) (.pack [1, 23, 12, 24, 27, 30, 2, 8, 17])) .leaf))) (.split 257 (.split 6 (.pack [12, 14, 0, 1, 5, 8, 15, 17, 29]) (.split 258 (.split 10 (.split 20 (.pack [1, 6, 0, 2, 9, 12, 18]) (.pack [1, 10, 2, 6, 0, 16, 17, 20])) (.split 12 (.split 18 (.pack [1, 2, 4, 7, 0, 10, 22]) (.split 20 (.split 66 (.pack [1, 2, 0, 5, 7, 13]) (.pack [1, 3, 2, 4, 0, 16, 17])) .leaf)) .leaf)) .leaf)) (.split 5 (.split 264 (.split 320 (.pack [4, 16, 0, 5, 9, 14, 19, 27]) (.split 65 (.split 6 (.pack [7, 12, 24, 0, 4, 10, 15]) (.split 258 (.split 10 (.pack [0, 1, 17, 20, 6, 10]) (.pack [0, 1, 2, 3, 5, 21, 24])) .leaf)) .leaf)) (.pack [0, 18, 2, 6, 20, 28, 7, 11, 21, 23])) .leaf))) (.split 132 (.split 160 (.split 257 (.split 96 (.split 6 (.split 10 (.split 48 (.split 144 (.pack [0, 1, 4, 9]) (.pack [0, 10, 13, 15, 1])) (.pack [0, 10, 15, 3, 7, 8])) (.split 34 (.split 66 (.pack [0, 3, 10, 12, 13]) (.pack [0, 1, 4, 6, 15, 16])) (.pack [0, 1, 2, 3, 5, 9, 19]))) (.split 10 (.split 20 (.split 66 (.split 258 (.pack [0, 2, 4, 11]) (.pack [0, 3, 4, 6, 9])) (.pack [0, 1, 5, 2, 10, 13])) (.pack [0, 1, 2, 9, 16, 18, 19])) (.pack [0, 1, 2, 3, 4, 6, 18, 22]))) (.split 33 (.split 72 (.split 288 (.split 6 (.pack [0, 3, 5, 7, 13]) (.pack [0, 1, 2, 3, 15, 17])) (.pack [23, 8, 19, 0, 7, 14, 18])) (.split 40 (.split 66 (.pack [12, 14, 0, 4, 7, 11]) (.pack [4, 2, 9, 10, 16, 6, 13])) .leaf)) (.split 65 (.split 72 (.split 288 (.split 6 (.pack [0, 3, 5, 7, 13]) (.pack [0, 1, 2, 3, 15, 17])) (.pack [23, 8, 19, 0, 7, 14, 18])) (.split 40 (.split 66 (.pack [12, 14, 0, 4, 7, 11]) (.pack [4, 2, 9, 10, 16, 6, 13])) .leaf)) .leaf))) (.pack [4, 0, 1, 3, 5, 12, 15, 20, 24, 25])) (.split 33 (.split 384 (.split 40 (.split 192 (.split 260 (.pack [0, 2, 7, 10, 12, 14]) (.pack [0, 6, 14, 16, 7, 9, 18])) (.split 96 (.split 66 (.split 80 (.pack [0, 3, 7, 13, 14]) (.pack [18, 12, 14, 19, 0, 3])) (.pack [12, 5, 7, 13, 22, 0, 9])) .leaf)) (.split 136 (.split 10 (.pack [15, 17, 0, 3, 8, 9, 21]) (.pack [7, 3, 8, 18, 25, 0, 10, 16])) .leaf)) (.pack [3, 34, 16, 25, 31, 32, 4, 11, 19, 26])) .leaf)) (.split 5 (.split 160 (.split 384 (.pack [16, 20, 0, 1, 4, 7, 14, 22, 26]) (.split 257 (.split 130 (.pack [11, 15, 25, 0, 2, 5, 9, 17]) (.split 258 (.split 10 (.pack [4, 5, 7, 0, 9, 12, 16]) (.pack [6, 1, 4, 5, 8, 15, 0, 14])) .leaf)) .leaf)) (.split 33 (.split 384 (.split 12 (.split 192 (.split 40 (.pack [0, 2, 5, 9, 14, 17]) (.pack [18, 5, 14, 17, 0, 2, 11])) (.pack [15, 25, 11, 20, 23, 0, 2, 10])) (.split 136 (.split 6 (.pack [9, 10, 13, 1, 2, 5, 18]) (.pack [2, 3, 4, 5, 25, 0, 18, 24])) .leaf)) (.split 257 (.split 288 (.split 130 (.pack [9, 13, 23, 1, 4, 7, 15]) (.split 258 (.split 136 (.pack [6, 7, 0, 10, 13, 16]) (.pack [5, 10, 19, 21, 7, 8, 12])) .leaf)) .leaf) .leaf)) .leaf)) .leaf))) (.split 5 (.split 12 (.split 96 (.split 288 (.split 257 (.split 160 (.split 6 (.split 10 (.pack [0, 2, 5, 10, 11]) (.split 34 (.pack [0, 1, 6, 9, 16]) (.pack [0, 1, 2, 3, 8, 18]))) (.split 18 (.split 66 (.pack [0, 1, 4, 9, 10]) (.pack [0, 1, 3, 5, 11, 15])) (.pack [0, 1, 2, 6, 7, 15, 18]))) (.split 33 (.split 136 (.split 6 (.split 10 (.pack [0, 2, 5, 10]) (.split 34 (.pack [0, 1, 5, 8]) (.pack [0, 1, 2, 6, 7]))) (.pack [0, 1, 2, 3, 14, 18])) (.pack [17, 5, 16, 19, 0, 9, 13])) (.split 129 (.split 136 (.split 6 (.split 10 (.pack [0, 2, 5, 10]) (.split 34 (.pack [0, 1, 5, 8]) (.pack [0, 1, 2, 6, 7]))) (.pack [0, 1, 2, 3, 14, 18])) (.pack [17, 5, 16, 19, 0, 9, 13])) .leaf))) (.split 264 (.split 320 (.split 384 (.split 160 (.split 6 (.split 10 (.pack [0, 2, 3]) (.pack [0, 1, 2, 6])) (.pack [0, 1, 2, 3, 13])) (.split 33 (.split 40 (.pack [0, 3, 10, 12]) (.pack [15, 3, 12, 0, 8])) (.split 129 (.split 40 (.pack [0, 3, 10, 12]) (.pack [15, 3, 12, 0, 8])) .leaf))) (.pack [1, 11, 20, 2, 5, 14, 16])) (.pack [1, 2, 12, 22, 3, 6, 16, 19])) (.split 9 (.split 320 (.split 384 (.split 160 (.split 6 (.split 10 (.pack [0, 2, 3]) (.pack [0, 1, 2, 6])) (.pack [0, 1, 2, 3, 13])) (.split 33 (.split 40 (.pack [0, 3, 10, 12]) (.pack [15, 3, 12, 0, 8])) (.split 129 (.split 40 (.pack [0, 3, 10, 12]) (.pack [15, 3, 12, 0, 8])) .leaf))) (.pack [1, 19, 11, 21, 2, 5, 14])) (.pack [1, 21, 2, 12, 24, 3, 6, 16])) .leaf))) (.split 260 (.split 34 (.split 272 (.split 384 (.pack [0, 1, 3, 5, 11, 12]) (.pack [21, 3, 11, 19, 4, 6, 13])) (.pack [20, 22, 23, 0, 1, 4, 6, 13])) (.split 258 (.split 10 (.split 18 (.split 272 (.pack [15, 0, 4, 8, 14]) (.pack [14, 16, 17, 0, 1, 4])) (.pack [6, 4, 7, 21, 0, 10, 12])) (.split 40 (.split 66 (.split 136 (.split 18 (.pack [8, 12, 0, 4]) (.pack [5, 4, 6, 15, 0])) (.pack [5, 6, 11, 13, 1, 2])) (.pack [6, 5, 7, 8, 21, 0, 18])) .leaf)) .leaf)) .leaf)) (.split 68 (.split 33 (.split 288 (.split 40 (.pack [20, 0, 3, 5, 11, 14, 18]) (.pack [17, 5, 14, 18, 0, 3, 10, 22])) (.pack [15, 28, 10, 19, 23, 27, 0, 3, 7])) (.split 65 (.split 160 (.split 288 (.split 72 (.pack [0, 2, 4, 8, 13, 16]) (.split 40 (.split 66 (.pack [9, 11, 1, 2, 4]) (.pack [4, 8, 9, 12, 0, 2])) .leaf)) (.pack [14, 25, 9, 18, 21, 0, 2, 6])) (.pack [1, 27, 15, 19, 0, 3, 7, 12, 26])) .leaf)) .leaf)) (.split 40 (.split 6 (.pack [13, 14, 15, 18, 2, 3, 5, 7, 12, 26]) (.split 10 (.split 20 (.split 66 (.pack [5, 10, 12, 0, 2, 6, 15, 22]) (.pack [5, 6, 10, 13, 0, 1, 7, 18, 25])) (.split 18 (.split 24 (.split 68 (.split 258 (.pack [6, 7, 1, 4, 5, 12]) (.pack [5, 6, 8, 9, 10, 0, 1])) (.pack [5, 13, 15, 6, 11, 0, 2, 20])) .leaf) .leaf)) .leaf)) .leaf)) (.split 33 (.split 132 (.split 260 (.split 40 (.split 68 (.split 257 (.split 10 (.split 18 (.pack [0, 1, 4, 7, 12]) (.pack [0, 1, 2, 5, 8, 11])) (.split 6 (.pack [0, 1, 2, 8, 14, 18]) (.split 12 (.split 18 (.split 66 (.pack [0, 1, 3, 10]) (.pack [0, 1, 4, 10, 11])) (.pack [0, 1, 2, 3, 14, 18])) .leaf))) (.split 264 (.split 320 (.split 384 (.split 10 (.pack [0, 3, 4, 6]) (.pack [0, 2, 3, 4, 12])) (.pack [0, 9, 15, 17, 1, 5])) (.pack [0, 1, 10, 17, 20, 2, 6])) (.split 9 (.split 320 (.split 384 (.split 10 (.pack [0, 3, 4, 6]) (.pack [0, 2, 3, 4, 12])) (.pack [0, 13, 9, 16, 18, 1])) (.pack [0, 15, 1, 10, 19, 22, 2])) .leaf))) (.split 96 (.split 66 (.split 80 (.split 257 (.pack [0, 3, 6, 8, 9]) (.pack [0, 1, 2, 3, 6, 11])) (.pack [11, 12, 17, 18, 0, 3, 6])) (.pack [5, 6, 11, 12, 15, 0, 8, 17])) .leaf)) (.split 12 (.split 10 (.pack [12, 13, 17, 0, 3, 7, 8, 22]) (.pack [5, 6, 7, 15, 16, 0, 3, 24, 29])) .leaf)) (.split 257 (.split 288 (.split 6 (.split 40 (.pack [8, 10, 11, 0, 2, 6, 13]) (.pack [9, 0, 12, 13, 14, 18, 4, 6])) (.split 258 (.split 10 (.split 20 (.pack [0, 4, 1, 8, 13, 17]) (.pack [0, 9, 1, 5, 14, 17, 18])) (.pack [0, 1, 2, 3, 5, 16, 24, 25])) .leaf)) .leaf) .leaf)) (.split 129 (.split 260 (.split 40 (.split 136 (.split 68 (.pack [0, 2, 5, 8, 12, 17, 19]) (.split 96 (.split 192 (.split 6 (.pack [9, 0, 2, 3, 7]) (.pack [4, 2, 3, 0, 8, 13])) .leaf) .leaf)) (.split 12 (.split 130 (.pack [9, 12, 14, 1, 2, 4, 6]) (.pack [5, 7, 9, 11, 13, 0, 15, 19])) .leaf)) (.split 12 (.split 10 (.pack [11, 13, 17, 0, 2, 6, 7, 22]) (.pack [4, 5, 6, 14, 16, 0, 2, 24, 29])) .leaf)) (.split 257 (.split 288 (.split 6 (.split 40 (.pack [8, 11, 12, 0, 2, 6, 18]) (.pack [9, 0, 13, 14, 16, 20, 4, 6])) (.split 258 (.split 12 (.split 18 (.pack [0, 6, 1, 10, 15, 19]) (.split 20 (.split 66 (.pack [2, 3, 4, 7, 10]) (.pack [0, 2, 4, 5, 13, 17])) .leaf)) (.pack [0, 10, 11, 12, 1, 2, 18, 26])) .leaf)) .leaf) .leaf)) .leaf)) .leaf))) (.split 20 (.split 24 (.split 33 (.split 80 (.split 129 (.split 260 (.split 264 (.pack [0, 1, 6, 9, 14, 17, 19]) (.split 257 (.split 72 (.split 136 (.pack [0, 3, 6, 10, 13]) (.pack [15, 3, 11, 14, 1, 4])) (.split 320 (.split 10 (.split 40 (.pack [9, 0, 1, 12]) (.pack [10, 6, 11, 0, 1])) (.pack [3, 0, 2, 4, 12, 17])) .leaf)) (.split 9 (.split 320 (.split 136 (.pack [0, 4, 7, 10, 14]) (.pack [16, 4, 11, 15, 1, 5])) (.pack [0, 18, 10, 19, 23, 1, 6])) .leaf))) (.split 257 (.split 258 (.split 12 (.pack [8, 0, 1, 5, 12, 16]) (.pack [10, 0, 8, 9, 5, 7, 19])) (.split 6 (.split 288 (.split 66 (.split 130 (.pack [4, 0, 5, 11]) (.pack [4, 1, 3, 7, 8])) (.pack [6, 1, 5, 10, 3, 11])) (.pack [5, 13, 7, 8, 11, 19, 14])) .leaf)) (.pack [0, 1, 2, 5, 19, 6, 10, 16, 27]))) (.split 144 (.split 132 (.split 257 (.split 10 (.pack [0, 2, 6, 7, 13, 16]) (.split 6 (.pack [0, 1, 2, 9, 10, 16]) (.pack [0, 1, 2, 3, 5, 17, 19]))) (.pack [3, 0, 1, 2, 4, 10, 12, 17])) (.split 5 (.split 384 (.split 12 (.split 68 (.pack [0, 2, 3, 8, 14]) (.pack [13, 2, 11, 0, 4, 17])) (.pack [13, 2, 12, 14, 17, 1, 8])) (.split 257 (.split 258 (.split 12 (.split 68 (.pack [9, 13, 0, 4]) (.pack [8, 0, 6, 12, 16])) (.pack [8, 0, 7, 9, 12, 20])) (.pack [10, 2, 7, 9, 12, 16, 17])) .leaf)) .leaf)) .leaf)) (.split 65 (.split 144 (.split 320 (.split 132 (.split 260 (.pack [0, 2, 7, 9, 12, 14]) (.split 257 (.split 6 (.split 12 (.pack [8, 0, 5, 11]) (.pack [8, 7, 1, 3, 6])) (.pack [2, 0, 1, 13, 6, 14])) (.pack [0, 1, 2, 5, 16, 6, 11]))) (.split 5 (.split 12 (.split 68 (.pack [0, 2, 3, 8, 14]) (.pack [13, 2, 11, 0, 4, 10])) (.pack [13, 2, 12, 14, 17, 1, 8])) (.split 129 (.split 260 (.pack [11, 13, 0, 3, 9, 17]) (.split 257 (.split 6 (.pack [8, 11, 12, 0, 6]) (.pack [2, 0, 1, 14, 6, 16])) .leaf)) .leaf))) (.split 272 (.split 66 (.pack [19, 22, 0, 4, 8, 10, 18]) (.pack [13, 5, 8, 12, 26, 0, 2, 10])) .leaf)) (.split 129 (.split 192 (.split 130 (.split 320 (.pack [18, 0, 2, 7, 12, 15]) (.pack [20, 9, 17, 22, 0, 2, 7])) (.split 18 (.split 10 (.split 258 (.pack [13, 0, 2, 3, 11]) (.pack [6, 3, 4, 5, 1, 7])) (.pack [7, 2, 5, 6, 10, 21, 0])) .leaf)) .leaf) .leaf)) .leaf)) (.split 48 (.split 36 (.split 65 (.split 129 (.pack [0, 2, 8, 9, 15, 16, 19, 21]) (.pack [3, 4, 0, 5, 6, 13, 14, 20, 25])) (.split 80 (.split 96 (.split 129 (.split 257 (.pack [0, 6, 7, 13, 14, 15]) (.pack [2, 0, 1, 3, 9, 10, 16])) (.pack [3, 4, 0, 5, 7, 14, 15, 23])) .leaf) .leaf)) (.split 5 (.split 65 (.split 144 (.pack [1, 13, 16, 17, 0, 7, 12, 23]) (.pack [1, 10, 15, 18, 19, 25, 27, 0, 8])) (.split 80 (.split 96 (.split 129 (.split 320 (.pack [11, 14, 0, 2, 6, 18]) (.pack [1, 11, 13, 16, 19, 7, 17])) (.split 144 (.split 160 (.split 257 (.pack [10, 13, 1, 5, 15]) (.pack [1, 2, 0, 13, 16, 4])) .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf)) (.split 9 (.split 33 (.split 80 (.split 144 (.split 40 (.split 132 (.pack [0, 3, 8, 10, 14, 16, 21]) (.pack [0, 14, 18, 2, 6, 7, 9, 24])) (.pack [21, 7, 15, 22, 23, 0, 2, 5, 14])) (.pack [2, 24, 12, 23, 30, 1, 5, 13, 20, 27])) (.pack [2, 25, 3, 24, 33, 1, 6, 14, 15, 21, 30])) (.split 48 (.split 36 (.split 80 (.split 129 (.split 96 (.split 136 (.pack [0, 2, 7, 8, 13, 14]) (.pack [16, 7, 13, 17, 19, 0, 3])) (.pack [1, 17, 18, 23, 24, 0, 3, 13])) (.pack [2, 4, 0, 3, 6, 7, 14, 15, 24])) (.split 65 (.split 72 (.split 144 (.pack [2, 18, 1, 4, 9, 10, 17]) (.pack [2, 18, 21, 10, 22, 1, 5, 11])) .leaf) .leaf)) (.split 5 (.split 80 (.split 144 (.split 96 (.split 160 (.split 12 (.pack [11, 0, 2, 4, 10]) (.pack [12, 2, 13, 14, 0, 8])) (.split 129 (.split 12 (.pack [10, 12, 0, 1, 9]) (.pack [11, 1, 12, 13, 19, 0])) .leaf)) (.split 65 (.split 68 (.split 160 (.split 12 (.pack [9, 10, 0, 4]) (.pack [10, 1, 11, 12, 17])) (.pack [0, 19, 11, 14, 5, 10])) .leaf) .leaf)) (.pack [0, 22, 1, 11, 16, 20, 27, 6, 25])) (.split 65 (.split 72 (.split 144 (.split 160 (.pack [10, 13, 14, 17, 0, 5]) (.split 129 (.split 12 (.pack [8, 9, 11, 13, 5]) (.pack [9, 0, 10, 11, 12, 17])) .leaf)) (.pack [0, 19, 22, 8, 13, 16, 17, 23])) .leaf) .leaf)) .leaf)) .leaf)) .leaf)) (.split 5 (.split 24 (.split 33 (.split 80 (.split 144 (.split 6 (.split 260 (.split 257 (.pack [0, 5, 9, 10, 14, 16]) (.pack [0, 1, 2, 3, 8, 12, 13])) (.split 272 (.split 264 (.split 288 (.pack [0, 2, 6, 10, 11]) (.pack [13, 6, 18, 19, 3, 11])) (.pack [13, 0, 15, 19, 20, 3, 8])) .leaf)) (.split 18 (.split 10 (.split 66 (.split 260 (.split 257 (.pack [0, 2, 5, 8]) (.pack [0, 1, 2, 3, 5])) (.pack [3, 9, 8, 11, 1, 12])) (.split 68 (.split 258 (.pack [3, 7, 0, 4, 15]) (.pack [3, 6, 4, 5, 0, 8])) .leaf)) (.pack [3, 4, 5, 6, 8, 0, 24, 25])) .leaf)) (.split 129 (.split 6 (.pack [6, 14, 0, 2, 9, 12, 15, 26]) (.split 18 (.split 10 (.split 66 (.pack [2, 17, 0, 5, 11, 19]) (.pack [2, 3, 5, 20, 0, 8, 22])) (.pack [2, 3, 4, 5, 7, 24, 0, 25])) .leaf)) .leaf)) (.split 65 (.split 68 (.split 144 (.split 6 (.split 260 (.pack [17, 0, 2, 7, 11, 20]) (.split 272 (.split 264 (.pack [11, 0, 1, 6, 10]) (.pack [12, 0, 13, 16, 17, 2])) .leaf)) (.pack [3, 2, 4, 23, 0, 10, 18, 26])) (.pack [1, 25, 4, 18, 0, 6, 13, 16, 30])) .leaf) .leaf)) (.split 48 (.split 80 (.split 129 (.split 96 (.split 6 (.pack [13, 0, 2, 5, 8, 11, 20]) (.split 18 (.split 10 (.split 66 (.pack [2, 0, 5, 10, 14]) (.pack [2, 3, 5, 0, 8, 17])) (.pack [2, 3, 4, 5, 7, 0, 21])) .leaf)) (.pack [1, 4, 18, 19, 22, 27, 28, 0, 9])) (.pack [1, 3, 2, 5, 7, 21, 10, 15, 19, 27])) (.split 65 (.split 68 (.split 144 (.pack [1, 4, 16, 0, 6, 10, 14, 24]) (.pack [1, 24, 5, 18, 0, 7, 13, 16, 29])) .leaf) .leaf)) .leaf)) (.split 9 (.split 12 (.split 48 (.split 80 (.split 144 (.split 6 (.split 260 (.split 96 (.pack [0, 1, 3, 7, 13]) (.pack [0, 11, 13, 17, 18, 3])) (.pack [11, 13, 0, 3, 4, 8, 17])) (.split 18 (.split 66 (.pack [4, 0, 3, 5, 12, 15]) (.pack [4, 5, 7, 10, 0, 3, 18])) .leaf)) (.pack [0, 20, 5, 16, 1, 8, 13, 23, 28])) (.pack [0, 17, 22, 1, 6, 18, 9, 14, 27, 32])) (.split 33 (.split 40 (.split 80 (.pack [0, 3, 14, 1, 6, 10, 15, 20]) (.pack [0, 15, 20, 1, 4, 16, 8, 11, 28])) .leaf) .leaf)) .leaf) .leaf)) .leaf))) (.split 5 (.split 10 (.split 33 (.split 66 (.split 129 (.split 24 (.split 264 (.split 80 (.split 320 (.split 18 (.split 258 (.pack [0, 2, 5, 11]) (.pack [0, 1, 2, 3, 8])) (.pack [0, 2, 3, 6, 11, 17])) (.split 65 (.split 288 (.split 18 (.pack [0, 2, 6, 9]) (.pack [0, 2, 3, 5, 9])) (.pack [17, 4, 10, 14, 18, 0])) (.split 257 (.split 288 (.split 18 (.pack [0, 2, 6, 9]) (.pack [0, 2, 3, 5, 9])) (.pack [17, 4, 10, 14, 18, 0])) .leaf))) (.pack [0, 10, 18, 19, 3, 4, 8, 23])) (.split 257 (.split 260 (.pack [13, 14, 0, 1, 4, 6, 10]) (.pack [9, 2, 11, 13, 17, 18, 0, 3])) (.split 9 (.split 320 (.split 260 (.pack [13, 0, 1, 4, 6, 10]) (.pack [9, 2, 11, 13, 17, 0, 3])) (.pack [1, 18, 10, 19, 22, 25, 2, 15])) .leaf))) (.split 9 (.split 12 (.split 40 (.split 80 (.split 144 (.pack [0, 1, 4, 7, 11]) (.pack [11, 4, 15, 0, 2, 8])) (.pack [13, 0, 8, 14, 19, 3, 4])) (.split 48 (.split 80 (.pack [10, 11, 0, 1, 4, 9]) (.pack [12, 0, 7, 13, 19, 3, 21])) .leaf)) (.pack [8, 9, 10, 11, 18, 1, 4, 7, 28])) (.split 17 (.split 264 (.pack [7, 15, 16, 17, 0, 2, 12, 26]) (.split 257 (.split 12 (.split 40 (.split 80 (.pack [10, 11, 0, 4, 7]) (.pack [11, 6, 12, 17, 1, 2])) (.split 48 (.split 80 (.pack [9, 10, 0, 3, 8]) (.pack [10, 5, 11, 17, 1, 19])) .leaf)) (.pack [6, 9, 7, 8, 16, 2, 5, 26])) .leaf)) .leaf))) (.split 130 (.split 144 (.split 257 (.split 24 (.split 80 (.split 6 (.pack [0, 2, 5, 8, 11]) (.pack [0, 1, 4, 10, 13, 15])) (.pack [0, 8, 18, 2, 3, 5, 16])) (.split 17 (.split 12 (.pack [9, 10, 0, 3, 6, 14]) (.pack [4, 5, 6, 7, 14, 2, 21])) (.pack [0, 1, 6, 15, 3, 12, 19, 25]))) (.split 384 (.split 264 (.split 320 (.split 24 (.pack [0, 1, 4, 5, 11]) (.pack [0, 6, 14, 15, 3, 11])) (.pack [2, 20, 22, 0, 3, 8, 14])) (.split 9 (.split 320 (.pack [8, 0, 1, 4, 11, 14]) (.pack [1, 19, 9, 21, 23, 2, 14])) .leaf)) .leaf)) (.split 17 (.split 384 (.split 24 (.split 80 (.split 264 (.pack [0, 1, 4, 5, 10]) (.pack [0, 8, 15, 2, 5, 10])) (.pack [18, 9, 19, 0, 3, 4, 6])) (.split 136 (.split 20 (.split 40 (.pack [9, 0, 2, 3, 6]) (.pack [10, 5, 11, 0, 2, 9])) (.pack [6, 2, 9, 10, 14, 0, 5])) .leaf)) (.split 257 (.split 272 (.split 24 (.split 136 (.pack [12, 15, 0, 4, 11]) (.pack [14, 5, 12, 15, 0, 3])) (.pack [14, 4, 12, 13, 22, 1, 9])) .leaf) .leaf)) .leaf)) .leaf)) (.split 65 (.split 130 (.split 68 (.split 320 (.split 24 (.split 264 (.split 144 (.pack [0, 1, 4, 5, 12]) (.pack [0, 13, 14, 2, 5, 6])) (.pack [0, 9, 14, 1, 3, 6, 12])) (.pack [0, 8, 14, 15, 16, 3, 5, 23])) (.split 258 (.split 264 (.split 272 (.pack [16, 0, 2, 3, 6, 14]) (.pack [17, 8, 15, 18, 0, 6, 19])) (.pack [17, 1, 9, 18, 21, 24, 2, 4])) .leaf)) (.pack [5, 9, 14, 16, 18, 0, 3, 7, 13, 23])) (.split 129 (.split 192 (.split 6 (.split 144 (.split 320 (.split 384 (.split 24 (.pack [0, 1, 3, 6]) (.pack [0, 4, 12, 13, 3])) (.pack [4, 17, 19, 0, 2, 6])) (.pack [4, 18, 21, 22, 0, 2, 7])) (.split 18 (.split 320 (.pack [3, 14, 1, 5, 8, 18]) (.split 258 (.split 24 (.split 264 (.split 272 (.pack [7, 0, 2]) (.pack [9, 10, 3, 8])) (.pack [10, 0, 3, 11, 13])) (.pack [12, 0, 2, 10, 11, 19])) .leaf)) .leaf)) (.split 68 (.split 18 (.split 258 (.split 24 (.split 264 (.split 40 (.pack [0, 1, 6]) (.pack [0, 4, 5, 2])) (.pack [0, 3, 8, 9, 10])) (.pack [0, 2, 8, 9, 10, 7])) (.split 260 (.split 320 (.split 384 (.split 288 (.split 24 (.pack [0, 1]) (.pack [0, 2, 5])) (.pack [2, 11, 0, 4])) .leaf) .leaf) .leaf)) (.pack [2, 5, 3, 4, 0, 10, 20, 26])) .leaf)) .leaf) .leaf)) .leaf)) (.split 34 (.split 65 (.split 129 (.split 48 (.split 24 (.split 264 (.split 6 (.split 130 (.pack [0, 1, 3, 12, 13]) (.pack [0, 1, 3, 4, 6, 17])) (.split 20 (.pack [0, 1, 2, 6, 14, 16]) (.split 18 (.split 68 (.pack [0, 1, 4, 11, 15]) (.pack [0, 7, 1, 9, 11, 13])) .leaf))) (.split 9 (.split 260 (.split 320 (.split 384 (.split 6 (.pack [0, 2, 4]) (.pack [0, 1, 4, 11])) (.pack [12, 4, 14, 16, 0])) (.pack [13, 4, 14, 16, 19, 0])) (.pack [9, 2, 11, 13, 17, 18, 3])) (.split 257 (.split 260 (.split 320 (.split 384 (.split 6 (.pack [0, 2, 4]) (.pack [0, 1, 4, 11])) (.pack [12, 4, 14, 16, 0])) (.pack [13, 4, 14, 16, 19, 0])) (.pack [9, 2, 11, 13, 17, 18, 3])) .leaf))) (.split 9 (.split 12 (.split 80 (.pack [11, 0, 4, 8, 14, 19]) (.pack [12, 7, 13, 19, 2, 4, 23])) (.pack [7, 8, 9, 10, 16, 1, 3, 25])) (.pack [0, 1, 9, 18, 19, 3, 8, 16, 27]))) (.split 17 (.split 24 (.split 272 (.split 264 (.split 6 (.pack [0, 2, 4, 6, 13]) (.pack [0, 1, 2, 7, 15, 17])) (.pack [0, 10, 17, 18, 1, 5, 12])) (.pack [20, 12, 22, 23, 0, 2, 8, 24])) (.pack [17, 8, 18, 19, 24, 0, 2, 7, 28])) .leaf)) (.split 130 (.split 160 (.split 17 (.split 384 (.pack [0, 1, 4, 6, 13, 15, 19]) (.pack [1, 20, 24, 2, 5, 7, 14, 16])) (.split 48 (.split 144 (.split 24 (.split 257 (.pack [0, 3, 4, 11, 14]) (.pack [1, 0, 2, 5, 6, 13])) (.split 9 (.split 384 (.split 12 (.pack [9, 0, 3, 6]) (.pack [4, 5, 6, 7, 13])) (.pack [0, 5, 14, 17, 2, 12])) .leaf)) .leaf) .leaf)) .leaf) .leaf)) (.split 66 (.split 96 (.split 129 (.split 17 (.split 320 (.pack [0, 1, 4, 6, 12, 14, 18]) (.pack [1, 18, 22, 2, 5, 7, 13, 16])) (.split 48 (.split 80 (.split 24 (.split 257 (.pack [0, 3, 4, 9, 11]) (.pack [1, 0, 2, 5, 6, 11])) (.pack [0, 2, 7, 14, 4, 13, 19])) .leaf) .leaf)) (.split 130 (.split 160 (.split 17 (.pack [1, 3, 6, 12, 14, 17, 18]) (.pack [2, 3, 4, 0, 5, 7, 10, 16])) .leaf) .leaf)) .leaf) .leaf)) .leaf)) (.split 9 (.split 33 (.split 66 (.split 130 (.split 12 (.split 40 (.split 80 (.split 144 (.split 320 (.split 384 (.split 6 (.pack [0, 2, 3]) (.pack [0, 1, 5, 8])) (.pack [0, 9, 12, 1, 6])) (.split 257 (.split 264 (.split 288 (.split 6 (.pack [0, 1]) (.pack [0, 1, 4])) (.pack [10, 3, 6, 8])) (.pack [8, 9, 12, 0, 7])) (.pack [0, 1, 10, 14, 2, 9]))) (.pack [0, 11, 15, 1, 3, 6, 8])) (.pack [0, 8, 13, 18, 19, 3, 5, 6])) (.pack [6, 14, 17, 18, 0, 3, 4, 12, 13])) (.split 6 (.split 40 (.split 20 (.split 136 (.split 260 (.pack [0, 3, 4, 6, 9]) (.pack [6, 8, 0, 3, 4, 9])) (.pack [6, 7, 12, 0, 3, 4, 8])) (.pack [6, 7, 8, 9, 1, 2, 4, 22])) (.pack [4, 8, 7, 9, 10, 19, 0, 3, 23])) .leaf)) (.split 129 (.split 136 (.split 12 (.split 34 (.pack [4, 5, 0, 7, 8, 11, 14]) (.split 40 (.split 18 (.split 288 (.pack [3, 0, 5, 6, 9]) (.pack [3, 8, 12, 17, 18, 0])) (.pack [4, 5, 2, 6, 0, 10, 14])) .leaf)) (.pack [2, 5, 7, 9, 10, 12, 0, 15, 22])) .leaf) .leaf)) (.split 65 (.split 72 (.split 130 (.split 12 (.split 68 (.pack [4, 7, 0, 2, 9, 13, 18]) (.pack [3, 5, 8, 9, 11, 13, 0, 17])) (.pack [2, 6, 9, 10, 12, 13, 0, 16, 23])) (.split 129 (.split 136 (.split 192 (.split 6 (.pack [0, 2, 4, 6, 11, 14]) (.split 12 (.split 68 (.split 18 (.split 258 (.pack [0, 1, 7]) (.pack [0, 3, 4, 1])) (.pack [0, 4, 1, 2, 11])) .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.split 34 (.split 66 (.split 129 (.split 48 (.split 96 (.split 12 (.pack [4, 0, 2, 9, 10, 14, 18]) (.pack [2, 5, 8, 9, 11, 0, 15, 23])) (.split 65 (.split 12 (.pack [2, 7, 12, 19, 20, 0, 18]) (.pack [0, 3, 6, 7, 9, 24, 25, 23])) .leaf)) (.split 17 (.split 96 (.split 12 (.split 136 (.pack [9, 12, 0, 1, 4, 8]) (.pack [3, 10, 15, 16, 0, 1, 9])) (.pack [1, 4, 7, 8, 10, 21, 0, 14])) (.split 65 (.split 12 (.pack [2, 7, 10, 17, 21, 0, 15]) (.split 6 (.split 136 (.pack [2, 3, 4, 14, 18, 0]) (.pack [0, 5, 3, 4, 6, 19, 23])) .leaf)) .leaf)) .leaf)) (.split 130 (.split 160 (.split 17 (.split 96 (.split 384 (.split 12 (.pack [0, 1, 5, 6, 7]) (.pack [1, 4, 5, 6, 7, 0])) (.pack [1, 2, 17, 21, 9, 11, 13])) (.pack [0, 2, 3, 12, 18, 25, 11, 17])) (.split 48 (.split 144 (.split 80 (.pack [0, 2, 3, 10, 13, 15]) (.pack [0, 3, 4, 11, 16, 20, 14])) .leaf) .leaf)) .leaf) .leaf)) (.split 65 (.split 72 (.split 130 (.split 48 (.split 160 (.split 12 (.split 68 (.pack [4, 0, 2, 6, 8]) (.pack [3, 5, 6, 8, 10, 0])) (.pack [2, 6, 7, 8, 9, 10, 0])) (.split 129 (.split 12 (.pack [1, 3, 10, 15, 17, 5]) (.pack [0, 4, 5, 6, 7, 8, 20])) .leaf)) (.split 17 (.split 160 (.split 12 (.pack [2, 4, 10, 13, 0, 14]) (.pack [1, 5, 6, 7, 8, 9, 18])) (.pack [0, 2, 6, 16, 20, 24, 11, 19])) .leaf)) (.split 129 (.split 136 (.split 192 (.split 48 (.split 6 (.pack [0, 1, 3, 8, 13]) (.pack [0, 2, 1, 3, 14, 17])) (.pack [0, 1, 5, 6, 15, 16, 11])) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf)) (.split 6 (.split 10 (.split 33 (.split 65 (.split 129 (.split 20 (.split 260 (.split 24 (.split 264 (.split 18 (.split 288 (.split 192 (.pack [0, 2, 8]) (.pack [0, 6, 9, 12])) (.pack [0, 10, 15, 16, 1])) (.pack [0, 1, 4, 6, 9, 18])) (.split 9 (.split 320 (.split 384 (.split 18 (.pack [0, 1, 2]) (.pack [0, 1, 4, 7])) (.pack [11, 4, 14, 16, 0])) (.pack [12, 4, 13, 16, 19, 0])) (.split 257 (.split 320 (.split 384 (.split 18 (.pack [0, 1, 2]) (.pack [0, 1, 4, 7])) (.pack [11, 4, 14, 16, 0])) (.pack [12, 4, 13, 16, 19, 0])) .leaf))) (.split 9 (.split 40 (.pack [9, 10, 0, 3, 7, 19]) (.split 48 (.split 12 (.pack [7, 8, 1, 2, 5]) (.pack [5, 6, 9, 0, 1, 18])) .leaf)) (.pack [0, 1, 12, 13, 14, 4, 5, 10]))) (.split 257 (.split 12 (.pack [8, 0, 1, 4, 13, 16, 19]) (.pack [9, 7, 8, 0, 1, 4, 22, 26])) .leaf)) (.split 17 (.split 260 (.split 24 (.pack [9, 0, 1, 4, 7, 19, 21]) (.split 12 (.split 80 (.pack [9, 10, 0, 3, 4, 7]) (.pack [7, 11, 10, 12, 19, 0, 3])) .leaf)) (.pack [0, 13, 8, 12, 15, 2, 5, 20, 23])) .leaf)) (.split 130 (.split 132 (.split 20 (.pack [0, 3, 5, 7, 8, 13, 18, 23]) (.split 17 (.split 260 (.split 384 (.pack [4, 6, 0, 1, 3, 11]) (.pack [1, 5, 7, 15, 19, 22, 2])) (.pack [0, 10, 6, 9, 12, 3, 5, 16])) .leaf)) .leaf) .leaf)) (.split 66 (.split 129 (.split 20 (.split 257 (.split 80 (.split 24 (.split 18 (.pack [0, 2, 7, 10, 13]) (.pack [0, 1, 4, 9, 12, 18])) (.split 9 (.split 40 (.pack [9, 0, 3, 5, 6]) (.pack [10, 4, 11, 12, 2, 9])) (.split 17 (.split 40 (.pack [9, 0, 3, 5, 6]) (.pack [10, 4, 11, 12, 2, 9])) .leaf))) (.split 17 (.split 24 (.split 144 (.pack [14, 0, 2, 3, 8]) (.pack [15, 1, 16, 2, 4, 13])) (.pack [11, 10, 12, 19, 2, 6, 7])) .leaf)) (.pack [0, 4, 2, 3, 5, 8, 9, 14, 17])) (.split 17 (.split 260 (.split 320 (.split 24 (.pack [7, 0, 1, 4, 5, 16]) (.pack [5, 8, 11, 13, 0, 3, 20])) (.pack [1, 6, 9, 17, 24, 2, 5, 16])) (.split 257 (.split 272 (.split 12 (.pack [4, 6, 0, 3, 10, 11]) (.pack [4, 7, 5, 6, 8, 0, 3])) .leaf) .leaf)) .leaf)) (.split 130 (.split 132 (.split 17 (.split 257 (.split 48 (.pack [0, 1, 6, 11, 12, 14]) (.split 34 (.split 24 (.pack [10, 0, 2, 8, 14]) (.pack [7, 0, 8, 9, 14, 5])) (.pack [0, 1, 9, 4, 5, 19, 20]))) (.pack [0, 2, 3, 1, 4, 6, 11, 17])) (.pack [0, 4, 5, 1, 2, 8, 11, 22, 28])) .leaf) .leaf)) .leaf)) (.split 34 (.split 36 (.split 65 (.split 129 (.split 20 (.split 257 (.split 48 (.pack [0, 1, 3, 5, 10, 19]) (.pack [1, 9, 16, 2, 4, 6, 20])) (.pack [0, 2, 3, 4, 6, 8, 12, 22])) (.pack [0, 1, 9, 12, 5, 7, 18, 21, 22])) (.split 130 (.split 132 (.split 160 (.split 17 (.pack [0, 3, 4, 11, 13, 14]) (.pack [0, 4, 5, 1, 2, 7, 15])) .leaf) .leaf) .leaf)) (.split 66 (.split 96 (.split 129 (.split 17 (.pack [0, 3, 5, 10, 14, 15, 17]) (.pack [0, 4, 5, 1, 2, 7, 10, 19])) (.split 130 (.split 132 (.split 160 (.split 17 (.pack [0, 4, 11, 13, 14]) (.pack [0, 4, 5, 6, 1, 2])) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf)) (.split 9 (.split 33 (.split 66 (.split 129 (.split 20 (.split 260 (.split 40 (.split 136 (.split 80 (.split 320 (.split 18 (.pack [0, 2, 5]) (.pack [0, 1, 4, 9])) (.pack [0, 7, 11, 1, 4])) (.pack [0, 8, 11, 12, 2, 5])) (.pack [2, 7, 11, 13, 0, 3, 8])) (.pack [2, 3, 8, 12, 15, 0, 11, 22])) (.split 257 (.split 40 (.pack [1, 7, 9, 0, 2, 10, 18]) (.pack [1, 2, 7, 13, 16, 0, 12, 23])) .leaf)) (.split 17 (.split 260 (.split 40 (.pack [1, 6, 8, 0, 2, 18, 19]) (.split 34 (.split 136 (.pack [3, 5, 10, 0, 1, 12]) (.pack [1, 14, 4, 7, 13, 16, 0])) .leaf)) (.pack [0, 13, 2, 3, 8, 12, 15, 22, 28])) .leaf)) (.split 130 (.split 132 (.split 20 (.split 257 (.split 144 (.split 40 (.pack [0, 1, 3, 4, 13]) (.pack [1, 4, 8, 10, 11, 0])) (.pack [1, 2, 11, 17, 19, 6, 7])) (.pack [0, 4, 2, 3, 5, 10, 13, 19])) (.split 17 (.split 260 (.pack [1, 2, 5, 7, 14, 16, 20]) (.pack [0, 10, 3, 6, 9, 12, 18, 24])) .leaf)) .leaf) .leaf)) (.split 65 (.split 72 (.split 130 (.split 20 (.split 129 (.pack [0, 1, 4, 6, 8, 15, 16]) (.pack [0, 1, 2, 4, 7, 11, 17, 18])) (.pack [0, 1, 2, 5, 8, 9, 13, 21, 22])) (.pack [0, 7, 11, 1, 3, 6, 9, 12, 20, 27])) .leaf) .leaf)) (.split 34 (.split 36 (.split 65 (.split 129 (.split 20 (.split 260 (.split 48 (.split 72 (.split 136 (.pack [0, 2, 4, 10]) (.pack [0, 5, 7, 8, 9])) (.pack [0, 1, 8, 10, 12, 7])) (.split 17 (.split 72 (.pack [0, 7, 11, 3, 6]) (.pack [0, 1, 8, 13, 15, 7])) .leaf)) (.pack [0, 1, 2, 3, 9, 10, 20, 24])) (.split 17 (.split 260 (.split 72 (.pack [0, 5, 7, 3, 13, 17]) (.pack [0, 1, 6, 8, 13, 15, 17])) (.split 257 (.split 272 (.split 72 (.pack [0, 5, 8, 3, 15]) (.pack [0, 1, 6, 9, 14, 16])) .leaf) .leaf)) .leaf)) (.pack [0, 2, 6, 1, 3, 8, 20, 26, 28, 32])) (.split 66 (.split 96 (.split 129 (.split 20 (.split 257 (.pack [0, 2, 6, 7, 9, 17]) (.pack [0, 3, 1, 4, 9, 11, 19])) (.split 17 (.split 260 (.split 320 (.split 136 (.pack [2, 3, 0, 7]) (.pack [0, 3, 5, 10, 11])) (.pack [0, 1, 4, 6, 12, 14])) (.pack [0, 9, 2, 5, 8, 15, 21])) .leaf)) (.split 130 (.split 132 (.split 160 (.split 17 (.pack [0, 3, 10, 12, 13]) (.pack [0, 2, 3, 4, 1, 14])) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf)) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 14 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=14) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link9Type0


/-! A finite covering certificate checked by kernel reduction. -/
namespace Tetrahedron.Link9Type1
open CoverProof
set_option maxHeartbeats 0
set_option maxRecDepth 500000
def clauses : List Clause := [{3,5,6},{3,9,10},{3,33,34},{3,65,66},{3,257,258},{5,17,20},{5,33,36},{5,129,132},{5,257,260},{9,17,24},{9,129,136},{17,33,48},{17,65,80},{17,257,272},{33,129,160},{33,257,288},{65,129,192},{129,257,384},{6,10,12},{6,18,20},{6,66,68},{6,130,132},{10,34,40},{10,66,72},{10,258,264},{18,34,48},{18,258,272},{34,66,96},{34,130,160},{66,258,320},{130,258,384},{12,20,24},{12,36,40},{12,132,136},{12,260,264},{20,68,80},{20,132,144},{36,68,96},{68,132,192},{68,260,320},{24,40,48},{24,72,80},{24,264,272},{40,136,160},{40,264,288},{72,136,192},{136,264,384},{48,80,96},{48,144,160},{80,272,320},{144,272,384},{96,160,192},{96,288,320},{192,320,384}]
def outcomes : List (Finset ℕ) := []
private def tree : Tree := (.split 3 (.split 17 (.split 5 (.split 136 (.split 160 (.split 288 (.split 192 (.split 384 (.split 6 (.split 10 (.split 48 (.pack [0, 1, 3, 9]) (.pack [0, 11, 14, 3, 6])) (.pack [0, 1, 2, 7, 12, 18])) (.split 10 (.split 20 (.pack [0, 1, 2, 6, 11]) (.split 18 (.split 68 (.pack [0, 3, 1, 11]) (.pack [0, 7, 1, 4, 9])) .leaf)) (.pack [0, 1, 2, 3, 4, 6, 19]))) (.split 129 (.split 258 (.split 272 (.split 6 (.split 34 (.pack [0, 1, 6]) (.pack [0, 2, 3, 4])) (.pack [0, 1, 2, 3, 15])) (.pack [20, 17, 19, 0, 6, 13])) (.split 130 (.split 10 (.split 272 (.pack [4, 0, 6, 13]) (.pack [3, 18, 5, 15, 7])) (.pack [5, 0, 3, 4, 7, 13])) .leaf)) (.split 257 (.split 258 (.split 272 (.split 6 (.split 34 (.pack [0, 1, 6]) (.pack [0, 2, 3, 4])) (.pack [0, 1, 2, 3, 15])) (.pack [20, 17, 19, 0, 6, 13])) (.split 130 (.split 10 (.split 272 (.pack [4, 0, 6, 13]) (.pack [3, 18, 5, 15, 7])) (.pack [5, 0, 3, 4, 7, 13])) .leaf)) .leaf))) (.split 129 (.split 68 (.split 320 (.split 10 (.pack [0, 4, 5, 7, 11]) (.pack [0, 3, 4, 5, 13, 17])) (.split 384 (.split 66 (.split 80 (.pack [0, 5, 10, 12]) (.pack [15, 12, 14, 0, 10])) (.pack [9, 4, 8, 18, 1, 11])) .leaf)) (.split 132 (.split 66 (.pack [10, 11, 12, 0, 4, 6]) (.pack [2, 4, 8, 9, 14, 12, 19])) .leaf)) (.split 65 (.split 384 (.split 68 (.split 10 (.split 18 (.pack [0, 1, 3, 11]) (.pack [0, 2, 3, 7, 11])) (.pack [0, 3, 4, 5, 13, 17])) (.pack [17, 2, 14, 16, 18, 4, 8])) (.pack [0, 27, 12, 19, 26, 1, 8, 22])) .leaf))) (.split 257 (.split 40 (.split 320 (.split 192 (.split 6 (.pack [0, 2, 5, 6, 10]) (.pack [0, 1, 2, 3, 15, 18])) (.split 65 (.split 68 (.pack [0, 5, 8, 11, 12]) (.pack [15, 2, 12, 14, 5, 6])) (.split 129 (.split 68 (.pack [0, 5, 8, 11, 12]) (.pack [15, 2, 12, 14, 5, 6])) .leaf))) (.pack [24, 10, 18, 22, 25, 1, 7, 15])) (.split 264 (.split 10 (.split 12 (.split 48 (.pack [16, 0, 1, 7, 13]) (.pack [14, 4, 16, 0, 2, 8])) (.pack [10, 9, 21, 0, 2, 4, 8])) (.pack [5, 1, 6, 19, 24, 0, 8, 14])) .leaf)) (.split 33 (.split 384 (.split 40 (.split 96 (.pack [0, 1, 7, 9, 12, 17]) (.pack [22, 9, 15, 20, 0, 1, 8])) (.split 264 (.split 10 (.split 12 (.split 48 (.pack [14, 0, 1, 12]) (.pack [13, 4, 15, 0, 2])) (.pack [9, 8, 19, 0, 2, 4])) (.pack [5, 1, 6, 18, 22, 0, 8])) .leaf)) (.split 129 (.split 258 (.split 40 (.split 272 (.split 96 (.pack [13, 0, 5, 8]) (.pack [16, 6, 11, 15, 0])) (.pack [18, 15, 17, 0, 5, 11])) (.pack [19, 4, 9, 16, 22, 23, 1])) (.split 130 (.split 10 (.split 272 (.pack [4, 15, 0, 10, 14]) (.pack [3, 20, 5, 16, 7, 9])) (.pack [5, 0, 3, 4, 7, 25, 13])) .leaf)) .leaf)) .leaf))) (.split 129 (.split 34 (.split 48 (.split 96 (.split 288 (.split 6 (.split 10 (.split 272 (.pack [0, 2, 7]) (.pack [0, 11, 12, 13])) (.pack [0, 1, 5, 10, 14])) (.pack [0, 1, 2, 3, 16, 19])) (.split 33 (.split 264 (.split 6 (.pack [0, 1, 4, 8]) (.pack [0, 1, 2, 3, 14])) (.pack [18, 5, 11, 17, 1, 14])) (.split 257 (.split 264 (.split 6 (.pack [0, 1, 4, 8]) (.pack [0, 1, 2, 3, 14])) (.pack [18, 5, 11, 17, 1, 14])) .leaf))) (.split 192 (.split 68 (.split 288 (.split 12 (.pack [0, 2, 6, 9]) (.pack [0, 8, 9, 10, 5])) (.pack [18, 0, 15, 1, 6, 12])) (.pack [15, 3, 13, 16, 0, 6, 21])) .leaf)) (.split 144 (.split 24 (.split 96 (.split 288 (.split 6 (.pack [0, 2, 5, 7]) (.pack [0, 1, 2, 3, 14])) (.pack [0, 15, 1, 7, 12, 17])) (.split 80 (.split 192 (.split 68 (.split 288 (.split 6 (.pack [0, 2]) (.pack [0, 1, 2])) (.pack [12, 0, 11, 1])) (.pack [12, 3, 13, 0, 6])) .leaf) .leaf)) (.pack [17, 10, 18, 19, 23, 0, 3, 9])) .leaf)) (.split 130 (.split 10 (.split 48 (.pack [4, 0, 1, 7, 12, 14, 18]) (.pack [3, 20, 5, 15, 0, 9, 10, 25])) (.pack [4, 1, 5, 6, 7, 27, 0, 14, 26])) .leaf)) (.split 33 (.split 192 (.split 384 (.split 34 (.split 48 (.split 6 (.pack [0, 2, 4, 9, 13]) (.pack [0, 1, 2, 3, 15, 17])) (.split 144 (.split 24 (.pack [14, 0, 6, 12, 13]) (.pack [14, 8, 15, 16, 2, 20])) .leaf)) (.split 130 (.split 10 (.split 48 (.pack [3, 0, 6, 11, 12]) (.pack [2, 18, 4, 13, 8, 9])) (.pack [3, 0, 4, 5, 6, 13, 24])) .leaf)) (.split 257 (.split 34 (.split 258 (.split 48 (.split 272 (.split 6 (.pack [0, 1, 6]) (.pack [0, 1, 2, 3])) (.pack [16, 13, 15, 0, 10])) (.split 144 (.split 24 (.pack [11, 0, 9, 10]) (.pack [11, 5, 12, 13, 2])) .leaf)) (.pack [8, 5, 6, 7, 21, 9, 14])) (.split 130 (.split 10 (.pack [2, 4, 20, 6, 12, 16]) (.pack [3, 0, 4, 5, 6, 24, 13])) .leaf)) .leaf)) (.pack [0, 31, 1, 12, 21, 28, 2, 10, 24, 26])) .leaf))) (.split 129 (.split 12 (.split 40 (.split 192 (.split 264 (.split 288 (.split 6 (.split 66 (.split 48 (.pack [0, 1, 3]) (.pack [0, 9, 10, 3])) (.pack [0, 3, 5, 7, 13])) (.split 18 (.split 66 (.split 130 (.split 80 (.pack [0, 1]) (.pack [0, 4, 5])) (.pack [0, 1, 2, 3])) (.pack [0, 1, 2, 3, 5])) (.pack [0, 1, 2, 4, 5, 14]))) (.split 33 (.split 96 (.pack [0, 3, 6, 11, 15]) (.pack [19, 6, 12, 15, 0, 9])) (.split 257 (.split 96 (.pack [0, 3, 6, 11, 15]) (.pack [19, 6, 12, 15, 0, 9])) .leaf))) (.pack [18, 5, 17, 0, 1, 8, 15, 20])) (.split 72 (.split 68 (.split 384 (.split 96 (.pack [0, 1, 3, 6, 11]) (.pack [14, 6, 11, 15, 1, 3])) (.pack [12, 19, 9, 16, 17, 0, 1])) (.pack [14, 2, 11, 13, 15, 17, 0, 5])) .leaf)) (.split 160 (.split 10 (.split 24 (.split 288 (.split 192 (.split 384 (.split 6 (.pack [0, 3, 4]) (.pack [0, 1, 2, 11])) (.pack [12, 7, 15, 0, 5])) (.pack [13, 11, 14, 0, 5, 16])) (.split 264 (.split 33 (.split 192 (.split 96 (.pack [0, 5, 11]) (.pack [15, 5, 10, 12])) (.pack [13, 11, 17, 0, 7])) (.split 257 (.split 192 (.split 96 (.pack [0, 5, 11]) (.pack [15, 5, 10, 12])) (.pack [13, 11, 17, 0, 7])) .leaf)) .leaf)) (.pack [14, 15, 16, 0, 1, 6, 8, 12])) (.split 34 (.split 66 (.pack [3, 11, 15, 0, 1, 8, 18]) (.split 72 (.split 68 (.split 258 (.split 24 (.pack [4, 1, 6, 8]) (.pack [4, 5, 0, 1, 12])) (.pack [3, 5, 4, 6, 8, 0])) (.pack [2, 4, 8, 10, 11, 12, 13])) .leaf)) .leaf)) .leaf)) (.split 132 (.split 10 (.pack [9, 10, 11, 20, 0, 2, 3, 8, 24]) (.split 6 (.split 40 (.split 66 (.pack [1, 6, 13, 0, 2, 9, 17]) (.split 72 (.split 258 (.pack [2, 4, 5, 0, 12, 13]) (.pack [1, 6, 3, 4, 7, 8, 0])) .leaf)) (.pack [1, 11, 19, 2, 3, 10, 0, 15, 23])) .leaf)) .leaf)) (.split 9 (.split 160 (.split 192 (.split 384 (.split 12 (.split 288 (.split 6 (.split 10 (.pack [0, 3, 4, 10]) (.split 34 (.pack [0, 1, 4, 8]) (.pack [0, 1, 2, 3, 7]))) (.split 18 (.split 66 (.pack [0, 1, 3, 9]) (.pack [0, 1, 3, 5, 6])) (.pack [0, 1, 2, 6, 7, 15]))) (.split 33 (.split 40 (.split 96 (.pack [0, 3, 10, 12]) (.pack [17, 7, 11, 15, 0])) (.split 264 (.split 34 (.pack [10, 14, 0, 3]) (.pack [3, 5, 7, 2, 9])) .leaf)) (.split 257 (.split 40 (.split 96 (.pack [0, 3, 10, 12]) (.pack [17, 7, 11, 15, 0])) (.split 264 (.split 34 (.pack [10, 14, 0, 3]) (.pack [3, 5, 7, 2, 9])) .leaf)) .leaf))) (.pack [14, 1, 12, 13, 15, 0, 8, 11])) (.pack [1, 26, 13, 16, 29, 3, 6, 20, 23])) (.split 65 (.split 72 (.split 384 (.pack [13, 0, 2, 5, 10, 17, 21]) (.pack [1, 25, 30, 12, 15, 28, 3, 6])) .leaf) .leaf)) (.pack [0, 29, 2, 3, 14, 19, 34, 5, 9, 23, 28])) .leaf))) (.split 33 (.split 132 (.split 260 (.split 136 (.split 192 (.split 384 (.split 10 (.split 18 (.pack [0, 2, 4, 11, 12]) (.pack [0, 2, 3, 8, 12, 18])) (.pack [0, 3, 4, 5, 13, 20, 22])) (.split 129 (.split 258 (.split 272 (.split 6 (.pack [0, 5, 8, 13]) (.pack [0, 1, 2, 7, 12])) (.pack [19, 14, 18, 0, 5, 11])) (.pack [11, 5, 7, 10, 12, 15, 21])) (.split 257 (.split 258 (.split 272 (.split 6 (.pack [0, 5, 8, 13]) (.pack [0, 1, 2, 7, 12])) (.pack [19, 14, 18, 0, 5, 11])) (.pack [11, 5, 7, 10, 12, 15, 21])) .leaf))) (.split 129 (.split 96 (.split 320 (.split 10 (.pack [0, 4, 7, 10, 14]) (.pack [0, 3, 4, 5, 12, 17])) (.split 384 (.split 66 (.split 80 (.split 10 (.pack [0, 3, 5]) (.pack [0, 2, 3, 12])) (.pack [15, 9, 11, 0, 4])) (.pack [9, 2, 4, 18, 6, 10])) .leaf)) (.split 160 (.split 66 (.split 36 (.split 80 (.pack [12, 0, 4, 6]) (.pack [13, 8, 10, 14, 0])) (.pack [10, 8, 15, 18, 1, 3])) (.pack [8, 2, 4, 9, 19, 11, 18])) .leaf)) (.split 65 (.split 384 (.split 96 (.split 10 (.pack [0, 4, 5, 7, 10]) (.pack [0, 3, 4, 5, 12, 17])) (.pack [22, 8, 14, 19, 23, 0, 7])) (.pack [0, 27, 12, 24, 25, 1, 7, 15])) .leaf))) (.split 129 (.split 40 (.split 72 (.split 384 (.pack [0, 4, 8, 10, 12, 16]) (.pack [14, 9, 18, 21, 0, 4, 11])) (.split 192 (.split 66 (.split 80 (.split 264 (.pack [0, 2, 5, 7]) (.pack [10, 2, 9, 1, 5])) (.pack [10, 8, 12, 13, 15, 0])) (.pack [3, 2, 7, 9, 14, 16, 18])) .leaf)) (.pack [19, 3, 13, 16, 20, 21, 1, 10, 26])) (.split 9 (.split 192 (.split 384 (.split 40 (.split 6 (.pack [0, 2, 7, 9, 14]) (.pack [0, 1, 2, 8, 13, 18])) (.pack [18, 3, 12, 15, 19, 1, 10])) (.pack [0, 22, 12, 20, 26, 1, 7, 15])) (.pack [0, 23, 1, 21, 2, 8, 12, 16, 20])) .leaf))) (.split 257 (.split 264 (.split 320 (.split 136 (.split 192 (.split 6 (.pack [0, 3, 7, 10, 14]) (.pack [0, 1, 2, 8, 14, 18])) (.split 65 (.split 96 (.split 6 (.pack [0, 3, 6, 11]) (.pack [0, 1, 2, 7, 12])) (.pack [19, 7, 13, 16, 0, 6])) (.split 129 (.split 96 (.split 6 (.pack [0, 3, 6, 11]) (.pack [0, 1, 2, 7, 12])) (.pack [19, 7, 13, 16, 0, 6])) .leaf))) (.split 129 (.split 40 (.split 72 (.pack [0, 3, 7, 9, 14]) (.pack [13, 3, 12, 1, 7, 11])) (.pack [16, 3, 11, 14, 17, 1, 9])) (.split 9 (.split 192 (.split 40 (.split 6 (.pack [0, 1, 5, 6]) (.pack [0, 1, 2, 7, 12])) (.pack [16, 3, 11, 14, 1, 9])) (.pack [0, 18, 17, 1, 6, 10, 13])) .leaf))) (.split 68 (.split 66 (.split 80 (.split 96 (.split 192 (.pack [0, 1, 4, 7]) (.pack [16, 1, 13, 2, 5])) (.pack [17, 16, 0, 2, 5, 8])) (.pack [17, 12, 15, 21, 0, 2, 7])) (.pack [10, 5, 8, 20, 24, 0, 3, 13])) .leaf)) (.pack [16, 7, 19, 22, 24, 26, 1, 3, 10, 28])) .leaf)) (.split 129 (.split 260 (.split 6 (.split 136 (.split 20 (.split 192 (.split 34 (.split 10 (.pack [0, 3, 6, 10]) (.pack [0, 1, 5, 11, 14])) (.pack [0, 3, 5, 6, 12, 18])) (.split 68 (.split 96 (.pack [16, 0, 4, 10, 13]) (.pack [18, 5, 14, 19, 2, 9])) .leaf)) (.split 144 (.split 24 (.split 68 (.split 34 (.pack [0, 2, 5, 7]) (.pack [0, 3, 5, 6, 12])) (.split 80 (.split 192 (.split 96 (.split 10 (.pack [0, 3]) (.pack [0, 1, 2])) (.pack [10, 5, 12, 2])) .leaf) .leaf)) (.pack [9, 11, 14, 16, 1, 6, 21])) .leaf)) (.split 12 (.split 144 (.split 192 (.pack [14, 16, 1, 3, 9, 19]) (.split 68 (.split 72 (.split 40 (.pack [8, 11, 1, 5]) (.pack [10, 0, 8, 11, 17])) .leaf) .leaf)) (.split 20 (.split 192 (.pack [13, 15, 1, 3, 9, 18]) (.split 68 (.split 72 (.split 40 (.pack [8, 10, 2, 3]) (.pack [10, 0, 8, 11, 16])) .leaf) .leaf)) .leaf)) .leaf)) (.split 130 (.split 10 (.split 20 (.pack [0, 6, 1, 10, 13, 19, 20]) (.split 18 (.split 144 (.split 68 (.split 24 (.pack [3, 0, 5, 9]) (.pack [2, 5, 6, 7, 0])) (.pack [0, 6, 8, 3, 7, 12])) .leaf) .leaf)) (.split 12 (.split 18 (.split 66 (.pack [0, 1, 3, 5, 7, 18]) (.pack [0, 2, 1, 3, 7, 17, 23])) (.split 20 (.split 66 (.pack [0, 1, 5, 7, 14, 18]) (.split 68 (.split 72 (.split 40 (.pack [0, 1, 9, 11]) (.pack [0, 1, 6, 8, 13])) .leaf) .leaf)) .leaf)) .leaf)) .leaf)) (.split 257 (.split 6 (.split 12 (.split 144 (.split 68 (.split 34 (.pack [0, 2, 5, 11, 14]) (.pack [0, 3, 5, 6, 10, 15])) (.pack [11, 12, 9, 10, 0, 4, 19])) (.split 20 (.split 192 (.split 320 (.pack [16, 17, 0, 8, 10]) (.pack [10, 7, 18, 19, 21, 0])) (.split 68 (.split 72 (.split 48 (.pack [12, 13, 0, 5]) (.pack [14, 2, 8, 13, 16])) (.pack [14, 1, 10, 17, 19, 13])) .leaf)) .leaf)) (.pack [11, 12, 9, 10, 16, 1, 3, 8, 27])) (.split 130 (.split 12 (.split 18 (.split 68 (.pack [5, 0, 4, 7, 12, 17]) (.pack [0, 9, 10, 6, 8, 1, 13])) (.split 20 (.split 66 (.pack [2, 3, 5, 8, 10, 19]) (.split 68 (.split 10 (.pack [0, 1, 5, 7, 16]) (.split 72 (.split 40 (.pack [0, 1, 9, 11]) (.pack [0, 1, 6, 8, 13])) .leaf)) .leaf)) .leaf)) (.pack [0, 12, 13, 1, 2, 11, 20, 27, 31])) .leaf)) .leaf)) .leaf)) (.split 36 (.split 129 (.split 260 (.split 288 (.split 6 (.split 34 (.split 72 (.pack [0, 4, 8, 11, 13, 16]) (.split 10 (.split 24 (.split 136 (.pack [0, 3, 7, 11]) (.pack [8, 3, 7, 9, 0])) (.pack [9, 3, 8, 10, 12, 1])) (.split 66 (.split 258 (.split 24 (.split 136 (.pack [0, 4, 8]) (.pack [5, 0, 4, 6])) (.pack [6, 0, 5, 7, 9])) (.pack [0, 1, 2, 9, 12, 6])) .leaf))) (.pack [0, 3, 5, 6, 9, 13, 19, 22])) (.split 10 (.split 20 (.split 66 (.split 130 (.pack [0, 2, 5, 13, 14]) (.pack [0, 3, 4, 7, 11, 15])) (.pack [0, 1, 4, 6, 10, 14, 19])) (.split 18 (.split 66 (.split 132 (.pack [2, 3, 0, 8, 13]) (.pack [0, 6, 3, 5, 11, 19])) (.pack [0, 1, 2, 4, 6, 14, 20])) .leaf)) (.pack [0, 1, 2, 3, 4, 6, 19, 25, 29]))) (.split 257 (.split 40 (.split 96 (.split 6 (.pack [0, 2, 6, 7, 11, 17]) (.pack [0, 1, 2, 3, 16, 19, 20])) (.pack [26, 8, 21, 25, 0, 7, 15, 20])) (.split 264 (.split 34 (.split 24 (.split 136 (.pack [16, 0, 5, 8, 12]) (.pack [12, 8, 13, 19, 1, 7])) (.pack [13, 8, 14, 15, 22, 2, 5])) (.split 10 (.split 48 (.pack [4, 5, 0, 9, 13, 17]) (.pack [3, 14, 5, 6, 10, 11, 21])) .leaf)) .leaf)) .leaf)) (.split 257 (.split 264 (.split 320 (.split 6 (.split 34 (.pack [0, 1, 3, 7, 10, 12]) (.pack [0, 2, 4, 5, 7, 11, 18])) (.split 10 (.split 20 (.pack [0, 1, 2, 10, 11, 15]) (.pack [0, 1, 2, 8, 15, 17, 19])) (.split 12 (.split 18 (.split 66 (.pack [0, 1, 4, 10, 12]) (.pack [0, 3, 1, 2, 14, 16])) (.pack [0, 1, 2, 3, 6, 14, 18])) .leaf))) (.pack [17, 10, 24, 27, 28, 0, 6, 15, 20])) (.split 12 (.split 258 (.pack [11, 14, 16, 18, 0, 4, 7, 19]) (.split 10 (.split 272 (.pack [6, 7, 15, 0, 10, 13, 19]) (.pack [4, 15, 7, 8, 17, 9, 18, 21])) .leaf)) .leaf)) .leaf)) (.split 132 (.split 160 (.split 257 (.split 136 (.split 192 (.split 10 (.pack [0, 4, 6, 8, 11, 16]) (.pack [0, 3, 4, 5, 13, 21, 22])) (.split 65 (.split 320 (.split 10 (.pack [0, 4, 5, 7, 9]) (.pack [0, 3, 4, 5, 12, 18])) (.pack [23, 9, 14, 20, 22, 0, 6])) .leaf)) (.split 9 (.split 192 (.split 264 (.split 6 (.pack [0, 3, 7, 9, 12]) (.pack [0, 1, 2, 9, 13, 16])) (.pack [19, 5, 12, 17, 18, 1, 8])) (.split 65 (.split 72 (.split 264 (.split 320 (.pack [0, 4, 7, 9]) (.pack [17, 7, 11, 14, 16])) (.pack [17, 4, 11, 15, 16, 1])) .leaf) .leaf)) .leaf)) (.pack [0, 2, 4, 1, 3, 5, 11, 14, 18, 22])) .leaf) .leaf)) .leaf))) (.split 20 (.split 24 (.split 33 (.split 80 (.split 257 (.split 132 (.split 136 (.pack [0, 1, 6, 10, 14, 16, 18]) (.pack [0, 17, 19, 20, 2, 7, 11, 15])) (.split 129 (.split 6 (.split 136 (.pack [12, 0, 4, 10, 15, 18]) (.pack [10, 13, 15, 18, 1, 3, 22])) (.split 130 (.split 10 (.pack [0, 6, 1, 12, 16, 17]) (.pack [0, 1, 2, 4, 17, 19, 22])) .leaf)) (.pack [0, 1, 2, 5, 6, 10, 17, 18, 25]))) (.split 272 (.split 260 (.split 129 (.split 10 (.pack [0, 2, 6, 7, 13, 17]) (.pack [0, 3, 4, 5, 13, 19, 22])) (.pack [3, 0, 1, 2, 4, 10, 13, 17])) (.split 5 (.split 384 (.split 12 (.split 68 (.pack [0, 2, 3, 9, 13]) (.pack [13, 2, 11, 12, 0, 4])) (.pack [14, 2, 12, 13, 17, 1, 8])) (.split 129 (.split 130 (.split 12 (.split 68 (.pack [9, 13, 0, 10]) (.pack [9, 0, 7, 8, 13])) (.pack [10, 0, 8, 9, 13, 5])) (.split 258 (.split 6 (.split 34 (.pack [3, 6, 0, 7]) (.pack [4, 0, 2, 3, 7])) (.pack [2, 0, 1, 7, 17, 21])) .leaf)) .leaf)) .leaf)) .leaf)) (.split 65 (.split 272 (.split 96 (.split 132 (.split 260 (.split 136 (.pack [0, 1, 6, 8, 11]) (.pack [0, 12, 14, 15, 2, 7])) (.pack [0, 13, 14, 1, 5, 11, 19])) (.split 129 (.pack [3, 12, 14, 0, 4, 9, 20]) (.pack [0, 2, 3, 6, 17, 7, 12, 16]))) (.split 48 (.split 66 (.split 68 (.split 160 (.pack [15, 0, 4, 8, 13]) (.pack [17, 8, 13, 18, 0, 4])) (.pack [13, 14, 15, 2, 4, 8, 17])) (.pack [10, 5, 8, 12, 24, 0, 14, 23])) .leaf)) (.pack [3, 29, 12, 27, 30, 0, 5, 14, 24, 25])) .leaf)) (.split 48 (.split 5 (.split 65 (.split 272 (.split 160 (.split 288 (.split 136 (.split 384 (.split 10 (.split 68 (.pack [0, 1]) (.pack [0, 6, 7])) (.pack [0, 3, 4, 5])) (.pack [0, 9, 15, 1, 7])) (.pack [0, 12, 17, 18, 3, 5])) (.pack [1, 18, 21, 0, 3, 11, 16])) (.split 129 (.split 288 (.split 34 (.split 136 (.split 192 (.pack [0, 5, 9]) (.pack [12, 10, 13, 0])) (.pack [13, 8, 14, 15, 1])) (.split 130 (.split 10 (.pack [1, 9, 5, 7]) (.pack [2, 0, 3, 4, 16])) .leaf)) (.split 257 (.split 34 (.split 136 (.pack [12, 13, 0, 5]) (.pack [13, 8, 15, 16, 18])) (.split 130 (.split 10 (.pack [1, 9, 5, 7]) (.pack [2, 0, 3, 4, 17])) .leaf)) .leaf)) .leaf)) (.pack [1, 2, 11, 26, 27, 5, 12, 20, 23])) (.split 80 (.split 257 (.split 160 (.split 192 (.pack [0, 1, 7, 8, 15, 16]) (.pack [1, 16, 19, 23, 2, 8, 9])) (.split 129 (.split 34 (.split 136 (.pack [15, 0, 5, 12, 13]) (.pack [14, 9, 16, 17, 1, 5])) (.split 130 (.split 10 (.pack [2, 10, 1, 6, 8]) (.pack [2, 0, 3, 4, 19, 13])) .leaf)) .leaf)) (.split 272 (.split 288 (.split 129 (.split 10 (.split 68 (.pack [0, 1, 5, 9]) (.pack [0, 9, 10, 11, 3])) (.pack [0, 3, 4, 5, 13, 20])) (.pack [1, 2, 3, 0, 4, 10, 19])) .leaf) .leaf)) .leaf)) (.split 36 (.split 129 (.split 257 (.split 80 (.split 10 (.pack [0, 2, 4, 7, 12, 18]) (.pack [0, 3, 4, 5, 13, 19, 21])) (.split 65 (.split 320 (.split 10 (.pack [0, 2, 4, 6, 10]) (.pack [0, 3, 4, 5, 12, 17])) (.pack [19, 9, 14, 22, 23, 0, 8])) .leaf)) (.pack [0, 2, 3, 1, 4, 11, 14, 17, 19])) (.pack [0, 5, 1, 2, 3, 9, 15, 16, 25, 32])) .leaf)) .leaf)) (.split 9 (.split 48 (.split 80 (.split 257 (.split 264 (.split 36 (.split 132 (.pack [0, 2, 6, 7, 11, 13]) (.pack [0, 5, 13, 14, 6, 8, 20])) (.split 5 (.pack [12, 14, 0, 4, 6, 7, 22]) (.pack [0, 1, 14, 16, 8, 9, 11, 24]))) (.pack [21, 9, 17, 23, 25, 0, 3, 5, 12])) (.split 272 (.split 5 (.split 288 (.split 384 (.split 160 (.split 192 (.split 10 (.split 66 (.pack [0, 1]) (.pack [0, 2, 3])) (.pack [0, 3, 4, 5])) (.pack [0, 13, 15, 1, 7])) (.pack [0, 9, 17, 19, 2, 10])) (.split 129 (.split 130 (.split 136 (.split 192 (.pack [0, 5, 10]) (.pack [13, 10, 12, 0])) (.pack [15, 8, 13, 14, 1])) (.pack [9, 2, 7, 18, 20, 4])) .leaf)) (.split 33 (.split 384 (.split 40 (.split 96 (.pack [0, 1, 6, 7]) (.pack [16, 6, 11, 15, 1])) (.pack [17, 4, 10, 16, 20, 0])) (.split 129 (.split 130 (.split 40 (.pack [12, 14, 0, 9]) (.pack [14, 2, 7, 13, 18])) (.pack [9, 2, 7, 17, 21, 4])) .leaf)) .leaf)) (.split 260 (.split 33 (.split 132 (.split 384 (.split 192 (.split 10 (.pack [0, 2, 4]) (.pack [0, 2, 3, 4])) (.pack [0, 13, 14, 1, 8])) (.pack [1, 10, 16, 19, 2, 7])) (.split 129 (.split 6 (.split 136 (.split 192 (.pack [0, 5, 8]) (.pack [9, 11, 13, 0])) (.pack [8, 10, 11, 14, 1])) (.split 130 (.split 10 (.pack [0, 4, 8, 11]) (.pack [0, 1, 2, 4, 13])) .leaf)) .leaf)) (.split 36 (.split 288 (.split 129 (.pack [0, 6, 9, 11, 12]) (.pack [0, 1, 3, 2, 4, 10])) .leaf) .leaf)) .leaf)) .leaf)) (.split 65 (.split 72 (.split 272 (.split 5 (.split 160 (.split 288 (.split 384 (.split 12 (.split 68 (.pack [0, 1]) (.pack [0, 6, 7])) (.pack [0, 7, 8, 9])) (.pack [0, 8, 15, 16, 1])) (.pack [0, 16, 18, 2, 9, 14])) (.split 33 (.pack [7, 16, 19, 0, 1, 8]) (.pack [0, 1, 9, 18, 21, 3, 10]))) (.split 33 (.split 132 (.split 260 (.split 384 (.split 10 (.pack [0, 2, 4]) (.pack [0, 2, 3, 8])) (.pack [0, 8, 13, 16, 1])) (.pack [0, 11, 13, 4, 9, 17])) (.pack [0, 1, 5, 13, 16, 6, 10])) (.split 36 (.split 132 (.pack [0, 1, 4, 8, 11, 15]) (.pack [0, 1, 7, 14, 16, 8, 12])) .leaf))) (.pack [3, 23, 27, 12, 28, 0, 7, 13, 21])) .leaf) .leaf)) (.split 33 (.split 40 (.split 80 (.split 272 (.split 34 (.split 160 (.split 132 (.pack [0, 1, 3, 7, 10]) (.pack [0, 6, 11, 14, 7, 18])) (.split 144 (.split 192 (.pack [0, 3, 8, 12, 14]) (.pack [18, 2, 14, 16, 20, 1])) .leaf)) (.split 18 (.split 66 (.split 130 (.pack [13, 0, 4, 8, 11]) (.pack [7, 5, 8, 1, 2, 11])) (.pack [9, 5, 7, 10, 11, 0, 14])) .leaf)) (.pack [2, 21, 10, 24, 0, 5, 14, 18, 22])) (.pack [2, 22, 26, 3, 11, 27, 0, 6, 15, 25])) .leaf) .leaf)) .leaf)) (.split 5 (.split 24 (.split 48 (.split 80 (.split 257 (.split 6 (.split 132 (.split 136 (.pack [0, 2, 5, 11, 12, 18]) (.pack [0, 15, 17, 18, 6, 7, 14])) (.split 144 (.split 136 (.pack [13, 0, 2, 5, 11, 17]) (.pack [12, 0, 15, 17, 20, 4, 6])) .leaf)) (.split 18 (.split 10 (.split 68 (.split 130 (.pack [8, 0, 3, 5, 16]) (.pack [3, 5, 7, 0, 8, 18])) (.pack [3, 4, 13, 15, 0, 17, 20])) (.pack [3, 4, 5, 6, 8, 0, 24, 25])) .leaf)) (.pack [1, 3, 5, 7, 21, 10, 16, 20, 22, 27])) (.split 65 (.split 68 (.split 272 (.pack [5, 17, 0, 2, 7, 12, 16, 22]) (.pack [1, 24, 6, 19, 0, 8, 15, 18, 26])) .leaf) .leaf)) (.split 33 (.split 80 (.split 272 (.split 6 (.pack [6, 14, 0, 4, 10, 11, 17, 23]) (.split 18 (.split 10 (.split 68 (.pack [3, 16, 0, 4, 8, 19]) (.pack [3, 4, 13, 15, 20, 0, 17])) (.pack [3, 4, 5, 6, 8, 24, 0, 26])) .leaf)) (.split 257 (.split 6 (.pack [5, 14, 0, 3, 10, 11, 17, 24]) (.split 18 (.split 10 (.split 68 (.pack [2, 15, 0, 3, 7, 19]) (.pack [2, 3, 12, 14, 19, 0, 16])) (.pack [2, 3, 4, 5, 7, 23, 0, 26])) .leaf)) .leaf)) (.split 65 (.split 68 (.split 96 (.split 272 (.split 6 (.pack [5, 12, 0, 3, 8, 9]) (.pack [3, 2, 4, 20, 0, 10, 17])) (.pack [1, 23, 4, 17, 0, 6, 13, 16])) .leaf) .leaf) .leaf)) .leaf)) (.split 9 (.split 12 (.split 48 (.split 80 (.split 272 (.split 6 (.split 132 (.split 160 (.pack [0, 1, 3, 7, 9]) (.pack [0, 8, 13, 17, 5, 12])) (.split 144 (.split 192 (.pack [0, 3, 8, 10, 14]) (.pack [12, 2, 16, 18, 20, 1])) .leaf)) (.split 18 (.split 66 (.split 130 (.pack [6, 0, 4, 7, 12]) (.pack [4, 7, 8, 1, 2, 10])) (.pack [4, 5, 7, 9, 11, 0, 18])) .leaf)) (.pack [0, 20, 5, 16, 1, 8, 14, 17, 23])) (.pack [0, 17, 22, 1, 6, 18, 2, 9, 15, 27])) (.split 33 (.split 40 (.split 80 (.pack [0, 3, 14, 1, 6, 11, 15, 20]) (.pack [0, 15, 20, 24, 1, 4, 16, 8, 12])) .leaf) .leaf)) .leaf) .leaf)) .leaf))) (.split 5 (.split 10 (.split 33 (.split 66 (.split 257 (.split 24 (.split 136 (.split 80 (.split 192 (.split 18 (.split 130 (.split 12 (.pack [0, 1, 3]) (.pack [0, 1, 2, 8])) (.pack [0, 1, 2, 3, 7])) (.split 6 (.pack [0, 1, 4, 6, 8]) (.pack [0, 1, 2, 3, 6, 10]))) (.split 65 (.split 68 (.split 160 (.split 384 (.pack [0, 4, 8]) (.pack [11, 4, 9, 0])) (.pack [12, 4, 10, 14, 0])) (.pack [10, 9, 11, 0, 4, 12])) (.split 129 (.split 68 (.split 160 (.split 384 (.pack [0, 4, 8]) (.pack [11, 4, 9, 0])) (.pack [12, 4, 10, 14, 0])) (.pack [10, 9, 11, 0, 4, 12])) .leaf))) (.split 65 (.split 68 (.split 48 (.split 272 (.pack [0, 2, 4, 9]) (.pack [9, 2, 10, 1, 5])) (.pack [10, 2, 11, 12, 1, 6])) (.pack [8, 10, 11, 12, 2, 5, 13])) (.split 17 (.split 192 (.split 20 (.split 48 (.split 272 (.pack [0, 3, 6]) (.pack [9, 1, 10, 0])) (.pack [10, 1, 11, 12, 0])) (.pack [8, 0, 9, 13, 15, 4])) (.split 129 (.split 68 (.pack [10, 12, 0, 4, 6]) (.pack [8, 11, 10, 12, 2, 5])) .leaf)) .leaf))) (.split 129 (.split 132 (.split 160 (.pack [11, 12, 0, 1, 5, 9]) (.pack [11, 4, 13, 14, 16, 0, 1])) (.pack [8, 2, 11, 13, 15, 18, 0, 3])) (.split 9 (.split 192 (.split 12 (.split 160 (.split 384 (.pack [0, 1, 7, 9]) (.pack [11, 5, 14, 0, 1])) (.pack [11, 5, 13, 15, 0, 1])) (.pack [8, 7, 9, 0, 1, 5, 20])) (.pack [1, 18, 9, 16, 19, 2, 13, 22])) .leaf))) (.split 9 (.split 12 (.split 48 (.split 80 (.split 264 (.pack [0, 1, 4, 7, 12]) (.pack [10, 12, 14, 0, 1, 4])) (.pack [12, 0, 7, 13, 3, 14, 21])) (.pack [13, 4, 14, 15, 21, 1, 3, 10])) (.pack [8, 9, 10, 11, 18, 1, 4, 7, 29])) (.split 17 (.split 136 (.split 20 (.split 48 (.pack [10, 11, 0, 1, 5, 9]) (.pack [11, 2, 12, 13, 16, 0, 1])) (.pack [7, 1, 10, 11, 15, 17, 0, 5])) (.split 129 (.split 12 (.pack [11, 12, 13, 0, 4, 8, 24]) (.pack [6, 8, 7, 9, 16, 2, 5, 26])) .leaf)) .leaf))) (.split 258 (.split 272 (.split 129 (.split 24 (.pack [0, 1, 4, 5, 11, 16, 20]) (.split 17 (.split 12 (.pack [9, 10, 0, 3, 6, 14]) (.pack [4, 5, 6, 7, 14, 2, 21])) (.split 9 (.split 80 (.split 12 (.pack [8, 0, 3, 5, 11]) (.pack [4, 5, 6, 7, 2, 18])) (.pack [0, 15, 5, 14, 2, 11, 19])) .leaf))) (.split 384 (.split 136 (.pack [2, 0, 3, 6, 8, 14, 18]) (.split 9 (.split 192 (.split 12 (.split 40 (.pack [0, 1, 4, 7]) (.pack [11, 9, 12, 0, 1])) (.pack [7, 5, 6, 8, 0, 3])) (.split 65 (.split 72 (.split 12 (.pack [7, 10, 0, 12]) (.pack [6, 4, 5, 7, 18])) .leaf) .leaf)) .leaf)) .leaf)) (.split 17 (.split 384 (.split 24 (.split 80 (.pack [0, 2, 5, 6, 11, 18]) (.split 320 (.split 20 (.split 48 (.pack [0, 2, 4, 12]) (.pack [13, 3, 14, 0, 2])) (.pack [9, 2, 10, 16, 0, 5])) .leaf)) (.split 264 (.split 20 (.split 48 (.pack [9, 0, 2, 4, 8]) (.pack [10, 3, 11, 15, 0, 2])) (.pack [6, 2, 9, 10, 14, 0, 5])) .leaf)) (.split 129 (.split 144 (.split 24 (.pack [14, 16, 0, 3, 4, 9]) (.pack [14, 4, 12, 13, 23, 1, 9])) .leaf) .leaf)) .leaf)) .leaf)) (.split 65 (.split 258 (.split 68 (.split 96 (.split 24 (.split 136 (.split 272 (.split 384 (.split 6 (.pack [0, 2, 4]) (.pack [0, 1, 4, 8])) (.pack [0, 10, 1, 4, 5])) (.pack [0, 11, 12, 2, 5, 6])) (.pack [0, 8, 11, 13, 14, 1, 3])) (.split 9 (.split 12 (.pack [7, 8, 9, 1, 2, 5]) (.pack [6, 7, 8, 9, 12, 0, 4])) (.pack [0, 1, 8, 13, 14, 15, 5, 23]))) (.split 34 (.split 48 (.split 192 (.split 288 (.pack [0, 3, 4, 7, 15]) (.pack [18, 14, 0, 3, 4, 8])) (.pack [19, 15, 20, 0, 3, 4, 7])) (.pack [18, 11, 19, 23, 1, 2, 4, 9])) .leaf)) (.split 6 (.split 96 (.split 20 (.split 192 (.split 260 (.pack [0, 3, 4, 6, 15]) (.pack [9, 8, 0, 3, 4, 13])) (.pack [9, 10, 16, 0, 3, 4, 6])) (.pack [10, 6, 11, 13, 1, 2, 4, 18])) (.split 34 (.split 36 (.split 80 (.split 192 (.pack [8, 0, 3, 5, 12]) (.pack [8, 18, 9, 14, 0, 3])) (.pack [7, 18, 9, 10, 12, 1, 2])) .leaf) .leaf)) .leaf)) (.split 257 (.split 320 (.split 68 (.split 18 (.split 96 (.split 130 (.split 24 (.split 136 (.split 12 (.pack [0, 1]) (.pack [0, 1, 2])) (.pack [0, 2, 5, 7])) (.pack [0, 2, 7, 8, 9])) (.pack [4, 2, 3, 0, 6, 15])) (.pack [3, 5, 18, 21, 0, 7, 10])) (.split 272 (.split 20 (.split 48 (.pack [3, 5, 0, 6, 12]) (.pack [3, 6, 10, 16, 17, 1])) (.pack [2, 4, 7, 8, 12, 1, 16])) .leaf)) (.pack [3, 6, 7, 9, 14, 17, 0, 11, 26])) .leaf) .leaf)) .leaf)) (.split 34 (.split 65 (.split 257 (.split 48 (.split 160 (.split 24 (.split 136 (.split 6 (.split 258 (.pack [0, 2, 9, 10]) (.pack [0, 1, 2, 3, 5])) (.split 20 (.pack [0, 1, 2, 5, 13]) (.split 18 (.split 68 (.pack [0, 1, 3, 8]) (.pack [0, 6, 1, 8, 10])) .leaf))) (.pack [0, 8, 16, 17, 1, 5, 12])) (.split 9 (.split 12 (.split 80 (.pack [10, 0, 4, 7, 12]) (.split 72 (.split 68 (.split 272 (.pack [0, 2, 5]) (.pack [6, 9, 2, 10])) (.pack [6, 1, 8, 9, 10])) .leaf)) (.pack [6, 7, 8, 9, 15, 1, 3])) (.pack [0, 1, 8, 17, 18, 3, 7, 24]))) (.split 129 (.split 136 (.split 96 (.pack [0, 1, 5, 8, 12, 18]) (.pack [20, 12, 21, 0, 1, 6, 9])) (.pack [18, 9, 20, 21, 0, 1, 5, 13])) .leaf)) (.split 17 (.split 160 (.pack [16, 22, 0, 1, 5, 10, 14, 24]) (.split 129 (.split 144 (.split 24 (.pack [13, 17, 0, 4, 8, 11]) (.pack [14, 6, 15, 16, 23, 1, 5])) .leaf) .leaf)) .leaf)) (.split 258 (.split 288 (.split 48 (.split 272 (.split 129 (.split 24 (.split 6 (.split 12 (.pack [0, 5, 9]) (.pack [0, 1, 2, 3])) (.pack [0, 1, 2, 3, 12])) (.pack [0, 4, 13, 2, 14, 18])) (.pack [2, 3, 1, 4, 8, 14, 16])) (.pack [2, 3, 18, 22, 23, 5, 9, 15])) (.split 17 (.split 160 (.split 384 (.pack [13, 17, 0, 1, 7, 11]) (.pack [1, 14, 18, 19, 21, 22, 2])) (.split 129 (.split 144 (.split 24 (.pack [10, 13, 0, 5, 8]) (.pack [11, 3, 12, 13, 19, 1])) .leaf) .leaf)) .leaf)) .leaf) .leaf)) (.split 66 (.split 257 (.split 48 (.split 80 (.split 129 (.split 24 (.split 6 (.pack [0, 2, 5, 8, 11]) (.pack [0, 1, 4, 10, 13, 15])) (.pack [0, 5, 13, 2, 10, 14, 21])) (.pack [2, 3, 1, 4, 7, 9, 15, 16])) (.split 17 (.split 129 (.pack [8, 13, 19, 1, 5, 18, 21]) (.pack [1, 2, 0, 11, 16, 22, 4, 8])) .leaf)) (.split 17 (.split 160 (.split 192 (.split 24 (.pack [14, 0, 1, 4, 5, 11]) (.pack [13, 5, 14, 15, 0, 2, 11])) (.pack [1, 13, 15, 19, 21, 25, 2, 9])) (.split 129 (.split 144 (.split 24 (.pack [11, 15, 0, 3, 6, 9]) (.pack [12, 4, 13, 14, 21, 1, 11])) .leaf) .leaf)) .leaf)) (.split 258 (.split 288 (.split 17 (.split 129 (.split 20 (.pack [0, 1, 6, 8, 12, 14]) (.split 6 (.split 12 (.split 68 (.pack [0, 1, 5, 9]) (.pack [0, 1, 2, 4, 5])) (.pack [0, 1, 2, 3, 4, 16])) (.split 18 (.split 132 (.split 24 (.pack [2, 0, 6, 9]) (.pack [0, 3, 6, 8, 10])) (.pack [0, 6, 1, 5, 13, 21])) .leaf))) (.pack [1, 2, 3, 0, 4, 7, 14, 16])) (.pack [2, 3, 4, 0, 5, 8, 11, 17, 24])) .leaf) .leaf)) .leaf)) .leaf)) (.split 9 (.split 34 (.split 66 (.split 257 (.split 12 (.split 264 (.split 48 (.split 80 (.split 160 (.split 192 (.split 6 (.pack [0, 2, 3]) (.pack [0, 1, 5, 7])) (.pack [0, 7, 9, 12, 1])) (.pack [0, 10, 13, 2, 5, 9])) (.split 65 (.split 68 (.pack [6, 9, 0, 1, 4]) (.pack [5, 7, 8, 9, 10, 0])) (.pack [0, 2, 7, 12, 15, 4, 13]))) (.pack [0, 13, 17, 18, 3, 4, 7, 12])) (.split 258 (.split 24 (.pack [12, 14, 0, 3, 4, 8, 17]) (.split 272 (.split 48 (.pack [10, 12, 14, 1, 3, 7]) (.pack [11, 0, 12, 16, 18, 3, 4])) .leaf)) .leaf)) (.split 6 (.split 264 (.split 20 (.pack [6, 7, 0, 3, 4, 10, 12]) (.pack [6, 7, 8, 9, 0, 3, 4, 23])) (.split 258 (.split 260 (.split 24 (.pack [4, 5, 0, 3, 6, 17]) (.pack [4, 13, 5, 6, 12, 0, 3])) .leaf) .leaf)) .leaf)) (.split 258 (.split 272 (.split 33 (.split 384 (.split 12 (.split 80 (.split 192 (.split 6 (.pack [0, 1, 3]) (.pack [0, 1, 3, 5])) (.pack [0, 5, 10, 12, 1])) (.pack [0, 4, 10, 14, 3, 11])) (.pack [2, 5, 6, 7, 8, 0, 20])) (.pack [2, 3, 20, 25, 0, 11, 12, 15])) (.split 288 (.split 48 (.split 129 (.pack [1, 0, 9, 10, 14, 18]) (.split 160 (.split 384 (.split 192 (.pack [1, 0, 9, 10]) (.split 65 (.split 12 (.pack [5, 8, 0]) (.pack [0, 3, 4, 5])) .leaf)) .leaf) .leaf)) (.pack [0, 2, 5, 17, 22, 13, 16, 20])) .leaf)) (.split 17 (.split 288 (.split 384 (.pack [2, 16, 21, 0, 10, 11, 18]) (.split 129 (.split 144 (.split 12 (.pack [8, 13, 0, 3, 9]) (.pack [0, 3, 4, 5, 6, 18])) .leaf) .leaf)) (.split 33 (.split 384 (.pack [1, 15, 21, 0, 9, 10, 16]) (.split 129 (.split 144 (.split 12 (.pack [8, 14, 0, 3, 9]) (.pack [0, 3, 4, 5, 6, 19])) .leaf) .leaf)) .leaf)) .leaf)) .leaf)) (.split 65 (.split 72 (.split 258 (.split 12 (.split 68 (.split 48 (.split 272 (.split 160 (.split 288 (.split 384 (.split 6 .leaf (.pack [0, 1])) (.pack [0, 4, 5])) (.pack [0, 5, 7, 2])) (.split 33 (.pack [4, 7, 0, 1]) (.pack [0, 1, 6, 9, 3]))) (.pack [0, 7, 11, 12, 1, 4])) (.split 33 (.pack [5, 10, 11, 0, 2, 9]) (.pack [0, 2, 3, 8, 13, 5, 12]))) (.pack [6, 8, 10, 11, 12, 0, 4, 14])) (.pack [5, 9, 10, 11, 12, 0, 4, 25, 27])) (.split 257 (.split 264 (.split 320 (.split 6 (.pack [2, 3, 0, 4, 9, 12]) (.pack [2, 4, 3, 5, 0, 16, 19])) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.split 33 (.split 40 (.split 66 (.split 258 (.pack [4, 7, 8, 0, 3, 13, 14, 18, 19]) (.split 257 (.split 264 (.split 6 (.pack [2, 4, 0, 6, 10, 14, 18]) (.split 12 (.split 18 (.split 130 (.split 80 (.split 192 (.split 144 (.split 68 .leaf (.pack [0, 1])) (.pack [0, 3, 4])) (.pack [0, 3, 5, 8])) (.pack [0, 2, 7, 9, 11])) (.pack [2, 3, 4, 0, 7, 11])) (.pack [2, 4, 5, 3, 0, 10, 14])) .leaf)) .leaf) .leaf)) (.split 65 (.split 72 (.split 96 (.split 258 (.split 6 (.pack [2, 3, 0, 4, 9, 12]) (.pack [2, 4, 3, 5, 0, 16, 17])) (.pack [0, 7, 11, 3, 8, 10, 16, 24])) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) (.split 6 (.split 10 (.split 33 (.split 65 (.split 257 (.split 20 (.split 132 (.split 24 (.split 136 (.split 34 (.split 258 (.pack [0, 3, 5, 8]) (.pack [0, 1, 2, 3, 8])) (.pack [0, 2, 3, 6, 9, 14])) (.pack [0, 11, 13, 14, 1, 5, 9])) (.split 9 (.split 40 (.split 80 (.pack [9, 0, 4, 7, 10]) (.split 72 (.split 272 (.pack [9, 2, 3, 5]) (.pack [9, 13, 1, 11, 14])) .leaf)) (.pack [10, 6, 11, 12, 13, 2, 5])) (.pack [0, 1, 12, 13, 14, 4, 7, 11]))) (.split 129 (.split 136 (.split 68 (.pack [0, 1, 5, 7, 16, 17]) (.pack [10, 9, 11, 0, 1, 6, 15])) (.split 12 (.split 192 (.pack [12, 14, 0, 1, 5, 7]) (.pack [8, 15, 13, 16, 0, 1, 5])) .leaf)) .leaf)) (.split 17 (.split 132 (.pack [7, 10, 0, 1, 5, 17, 23, 24]) (.split 129 (.split 144 (.split 12 (.split 68 (.split 34 (.pack [0, 3, 8, 13]) (.pack [0, 2, 3, 7, 10])) (.pack [6, 8, 7, 9, 0, 5])) (.pack [6, 8, 7, 9, 10, 0, 4])) .leaf) .leaf)) .leaf)) (.split 258 (.split 260 (.split 20 (.split 129 (.pack [1, 2, 5, 8, 10, 15, 21]) (.pack [0, 4, 2, 3, 5, 8, 13, 23])) (.split 17 (.split 132 (.split 384 (.pack [4, 6, 0, 1, 12, 17]) (.pack [1, 5, 7, 15, 19, 22, 2])) (.split 129 (.split 144 (.split 24 (.pack [4, 5, 0, 9, 14]) (.pack [3, 6, 9, 11, 1, 14])) .leaf) .leaf)) .leaf)) .leaf) .leaf)) (.split 66 (.split 257 (.split 20 (.split 129 (.split 80 (.split 24 (.split 18 (.pack [0, 2, 6, 11, 15]) (.pack [0, 1, 4, 8, 13, 17])) (.pack [0, 11, 12, 3, 6, 8, 21])) (.pack [1, 13, 19, 21, 4, 6, 10, 18])) (.pack [0, 4, 2, 3, 5, 8, 9, 14, 17])) (.split 17 (.split 132 (.split 192 (.split 24 (.pack [7, 0, 1, 4, 5, 17]) (.pack [5, 8, 11, 13, 0, 3, 21])) (.pack [1, 6, 9, 17, 23, 25, 2, 16])) (.split 129 (.split 144 (.split 12 (.pack [4, 0, 3, 10, 11, 18]) (.pack [4, 6, 5, 7, 8, 0, 3])) .leaf) .leaf)) .leaf)) (.split 258 (.split 260 (.split 17 (.split 129 (.split 48 (.pack [0, 1, 6, 11, 12, 14]) (.split 34 (.split 24 (.pack [10, 11, 0, 5, 9]) (.pack [7, 0, 8, 9, 15, 5])) (.split 18 (.split 160 (.split 24 (.pack [9, 0, 3, 7]) (.pack [7, 0, 8, 9, 5])) (.pack [0, 16, 8, 15, 3, 21])) .leaf))) (.pack [0, 2, 3, 1, 4, 6, 11, 17])) (.pack [0, 4, 5, 1, 2, 8, 11, 22, 29])) .leaf) .leaf)) .leaf)) (.split 34 (.split 36 (.split 65 (.split 257 (.split 20 (.split 129 (.pack [1, 2, 5, 8, 10, 13, 20]) (.pack [0, 4, 2, 3, 5, 9, 13, 24])) (.split 17 (.split 132 (.split 160 (.pack [4, 6, 0, 1, 11, 18]) (.pack [1, 5, 7, 12, 17, 20, 2])) (.split 129 (.split 144 (.split 24 (.pack [3, 5, 0, 9, 14]) (.pack [3, 6, 9, 11, 1, 14])) .leaf) .leaf)) .leaf)) (.split 258 (.split 260 (.split 288 (.split 17 (.split 129 (.pack [0, 4, 8, 11, 14]) (.pack [0, 2, 3, 1, 4, 15])) (.pack [0, 4, 5, 1, 2, 16, 24])) .leaf) .leaf) .leaf)) (.split 66 (.split 257 (.split 17 (.split 129 (.split 272 (.split 384 (.split 12 (.pack [0, 4, 8, 12]) (.split 20 (.pack [0, 1, 4, 11]) (.pack [0, 1, 2, 3, 13]))) (.split 130 (.split 136 (.pack [13, 0, 8, 9]) (.pack [12, 1, 9, 11, 3])) (.split 258 (.split 136 (.pack [13, 0, 8, 9]) (.pack [12, 1, 9, 11, 3])) .leaf))) (.split 258 (.split 24 (.pack [12, 13, 0, 7, 14]) (.pack [9, 0, 7, 8, 17, 5])) (.split 18 (.split 384 (.split 24 (.pack [11, 0, 7, 10]) (.pack [9, 0, 7, 8, 5])) (.pack [0, 18, 10, 17, 2, 19])) .leaf))) (.pack [0, 2, 3, 1, 4, 6, 12, 17])) (.pack [0, 4, 5, 1, 2, 8, 12, 20, 29])) (.split 258 (.split 260 (.split 288 (.split 17 (.split 129 (.pack [0, 4, 8, 11, 14]) (.pack [0, 2, 3, 4, 1, 5])) (.pack [0, 4, 5, 6, 1, 2, 18])) .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf)) (.split 9 (.split 33 (.split 66 (.split 257 (.split 20 (.split 132 (.split 40 (.split 264 (.split 80 (.split 192 (.split 18 (.pack [0, 2, 5]) (.split 34 (.pack [0, 2, 4]) (.pack [0, 1, 2, 4]))) (.pack [0, 7, 10, 12, 1])) (.split 65 (.split 72 (.split 96 (.pack [6, 0, 3]) (.pack [6, 4, 8, 10])) (.pack [6, 7, 8, 10, 2])) (.pack [0, 1, 8, 10, 12, 4]))) (.pack [2, 7, 11, 13, 0, 3, 8])) (.pack [2, 3, 8, 12, 15, 0, 11, 22])) (.split 129 (.split 40 (.pack [1, 6, 9, 0, 2, 18, 20]) (.pack [1, 2, 7, 11, 13, 16, 0, 23])) .leaf)) (.split 17 (.split 132 (.split 40 (.pack [1, 6, 8, 0, 2, 18, 20]) (.pack [1, 2, 7, 10, 16, 0, 23, 25])) (.split 129 (.split 144 (.split 40 (.pack [0, 5, 8, 1, 14, 19]) (.split 34 (.split 264 (.pack [2, 5, 11, 0, 16]) (.pack [0, 15, 3, 7, 14, 22])) .leaf)) .leaf) .leaf)) .leaf)) (.split 258 (.split 260 (.split 20 (.split 129 (.pack [1, 2, 6, 7, 10, 17, 22]) (.pack [0, 4, 2, 3, 5, 10, 13, 20])) (.split 17 (.split 132 (.pack [1, 2, 5, 7, 14, 17, 21]) (.split 129 (.split 144 (.split 40 (.pack [2, 4, 0, 9, 14]) (.pack [0, 3, 6, 12, 13, 20])) .leaf) .leaf)) .leaf)) .leaf) .leaf)) (.split 65 (.split 72 (.split 258 (.split 20 (.split 132 (.split 257 (.split 40 (.split 96 (.split 34 (.pack [0, 4, 5]) (.pack [0, 1, 2, 7])) (.pack [1, 4, 8, 12, 13])) (.pack [0, 4, 8, 10, 11, 7])) (.split 260 (.split 272 (.split 384 (.split 40 (.split 96 (.split 34 .leaf (.pack [0, 1])) (.pack [1, 3, 4])) (.pack [0, 4, 6, 7])) (.pack [0, 1, 10, 15, 6])) (.pack [0, 1, 2, 9, 15, 7])) .leaf)) (.split 129 (.split 260 (.split 40 (.pack [2, 4, 6, 0, 10]) (.pack [1, 5, 8, 9, 11, 12])) (.split 257 (.split 40 (.pack [1, 3, 6, 8, 11]) (.pack [0, 4, 8, 10, 12, 13])) .leaf)) .leaf)) (.pack [0, 1, 2, 5, 9, 13, 22, 24, 28])) (.pack [0, 7, 12, 1, 2, 6, 9, 13, 20, 29])) .leaf) .leaf)) (.split 34 (.split 36 (.split 65 (.split 257 (.split 20 (.split 132 (.split 48 (.split 160 (.split 72 (.split 264 (.split 258 (.pack [0, 2]) (.pack [0, 1, 2])) (.pack [0, 4, 6, 7])) (.pack [0, 1, 7, 10, 6])) (.pack [0, 1, 2, 10, 16, 7])) (.pack [0, 1, 2, 3, 9, 16, 8])) (.split 129 (.split 48 (.split 72 (.split 264 (.pack [3, 4, 0, 10]) (.pack [0, 4, 6, 8, 10])) (.pack [0, 1, 5, 7, 9, 16])) (.pack [0, 1, 2, 6, 8, 10, 17])) .leaf)) (.pack [0, 1, 4, 5, 9, 12, 19, 26, 28])) (.pack [0, 3, 7, 1, 2, 9, 21, 27, 30, 32])) (.split 66 (.split 257 (.split 20 (.split 129 (.pack [0, 2, 5, 8, 10, 19, 20]) (.pack [0, 3, 4, 1, 5, 11, 13, 22])) (.split 17 (.split 132 (.pack [0, 2, 5, 7, 14, 19, 21]) (.split 129 (.split 144 (.split 264 (.pack [2, 4, 0, 9, 14]) (.pack [0, 3, 6, 13, 15, 18])) .leaf) .leaf)) .leaf)) (.split 258 (.split 260 (.split 288 (.split 17 (.split 129 (.pack [0, 4, 8, 11, 14]) (.pack [0, 1, 2, 3, 4, 15])) (.pack [0, 2, 3, 4, 1, 16, 24])) .leaf) .leaf) .leaf)) .leaf)) .leaf) .leaf)) .leaf)) .leaf)))
private theorem certified : accepts outcomes tree 14 ∅ clauses = true := by decide +kernel
theorem enumerate (M : Finset ℕ) (size : M.card=14) (cover : Hits M clauses) : M ∈ outcomes := by
  simpa using sound outcomes tree _ ∅ M clauses certified size cover
#print axioms enumerate
end Tetrahedron.Link9Type1


/-! Soundness of explicit relabelling tables and their connection to link covers. -/
namespace Tetrahedron
open Finset
abbrev Rows := List (Finset ℕ × List (ℕ × ℕ))
def tableValid (n : ℕ) (build : Finset ℕ → Family) (targets : List Family) (rows : Rows) :=
  ∀ r∈rows, (∀ q∈r.2, q.1<n ∧ q.2<n) ∧ relabel (swaps r.2) (build r.1) ∈ targets

theorem read_table {n build targets rows} (h : tableValid n build targets rows) {M}
    (hm : M∈(rows : Rows).map Prod.fst) : ∃ T∈targets, isCopy n (build M) T := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact ⟨_,(h r hr).2,_,swaps_fix _ _ (h r hr).1,rfl⟩

def rootBuild (M : Finset ℕ) : Family := ((range 6).powersetCard 3).filter (fun t => code t ∉ M)

theorem root_cover (F : Family) (h : Valid (range 6) F) (sz : F.card=14) :
    ∃ M∈SixRoot.outcomes, rootBuild M=F := by
  let P := (range 6).powersetCard 3
  let M := (P \ F).image code
  have sub : F ⊆ P := fun t ht => mem_powersetCard.mpr (h.1 t ht)
  have size : M.card=6 := by
    rw [card_image_of_injective _ code_inj,card_sdiff_of_subset sub,sz,show P.card=20 by decide]
  have data : ∀ c ∈ SixRoot.clauses, ∃ K ∈ (range 6).powersetCard 4,
      ∀ t ∈ K.powersetCard 3, code t ∈ c := by decide +kernel
  apply Exists.intro M
  constructor
  · apply SixRoot.enumerate _ size
    intro c hc
    obtain ⟨K,hK,faces⟩ := data c hc
    obtain ⟨hs,ks⟩ := mem_powersetCard.mp hK
    obtain ⟨t,ht,out⟩ := not_subset.mp (h.2 K hs ks)
    have tp : t ∈ P := mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans hs,(mem_powersetCard.mp ht).2⟩
    exact ⟨_,mem_image_of_mem _ (mem_sdiff.mpr ⟨tp,out⟩),faces _ ht⟩
  · ext t
    change (t ∈ P.filter (fun p => code p ∉ M)) ↔ t ∈ F
    simp [M,code_inj.eq_iff]; exact ⟨fun z => z.2 z.1, fun ht => ⟨sub ht,fun _ => ht⟩⟩

theorem extension_table {n count budget oldCount : ℕ} {B F : Family}
    (h : Valid (range (n+1)) F) (size : F.card=count) (base : deleteAt F n=B)
    (bsize : B.card=oldCount) (ar : oldCount+n.choose 2=budget+count)
    {cs : List CoverProof.Clause} {good : List (Finset ℕ)}
    (checked : ∀ M : Finset ℕ, M.card=budget → CoverProof.Hits M cs → M∈good)
    (face : ∀ c∈cs, ∃ t∈B, ∀ p∈t.powersetCard 2, code p∈c)
    {targets : List Family} {rows : Rows} (eq : good=rows.map Prod.fst)
    (renames : tableValid (n+1) (addLink n B) targets rows) :
    ∃ T∈targets, isCopy (n+1) F T := by
  have z := link_size h
  rw [size,base,bsize,ar] at z
  obtain ⟨T,hT,equiv⟩ := read_table renames (eq ▸ checked (linkMask n F) (by omega) (link_hits h _ (base ▸ face)))
  have part := link_partition h
  rw [base] at part
  exact ⟨T,hT,part ▸ equiv⟩
end Tetrahedron


namespace Tetrahedron
def base6_0 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,2,4},{0,2,5},{0,3,4},{0,4,5},{1,2,3},{1,2,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{3,4,5}}
def classes6 : List Family := [base6_0]
def base7_0 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,2,4},{0,2,5},{0,3,4},{0,4,5},{0,4,6},{0,5,6},{1,2,3},{1,2,4},{1,2,6},{1,3,5},{1,3,6},{1,4,5},{2,3,4},{2,3,5},{2,4,6},{2,5,6},{3,4,5},{3,4,6},{3,5,6}}
def base7_1 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,2,4},{0,2,5},{0,3,4},{0,4,5},{0,4,6},{0,5,6},{1,2,3},{1,2,4},{1,2,6},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{2,3,4},{2,3,5},{2,5,6},{3,4,5},{3,4,6},{3,5,6}}
def base7_2 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,6},{0,4,5},{0,4,6},{1,2,3},{1,2,4},{1,2,6},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{2,3,4},{2,3,5},{2,5,6},{3,4,5},{3,5,6},{4,5,6}}
def base7_3 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,2,4},{0,2,5},{0,3,4},{0,4,5},{0,4,6},{1,2,3},{1,2,4},{1,2,6},{1,3,5},{1,3,6},{1,4,5},{1,5,6},{2,3,4},{2,3,5},{2,4,6},{2,5,6},{3,4,5},{3,4,6},{4,5,6}}
def classes7 : List Family := [base7_0,base7_1,base7_2,base7_3]
def base8_0 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,1,7},{0,2,4},{0,2,5},{0,2,7},{0,3,4},{0,4,5},{0,4,6},{0,4,7},{0,5,6},{0,5,7},{1,2,3},{1,2,4},{1,2,6},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,4,7},{1,6,7},{2,3,4},{2,3,5},{2,3,7},{2,4,6},{2,5,6},{2,6,7},{3,4,5},{3,4,6},{3,4,7},{3,5,6},{3,5,7},{4,6,7},{5,6,7}}
def base8_1 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,2,4},{0,2,5},{0,2,7},{0,3,4},{0,3,7},{0,4,5},{0,4,6},{0,5,6},{0,6,7},{1,2,3},{1,2,4},{1,2,6},{1,2,7},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,4,6},{2,4,7},{2,5,6},{2,5,7},{3,4,5},{3,4,6},{3,4,7},{3,5,6},{4,5,7},{4,6,7},{5,6,7}}
def base8_2 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,2,4},{0,2,5},{0,2,7},{0,3,4},{0,3,7},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,3},{1,2,4},{1,2,6},{1,2,7},{1,3,5},{1,3,6},{1,4,5},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,3,7},{2,4,6},{2,4,7},{2,5,6},{3,4,5},{3,4,6},{3,5,6},{3,5,7},{3,6,7},{4,5,7},{4,6,7}}
def base8_3 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,2,4},{0,2,5},{0,2,7},{0,3,4},{0,3,7},{0,4,5},{0,4,6},{0,5,6},{0,6,7},{1,2,3},{1,2,4},{1,2,6},{1,2,7},{1,3,5},{1,3,6},{1,4,5},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,3,7},{2,4,6},{2,4,7},{2,5,6},{2,5,7},{3,4,5},{3,4,6},{3,5,6},{3,6,7},{4,5,7},{4,6,7},{5,6,7}}
def base8_4 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,2,4},{0,2,5},{0,2,7},{0,3,4},{0,3,7},{0,4,5},{0,4,6},{0,5,6},{0,5,7},{0,6,7},{1,2,3},{1,2,4},{1,2,6},{1,2,7},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,5,7},{1,6,7},{2,3,4},{2,3,5},{2,3,7},{2,4,7},{2,5,6},{3,4,5},{3,4,6},{3,5,6},{3,5,7},{3,6,7},{4,5,7},{4,6,7}}
def base8_5 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,2,4},{0,2,5},{0,2,7},{0,3,4},{0,3,7},{0,4,5},{0,4,6},{0,5,7},{0,6,7},{1,2,3},{1,2,4},{1,2,6},{1,2,7},{1,3,5},{1,3,6},{1,4,5},{1,5,6},{1,5,7},{2,3,4},{2,3,5},{2,3,7},{2,4,6},{2,4,7},{2,5,6},{2,6,7},{3,4,5},{3,4,6},{3,5,7},{3,6,7},{4,5,6},{4,5,7},{5,6,7}}
def classes8 : List Family := [base8_0,base8_1,base8_2,base8_3,base8_4,base8_5]
def base9_0 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,1,7},{0,2,4},{0,2,5},{0,2,7},{0,2,8},{0,3,4},{0,3,8},{0,4,5},{0,4,6},{0,4,7},{0,5,6},{0,5,7},{0,6,8},{0,7,8},{1,2,3},{1,2,4},{1,2,6},{1,2,8},{1,3,5},{1,3,6},{1,3,7},{1,4,5},{1,4,7},{1,5,8},{1,6,7},{1,6,8},{1,7,8},{2,3,4},{2,3,5},{2,3,7},{2,3,8},{2,4,6},{2,4,8},{2,5,6},{2,5,8},{2,6,7},{3,4,5},{3,4,6},{3,4,7},{3,5,6},{3,5,7},{3,6,8},{3,7,8},{4,5,8},{4,6,7},{4,6,8},{4,7,8},{5,6,7},{5,6,8},{5,7,8}}
def base9_1 : Family := {{0,1,2},{0,1,3},{0,1,5},{0,1,6},{0,1,8},{0,2,4},{0,2,5},{0,2,7},{0,2,8},{0,3,4},{0,3,7},{0,4,5},{0,4,6},{0,4,8},{0,5,7},{0,5,8},{0,6,7},{0,7,8},{1,2,3},{1,2,4},{1,2,6},{1,2,7},{1,3,5},{1,3,6},{1,3,8},{1,4,5},{1,4,8},{1,5,6},{1,5,7},{1,6,8},{1,7,8},{2,3,4},{2,3,5},{2,3,7},{2,3,8},{2,4,6},{2,4,7},{2,5,6},{2,6,7},{2,6,8},{3,4,5},{3,4,6},{3,4,8},{3,5,7},{3,5,8},{3,6,7},{3,7,8},{4,5,6},{4,5,7},{4,6,8},{4,7,8},{5,6,7},{5,6,8},{6,7,8}}
def classes9 : List Family := [base9_0,base9_1]
def classes10 : List Family := []
end Tetrahedron


namespace Tetrahedron.SixRoot
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({7,11,28,44,49,50},[(1,3),(1,5),(4,1)]),({7,13,26,42,49,52},[(1,2),(1,3),(1,5),(4,1)]),({7,14,25,41,50,52},[(2,4)]),({7,19,28,41,42,52},[(1,3),(4,5)]),({7,21,26,41,44,50},[(1,2),(1,3),(4,5)]),({7,22,25,42,44,49},[(2,4),(3,2)]),({7,25,26,35,44,52},[(1,3)]),({7,25,28,37,42,50},[(1,2),(1,3)]),({7,26,28,38,41,49},[(2,4),(3,2),(3,5)]),({11,13,22,38,49,56},[(1,2),(1,5),(4,1)]),({11,14,21,37,50,56},[(2,3),(2,4)]),({11,19,28,37,38,56},[(1,3),(2,1),(4,5)]),({11,21,22,35,44,56},[(1,3),(2,1)]),({11,21,26,38,44,49},[(3,4)]),({11,21,28,38,41,50},[(1,2)]),({11,22,25,37,44,50},[(1,2),(4,5)]),({11,22,28,37,42,49},[(3,4),(3,5)]),({13,14,19,35,52,56},[(1,3),(2,1),(2,4)]),({13,19,22,37,42,56},[(2,3)]),({13,19,26,38,41,52},[]),({13,19,28,38,42,49},[(1,2),(3,4)]),({13,21,26,35,38,56},[(2,3),(4,5)]),({13,22,25,35,42,52},[(4,5)]),({13,22,26,35,44,49},[(1,2),(3,4),(3,5)]),({14,19,21,38,41,56},[(1,2),(1,5),(3,1),(4,3)]),({14,19,25,37,42,52},[(1,2),(3,5),(4,3)]),({14,19,28,37,41,50},[(3,5)]),({14,21,25,35,44,50},[(3,5),(4,3)]),({14,21,26,35,41,52},[(1,2),(3,5)]),({14,22,25,35,37,56},[(1,2),(1,5),(3,1)])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 6 rootBuild classes6 rows := by unfold tableValid; decide +kernel
theorem classifies : Classified 6 14 classes6 := by
  intro F h sz
  obtain ⟨M,hM,eq⟩ := root_cover F h sz
  obtain ⟨T,hT,orbit⟩ := read_table renames (listed ▸ hM)
  exact ⟨T,hT,eq ▸ orbit⟩
end Tetrahedron.SixRoot


namespace Tetrahedron.Link6Type0
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({3,5,6,24,40,48},[(2,5)]),({3,5,12,17,18,40},[(0,2),(1,0),(1,4),(3,5),(1,3)]),({3,6,17,24,34,36},[(0,4),(1,2),(1,0),(3,1),(3,5)]),({3,9,10,20,36,48},[(0,1),(0,5),(2,0),(3,4),(3,2)]),({3,10,17,18,24,36},[(0,2),(1,0),(3,5),(4,3)]),({3,10,17,20,36,48},[(0,4),(1,5),(2,0),(3,1)]),({3,10,20,24,36,48},[(0,1),(0,5),(2,0),(3,4),(3,2)]),({3,12,17,18,33,40},[(0,2),(1,0),(3,5),(4,3)]),({3,12,17,18,36,40},[(0,2),(1,0),(3,5),(4,3)]),({3,12,20,24,33,34},[]),({5,6,9,12,34,48},[(1,4)]),({5,9,12,18,33,40},[]),({5,9,12,18,34,48},[]),({5,9,12,20,34,48},[]),({5,10,12,18,24,33},[(0,5),(1,0),(2,4),(3,2)]),({5,10,17,20,34,40},[(1,4),(2,5)]),({5,10,18,24,33,36},[(0,5),(1,0),(2,1),(3,2),(4,3)]),({5,10,18,24,33,40},[(0,5),(1,0),(2,1),(3,2),(4,3)]),({6,9,17,24,34,36},[(0,1),(0,2),(3,4),(3,5)]),({6,9,18,20,33,40},[(2,5)]),({6,9,20,33,34,40},[(1,4),(2,5)]),({6,9,20,33,40,48},[(2,5)]),({6,9,20,34,36,48},[(0,1),(0,2),(3,4),(3,5)]),({6,10,12,17,33,48},[(1,4)]),({6,10,17,24,34,36},[(0,1),(0,2),(3,4),(3,5)])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 7 (addLink 6 base6_0) classes7 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 7) F) (size : F.card=23)
    (base : deleteAt F 6=base6_0) : ∃ T∈classes7, isCopy 7 F T := by
  apply extension_table (oldCount:=14) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link6Type0


namespace Tetrahedron.Link7Type0
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({3,10,17,18,24,33,40,68},[]),({3,10,17,18,24,36,68,96},[]),({3,12,17,18,33,40,68,72},[]),({5,10,18,24,33,40,65,68},[(0,3)]),({6,9,20,34,36,48,65,72},[])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 8 (addLink 7 base7_0) classes8 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 8) F) (size : F.card=36)
    (base : deleteAt F 7=base7_0) : ∃ T∈classes8, isCopy 8 F T := by
  apply extension_table (oldCount:=23) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link7Type0


namespace Tetrahedron.Link7Type1
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({3,6,10,17,18,24,36,96},[(2,6),(4,7)]),({3,6,17,24,34,36,66,96},[(0,6),(2,0),(3,2),(4,5),(4,7)]),({3,10,17,18,24,33,40,68},[(1,2),(3,7),(4,6)]),({3,10,17,18,24,36,66,96},[(4,7)]),({3,10,17,18,24,36,68,96},[]),({3,12,17,18,33,40,68,72},[(1,2),(3,7),(4,6)]),({5,10,18,24,33,40,65,68},[(0,7),(1,2),(3,0),(4,6)]),({6,9,17,24,34,36,66,96},[(0,1),(0,2),(3,4),(3,5),(6,7)]),({6,10,17,24,34,36,66,96},[(0,2),(3,6),(4,5),(4,7)])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 8 (addLink 7 base7_1) classes8 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 8) F) (size : F.card=36)
    (base : deleteAt F 7=base7_1) : ∃ T∈classes8, isCopy 8 F T := by
  apply extension_table (oldCount:=23) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link7Type1


namespace Tetrahedron.Link7Type2
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 8 (addLink 7 base7_2) classes8 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 8) F) (size : F.card=36)
    (base : deleteAt F 7=base7_2) : ∃ T∈classes8, isCopy 8 F T := by
  apply extension_table (oldCount:=23) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link7Type2


namespace Tetrahedron.Link7Type3
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({3,6,10,17,24,34,36,80},[(0,4),(1,2),(1,0),(3,7),(1,5),(1,3),(6,1)]),({3,6,17,20,34,36,48,72},[(0,6),(3,0),(5,7)]),({3,6,17,24,34,36,66,80},[(0,4),(1,2),(1,0),(3,1),(3,5),(6,7)]),({3,6,17,24,34,36,72,80},[(0,7),(1,2),(1,0),(3,1),(4,5),(4,3),(6,4)]),({3,9,10,20,36,48,66,80},[(0,1),(0,5),(2,0),(3,4),(3,2),(6,7)]),({3,10,17,18,24,36,66,80},[]),({3,10,17,18,24,36,68,96},[(0,2),(1,0),(3,7),(4,3),(5,4),(6,5)]),({3,10,17,20,24,36,48,66},[(0,4),(1,5),(2,0),(3,7),(1,3),(6,1)]),({3,10,17,20,36,48,66,72},[(0,7),(1,5),(2,0),(3,1),(4,2),(6,4)]),({3,10,17,20,36,48,66,80},[(0,4),(1,5),(2,0),(3,1),(6,7)]),({3,10,20,24,36,48,65,66},[(0,1),(0,5),(2,0),(3,7),(4,2),(4,3),(6,4)]),({3,10,20,24,36,48,66,80},[(0,1),(0,5),(2,0),(3,4),(3,2),(6,7)]),({3,12,17,18,36,40,66,80},[(0,2),(1,0),(3,5),(4,3),(6,7)]),({5,10,18,24,33,36,66,80},[(0,5),(1,0),(2,1),(3,2),(4,3),(6,7)]),({6,9,17,24,34,36,66,80},[(0,1),(0,2),(3,4),(3,5),(6,7)]),({6,9,20,34,36,48,65,72},[(0,1),(0,2),(3,4),(3,5),(6,7)]),({6,9,20,34,36,48,66,80},[(5,7)]),({6,10,17,24,34,36,65,80},[(0,1),(0,2),(3,7),(4,5),(4,3),(6,4)]),({6,10,17,24,34,36,66,80},[(0,1),(0,2),(3,4),(3,5),(6,7)]),({6,10,20,24,34,36,48,65},[(3,6),(5,7)])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 8 (addLink 7 base7_3) classes8 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 8) F) (size : F.card=36)
    (base : deleteAt F 7=base7_3) : ∃ T∈classes8, isCopy 8 F T := by
  apply extension_table (oldCount:=23) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link7Type3


namespace Tetrahedron.Link8Type0
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({3,10,17,18,24,33,40,68,132,192},[])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 9 (addLink 8 base8_0) classes9 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 9) F) (size : F.card=54)
    (base : deleteAt F 8=base8_0) : ∃ T∈classes9, isCopy 9 F T := by
  apply extension_table (oldCount:=36) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link8Type0


namespace Tetrahedron.Link8Type1
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 9 (addLink 8 base8_1) classes9 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 9) F) (size : F.card=54)
    (base : deleteAt F 8=base8_1) : ∃ T∈classes9, isCopy 9 F T := by
  apply extension_table (oldCount:=36) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link8Type1


namespace Tetrahedron.Link8Type2
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 9 (addLink 8 base8_2) classes9 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 9) F) (size : F.card=54)
    (base : deleteAt F 8=base8_2) : ∃ T∈classes9, isCopy 9 F T := by
  apply extension_table (oldCount:=36) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link8Type2


namespace Tetrahedron.Link8Type3
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({6,9,20,34,36,48,65,72,132,192},[(7,8)])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 9 (addLink 8 base8_3) classes9 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 9) F) (size : F.card=54)
    (base : deleteAt F 8=base8_3) : ∃ T∈classes9, isCopy 9 F T := by
  apply extension_table (oldCount:=36) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link8Type3


namespace Tetrahedron.Link8Type4
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 9 (addLink 8 base8_4) classes9 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 9) F) (size : F.card=54)
    (base : deleteAt F 8=base8_4) : ∃ T∈classes9, isCopy 9 F T := by
  apply extension_table (oldCount:=36) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link8Type4


namespace Tetrahedron.Link8Type5
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({6,9,20,34,36,48,65,72,132,160},[])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 9 (addLink 8 base8_5) classes9 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 9) F) (size : F.card=54)
    (base : deleteAt F 8=base8_5) : ∃ T∈classes9, isCopy 9 F T := by
  apply extension_table (oldCount:=36) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link8Type5


namespace Tetrahedron.Link9Type0
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 10 (addLink 9 base9_0) classes10 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 10) F) (size : F.card=76)
    (base : deleteAt F 9=base9_0) : ∃ T∈classes10, isCopy 10 F T := by
  apply extension_table (oldCount:=54) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link9Type0


namespace Tetrahedron.Link9Type1
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 10 (addLink 9 base9_1) classes10 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 10) F) (size : F.card=76)
    (base : deleteAt F 9=base9_1) : ∃ T∈classes10, isCopy 10 F T := by
  apply extension_table (oldCount:=54) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link9Type1


/-! The two candidates on nine vertices are attained and have different pair codegrees. -/
namespace Tetrahedron
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem deg_relabel (g : Equiv.Perm ℕ) (F : Family) (p : Finset ℕ) :
    deg (relabel g F) (p.map g.toEmbedding) = deg F p := by
  unfold deg relabel
  rw [filter_map,card_map]
  congr 1
  ext t; simp [Function.comp_def]

theorem distinct_nine : ¬ isCopy 9 base9_0 base9_1 := by
  rintro ⟨g,hg,eq⟩
  have witness : ∃ p∈(range 9).powersetCard 2, deg base9_0 p=4 := by decide +kernel
  have exclude : ∀ p∈(range 9).powersetCard 2, deg base9_1 p≠4 := by decide +kernel
  obtain ⟨p,hp,dp⟩ := witness
  have member : p.map g.toEmbedding ∈ (range 9).powersetCard 2 :=
    mem_powersetCard.mpr ⟨range_preserved hg ▸ map_subset_map.mpr (mem_powersetCard.mp hp).1,
      by simpa using (mem_powersetCard.mp hp).2⟩
  apply exclude _ member
  rw [←eq,deg_relabel,dp]

theorem nine_types_attained : ∀ T∈classes9, Valid (range 9) T ∧ T.card=54 := by
  intro T ht
  simp only [classes9,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> constructor
  all_goals first | decide +kernel | (constructor <;> decide +kernel)

#print axioms distinct_nine
end Tetrahedron


/-! Exact ten-vertex tetrahedron bound from a saturated deletion and verified classifications. -/
namespace Tetrahedron
open Finset
theorem classification7 : Classified 7 23 classes7 := by
  apply lift_class SixRoot.classifies six (by decide) (by decide)
  intro T hT
  simp only [classes6,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl
  · exact Link6Type0.extend
theorem classification8 : Classified 8 36 classes8 := by
  apply lift_class classification7 seven_bound (by decide) (by decide)
  intro T hT
  simp only [classes7,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact Link7Type0.extend
  · exact Link7Type1.extend
  · exact Link7Type2.extend
  · exact Link7Type3.extend
theorem classification9 : Classified 9 54 classes9 := by
  apply lift_class classification8 eight_bound (by decide) (by decide)
  intro T hT
  simp only [classes8,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Link8Type0.extend
  · exact Link8Type1.extend
  · exact Link8Type2.extend
  · exact Link8Type3.extend
  · exact Link8Type4.extend
  · exact Link8Type5.extend
theorem classification10 : Classified 10 76 classes10 := by
  apply lift_class classification9 nine_bound (by decide) (by decide)
  intro T hT
  simp only [classes9,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl
  · exact Link9Type0.extend
  · exact Link9Type1.extend

theorem mapped_valid {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {S : Finset X} {F : Finset (Finset X)} (h : Valid S F) (g : X ↪ Y) :
    Valid (S.map g) (F.map (mapEmbedding g).toEmbedding) := by
  constructor
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ht
    exact ⟨map_subset_map.mpr (h.1 p hp).1, by simpa using (h.1 p hp).2⟩
  · intro K ks sz full
    have member := mem_powersetCard.mpr ⟨ks,sz⟩
    rw [powersetCard_map] at member
    obtain ⟨p,hp,rfl⟩ := mem_map.mp member
    apply h.2 p (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hp).2
    apply (map_subset_map (f:=(mapEmbedding g).toEmbedding)).mp
    simpa [mapEmbedding_apply,powersetCard_map] using full

theorem ten_sharp_bound {V : Type*} [DecidableEq V] : Bound V 10 75 := by
  apply transport_bound
  intro F h
  let g := Fin.valEmbedding (n:=10)
  have whole : univ.map g = range 10 := by decide
  have h' := mapped_valid h g
  rw [whole] at h'
  have upper := ten_bound _ _ (card_range 10) h'
  simp only [card_map] at upper
  by_contra! bad
  have sz : (F.map (mapEmbedding g).toEmbedding).card=76 := by rw [card_map]; omega
  obtain ⟨T,impossible,_⟩ := classification10 _ h' sz
  exact List.not_mem_nil impossible
#print axioms classification9
#print axioms ten_sharp_bound
end Tetrahedron


/-! A sharp witness on ten vertices and the resulting density bound at larger orders. -/
namespace Tetrahedron
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem sharp_ten : (∀ F : Finset (Finset (Fin 10)), Valid univ F → F.card ≤ 75) ∧
    ∃ F : Finset (Finset (Fin 10)), Valid univ F ∧ F.card=75 :=
  ⟨fun F => ten_sharp_bound univ F (by decide), balancedFamily 10, by unfold Valid; decide +kernel, by decide +kernel⟩

theorem density_five_eighths {V : Type*} [DecidableEq V] {n : ℕ} (hn : 10 ≤ n) :
    Bound V n (5*n.choose 3/8) :=
  propagate_density (s:=10) (by decide) (by decide) ten_sharp_bound hn

#print axioms sharp_ten
#print axioms density_five_eighths
end Tetrahedron

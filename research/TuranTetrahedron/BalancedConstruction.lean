import TenVertex

/-! Sharpness of the balanced cyclic construction and necessary edit distance from a counterexample. -/


/-! The cyclic three-part construction is tetrahedron-free for arbitrary class sizes. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]

def pattern (c : V → Fin 3) (t : Finset V) : Prop :=
    (∀ i : Fin 3, (t.filter (fun x => c x=i)).card=1) ∨
    ∃ i : Fin 3, (t.filter (fun x => c x=i)).card=2 ∧ (t.filter (fun x => c x=i+1)).card=1
instance (c : V → Fin 3) (t : Finset V) : Decidable (pattern c t) := by unfold pattern; infer_instance

theorem color_obstruction (c : Fin 4 → Fin 3) :
    ∃ p ∈ (univ : Finset (Fin 4)).powersetCard 3, ¬ pattern c p := by
  revert c
  decide +kernel

theorem pattern_map {U : Type*} [DecidableEq U] (e : U ↪ V) (c : V → Fin 3) (p : Finset U) :
    pattern c (p.map e) ↔ pattern (c ∘ e) p := by simp [pattern,filter_map,Function.comp_def]

theorem valid_pattern {S : Finset V} {F : Finset (Finset V)} (c : V → Fin 3)
    (edges : ∀ t∈F, t⊆S ∧ t.card=3 ∧ pattern c t) : Valid S F := by
  refine ⟨fun t ht => ⟨(edges t ht).1,(edges t ht).2.1⟩,?_⟩
  intro K _ ks full
  let e := (K.equivFinOfCardEq ks).symm.toEmbedding.trans (Function.Embedding.subtype (·∈K))
  obtain ⟨p,hp,bad⟩ := color_obstruction (c ∘ e)
  have sub : p.map e ⊆ K := by
    intro x hx; obtain ⟨y,_,rfl⟩ := mem_map.mp hx; exact ((K.equivFinOfCardEq ks).symm y).property
  have size : (p.map e).card=3 := by rw [card_map]; exact (mem_powersetCard.mp hp).2
  exact bad ((pattern_map e c p).mp (edges _ (full (mem_powersetCard.mpr ⟨sub,size⟩))).2.2)

theorem cyclic_valid {n : ℕ} (c : Fin n → Fin 3) : Valid univ (cyclicFamily c) :=
  valid_pattern c fun t ht => ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp ht).1).2,(mem_filter.mp ht).2⟩
#print axioms cyclic_valid
end Tetrahedron

/-! An extremal-size candidate on every multiple of three vertices. -/
namespace Tetrahedron.Construction
open Finset
abbrev Index (n : ℕ) := (Fin 3 → Fin n) ⊕ (Fin 3 × {p : Finset (Fin n) // p.card=2} × Fin n)
def slices {n : ℕ} (a : Index n) (j : Fin 3) : Finset (Fin n) :=
  match a with
  | .inl f => {f j}
  | .inr (i,p,x) => if j=i then p.val else if j=i+1 then {x} else ∅

theorem next_ne (i : Fin 3) : i+1 ≠ i := by revert i; decide

def triple {n : ℕ} (a : Index n) : Finset (Fin 3 × Fin n) :=
  univ.filter (fun u => u.2 ∈ slices a u.1)

theorem triple_slice {n : ℕ} (a : Index n) (i : Fin 3) :
    ((triple a).filter (fun u => u.1=i)).card = (slices a i).card := by
  let emb : Fin n ↪ Fin 3 × Fin n := ⟨fun x => (i,x),fun x y h => congrArg Prod.snd h⟩
  have eq : (triple a).filter (fun u => u.1=i) = (slices a i).map emb := by
    ext ⟨j,x⟩
    simp only [mem_filter,triple,mem_univ,true_and,mem_map]
    constructor
    · rintro ⟨hx,rfl⟩; exact ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,h⟩
      change (i,y) = (j,x) at h
      cases h; exact ⟨hy,rfl⟩
  rw [eq,card_map]

theorem triple_spec {n : ℕ} (a : Index n) : (triple a).card=3 ∧ pattern Prod.fst (triple a) := by
  have size : (triple a).card = ∑ i : Fin 3, (slices a i).card := by
    rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (s:=triple a) (fun _ _ => mem_univ _)]
    simp_rw [triple_slice]
  unfold pattern
  simp_rw [triple_slice]
  rw [size]
  rcases a with f | ⟨i,p,x⟩
  · simp [slices]
  · refine ⟨?_,Or.inr ⟨i,by simp [slices,p.property],by simp [slices,next_ne]⟩⟩
    fin_cases i <;> simp [Fin.sum_univ_three,slices,p.property] <;> decide

theorem double_at {n : ℕ} (i j : Fin 3) (p : {s : Finset (Fin n) // s.card=2}) (x : Fin n) :
    (slices (.inr (i,p,x)) j).card = 2 ↔ j=i := by
  by_cases ji : j=i <;> simp [slices,ji,p.property] <;> split <;> simp

theorem triple_injective (n : ℕ) : Function.Injective (triple (n:=n)) := by
  intro a b eq
  have same (j : Fin 3) : slices a j = slices b j := by
    ext x
    have z := congrArg (fun s : Finset (Fin 3 × Fin n) => (j,x) ∈ s) eq
    simpa [triple] using z
  rcases a with f | ⟨i,p,x⟩ <;> rcases b with g | ⟨j,q,y⟩
  · congr 1; funext k; simpa [slices] using same k
  · have z := congrArg Finset.card (same j); simp [slices,q.property] at z
  · have z := congrArg Finset.card (same i); simp [slices,p.property] at z
  · have ji : i=j := (double_at j i q y).mp (by rw [←same i]; exact (double_at i i p x).mpr rfl)
    subst j
    have pe : p.val=q.val := by simpa [slices] using same i
    have xe : x=y := by simpa [slices,next_ne] using same (i+1)
    rw [Subtype.ext pe,xe]

def construction (n : ℕ) := (univ : Finset (Index n)).image triple

theorem construction_valid (n : ℕ) : Valid univ (construction n) := by
  apply valid_pattern Prod.fst
  intro t ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp ht
  exact ⟨subset_univ _,triple_spec a⟩

theorem construction_size (n : ℕ) : (construction n).card = n^3 + 3*(n.choose 2)*n := by
  rw [construction, card_image_of_injective _ (triple_injective _),card_univ]
  simp [Index,Fintype.card_fun,mul_assoc]

theorem attained (n : ℕ) :
    ∃ F : Finset (Finset (Fin (3*n))), Valid univ F ∧ 2*F.card=n^2*(5*n-3) := by
  let g := (finProdFinEquiv (m:=3) (n:=n)).toEmbedding
  refine ⟨(construction n).map (mapEmbedding g).toEmbedding,?_,?_⟩
  · have h := mapped_valid (construction_valid n) g
    simpa [g] using h
  · rw [card_map,construction_size]
    have c := Nat.choose_succ_right_eq n 1
    simp at c
    cases n with
    | zero => decide
    | succ n =>
      rw [show 5*(n+1)-3=5*n+2 by omega]
      simp at c
      nlinarith only [congrArg (fun k : ℕ => k*(n+1)) c]
#print axioms attained
end Tetrahedron.Construction


/-! Optimizing the cyclic construction over integer choices of the three class sizes. -/
namespace Tetrahedron.Construction
def twiceEdges (a b c : ℤ) := 2*a*b*c+a*(a-1)*b+b*(b-1)*c+c*(c-1)*a
private def gap (m x y : ℤ) := (18*m-9)*(x^2+x*y+y^2)+13*x^3+6*x^2*y+3*x*y^2+5*y^3

private theorem gap_positive {m x y : ℤ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (size : 6 ≤ 3*m+2*x+y) (sep : 0 < x+y) : 0 < gap m x y := by
  by_cases hm0 : m=0
  · subst m
    by_cases big : 3 ≤ x
    · obtain ⟨u,hu,eq⟩ : ∃ u : ℤ, 0 ≤ u ∧ x=u+3 := ⟨x-3,by omega,by ring⟩
      subst x; unfold gap; ring_nf; positivity
    by_cases by3 : 3 ≤ y
    · obtain ⟨v,hv,eq⟩ : ∃ v : ℤ, 0 ≤ v ∧ y=v+3 := ⟨y-3,by omega,by ring⟩
      subst y; unfold gap; ring_nf; positivity
    have eq : x=2 ∧ y=2 := by omega
    norm_num [gap,eq.1,eq.2]
  · have pos : 0 < 18*m-9 := by omega
    rcases lt_or_eq_of_le hx with hxp|eq
    · unfold gap; positivity
    · have hyp : 0 < y := by omega
      unfold gap; positivity

private theorem ordered_bound {m x y : ℤ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (size : 6 ≤ 3*m+2*x+y) (sep : 0 < x+y) :
    let s := 3*m+2*x+y
    27*twiceEdges (m+x+y) (m+x) m  <  s^2*(5*s-9) ∧
    27*twiceEdges (m+x) (m+x+y) m  <  s^2*(5*s-9) := by
  dsimp only
  have g := gap_positive hm hx hy size sep
  have more : 0 ≤ 27*x*y*(x+y) := by positivity
  unfold gap at g
  unfold twiceEdges
  constructor <;> nlinarith only [g,more]

private theorem minimum_last {a b c : ℤ} (hc : 0 ≤ c) (ca : c ≤ a) (cb : c ≤ b) (s : 6 ≤ a+b+c)
    (unbalanced : ¬(a=b ∧ b=c)) :
    27*twiceEdges a b c  <  (a+b+c)^2*(5*(a+b+c)-9) := by
  rcases le_total b a with ba|ab
  · have z := (ordered_bound (m:=c) (x:=b-c) (y:=a-b) hc (by omega) (by omega) (by omega) (by omega)).1
    convert z using 2 <;> ring
  · have z := (ordered_bound (m:=c) (x:=a-c) (y:=b-a) hc (by omega) (by omega) (by omega) (by omega)).2
    convert z using 2 <;> ring

theorem strict_when_unbalanced {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (s : 6 ≤ a+b+c)
    (unbalanced : ¬(a=b ∧ b=c)) :
    27*twiceEdges a b c  <  (a+b+c)^2*(5*(a+b+c)-9) := by
  by_cases ca : c ≤ a ∧ c ≤ b
  · exact minimum_last hc ca.1 ca.2 s unbalanced
  by_cases ab : a ≤ b
  · have z := minimum_last (a:=b) (b:=c) (c:=a) ha ab (by omega) (by omega) (by omega)
    unfold twiceEdges at *; nlinarith only [z]
  · have z := minimum_last (a:=c) (b:=a) (c:=b) hb (by omega) (by omega) (by omega) (by omega)
    unfold twiceEdges at *; nlinarith only [z]
#print axioms strict_when_unbalanced
end Tetrahedron.Construction


/-! Counting triples by their three color classes. -/
namespace Tetrahedron.Construction
open Finset
variable {n : ℕ}
def profile (c : Fin n → Fin 3) (t : Finset (Fin n)) (i : Fin 3) := t.filter (fun v => c v=i)
def box (c : Fin n → Fin 3) (k : Fin 3 → ℕ) :=
  Fintype.piFinset (fun i => (profile c univ i).powersetCard (k i))
def counts (i j : Fin 3) : ℕ := if j=i then 2 else if j=i+1 then 1 else 0
def choices (c : Fin n → Fin 3) :=
  box c (fun _ => 1) ∪ univ.biUnion (fun i => box c (counts i))

private theorem partition_size (c : Fin n → Fin 3) (t : Finset (Fin n)) :
    ∑ i : Fin 3, (profile c t i).card = t.card :=
  (card_eq_sum_card_fiberwise (f:=c) (t:=univ) (fun _ _ => mem_univ _)).symm

private theorem complete_counts (v : Fin 3 → ℕ) (i : Fin 3) (h : ∑ j, v j = 3)
    (two : v i=2) (one : v (i+1)=1) : ∀ j, v j=counts i j := by
  rw [Fin.sum_univ_three] at h
  intro j
  fin_cases i <;> fin_cases j <;> simp [counts] at * <;> omega

theorem card_profile_bound (c : Fin n → Fin 3) :
    let s := fun i => (profile c univ i).card
    (cyclicFamily c).card ≤ s 0*s 1*s 2 +
      (s 0).choose 2*s 1 + (s 1).choose 2*s 2 + (s 2).choose 2*s 0 := by
  dsimp only
  have inj : Function.Injective (profile c) := by
    intro t u eq; ext x
    have a := congrArg (fun f : Fin 3 → Finset (Fin n) => x ∈ f (c x)) eq
    simpa [profile] using a
  have subset : (cyclicFamily c).image (profile c) ⊆ choices c := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
    obtain ⟨tr,pat⟩ := mem_filter.mp ht
    have inBox {k : Fin 3 → ℕ} (h : ∀ i, (profile c t i).card = k i) : profile c t ∈ box c k :=
      Fintype.mem_piFinset.mpr (fun i => mem_powersetCard.mpr ⟨filter_subset_filter _ (subset_univ _),h i⟩)
    rcases pat with all | ⟨i,two,one⟩
    · exact mem_union_left _ (inBox all)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,inBox (complete_counts _ i
          ((partition_size c t).trans (mem_powersetCard.mp tr).2) two one)⟩)
  have h := (card_le_card subset).trans (card_union_le ..)
  rw [card_image_of_injective _ inj] at h
  have total := h.trans (Nat.add_le_add_left card_biUnion_le _)
  simpa [box,counts,Fintype.card_piFinset,Fin.prod_univ_three,Fin.sum_univ_three,
    Nat.add_assoc,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using total

theorem double_choose (a : ℕ) : 2*(a.choose 2 : ℤ)=(a:ℤ)*(a-1) := by
  cases a with
  | zero => decide
  | succ a =>
    have h := Nat.choose_succ_right_eq (a+1) 1
    simp only [Nat.choose_one_right,Nat.add_sub_cancel] at h
    have hh : (2:ℤ)*((a+1).choose 2 : ℤ) = ((a+1 : ℕ):ℤ)*(a:ℤ) := by
      exact_mod_cast (by rw [mul_comm]; exact h : 2*(a+1).choose 2 = (a+1)*a)
    push_cast at hh ⊢
    linarith


theorem cyclic_upper {k : ℕ} (hk : 2 ≤ k) (c : Fin (3*k) → Fin 3) :
    2*(cyclicFamily c).card ≤ k^2*(5*k-3) ∧
    (2*(cyclicFamily c).card = k^2*(5*k-3) →
      (profile c univ 0).card=k ∧ (profile c univ 1).card=k ∧ (profile c univ 2).card=k) := by
  let s (i : Fin 3) := (profile c univ i).card
  have sum : s 0+s 1+s 2=3*k := by simpa [s,Fin.sum_univ_three] using partition_size c univ
  have sumZ : (s 0 : ℤ)+s 1+s 2=3*k := by exact_mod_cast sum
  have bd := card_profile_bound c
  change (cyclicFamily c).card ≤ s 0*s 1*s 2 + (s 0).choose 2*s 1 + (s 1).choose 2*s 2 + (s 2).choose 2*s 0 at bd
  have cast : ((cyclicFamily c).card:ℤ) ≤ (s 0:ℤ)*s 1*s 2 + ((s 0).choose 2:ℤ)*s 1 +
      ((s 1).choose 2:ℤ)*s 2 + ((s 2).choose 2:ℤ)*s 0 := by exact_mod_cast bd
  have edgeBound : 2*((cyclicFamily c).card:ℤ) ≤ twiceEdges (s 0) (s 1) (s 2) := by
    unfold twiceEdges
    nlinarith only [cast,congrArg (fun z : ℤ => z*s 1) (double_choose (s 0)),
      congrArg (fun z : ℤ => z*s 2) (double_choose (s 1)),congrArg (fun z : ℤ => z*s 0) (double_choose (s 2))]
  have hk' : 3 ≤ 5*k := by omega
  by_cases equal : s 0=s 1 ∧ s 1=s 2
  · have z0 : s 0=k := by omega
    have z1 : s 1=k := by omega
    have z2 : s 2=k := by omega
    rw [z0,z1,z2] at edgeBound
    refine ⟨?_,fun _ => ⟨z0,z1,z2⟩⟩
    zify [hk']
    unfold twiceEdges at edgeBound
    nlinarith only [edgeBound]
  · have unbal : ¬ ((s 0:ℤ)=s 1 ∧ (s 1:ℤ)=s 2) := by exact_mod_cast equal
    have z := strict_when_unbalanced (a:=(s 0:ℤ)) (b:=(s 1:ℤ)) (c:=(s 2:ℤ))
      (by positivity) (by positivity) (by positivity) (by omega) unbal
    rw [sumZ] at z
    have strict : 2*(cyclicFamily c).card < k^2*(5*k-3) := by
      zify [hk']
      nlinarith only [edgeBound,z]
    exact ⟨strict.le,fun eq => (strict.ne eq).elim⟩

#print axioms cyclic_upper
end Tetrahedron.Construction


/-! One forbidden triple forces a whole color class worth of missing construction edges. -/
namespace Tetrahedron.Construction
open Finset
private theorem blocking_color (d : Fin 3 → Fin 3) (bad : ¬pattern d univ) :
    ∃ j : Fin 3, (∀ i, d i≠j) ∧
      ∀ p∈(univ : Finset (Fin 3)).powersetCard 2,
        pattern (fun o : Option (Fin 3) => o.elim j d) (insert none (p.map Function.Embedding.some)) := by
  revert bad d; decide +kernel

private theorem block_actual {n : ℕ} (c : Fin n → Fin 3) {t : Finset (Fin n)}
    (size : t.card=3) (bad : ¬pattern c t) :
    ∃ j : Fin 3, (∀ v∈t, c v≠j) ∧
      ∀ x, c x=j → ∀ p∈t.powersetCard 2, pattern c (insert x p) := by
  let e := (t.equivFinOfCardEq size).symm.toEmbedding.trans (Function.Embedding.subtype (·∈t))
  have rangeE : univ.map e = t := by
    ext y
    constructor
    · intro hy; obtain ⟨v,_,rfl⟩ := mem_map.mp hy; exact ((t.equivFinOfCardEq size).symm v).property
    · intro hy
      exact mem_map.mpr ⟨t.equivFinOfCardEq size ⟨y,hy⟩,mem_univ _,by simp [e]⟩
  have dBad : ¬pattern (c ∘ e) univ := by
    rw [←pattern_map,rangeE]; exact bad
  obtain ⟨j,absent,works⟩ := blocking_color _ dBad
  have missing (v) (hv : v∈t) : c v≠j := by
    rw [←rangeE] at hv; obtain ⟨i,_,rfl⟩ := mem_map.mp hv; exact absent i
  refine ⟨j,missing,?_⟩
  intro x cx p hp
  rw [←rangeE,powersetCard_map] at hp
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  have avoid (i : Fin 3) : x≠e i := by rintro rfl; exact absent i cx
  let g : Option (Fin 3) ↪ Fin n := ⟨fun o => o.elim x e,by
    intro a b h
    cases a with
    | none => cases b with
              | none => rfl
              | some b => exact (avoid b h).elim
    | some a => cases b with
                | none => exact (avoid a h.symm).elim
                | some b => exact congrArg some (e.injective h)⟩
  have col : c ∘ g = fun o : Option (Fin 3) => o.elim j (c ∘ e) := by
    funext o; cases o with | none => exact cx | some _ => rfl
  have same : (insert none (q.map Function.Embedding.some)).map g = insert x (q.map e) := by
    rw [map_insert,map_map]; rfl
  change pattern c (insert x (q.map e))
  rw [←same,pattern_map,col]
  exact works q hq

theorem distinct_deletion_witnesses {n : ℕ} (c : Fin n → Fin 3) {F : Finset (Finset (Fin n))}
    (h : Valid univ F) {t : Finset (Fin n)} (ht : t∈F) (outside : t∉cyclicFamily c) :
    ∃ j : Fin 3, ∃ f : profile c univ j → Finset (Fin n), Function.Injective f ∧
      ∀ x, f x ∈ ((cyclicFamily c \ F).filter (fun q => ((q.powersetCard 2).filter (· ⊆ t)).Nonempty)) ∧
        x.val ∈ f x ∧ f x ⊆ insert x.val t ∧ x.val ∉ t := by
  have size := (h.1 t ht).2
  have bad : ¬pattern c t := fun ok => outside (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,ok⟩)
  obtain ⟨j,absent,works⟩ := block_actual c size bad
  let P := profile c univ j
  let D := (cyclicFamily c \ F).filter (fun q => ((q.powersetCard 2).filter (· ⊆ t)).Nonempty)
  have witness (x : P) : ∃ q∈D, x.val∈q ∧ q⊆insert x.val t := by
    have col := (mem_filter.mp x.property).2
    have xt : x.val∉t := fun hx => absent _ hx col
    have ksize : (insert x.val t).card=4 := by rw [card_insert_of_notMem xt,size]
    obtain ⟨q,hq,out⟩ := not_subset.mp (h.2 _ (subset_univ _) ksize)
    obtain ⟨sub,qs⟩ := mem_powersetCard.mp hq
    have xq : x.val∈q := by
      by_contra no
      have eq := eq_of_subset_of_card_le (s:=q) (t:=t) (fun y hy =>
        (mem_insert.mp (sub hy)).resolve_left (fun z => no (z ▸ hy))) (by omega)
      exact out (eq ▸ ht)
    have pair : q.erase x.val ∈ t.powersetCard 2 := mem_powersetCard.mpr ⟨fun y hy =>
      (mem_insert.mp (sub (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy),
      by rw [card_erase_of_mem xq,qs]⟩
    have good := works x.val col _ pair
    rw [insert_erase xq] at good
    refine ⟨q,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,qs⟩,good⟩,out⟩,?_⟩,xq,sub⟩
    exact ⟨q.erase x.val,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _,(mem_powersetCard.mp pair).2⟩,(mem_powersetCard.mp pair).1⟩⟩
  classical
  choose f memF contains within using witness
  refine ⟨j,f,?_,fun x => ⟨memF x,contains x,within x,fun hx => absent _ hx (mem_filter.mp x.property).2⟩⟩
  intro x y eq
  apply Subtype.ext
  have inY := within y (eq ▸ contains x)
  exact (mem_insert.mp inY).resolve_right (fun hx => absent x.val hx (mem_filter.mp x.property).2)

theorem forced_pair_neighbors {n : ℕ} (c : Fin n → Fin 3) {F : Finset (Finset (Fin n))}
    (h : Valid univ F) {t : Finset (Fin n)} (ht : t∈F) (outside : t∉cyclicFamily c) :
    ∃ j : Fin 3, (profile c univ j).card ≤ ((cyclicFamily c \ F).filter (fun q => ((q.powersetCard 2).filter (· ⊆ t)).Nonempty)).card := by
  obtain ⟨j,f,inj,props⟩ := distinct_deletion_witnesses c h ht outside
  let D := (cyclicFamily c \ F).filter (fun q => ((q.powersetCard 2).filter (· ⊆ t)).Nonempty)
  let g : profile c univ j → D := fun x => ⟨f x,(props x).1⟩
  have ig : Function.Injective g := fun _ _ eq => inj (congrArg Subtype.val eq)
  exact ⟨j,by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g ig⟩
theorem forced_deletions {n : ℕ} (c : Fin n → Fin 3) {F : Finset (Finset (Fin n))}
    (h : Valid univ F) {t : Finset (Fin n)} (ht : t∈F) (outside : t∉cyclicFamily c) :
    ∃ j : Fin 3, (profile c univ j).card ≤ (cyclicFamily c \ F).card := by
  obtain ⟨j,lower⟩ := forced_pair_neighbors c h ht outside
  exact ⟨j,lower.trans (card_le_card (filter_subset _ _))⟩

/-- A counterexample would have to differ by at least 2k+1 triples from
every balanced cyclic construction on 3k vertices. -/
theorem distance_of_counterexample {k : ℕ} (hk : 2 ≤ k) (c : Fin (3*k) → Fin 3)
    (balanced : ∀ i, (profile c univ i).card=k) {F : Finset (Finset (Fin (3*k)))}
    (h : Valid univ F) (above : k^2*(5*k-3) < 2*F.card) :
    k ≤ (cyclicFamily c \ F).card ∧ k < (F \ cyclicFamily c).card ∧
      2*k < (F \ cyclicFamily c).card + (cyclicFamily c \ F).card := by
  let B := cyclicFamily c
  have upper := (cyclic_upper hk c).1
  have extra : B.card < F.card := by dsimp [B]; omega
  have outside : ¬ F⊆B := fun sub => extra.not_ge (card_le_card sub)
  obtain ⟨t,tf,tb⟩ := not_subset.mp outside
  obtain ⟨j,loss⟩ := forced_deletions c h tf tb
  rw [balanced] at loss
  have cntF := card_sdiff_add_card_inter F B
  have cntB := card_sdiff_add_card_inter B F
  rw [inter_comm B F] at cntB
  change k ≤ (B \ F).card at loss
  change k ≤ (B \ F).card ∧ k < (F \ B).card ∧ 2*k < (F \ B).card+(B \ F).card
  omega

#print axioms distance_of_counterexample
end Tetrahedron.Construction


/-! Once the eleven-vertex bound is known, deletion is sharp on twelve vertices. -/
namespace Tetrahedron
open Finset
theorem twelve_from_eleven {V : Type*} [DecidableEq V] (h : Bound V 11 102) :
    Bound V 12 136 := delete_bound h (by decide)

theorem witness_twelve : Valid univ (balancedFamily 12) ∧ (balancedFamily 12).card=136 :=
  ⟨cyclic_valid _,by decide +kernel⟩
#print axioms witness_twelve
end Tetrahedron

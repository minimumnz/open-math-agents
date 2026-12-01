import Mathlib



/-! Finite tetrahedron bounds by vertex deletion and integer averaging. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
def Valid (S : Finset V) (F : Finset (Finset V)) : Prop :=
  (∀ e ∈ F, e ⊆ S ∧ e.card = 3) ∧
  ∀ K ⊆ S, K.card = 4 → ¬ K.powersetCard 3 ⊆ F

def Bound (V : Type*) [DecidableEq V] (n b : ℕ) : Prop :=
  ∀ (S : Finset V) (F : Finset (Finset V)), S.card = n → Valid S F → F.card ≤ b

theorem four : Bound V 4 3 := by
  intro S F size h
  have hsub : F ⊆ S.powersetCard 3 := fun e he => mem_powersetCard.mpr (h.1 e he)
  have strict : F ⊂ S.powersetCard 3 := ssubset_iff_subset_not_subset.mpr ⟨hsub,h.2 S Subset.rfl size⟩
  have := card_lt_card strict
  rw [card_powersetCard,size] at this
  norm_num [Nat.choose] at this
  omega

theorem delete_bound {n b : ℕ} (h : Bound V n b) (hn : 3 ≤ n) :
    Bound V (n+1) ((n+1)*b/(n-2)) := by
  intro S F size valid
  have count := card_nsmul_le_card_nsmul (s:=F) (t:=S) (fun (e : Finset V) (x : V) => x ∉ e)
    (m:=(n-2 : ℕ)) (n:=(b : ℕ)) (by
      intro e he
      have eq : S.bipartiteAbove (fun (f : Finset V) (x : V) => x ∉ f) e = S \ e := by
        ext; simp
      rw [eq,card_sdiff_of_subset (valid.1 e he).1,size,(valid.1 e he).2]
      simp [show n+1-3 = n-2 by omega]) (by
      intro x hx
      apply h (S.erase x) _ (by rw [card_erase_of_mem hx,size]; omega)
      constructor
      · intro e he
        obtain ⟨hf,absent⟩ := mem_filter.mp he
        exact ⟨fun y hy => mem_erase.mpr ⟨fun eq => absent (eq ▸ hy), (valid.1 e hf).1 hy⟩,(valid.1 e hf).2⟩
      · intro K sub sz full
        exact valid.2 K (sub.trans (erase_subset _ _)) sz (fun e he => (mem_filter.mp (full he)).1))
  rw [Nat.le_div_iff_mul_le (by omega)]
  simpa [size] using count

theorem five : Bound V 5 7 := delete_bound (four (V:=V)) (by decide)
theorem six : Bound V 6 14 := delete_bound (five (V:=V)) (by decide)
#print axioms six
end Tetrahedron


/-! Pair codegrees and a finite upper bound for tetrahedron-free triple systems. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {F : Finset (Finset V)}

def completes (F : Finset (Finset V)) (p : Finset V) (x : V) := x ∉ p ∧ insert x p ∈ F
instance (p : Finset V) (x : V) : Decidable (completes F p x) := by unfold completes; infer_instance

theorem incident_eq (h : Valid S F) {p : Finset V} (hp : p.card=2) :
    (S.filter (completes F p)).card = (F.filter (p ⊆ ·)).card := by
  apply card_bij (fun x _ => insert x p)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2.2,subset_insert _ _⟩
  · intro x hx y hy eq
    have this : x ∈ insert y p := eq ▸ mem_insert_self x p
    exact (mem_insert.mp this).resolve_right (mem_filter.mp hx).2.1
  · intro e he
    obtain ⟨hf,sub⟩ := mem_filter.mp he
    have size : (e \ p).card = 1 := by rw [card_sdiff_of_subset sub,(h.1 e hf).2,hp]
    obtain ⟨x,hx⟩ := card_eq_one.mp size
    have xmem : x ∈ e ∧ x ∉ p := mem_sdiff.mp (hx ▸ mem_singleton_self x)
    have restore : insert x p = e := by
      ext y
      constructor
      · intro hy; rcases mem_insert.mp hy with rfl|hy; exact xmem.1; exact sub hy
      · intro hy
        by_cases yp : y ∈ p
        · exact mem_insert_of_mem yp
        · have yz := mem_sdiff.mpr ⟨hy,yp⟩
          rw [hx,mem_singleton] at yz
          simp [yz]
    exact ⟨x,mem_filter.mpr ⟨(h.1 e hf).1 xmem.1,xmem.2,restore ▸ hf⟩,restore⟩

theorem local_bound (h : Valid S F) {e : Finset V} (he : e ∈ F) {x : V} (hx : x ∈ S) :
    ((e.powersetCard 2).filter (fun p => completes F p x)).card ≤ if x ∈ e then 1 else 2 := by
  obtain ⟨es,size⟩ := h.1 e he
  split_ifs with xe
  · apply le_trans (card_le_card (t:={e.erase x}) ?_) (by simp)
    intro p hp
    obtain ⟨hp,ne,_⟩ := mem_filter.mp hp
    obtain ⟨sub,ps⟩ := mem_powersetCard.mp hp
    exact mem_singleton.mpr (eq_of_subset_of_card_le (fun y hy => mem_erase.mpr
      ⟨fun eq => ne (eq ▸ hy),sub hy⟩) (by rw [card_erase_of_mem xe,size,ps]))
  · by_contra! tooMany
    have all := eq_of_subset_of_card_le (filter_subset (fun p => completes F p x) (e.powersetCard 2))
      (by simp [card_powersetCard,size,Nat.choose]; omega)
    apply h.2 (insert x e) (insert_subset hx es) (by rw [card_insert_of_notMem xe,size])
    intro t ht
    obtain ⟨sub,ts⟩ := mem_powersetCard.mp ht
    by_cases xt : x ∈ t
    · have tp : t.erase x ∈ e.powersetCard 2 := mem_powersetCard.mpr ⟨fun y hy =>
        (mem_insert.mp (sub (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy),
        by rw [card_erase_of_mem xt,ts]⟩
      rw [←all] at tp
      simpa [insert_erase xt] using (mem_filter.mp tp).2.2
    · have te := eq_of_subset_of_card_le (s:=t) (t:=e) (fun y hy =>
        (mem_insert.mp (sub hy)).resolve_left (fun eq => xt (eq ▸ hy))) (by omega)
      exact te ▸ he
end Tetrahedron


/-! Finite de Caen bound in the finite-set representation of the desk problem. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {F : Finset (Finset V)}
def deg (F : Finset (Finset V)) (p : Finset V) := (F.filter (p ⊆ ·)).card

theorem weighted (h : Valid S F) (w : Finset V → ℕ) :
    ∑ p ∈ S.powersetCard 2, deg F p * w p = ∑ e ∈ F, ∑ p ∈ e.powersetCard 2, w p := by
  calc
    _ = ∑ p ∈ S.powersetCard 2, ∑ _e ∈ F.bipartiteAbove (fun p e => p ⊆ e) p, w p := by
      simp [deg,bipartiteAbove]
    _ = _ := by
      rw [sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (fun (p e : Finset V) => p ⊆ e) (fun p _ => w p)]
      apply sum_congr rfl
      intro e he
      have eq : (S.powersetCard 2).bipartiteBelow (fun p e => p ⊆ e) e = e.powersetCard 2 := by
        ext p
        simp only [bipartiteBelow,mem_filter,mem_powersetCard]
        exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨z.1.trans (h.1 e he).1,z.2⟩,z.1⟩⟩
      rw [eq]

theorem edge_sum (h : Valid S F) {e : Finset V} (he : e ∈ F) :
    ∑ p ∈ e.powersetCard 2, deg F p ≤ 2*S.card-3 := by
  obtain ⟨es,sz⟩ := h.1 e he
  calc
    _ = ∑ p ∈ e.powersetCard 2, (S.bipartiteAbove (completes F) p).card := by
      apply sum_congr rfl; intro p hp
      exact (incident_eq h (mem_powersetCard.mp hp).2).symm
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (completes F)
    _ ≤ ∑ x ∈ S, if x ∈ e then 1 else 2 := sum_le_sum fun x hx => local_bound h he hx
    _ = _ := by
      rw [sum_ite]
      have yes : S.filter (· ∈ e) = e := by ext x; simp; exact fun hx => es hx
      have no : S.filter (fun x => x ∉ e) = S \ e := by ext; simp
      simp [yes,no,card_sdiff_of_subset es,sz]
      have := card_le_card es
      omega

theorem pair_upper (h : Valid S F) : 9*F.card ≤ S.card.choose 2*(2*S.card-3) := by
  have linear : ∑ p ∈ S.powersetCard 2, deg F p = 3*F.card := by
    have z := weighted h (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,mul_one,card_powersetCard] at z
    rw [z]
    calc
      _ = ∑ _e ∈ F, 3 := sum_congr rfl fun e he => by rw [(h.1 e he).2]; decide
      _ = _ := by simp [mul_comm]
  have upper : ∑ p ∈ S.powersetCard 2, (deg F p)^2 ≤ F.card*(2*S.card-3) := by
    simp_rw [sq,weighted h]
    simpa using sum_le_sum (s:=F) (fun e he => edge_sum h he)
  have cs := sq_sum_le_card_mul_sum_sq (s:=S.powersetCard 2) (f:=deg F)
  rw [linear,card_powersetCard] at cs
  by_cases empty : F.card=0
  · simp [empty]
  have endbound := cs.trans (Nat.mul_le_mul_left _ upper)
  have prod : 9*F.card*F.card ≤ S.card.choose 2*(2*S.card-3)*F.card := by
    calc
      _ = (3*F.card)^2 := by ring
      _ ≤ _ := endbound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right prod (by omega)
#print axioms pair_upper
end Tetrahedron


/-! Exact extremal number on six vertices, including a sharpness witness. -/
namespace Tetrahedron
open Finset
def witness : Finset (Finset (Fin 6)) := {{0,1,2}, {0,1,3}, {0,2,4}, {0,2,5}, {0,3,4}, {0,3,5}, {0,4,5}, {1,2,4}, {1,2,5}, {1,3,4}, {1,3,5}, {1,4,5}, {2,3,4}, {2,3,5}}

theorem witness_size : witness.card = 14 := by decide

theorem witness_valid : Valid univ witness := by
  unfold Valid
  decide

theorem sharp_six : (∀ F : Finset (Finset (Fin 6)), Valid univ F → F.card ≤ 14) ∧
    ∃ F : Finset (Finset (Fin 6)), Valid univ F ∧ F.card = 14 :=
  ⟨fun F => six univ F (by decide), witness,witness_valid,witness_size⟩
#print axioms sharp_six
end Tetrahedron

/-! A certificate for finite covering problems with a total and a restricted budget. -/
namespace Tetrahedron
open Finset

def possible : ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | 0, _, _::_ => false
  | k+1, b, c::cs => c.any fun x =>
      (!(x < 64) || 0 < b) && possible k (if x < 64 then b-1 else b)
        (cs.filter fun q => !q.contains x)

theorem possible_of_cover (M : Finset ℕ) (k b : ℕ) (cs : List (List ℕ))
    (hk : M.card ≤ k) (hb : (M.filter (· < 64)).card ≤ b)
    (hc : ∀ c ∈ cs, ∃ x ∈ M, x ∈ c) : possible k b cs = true := by
  induction k generalizing M b cs with
  | zero =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨x,hx,_⟩ := hc c (by simp)
      have := card_pos.mpr ⟨x,hx⟩
      omega
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨x,hx,hc'⟩ := hc c (by simp)
      simp only [possible,List.any_eq_true,Bool.and_eq_true]
      refine ⟨x,hc',?_,ih (M.erase x) _ _ ?_ ?_ ?_⟩
      · by_cases lo : x<64
        · have pos : 0 < (M.filter (· < 64)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,lo⟩⟩
          simp [lo,show 0<b by omega]
        · simp [lo]
      · rw [card_erase_of_mem hx]; omega
      · have eq : (M.erase x).filter (· < 64) = (M.filter (· < 64)).erase x := by ext; simp; tauto
        rw [eq]
        split_ifs with lo
        · rw [card_erase_of_mem (mem_filter.mpr ⟨hx,lo⟩)]; omega
        · exact (card_le_card (erase_subset _ _)).trans hb
      · intro q hq
        obtain ⟨hq,skip⟩ := List.mem_filter.mp hq
        obtain ⟨y,hy,hyq⟩ := hc q (by simp [hq])
        refine ⟨y,mem_erase.mpr ⟨?_,hy⟩,hyq⟩
        rintro rfl
        simp [hyq] at skip
end Tetrahedron

/-! The 35 tetrahedron constraints, listed with the four three-element faces of each. -/
namespace Tetrahedron
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev V7 := Fin 7
def encode (t : Finset V7) : ℕ := ∑ i ∈ t, 2^i.val
def data7 : List (Finset V7 × List ℕ) := [
({0,1,2,3}, [7,11,13,14]),
({0,1,2,4}, [7,19,21,22]),
({0,1,2,5}, [7,35,37,38]),
({0,1,3,4}, [11,19,25,26]),
({0,1,3,5}, [11,35,41,42]),
({0,1,4,5}, [19,35,49,50]),
({0,2,3,4}, [13,21,25,28]),
({0,2,3,5}, [13,37,41,44]),
({0,2,4,5}, [21,37,49,52]),
({0,3,4,5}, [25,41,49,56]),
({1,2,3,4}, [14,22,26,28]),
({1,2,3,5}, [14,38,42,44]),
({1,2,4,5}, [22,38,50,52]),
({1,3,4,5}, [26,42,50,56]),
({2,3,4,5}, [28,44,52,56]),
({0,1,2,6}, [7,67,69,70]),
({0,1,3,6}, [11,67,73,74]),
({0,1,4,6}, [19,67,81,82]),
({0,1,5,6}, [35,67,97,98]),
({0,2,3,6}, [13,69,73,76]),
({0,2,4,6}, [21,69,81,84]),
({0,2,5,6}, [37,69,97,100]),
({0,3,4,6}, [25,73,81,88]),
({0,3,5,6}, [41,73,97,104]),
({0,4,5,6}, [49,81,97,112]),
({1,2,3,6}, [14,70,74,76]),
({1,2,4,6}, [22,70,82,84]),
({1,2,5,6}, [38,70,98,100]),
({1,3,4,6}, [26,74,82,88]),
({1,3,5,6}, [42,74,98,104]),
({1,4,5,6}, [50,82,98,112]),
({2,3,4,6}, [28,76,84,88]),
({2,3,5,6}, [44,76,100,104]),
({2,4,5,6}, [52,84,100,112]),
({3,4,5,6}, [56,88,104,112])]
theorem data_correct : ∀ a ∈ data7, a.1.card = 4 ∧
    ∀ t ∈ a.1.powersetCard 3, encode t ∈ a.2 := by decide

theorem low_code (t : Finset V7) : encode t < 64 ↔ (6:V7) ∉ t := by
  revert t; decide

theorem exhausted : possible 11 6 (data7.map Prod.snd) = false := by decide +kernel
#print axioms exhausted
end Tetrahedron

/-! Every hypothetical 24-edge family supplies a covering instance within both budgets. -/
namespace Tetrahedron
open Finset
abbrev triples7 := (univ : Finset V7).powersetCard 3

theorem budget_instance (F : Finset (Finset V7)) (h : Valid univ F)
    (many : 24 ≤ F.card) (base : 14 ≤ (F.filter fun t => 6 ∉ t).card) :
    possible 11 6 (data7.map Prod.snd) = true := by
  let M := triples7 \ F
  have sub : F ⊆ triples7 := fun t ht => mem_powersetCard.mpr ⟨subset_univ _,(h.1 t ht).2⟩
  apply possible_of_cover (M.image encode)
  · apply card_image_le.trans
    dsimp [M]; rw [card_sdiff_of_subset sub,show triples7.card=35 by decide]; omega
  · rw [filter_image]
    apply card_image_le.trans
    have eq : M.filter (fun t => encode t < 64) =
        (triples7.filter (fun t => 6 ∉ t)) \ (F.filter (fun t => 6 ∉ t)) := by
      ext t; simp [M,low_code]; tauto
    rw [eq,card_sdiff_of_subset (filter_subset_filter _ sub),
      show (triples7.filter (fun t => 6 ∉ t)).card=20 by decide]
    omega
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨sz,codes⟩ := data_correct a ha
    have absent := h.2 a.1 (subset_univ _) sz
    obtain ⟨t,ht,out⟩ := not_subset.mp absent
    have mt : t ∈ M := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ht).2⟩,out⟩
    exact ⟨encode t,mem_image_of_mem _ mt,codes t ht⟩

theorem heavy_deletion (F : Finset (Finset V7)) (h : Valid univ F) (many : 24 ≤ F.card) :
    ∃ x : V7, 14 ≤ (F.filter (fun t => x ∉ t)).card := by
  by_contra! small
  have count := card_nsmul_le_card_nsmul (s:=F) (t:=(univ : Finset V7))
    (fun (e : Finset V7) (x : V7) => x ∉ e) (m:=(4:ℕ)) (n:=(13:ℕ)) (by
      intro e he
      have eq : (univ : Finset V7).bipartiteAbove (fun (t : Finset V7) (x : V7) => x ∉ t) e = univ \ e := by ext; simp
      rw [eq,card_sdiff_of_subset (subset_univ _),(h.1 e he).2]; decide) (by
      intro x _; change (F.filter (fun t => x ∉ t)).card ≤ 13; have := small x; omega)
  simp at count
  omega

theorem rename_valid (F : Finset (Finset V7)) (h : Valid univ F) (g : Equiv.Perm V7) :
    Valid univ (F.map g.finsetCongr.toEmbedding) := by
  constructor
  · intro e he
    obtain ⟨t,ht,rfl⟩ := mem_map.mp he
    exact ⟨subset_univ _,by simpa using (h.1 t ht).2⟩
  · intro K _ size full
    apply h.2 (K.map g.symm.toEmbedding) (subset_univ _) (by simpa using size)
    intro t ht
    have mem : g.finsetCongr t ∈ K.powersetCard 3 := by
      rw [mem_powersetCard] at ht ⊢
      refine ⟨?_,by simpa using ht.2⟩
      have := (map_subset_map (f:=g.toEmbedding)).mpr ht.1
      simpa [map_map] using this
    have eq := full mem
    exact (mem_map.mp eq).elim fun s ⟨hs,he⟩ => g.finsetCongr.injective he ▸ hs

theorem seven_implies_cover (F : Finset (Finset V7)) (h : Valid univ F) (many : 24 ≤ F.card) :
    possible 11 6 (data7.map Prod.snd) = true := by
  obtain ⟨x,base⟩ := heavy_deletion F h many
  let g := Equiv.swap x (6:V7)
  apply budget_instance _ (rename_valid F h g) (by simpa using many)
  rw [filter_map,card_map]
  change 14 ≤ (F.filter fun t => 6 ∉ g.finsetCongr t).card
  suffices eq : (F.filter fun t => 6 ∉ g.finsetCongr t) = F.filter fun t => x ∉ t by rwa [eq]
  ext t
  have test : 6 ∈ g.finsetCongr t ↔ x ∈ t := by
    change 6 ∈ t.map g.toEmbedding ↔ x ∈ t
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,eq⟩
      have same : y=x := g.injective (eq.trans (Equiv.swap_apply_left x 6).symm)
      exact same ▸ hy
    · exact fun hx => ⟨x,hx,Equiv.swap_apply_left x 6⟩
  simp only [mem_filter,test]
end Tetrahedron

/-! Exact extremal number on seven vertices. -/
namespace Tetrahedron
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem seven_upper (F : Finset (Finset V7)) (h : Valid univ F) : F.card ≤ 23 := by
  by_contra! large
  have incompatible := seven_implies_cover F h large
  rw [exhausted] at incompatible
  contradiction

def witness7 : Finset (Finset V7) := {{0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,5}, {0,3,6}, {0,4,5}, {0,4,6}, {0,5,6}, {1,2,3}, {1,2,4}, {1,3,5}, {1,3,6}, {1,4,5}, {1,4,6}, {1,5,6}, {2,3,5}, {2,3,6}, {2,4,5}, {2,4,6}, {2,5,6}, {3,4,5}, {3,4,6}}
theorem sharp_seven : (∀ F : Finset (Finset V7), Valid univ F → F.card ≤ 23) ∧
    ∃ F : Finset (Finset V7), Valid univ F ∧ F.card = 23 :=
  ⟨seven_upper, witness7, by unfold Valid; decide, by decide⟩
#print axioms sharp_seven
end Tetrahedron

/-! The seven-vertex covering certificate propagates the sharp bound to eight and nine. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
theorem transport_bound {n b : ℕ}
    (hfin : ∀ F : Finset (Finset (Fin n)), Valid univ F → F.card ≤ b) : Bound V n b := by
  classical
  intro S F sz h
  let g := (S.equivFinOfCardEq sz).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have whole : univ.map g = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,_,rfl⟩ := mem_map.mp hy
      exact ((S.equivFinOfCardEq sz).symm x).property
    · intro hy
      refine mem_map.mpr ⟨S.equivFinOfCardEq sz ⟨y,hy⟩,mem_univ _,?_⟩
      simp [g]
  let P := ((univ : Finset (Fin n)).powersetCard 3).filter (fun t => t.map g ∈ F)
  have eq : P.map (mapEmbedding g).toEmbedding = F := by
    ext e
    constructor
    · intro he; obtain ⟨t,ht,rfl⟩ := mem_map.mp he; exact (mem_filter.mp ht).2
    · intro he
      have member := mem_powersetCard.mpr (h.1 e he)
      rw [←whole,powersetCard_map] at member
      obtain ⟨t,ht,rfl⟩ := mem_map.mp member
      exact mem_map.mpr ⟨t,mem_filter.mpr ⟨ht,he⟩,rfl⟩
  rw [←eq,card_map]
  apply hfin
  constructor
  · intro e he; exact mem_powersetCard.mp (mem_filter.mp he).1
  · intro K _ ks full
    apply h.2 (K.map g) (whole ▸ map_subset_map.mpr (subset_univ K)) (by simpa using ks)
    rw [powersetCard_map,←eq]
    exact map_subset_map.mpr full

theorem seven_bound : Bound V 7 23 := transport_bound seven_upper
theorem eight_bound : Bound V 8 36 := delete_bound (seven_bound (V:=V)) (by decide)
theorem nine_bound : Bound V 9 54 := delete_bound (eight_bound (V:=V)) (by decide)
#print axioms nine_bound
end Tetrahedron

/-! Cyclic three-part witnesses for the sharp eight- and nine-vertex bounds. -/
namespace Tetrahedron
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cyclicFamily {n : ℕ} (part : Fin n → Fin 3) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard 3).filter fun t =>
    (∀ i : Fin 3, (t.filter (fun v => part v = i)).card = 1) ∨
    ∃ i : Fin 3, (t.filter (fun v => part v = i)).card = 2 ∧
      (t.filter (fun v => part v = i+1)).card = 1

def balancedFamily (n : ℕ) := cyclicFamily (fun (v : Fin n) => (⟨v.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))

theorem sharp_eight : (∀ F : Finset (Finset (Fin 8)), Valid univ F → F.card ≤ 36) ∧
    ∃ F : Finset (Finset (Fin 8)), Valid univ F ∧ F.card = 36 :=
  ⟨fun F => eight_bound univ F (by decide), balancedFamily 8, by unfold Valid; decide +kernel, by decide +kernel⟩

theorem sharp_nine : (∀ F : Finset (Finset (Fin 9)), Valid univ F → F.card ≤ 54) ∧
    ∃ F : Finset (Finset (Fin 9)), Valid univ F ∧ F.card = 54 :=
  ⟨fun F => nine_bound univ F (by decide), balancedFamily 9, by unfold Valid; decide +kernel, by decide +kernel⟩

#print axioms sharp_eight
#print axioms sharp_nine
end Tetrahedron

/-! Vertex deletion propagates the nine-vertex density to every larger vertex set. -/
namespace Tetrahedron
variable {V : Type*} [DecidableEq V]

theorem propagate_density {s n p q : ℕ} (hs : 3 ≤ s) (hq : 0 < q)
    (base : Bound V s (p*s.choose 3/q)) (hn : s ≤ n) : Bound V n (p*n.choose 3/q) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | @succ n hn ih =>
    intro S F size valid
    have bound := delete_bound ih (le_trans hs hn) S F size valid
    have pos : 0 < n-2 := by omega
    have b := (Nat.le_div_iff_mul_le pos).mp bound
    have lhs := Nat.mul_le_mul_right q b
    have rhs := Nat.mul_le_mul_left (n+1) (Nat.div_mul_le_self (p*n.choose 3) q)
    have bin := Nat.choose_mul_succ_eq n 3
    rw [show n+1-3 = n-2 by omega] at bin
    apply (Nat.le_div_iff_mul_le hq).mpr
    apply Nat.le_of_mul_le_mul_right (a:=F.card*q) (b:=p*(n+1).choose 3) (c:=n-2) _ pos
    calc
      F.card*q*(n-2) = F.card*(n-2)*q := by ac_rfl
      _ ≤ _ := lhs
      _ = (n+1)*(p*n.choose 3/q*q) := by ac_rfl
      _ ≤ _ := rhs
      _ = p*(n.choose 3*(n+1)) := by ac_rfl
      _ = _ := by rw [bin]; ac_rfl

theorem nine_density {n : ℕ} (hn : 9 ≤ n) : Bound V n (9*n.choose 3/14) :=
  propagate_density (s:=9) (by decide) (by decide) nine_bound hn

#print axioms nine_density
end Tetrahedron

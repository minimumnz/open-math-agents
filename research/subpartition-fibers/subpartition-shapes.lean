import OMAStatements.S_oeis_a116473
open YoungDiagram OMA.S_oeis_a116473
namespace SubpartitionFibers

def shape (a b t : ℕ) : YoungDiagram where
  cells := ((Finset.range (t+1) ×ˢ Finset.range a).filter fun p =>
    (p.1=0 ∨ p.2<b) ∧ (p.1≤1 ∨ p.2=0))
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ hij hh
    change _ ∈ Finset.filter _ _ at hh ⊢
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hh ⊢
    have hi := hij.1
    have hj := hij.2
    dsimp at hi hj hh ⊢
    omega

theorem mem_shape (a b t i j : ℕ) : (i,j) ∈ shape a b t ↔
    i≤t ∧ j<a ∧ (i=0 ∨ j<b) ∧ (i≤1 ∨ j=0) := by
  change ((i,j) ∈ Finset.filter _ _) ↔ _
  simp [and_assoc]

theorem mono_shape {a b t A B T : ℕ} (ha : a≤A) (hb : b≤B) (ht : t≤T) :
    shape a b t ≤ shape A B T := by
  rintro ⟨i,j⟩ h
  rw [mem_shape] at h ⊢
  omega

theorem row0 (a b t : ℕ) : (shape a b t).rowLen 0=a := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen,mem_shape]
  simp

theorem row1 (a b t : ℕ) (hb : b≤a) (ht : 0<t) : (shape a b t).rowLen 1=b := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen,mem_shape]
  omega

theorem row1_empty (a : ℕ) : (shape a 0 0).rowLen 1=0 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen,mem_shape]
  omega

theorem height (a b t : ℕ) (ha : 0<a) (hb : 0<b) : (shape a b t).colLen 0=t+1 := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen,mem_shape]
  omega

theorem row_mono {μ ν : YoungDiagram} (h : μ≤ν) (i : ℕ) : μ.rowLen i ≤ ν.rowLen i := by
  by_contra! hh
  exact Nat.lt_irrefl _ (mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr hh)))

theorem col_mono {μ ν : YoungDiagram} (h : μ≤ν) : μ.colLen 0 ≤ ν.colLen 0 := by
  simpa only [rowLen_transpose] using row_mono (YoungDiagram.transpose_mono h) 0

abbrev Code (a b t : ℕ) := Fin (a+1) ⊕ (Σ j : Fin b, Fin (a-j.val) × Fin t)

def decode {a b t : ℕ} : Code a b t → YoungDiagram
  | .inl i => shape i 0 0
  | .inr ⟨j,i,h⟩ => shape (j.val+1+i.val) (j.val+1) (h.val+1)

theorem decode_le {a b t : ℕ} (e : Code a b t) : decode e ≤ shape a b t := by
  rcases e with i | ⟨j,i,h⟩
  · exact mono_shape (by omega) (Nat.zero_le _) (Nat.zero_le _)
  · exact mono_shape (by have := i.isLt; omega) (by have := j.isLt; omega) (by have := h.isLt; omega)

theorem decode_injective {a b t : ℕ} : Function.Injective (@decode a b t) := by
  rintro (i|⟨j,i,h⟩) (i'|⟨j',i',h'⟩) eq
  · have h := congrArg (fun μ : YoungDiagram => μ.rowLen 0) eq
    simp only [decode,row0] at h
    exact congrArg Sum.inl (Fin.ext h)
  · have h := congrArg (fun μ : YoungDiagram => μ.rowLen 1) eq
    simp [decode,row1_empty,row1] at h
  · have h := congrArg (fun μ : YoungDiagram => μ.rowLen 1) eq
    simp [decode,row1_empty,row1] at h
  · have e1 := congrArg (fun μ : YoungDiagram => μ.rowLen 1) eq
    have e0 := congrArg (fun μ : YoungDiagram => μ.rowLen 0) eq
    have eh := congrArg (fun μ : YoungDiagram => μ.colLen 0) eq
    simp [decode,row1] at e1
    have jj : j=j' := Fin.ext e1
    subst j'
    simp [decode,row0] at e0
    simp [decode,height] at eh
    have ii : i=i' := Fin.ext e0
    have hh : h=h' := Fin.ext eh
    subst i'; subst h'; rfl

theorem decode_surj {a b t : ℕ} (hb : 0<b) (hba : b≤a) (ht : 0<t)
    (μ : YoungDiagram) (hm : μ ≤ shape a b t) : ∃ e : Code a b t, decode e=μ := by
  have w := row_mono hm 0
  have s := row_mono hm 1
  have h := col_mono hm
  rw [row0] at w
  rw [row1 _ _ _ hba ht] at s
  rw [height _ _ _ (hb.trans_le hba) hb] at h
  have sw := μ.rowLen_anti 0 1 (by decide)
  by_cases hn : μ.rowLen 1=0
  · refine ⟨.inl ⟨μ.rowLen 0,by omega⟩,?_⟩
    apply SetLike.ext
    rintro ⟨i,j⟩
    change (i,j) ∈ shape _ _ _ ↔ _
    rw [mem_shape]
    constructor
    · rintro ⟨hz,hj,_⟩
      change j<μ.rowLen 0 at hj
      have : i=0 := by omega
      subst i
      exact mem_iff_lt_rowLen.mpr hj
    · intro hp
      have hj := mem_iff_lt_rowLen.mp hp
      have hi : i=0 := by
        by_contra! hi
        have := μ.rowLen_anti 1 i (by omega)
        omega
      subst i
      simp [hj]
  · have hpos : 1 < μ.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn))
    let j : Fin b := ⟨μ.rowLen 1-1,by omega⟩
    let i : Fin (a-j.val) := ⟨μ.rowLen 0-μ.rowLen 1,by dsimp [j]; omega⟩
    let h' : Fin t := ⟨μ.colLen 0-2,by omega⟩
    refine ⟨.inr ⟨j,i,h'⟩,?_⟩
    have e0 : j.val+1+i.val=μ.rowLen 0 := by dsimp [j,i]; omega
    have e1 : j.val+1=μ.rowLen 1 := by dsimp [j]; omega
    have ec : h'.val+1=μ.colLen 0-1 := by dsimp [h']; omega
    change shape _ _ _ = μ
    rw [e0,e1,ec]
    apply SetLike.ext
    rintro ⟨r,c⟩
    rw [mem_shape]
    constructor
    · rintro ⟨hr,hc,hb',hr'⟩
      rcases hb' with rfl | hc1
      · exact mem_iff_lt_rowLen.mpr hc
      rcases hr' with hr1 | rfl
      · exact mem_iff_lt_rowLen.mpr (hc1.trans_le (μ.rowLen_anti r 1 hr1))
      · exact mem_iff_lt_colLen.mpr (by omega)
    · intro hp
      have hc0 := mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) (le_refl _) hp)
      have hr0 := mem_iff_lt_colLen.mp (μ.up_left_mem (le_refl _) (Nat.zero_le _) hp)
      have hshape := (mem_shape a b t r c).mp (hm hp)
      refine ⟨by omega,hc0,?_,hshape.2.2.2⟩
      by_cases er : r=0
      · exact Or.inl er
      · exact Or.inr (mem_iff_lt_rowLen.mp (μ.up_left_mem (by omega : 1≤r) (le_refl _) hp))

theorem sum_triangle (a b : ℕ) (hb : b≤a) :
    2*(∑ j : Fin b, (a-j.val))+b*(b+1)=2*b*(a+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    have e := ih (by omega)
    nlinarith [Nat.sub_add_cancel (by omega : b≤a)]

theorem count_shape (a b t : ℕ) (hb : 0<b) (hba : b≤a) (ht : 0<t) :
    2*numSub (shape a b t)+t*b*(b+1)=2*(a+1)*(1+t*b) := by
  classical
  let f (e : Code a b t) : {μ : YoungDiagram // μ ≤ shape a b t} := ⟨decode e,decode_le e⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact decode_injective (congrArg Subtype.val h)
    · rintro ⟨μ,hm⟩
      obtain ⟨e,he⟩ := decode_surj hb hba ht μ hm
      exact ⟨e,Subtype.ext he⟩
  have eq := Nat.card_congr (Equiv.ofBijective f hf)
  change Nat.card (Code a b t) = Nat.card {μ : YoungDiagram // μ∈{μ | μ ≤ shape a b t}} at eq
  rw [Nat.card_coe_set_eq] at eq
  change Nat.card (Code a b t)=numSub (shape a b t) at eq
  rw [← eq,Nat.card_eq_fintype_card]
  simp only [Code,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Fintype.card_prod,
    ← Finset.sum_mul]
  have h := congrArg (fun z : ℕ => z*t) (sum_triangle a b hba)
  nlinarith only [h]
end SubpartitionFibers

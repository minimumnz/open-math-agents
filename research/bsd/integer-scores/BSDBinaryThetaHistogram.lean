import BSDBinaryRepresentations

/-! Certify all binary quadratic representation counts up to a given bound
by visiting the enclosing box of lattice points once. -/
namespace BSDBinaryThetaHistogram
open BSDBinaryTheta BSDBinaryRepresentations

def entry (a : Array ℤ) (n : ℕ) := a[n]?.getD 0

private def bump (a : Array ℤ) (k : ℕ) := a.setIfInBounds k (entry a k+1)

private def counts (keys : List ℕ) (a : Array ℤ) := keys.foldl bump a

private theorem counts_entry (keys : List ℕ) (a : Array ℤ) (n : ℕ) (h : n<a.size) :
    entry (counts keys a) n=entry a n+keys.count n := by
  induction keys generalizing a with
  | nil => simp [counts]
  | cons k keys ih =>
    change entry (counts keys (bump a k)) n=_
    rw [ih _ (by simpa [bump] using h)]
    by_cases e : k=n
    · subst k; simp [bump,entry,h]; omega
    · simp [bump,entry,e]

private def coords (m : ℕ) := (List.range (2*m+1)).map fun (i : ℕ) ↦ (i:ℤ)-m

private theorem coords_nodup (m : ℕ) : (coords m).Nodup :=
  by
  unfold coords
  apply List.Nodup.map _ List.nodup_range
  intro x y eq
  dsimp at eq
  omega

private theorem mem_coords (m : ℕ) (x : ℤ) : x∈coords m ↔ -(m:ℤ)≤x ∧ x ≤ m := by
  simp only [coords,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨h1,h2⟩; exact ⟨(x+m).toNat,by omega,by omega⟩

private def box (m : ℕ) := (coords m).product (coords m)
private def key (F : Form) (xy : ℤ × ℤ) := (value F xy).toNat

def histogram (F : Form) (b : ℕ) :=
  counts ((box (2*b).sqrt).map (key F)) (Array.replicate (b+1) 0)

theorem correct (F : Form) (red : Reduced F) (b n : ℕ) (hn : n≤b) :
    entry (histogram F b) n=(rep F n:ℤ) := by
  let xs := box (2*b).sqrt
  have nodup : xs.Nodup := (coords_nodup _).product (coords_nodup _)
  have ne (p : ℤ × ℤ) : 0≤value F p := by
    have h := coercive F red p
    nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  have same : (xs.filter (fun x ↦ decide (key F x=n))).toFinset=shell F n := by
    ext ⟨x,y⟩
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_shell F red]
    constructor
    · rintro ⟨_,e⟩; dsimp [key] at e; have := ne (x,y); omega
    · intro e
      have mem := (mem_shell F red n (x,y)).mpr e
      simp only [shell,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at mem
      have le : (2*n).sqrt≤(2*b).sqrt := Nat.sqrt_le_sqrt (by omega)
      change (x,y)∈(coords (2*b).sqrt).product (coords (2*b).sqrt) ∧ _
      constructor
      · apply List.mem_product.mpr
        rw [mem_coords,mem_coords]
        omega
      · dsimp [key]; omega
  change entry (counts (xs.map (key F)) _) n=_
  rw [counts_entry _ _ _ (by simpa using Nat.lt_succ_of_le hn)]
  simp only [entry,Array.getElem?_replicate,if_pos (Nat.lt_succ_of_le hn),Option.getD_some,zero_add]
  unfold rep; rw [←same,List.toFinset_card_of_nodup (nodup.filter _)]
  congr 1
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  have pred : (fun a ↦ key F a == n)=(fun a ↦ decide (key F a=n)) := by
    funext a
    by_cases e : key F a=n <;> simp [e]
  simp only [Function.comp_def,pred]

end BSDBinaryThetaHistogram

import BSDPureCubicClassGroup

/-! Unit square classes in the pure cubic field. -/
namespace BSDPureCubicUnits
open BSDPureCubicField BSDPureCubicIntegers NumberField NumberField.InfinitePlace
open scoped NumberField
noncomputable section

theorem signature : nrRealPlaces K=1 ∧ nrComplexPlaces K=1 := by
  classical
  have sub : Subsingleton {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} := by
    constructor
    intro φ ψ
    have rootval (f : K →+* ℝ) : (f α)^3=2 := by simpa only [map_pow,map_ofNat] using congrArg f cube
    have he : φ.2.embedding α=ψ.2.embedding α :=
      (show Odd 3 by decide).pow_injective ((rootval _).trans (rootval _).symm)
    have hc := congrArg (fun x : ℝ ↦ (x:ℂ)) he
    simp only [ComplexEmbedding.IsReal.coe_embedding_apply] at hc
    apply Subtype.ext
    apply RingHom.ext
    intro z
    obtain ⟨a,b,c,rfl⟩ := coords z
    simp [elt,hc]
  have h : nrRealPlaces K≤1 := by rw [←card_real_embeddings]; exact Fintype.card_le_one_iff_subsingleton.mpr sub
  have H := card_add_two_mul_card_eq_rank K
  rw [BSDPureCubicClassGroup.degree] at H
  omega

theorem unit_rank : NumberField.Units.rank K=1 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,signature.1,signature.2]

def epsilon : Rˣ where
  val := root-1
  inv := root^2+root+1
  val_inv := by linear_combination root_cube
  inv_val := by linear_combination root_cube

theorem epsilon_nonsquare (v : R) : (epsilon:R)≠v^2 ∧ (epsilon:R)≠ -(v^2) := by
  obtain ⟨a,b,c,rfl⟩ := coordinates v
  have e : (epsilon:R)=element (-1) 1 0 := by change root-1=_; simp [element]; ring
  rw [e,pow_two,product]
  have neg (a b c : ℤ) : -element a b c=element (-a) (-b) (-c) := by simp [element]; ring
  rw [neg]
  constructor <;> intro h <;> have he := (unique h).2.1 <;> ring_nf at he <;> omega

private theorem raw : ∃ g : Rˣ, ∀ u : Rˣ, ∃ s v : Rˣ, (s=1 ∨ s= -1) ∧
    (u=s*v^2 ∨ u=s*g*v^2) := by
  classical
  have hr := unit_rank
  let i : Fin (NumberField.Units.rank K) := ⟨0,by omega⟩
  let g := NumberField.Units.fundSystem K i
  refine ⟨g,?_⟩
  intro u
  obtain ⟨⟨ζ,e⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  have hprod : (∏ j, NumberField.Units.fundSystem K j ^ e j)=g ^ e i :=
    Finset.prod_eq_single i (fun j _ hj ↦ (hj (Fin.ext (by dsimp [i]; have := j.isLt; omega))).elim)
      (fun h ↦ (h (Finset.mem_univ i)).elim)
  change u=ζ.val*∏ j, NumberField.Units.fundSystem K j ^ e j at he
  rw [hprod] at he
  refine ⟨ζ.val,g^(e i/2),NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank
    (by rw [BSDPureCubicClassGroup.degree]; decide) ζ,?_⟩
  have split : e i=2*(e i/2) ∨ e i=1+2*(e i/2) := by omega
  rcases split with hh|hh
  · left; conv_lhs => rw [he,hh,mul_comm (2:ℤ),zpow_mul]; simp
  · right; conv_lhs => rw [he,hh,zpow_add,mul_comm (2:ℤ),zpow_mul]
    simp [mul_assoc]

theorem square_classes (u : Rˣ) : ∃ s v : Rˣ, (s=1 ∨ s= -1) ∧
    (u=s*v^2 ∨ u=s*epsilon*v^2) := by
  obtain ⟨g,hg⟩ := raw
  obtain ⟨a,w,hs,he⟩ := hg epsilon
  rcases he with he|he
  · rcases hs with rfl|rfl <;> have hv := congrArg (fun t : Rˣ ↦ (t:R)) he
    · exact False.elim ((epsilon_nonsquare w).1 (by simpa using hv))
    · exact False.elim ((epsilon_nonsquare w).2 (by simpa using hv))
  obtain ⟨s,v,hs',hu⟩ := hg u
  rcases hu with hu|hu
  · exact ⟨s,v,hs',Or.inl hu⟩
  have hsign : s/a=1 ∨ s/a= -1 := by rcases hs with rfl|rfl <;> rcases hs' with rfl|rfl <;> simp
  exact ⟨s/a,v/w,hsign,Or.inr (by rw [hu,he,div_pow]; rcases hs with rfl|rfl <;> simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm])⟩

end
end BSDPureCubicUnits

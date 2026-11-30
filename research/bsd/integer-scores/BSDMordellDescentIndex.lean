import BSDMordellTripling

/-! The rational rank of a Mordell curve from the indices of the two isogenies.
The group identity includes the kernel terms at rational three-torsion. -/
namespace BSDMordellDescentIndex
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellThreeIsogeny BSDMordellCubicLift
noncomputable section

/-- For a composite equal to multiplication by n, the two cokernel indices
determine the free rank after accounting for the two rational kernels. -/
theorem index_product {A B : Type*} [AddCommGroup A] [AddCommGroup B] [IsAddFG A]
    (f : A →+ B) (g : B →+ A) {n : ℕ} (hn : n≠0) (comp : g.comp f=nsmulAddMonoidHom n) :
    f.range.index*g.range.index=n^Module.finrank ℤ A*Nat.card f.ker*Nat.card g.ker := by
  let T := (g.comp f).ker
  let C := f.range.addSubgroupOf g.ker
  let k : T →+ C :=
    { toFun := fun x ↦ ⟨⟨f x,x.property⟩,⟨x,rfl⟩⟩
      map_zero' := by ext; exact map_zero f
      map_add' := fun x y ↦ by ext; exact map_add f _ _ }
  have surj : Function.Surjective k := by
    rintro ⟨⟨v,hv⟩,w,hw⟩
    exact ⟨⟨w,by change g (f w)=0; rw [hw]; exact hv⟩,Subtype.ext (Subtype.ext hw)⟩
  let e : k.ker ≃ f.ker :=
    { toFun := fun x ↦ ⟨x.val.val,congrArg (fun y : C ↦ (y.val.val:B)) x.property⟩
      invFun := fun x ↦ ⟨⟨x.val,by change g (f x)=0; rw [show f x=0 from x.property,map_zero]⟩,Subtype.ext (Subtype.ext x.property)⟩
      left_inv := fun x ↦ by rfl
      right_inv := fun x ↦ by rfl }
  have cardT : Nat.card T=Nat.card f.ker*Nat.card C := by
    rw [← k.ker.card_mul_index,AddSubgroup.index_ker,Nat.card_congr e,AddMonoidHom.range_eq_top.mpr surj]
    simp
  have cardG : f.range.relIndex g.ker*Nat.card C=Nat.card g.ker := C.index_mul_card
  have idx := AddSubgroup.index_range_nsmul_of_fg A hn
  rw [←comp,AddMonoidHom.range_comp,AddSubgroup.index_map] at idx
  change _=n^Module.finrank ℤ A*Nat.card T at idx
  have tower := AddSubgroup.relIndex_mul_index (le_sup_left : f.range≤f.range⊔g.ker)
  rw [AddSubgroup.relIndex_sup_left] at tower
  calc
    _ = f.range.relIndex g.ker*((f.range⊔g.ker).index*g.range.index) := by rw [←tower]; ring
    _ = _ := by rw [idx,cardT,←cardG]; ring

theorem mordell_index {b : ℚ} (hb : b≠0) [(curve (-27*b)).IsElliptic] :
    (hom b hb).range.index*(dualHom b hb).range.index =
      3^Module.finrank ℤ (curve b).toAffine.Point*Nat.card (hom b hb).ker*Nat.card (dualHom b hb).ker := by
  have := elliptic hb
  letI : IsAddFG (curve b).toAffine.Point := Affine.fg_point_of_numberField
  apply index_product _ _ (by decide : (3:ℕ)≠0)
  ext P
  exact BSDMordellTripling.composite_all hb P

private theorem kernel_iff {b : ℚ} (hb : b≠0) [(curve (-27*b)).IsElliptic]
    {x y} (p : (curve b).toAffine.Nonsingular x y) :
    (hom b hb) (.some x y p)=0 ↔ x=0 := by
  change phi b (.some x y p)=0 ↔ x=0
  by_cases h : x=0
  · simp [phi,h]
  · rw [phi,dif_neg h]; simp [Point.mk,h]

/-- The nonidentity kernel points have x = 0 and y² = b. -/
theorem kernel_card {b : ℚ} (hb : b≠0) [(curve (-27*b)).IsElliptic] :
    Nat.card (hom b hb).ker = if IsSquare b then 3 else 1 := by
  classical
  have := elliptic hb
  let K := (hom b hb).ker
  let Y := {y : ℚ | y^2=b}
  let mk (y : Y) : K :=
    ⟨Point.mk (x:=0) (y:=y.val) (equation.mpr (by simpa using (show y.val^2=b from y.property))),(kernel_iff hb _).mpr rfl⟩
  let f : Option Y → K := fun t ↦ t.elim 0 mk
  have fi : Function.Injective f := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => have h := congrArg Subtype.val he; cases h
    | some i =>
      cases j with
      | none => have h := congrArg Subtype.val he; cases h
      | some j =>
        have h := congrArg Subtype.val he
        change Point.some 0 i.val _ = Point.some 0 j.val _ at h
        rw [Point.some.injEq] at h
        exact congrArg Option.some (Subtype.ext h.2)
  have fs : Function.Surjective f := by
    rintro ⟨P,hP⟩
    cases P with
    | zero => exact ⟨none,rfl⟩
    | some x y p =>
      obtain rfl := (kernel_iff hb p).mp hP
      exact ⟨some ⟨y,by change y^2=b; simpa using equation.mp p.1⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)]
  by_cases h : IsSquare b
  · obtain ⟨s,hs⟩ := h
    have sy : s≠ -s := by
      intro H
      have hz : s=0 := by linarith
      exact hb (by rw [hs,hz]; ring)
    have eq : Y=({s,-s} : Set ℚ) := by
      ext y; change y^2=b ↔ _
      rw [hs,←pow_two,sq_eq_sq_iff_eq_or_eq_neg]; rfl
    have : Finite Y := eq ▸ (Set.toFinite ({s,-s}:Set ℚ)).to_subtype
    rw [Finite.card_option,Nat.card_coe_set_eq,eq,Set.ncard_pair sy,if_pos ⟨s,hs⟩]
  · have eq : Y=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy; exact h ⟨y,by change y^2=b at hy; rw [←hy,pow_two]⟩
    have : Finite Y := eq ▸ inferInstance
    rw [Finite.card_option,Nat.card_coe_set_eq,eq,Set.ncard_empty,if_neg h]

theorem dual_kernel_card {b : ℚ} (hb : b≠0) [(curve (-27*b)).IsElliptic] :
    Nat.card (dualHom b hb).ker=if IsSquare (-27*b) then 3 else 1 := by
  let B := -27*b
  have hB : B≠0 := mul_ne_zero (by norm_num) hb
  have := elliptic (b:= -27*B) (mul_ne_zero (by norm_num) hB)
  have h : (dualHom b hb).ker=(hom B hB).ker := by
    ext P
    change (tripleScale b hb).symm (hom B hB P)=0 ↔ hom B hB P=0
    exact (tripleScale b hb).symm.map_eq_zero_iff
  rw [h,kernel_card hB]

/-- Only the existence of rational 3-torsion changes the factor of 3 in
the rational descent index formula. -/
theorem rank_formula {b : ℚ} (hb : b≠0) [(curve (-27*b)).IsElliptic] :
    (hom b hb).range.index*(dualHom b hb).range.index =
      3^Module.finrank ℤ (curve b).toAffine.Point*(if IsSquare b ∨ IsSquare (-27*b) then 3 else 1) := by
  classical
  rw [mordell_index hb,kernel_card hb,dual_kernel_card hb]
  by_cases h : IsSquare b
  · have h' : ¬IsSquare (-27*b) := by
      rintro ⟨t,ht⟩; obtain ⟨s,hs⟩ := h
      have hp : 0<b := lt_of_le_of_ne (hs ▸ mul_self_nonneg s) hb.symm
      nlinarith [sq_nonneg t]
    rw [if_pos h,if_neg h',if_pos (Or.inl h),mul_one]
  · by_cases h' : IsSquare (-27*b) <;> simp only [h,h',ite_true,ite_false,false_or,mul_one]


end
end BSDMordellDescentIndex

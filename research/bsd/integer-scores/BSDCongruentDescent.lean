import BSDQuarticDescent
import BSDLocalPrefixes

/-! Weak BSD for the congruent-number curves with parameters 3, 5, 6 and 7. -/

namespace BSDCongruentDescent

open WeierstrassCurve.Affine BSDRankSampling OMACM8

private abbrev C := congruentCurve

local instance shortForm (N : ℕ) : (C N).IsCharNeTwoNF := ⟨rfl,rfl⟩

private theorem eval_cubic (N : ℕ) (x : ℚ) : (C N).f.eval x = x*(x^2-(N:ℚ)^2) := by
  rw [WeierstrassCurve.Affine.eval_f]
  simp [C,congruentCurve]
  ring

private theorem curve_equation {N : ℕ} {x y : ℚ} (h : (C N).Equation x y) :
    y^2=x^3-(N:ℚ)^2*x := by
  simpa [C,congruentCurve,WeierstrassCurve.Affine.equation_iff,sub_eq_add_neg] using h

private noncomputable abbrev alpha (N : ℕ) [NeZero N] := cm8Rn2_alpha (C N) (show (C N).a₆ = 0 from rfl)

private theorem alpha_some_nonzero {N : ℕ} [NeZero N] {x y : ℚ}
    (h : (C N).Nonsingular x y) (hx : x ≠ 0) :
    alpha N (Multiplicative.ofAdd (Point.some x y h)) = cm8Rn2_cls x hx := by
  by_cases hf : (C N).f.eval x=0
  · have hx' := (mul_eq_zero.mp ((eval_cubic N x) ▸ hf)).resolve_left hx
    have hm : x+(x^2+(C N).a₂*x+(C N).a₄)=x := by
      simp [C,congruentCurve] at ⊢
      linarith
    have hz : x+(x^2+(C N).a₂*x+(C N).a₄) ≠ 0 := hm.trans_ne hx
    exact (cm8Rn2_alpha_of_eval_f_eq_zero (C N) rfl h hf hz).trans (cm8Rn2_cls_congr hm _ _)
  · exact cm8Rn2_alpha_of_eval_f_ne_zero _ _ h hf hx

private theorem alpha_some_zero {N : ℕ} [NeZero N] {y : ℚ} (h : (C N).Nonsingular 0 y) :
    alpha N (Multiplicative.ofAdd (Point.some 0 y h)) = cm8Rn2_cls (-1:ℚ) (by decide) := by
  have hN : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hval : (0:ℚ)+(0^2+(C N).a₂*0+(C N).a₄) = -(N:ℚ)^2 := by simp [C,congruentCurve]
  have hz := hval.trans_ne (neg_ne_zero.mpr (pow_ne_zero 2 hN))
  apply (cm8Rn2_alpha_of_eval_f_eq_zero (C N) rfl h (by rw [eval_cubic]; ring) hz).trans
  rw [cm8Rn2_cls_eq_iff,hval]
  exact ⟨(N:ℚ),by ring⟩

private theorem square_x_parameter {N : ℕ} [NeZero N] {x y u : ℚ}
    (h : (C N).Equation x y) (hx : x=u^2) (hu : u ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ 2*t*u^2=t^2+(N:ℚ)^2 ∧
      (4*t*u)^2=(2*t)^3+((2*N:ℕ):ℚ)^2*(2*t) := by
  let t := y/u+u^2
  have hw : (y/u)^2=u^4-(N:ℚ)^2 := by
    have he := curve_equation h
    rw [hx] at he
    field_simp
    linear_combination he
  have ht : 2*t*u^2=t^2+(N:ℚ)^2 := by dsimp [t]; linear_combination -hw
  have hN : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have htn : t ≠ 0 := by
    intro hz; rw [hz] at ht
    nlinarith [sq_pos_of_ne_zero hN]
  exact ⟨t,htn,ht,by push_cast; linear_combination (8*t)*ht⟩

private theorem half_with_parameter {N : ℕ} [NeZero N] {x y u t v : ℚ}
    (h : (C N).Nonsingular x y) (hx : x=u^2) (htn : t ≠ 0)
    (ht : 2*t*u^2=t^2+(N:ℚ)^2) (hv : 2*t=v^2) :
    ∃ Q : (C N).Point, Point.some x y h = 2 • Q := by
  apply cm8Rn2_two_smul_of_param_t (W:=C N) rfl rfl h (u:=u) (t:=t) (s:=v/2) hx
  · simpa [C,congruentCurve] using ht
  · exact htn
  · exact Or.inl (by linarith)

/-- If all nonzero dual abscissas are squares, every point in the kernel of
the first descent character is divisible by two. -/
private theorem half_of_alpha {N : ℕ} [NeZero N]
    (dual : ∀ X Y : ℚ, X ≠ 0 → Y^2=X^3+((2*N:ℕ):ℚ)^2*X → ∃ v : ℚ, X=v^2)
    (P : (C N).Point) (hp : alpha N (Multiplicative.ofAdd P) = 1) :
    ∃ Q : (C N).Point, P = 2 • Q := by
  cases P with
  | zero => exact ⟨0,(nsmul_zero 2).symm⟩
  | some x y h =>
    by_cases hx : x=0
    · subst x
      rw [alpha_some_zero h,cm8Rn2_cls_eq_one_iff] at hp
      obtain ⟨v,hv⟩ := hp
      nlinarith [sq_nonneg v]
    rw [alpha_some_nonzero h hx,cm8Rn2_cls_eq_one_iff] at hp
    obtain ⟨u,hu⟩ := hp
    have hu' : x=u^2 := by simpa [pow_two] using hu
    have hun : u ≠ 0 := by rintro rfl; simp_all
    obtain ⟨t,htn,ht,hdual⟩ := square_x_parameter h.1 hu' hun
    obtain ⟨v,hv⟩ := dual (2*t) (4*t*u) (mul_ne_zero (by norm_num) htn) hdual
    exact half_with_parameter h hu' htn ht hv

private noncomputable def classZ (d : ℤ) : Units.modPow ℚ 2 :=
  if h : (d:ℚ) = 0 then 1 else cm8Rn2_cls (d:ℚ) h

private def divisors (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N:ℤ)) (N:ℤ)).filter (fun d ↦ d ∣ (N:ℤ))

private theorem mem_divisors {N : ℕ} [NeZero N] {d : ℤ} (h : d ∣ (N:ℤ)) : d ∈ divisors N := by
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) (Int.natAbs_dvd_natAbs.mpr h)
  simp [divisors,h]
  omega

private theorem alpha_candidates {N : ℕ} [NeZero N] (P : (C N).Point) :
    ∃ d ∈ divisors N, alpha N (Multiplicative.ofAdd P) = classZ d := by
  cases P with
  | zero =>
    refine ⟨1,mem_divisors (one_dvd _),?_⟩
    change (alpha N) 1 = classZ 1
    rw [map_one]
    simp [classZ,cm8Rn2_cls]
  | some x y h =>
    by_cases hx : x=0
    · subst x
      exact ⟨-1,mem_divisors (by simp),by simpa [classZ] using alpha_some_zero h⟩
    obtain ⟨d,hs,hd,t,ht,he⟩ := BSDQuarticDescent.x_class_supported (C:=-(N:ℤ)^2) (y:=y) hx
      (by push_cast; linear_combination (curve_equation h.1))
    have hdiv := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (dvd_neg.mp hd)
    have hdq : (d:ℚ) ≠ 0 := fun hh ↦ hx (by simp [he,hh])
    refine ⟨d,mem_divisors hdiv,?_⟩
    rw [alpha_some_nonzero h hx,classZ,dif_neg hdq,cm8Rn2_cls_eq_iff]
    exact ⟨d*t,by rw [he]; ring⟩

private theorem index_bound (N : ℕ) [NeZero N] (hN : N=3 ∨ N=6) :
    (nsmulAddMonoidHom (α:=(C N).Point) 2).range.index ≤ (divisors N).card := by
  classical
  let S := (divisors N).image classZ
  have h := cm8Rn2_index_le_of_alpha (C N) rfl (S : Set _) S.finite_toSet (by
    intro P; obtain ⟨d,hd,he⟩ := alpha_candidates P
    exact Finset.mem_image.mpr ⟨d,hd,he.symm⟩) (by
    apply half_of_alpha
    intro X Y hx he
    have hn : N=3 ∨ N=5 ∨ N=6 ∨ N=7 := by omega
    obtain ⟨t,_,ht⟩ := BSDQuarticDescent.small_dual_x_classes N hn hx he
    refine ⟨t,?_⟩
    rcases ht with e|⟨e,_⟩|⟨e,_⟩ <;> first | exact e | omega)
  rw [Set.ncard_coe_finset] at h
  exact h.trans Finset.card_image_le

private theorem two_torsion_card (N : ℕ) [NeZero N] :
    Nat.card (nsmulAddMonoidHom (α:=(C N).Point) 2).ker = 4 := by
  have hN : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  let root (x : ℚ) (h : (C N).f.eval x=0) : (C N).Point :=
    Point.some x 0 (WeierstrassCurve.Affine.nonsingular_of_eval_f_eq_zero h)
  let T := root 0 (by rw [eval_cubic]; ring)
  let U := root N (by rw [eval_cubic]; ring)
  let V := root (-(N:ℚ)) (by rw [eval_cubic]; ring)
  have hset : ((nsmulAddMonoidHom (α:=(C N).Point) 2).ker : Set (C N).Point) =
      {0,T,U,V} := by
    ext P
    simp only [SetLike.mem_coe,AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    cases P with
    | zero => exact ⟨fun _ ↦ Or.inl rfl,fun _ ↦ nsmul_zero 2⟩
    | some x y h =>
      rw [cm8Rn2_two_nsmul_some_eq_zero_iff]
      constructor
      · rintro rfl
        have he := curve_equation h.1
        have hf : x*(x-(N:ℚ))*(x+N)=0 := by linear_combination -he
        rcases mul_eq_zero.mp hf with h1|h1
        · rcases mul_eq_zero.mp h1 with h2|h2
          · subst x; exact Or.inr (Or.inl rfl)
          · have hx := sub_eq_zero.mp h2; subst x; exact Or.inr (Or.inr (Or.inl rfl))
        · have hx : x=-(N:ℚ) := by linarith
          subst x
          exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (h0|h0|h0|h0)
        · exact (Point.some_ne_zero _ h0).elim
        all_goals exact (Point.some.inj h0).2
  change ((nsmulAddMonoidHom (α:=(C N).Point) 2).ker : Set (C N).Point).ncard=4
  rw [hset]
  have hUV : U ≠ V := by
    intro h; have hh : (N:ℚ) = -(N:ℚ) := (Point.some.inj h).1
    exact hN (by linarith)
  have hT : T ∉ ({U,V}:Set (C N).Point) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (h|h)
    · exact hN (Point.some.inj h).1.symm
    · have hh : (0:ℚ) = -(N:ℚ) := (Point.some.inj h).1
      exact hN (by linarith)
  have hO : (0:(C N).Point) ∉ ({T,U,V}:Set (C N).Point) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (h|h|h) <;> exact Point.some_ne_zero _ h.symm
  rw [Set.ncard_insert_of_notMem hO,Set.ncard_insert_of_notMem hT,Set.ncard_pair hUV]

/-- Exact rational ranks of C3 and C6 by two-isogeny descent. -/
theorem ranks_C3_C6 : Module.finrank ℤ (C 3).Point=0 ∧ Module.finrank ℤ (C 6).Point=1 := by
  have bound (N : ℕ) [NeZero N] (hN : N=3 ∨ N=6) :
      2^Module.finrank ℤ (C N).Point*4 ≤ (divisors N).card := by
    have : AddGroup.FG (C N).Point := WeierstrassCurve.Affine.fg_point_of_numberField
    have h := index_bound N hN
    rwa [AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero,two_torsion_card] at h
  have h3 := bound 3 (Or.inl rfl)
  have h6 := bound 6 (Or.inr rfl)
  rw [show (divisors 3).card=4 by decide +kernel] at h3
  rw [show (divisors 6).card=8 by decide +kernel] at h6
  have hr3 : 2^Module.finrank ℤ (C 3).Point ≤ 2^0 := by omega
  have hr6 : 2^Module.finrank ℤ (C 6).Point ≤ 2^1 := by omega
  have h5 := BSDLocalPrefixes.positive_rank_C5_C6_C7.2.1
  exact ⟨Nat.eq_zero_of_le_zero ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hr3),
    le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hr6) h5⟩

/-- Weak BSD unconditionally on y²=x³−9x and y²=x³−36x. -/
theorem weakBSD_C3_C6 : NumberField.WeakBSD (C 3) ∧ NumberField.WeakBSD (C 6) :=
  ⟨OMARN.leadN_weakBSD_C3 ranks_C3_C6.1,OMARN.leadN_weakBSD_C6 ranks_C3_C6.2⟩

private theorem positive_root (N : ℕ) : (C N).f.eval (N:ℚ) = 0 := by
  rw [eval_cubic]; ring

private noncomputable abbrev beta (N : ℕ) [NeZero N] := cm8Rn8_pi1 (positive_root N)

private theorem cls_bridge {a : ℚ} (ha : IsUnit a) :
    cm8Rn8_cls a ha = cm8Rn2_cls a ha.ne_zero :=
  congrArg QuotientGroup.mk (Units.ext ha.unit_spec)

/-- A list containing the identity class and a representative for every
nonzero abscissa on the two-isogenous curve. -/
def CoversDual (N : ℕ) (S : Finset ℕ) : Prop :=
  1 ∈ S ∧ ∀ x y : ℚ, x ≠ 0 → y^2=x^3+((2*N:ℕ):ℚ)^2*x →
    ∃ d ∈ S, ∃ t : ℚ, x=d*t^2

private theorem second_character (N : ℕ) [NeZero N] (hns : ¬IsSquare (N:ℚ))
    {S : Finset ℕ} (hS : CoversDual N S)
    (P : (C N).Point) (hp : alpha N (Multiplicative.ofAdd P)=1) :
    (beta N (Multiplicative.ofAdd P)=1 → ∃ Q : (C N).Point, P=2 • Q) ∧
      ∃ d ∈ S, beta N (Multiplicative.ofAdd P)=classZ d := by
  cases P with
  | zero =>
    refine ⟨fun _ ↦ ⟨0,(nsmul_zero 2).symm⟩,1,hS.1,?_⟩
    change (beta N) 1=classZ 1
    simp [classZ,cm8Rn2_cls]
  | some x y h =>
    by_cases hx : x=0
    · subst x
      rw [alpha_some_zero h,cm8Rn2_cls_eq_one_iff] at hp
      norm_num at hp
    rw [alpha_some_nonzero h hx,cm8Rn2_cls_eq_one_iff] at hp
    obtain ⟨u,hu⟩ := hp
    have hu' : x=u^2 := by simpa [pow_two] using hu
    have hun : u ≠ 0 := by rintro rfl; simp_all
    have hN : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hxn : x ≠ (N:ℚ) := fun he ↦ hns ⟨u,he ▸ hu⟩
    have hplus : x+(N:ℚ) ≠ 0 := by
      have := Nat.cast_pos (α:=ℚ).mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      nlinarith [sq_nonneg u]
    have hf : (C N).f.eval x ≠ 0 := by
      rw [eval_cubic, sq_sub_sq]
      exact mul_ne_zero hx (mul_ne_zero hplus (sub_ne_zero.mpr hxn))
    obtain ⟨t,htn,ht,hdual⟩ := square_x_parameter h.1 hu' hun
    have hX : 2*t ≠ 0 := mul_ne_zero (by norm_num) htn
    have hbeta : beta N (Multiplicative.ofAdd (Point.some x y h))=cm8Rn2_cls (2*t) hX := by
      have hunit : IsUnit (x-(N:ℚ)) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxn)
      apply (cm8Rn8_pi1_some (positive_root N) h hf rfl hunit).trans
      rw [cls_bridge,cm8Rn2_cls_eq_iff]
      exact ⟨t-N,by rw [hu']; linear_combination ht⟩
    constructor
    · intro htrivial
      rw [hbeta,cm8Rn2_cls_eq_one_iff] at htrivial
      obtain ⟨v,hv⟩ := htrivial
      exact half_with_parameter h hu' htn ht (by simpa [pow_two] using hv)
    · obtain ⟨d,hd,v,hv⟩ := hS.2 _ _ hX hdual
      have hd0 : (d:ℚ) ≠ 0 := fun hz ↦ hX (by simp [hv,hz])
      refine ⟨d,hd,?_⟩
      rw [hbeta,classZ,dif_neg (by exact_mod_cast hd0),cm8Rn2_cls_eq_iff]
      exact ⟨(d:ℚ)*v,by rw [hv]; push_cast; ring⟩

private theorem range_bound {G H : Type*} [Group G] [Group H] (f : G →* H) (S : Finset H)
    (h : ∀ g, f g ∈ S) : Nat.card f.range ≤ S.card := by
  change (f.range : Set H).ncard ≤ S.card
  rw [← Set.ncard_coe_finset S]
  apply Set.ncard_le_ncard _ S.finite_toSet
  rintro _ ⟨x,rfl⟩; exact h x

private theorem index_bound_sets (N : ℕ) [NeZero N] (hns : ¬IsSquare (N:ℚ))
    {S : Finset ℕ} (hS : CoversDual N S)
    (Aset : Finset ℤ) (hA : ∀ P : (C N).Point, ∃ d ∈ Aset, alpha N (Multiplicative.ofAdd P)=classZ d) :
    (nsmulAddMonoidHom (α:=(C N).Point) 2).range.index ≤ S.card*Aset.card := by
  classical
  let D := (nsmulAddMonoidHom (α:=(C N).Point) 2).range.toSubgroup
  let A := alpha N
  let B := beta N
  let f := B.comp A.ker.subtype
  have images (P : Multiplicative (C N).Point) (h : P ∈ D) : A P=1 ∧ B P=1 := by
    simp only [D,Multiplicative.mem_toSubgroup,AddMonoidHom.mem_range,nsmulAddMonoidHom_apply] at h
    obtain ⟨Q,hQ⟩ := h
    have hp : P=Multiplicative.ofAdd (2 • Q) := by rw [hQ]; rfl
    rw [hp,ofAdd_nsmul,map_pow,map_pow,Units.modPow.pow_eq_one,Units.modPow.pow_eq_one]
    exact ⟨rfl,rfl⟩
  have hd : D ≤ A.ker := fun P h ↦ (images P h).1
  have hh : D.subgroupOf A.ker = f.ker := by
    ext ⟨P,hP⟩
    change P ∈ D ↔ B P=1
    constructor
    · intro h; exact (images P h).2
    · intro h
      obtain ⟨Q,hQ⟩ := (second_character N hns hS P.toAdd hP).1 h
      simp only [D,Multiplicative.mem_toSubgroup,AddMonoidHom.mem_range,nsmulAddMonoidHom_apply]
      exact ⟨Q,hQ.symm⟩
  have hf : Nat.card f.range ≤ S.card := by
    apply (range_bound f (S.image (fun d : ℕ ↦ classZ (d:ℤ))) ?_).trans Finset.card_image_le
    rintro ⟨P,hP⟩
    obtain ⟨d,hd',he⟩ := (second_character N hns hS P.toAdd hP).2
    exact Finset.mem_image.mpr ⟨d,hd',he.symm⟩
  have ha : Nat.card A.range ≤ Aset.card := by
    apply (range_bound A (Aset.image classZ) ?_).trans Finset.card_image_le
    intro P
    obtain ⟨d,hd',he⟩ := hA P.toAdd
    exact Finset.mem_image.mpr ⟨d,hd',he.symm⟩
  change D.index ≤ _
  rw [← Subgroup.relIndex_mul_index hd,Subgroup.relIndex,hh,Subgroup.index_ker,Subgroup.index_ker]
  exact Nat.mul_le_mul hf ha

private theorem index_bound_dual (N : ℕ) [NeZero N] (hns : ¬IsSquare (N:ℚ))
    {S : Finset ℕ} (hS : CoversDual N S) :
    (nsmulAddMonoidHom (α:=(C N).Point) 2).range.index ≤ S.card*(divisors N).card :=
  index_bound_sets N hns hS (divisors N) alpha_candidates

/-- A two-sided descent bound in which both lists of square classes can be
restricted by local quartic obstructions. -/
theorem rank_bound_of_classes (N : ℕ) [NeZero N] (hns : ¬IsSquare (N:ℚ))
    {S : Finset ℕ} (hS : CoversDual N S) (A : Finset ℤ) (h1 : 1∈A) (hm : -1∈A)
    (hx : ∀ x y : ℚ, x≠0 → y^2=x^3-(N:ℚ)^2*x →
      ∃ d ∈ A, ∃ t : ℚ, x=d*t^2) :
    2^Module.finrank ℤ (congruentCurve N).Point*4 ≤ S.card*A.card := by
  classical
  have h := index_bound_sets N hns hS A (by
    intro P
    cases P with
    | zero => exact ⟨1,h1,by change (alpha N) 1=classZ 1; simp [classZ,cm8Rn2_cls]⟩
    | some x y he =>
      by_cases hz : x=0
      · subst x; exact ⟨-1,hm,by simpa [classZ] using alpha_some_zero he⟩
      obtain ⟨d,hd,t,ht⟩ := hx x y hz (curve_equation he.1)
      have hd0 : (d:ℚ)≠0 := fun e ↦ hz (by simp [ht,e])
      refine ⟨d,hd,?_⟩
      rw [alpha_some_nonzero he hz,classZ,dif_neg hd0,cm8Rn2_cls_eq_iff]
      exact ⟨d*t,by rw [ht]; ring⟩)
  have : AddGroup.FG (C N).Point := WeierstrassCurve.Affine.fg_point_of_numberField
  rwa [AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero,two_torsion_card] at h

/-- A uniform numerical rank bound from the surviving dual square classes. -/
theorem rank_bound_of_dual_classes (N : ℕ) [NeZero N] (hns : ¬IsSquare (N:ℚ))
    {S : Finset ℕ} (hS : CoversDual N S) :
    2^Module.finrank ℤ (congruentCurve N).Point * 4 ≤ S.card * (2*N.divisors.card) := by
  classical
  have : AddGroup.FG (C N).Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have h := index_bound_dual N hns hS
  rw [AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero,two_torsion_card] at h
  apply h.trans (Nat.mul_le_mul_left _ ?_)
  let pos := N.divisors.image (fun d : ℕ ↦ (d:ℤ))
  let neg := N.divisors.image (fun d : ℕ ↦ -(d:ℤ))
  have hsub : divisors N ⊆ pos ∪ neg := by
    intro d hd
    have hdN := (Finset.mem_filter.mp hd).2
    have hm : d.natAbs ∈ N.divisors :=
      Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hdN,NeZero.ne N⟩
    rcases le_or_gt 0 d with hh|hh
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨d.natAbs,hm,by simp [abs_of_nonneg hh]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨d.natAbs,hm,by simp [abs_of_neg hh]⟩)
  calc
    _ ≤ (pos ∪ neg).card := Finset.card_le_card hsub
    _ ≤ pos.card + neg.card := Finset.card_union_le _ _
    _ ≤ N.divisors.card + N.divisors.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by omega

private theorem index_bound_second (N : ℕ) [NeZero N] (hn : N=5 ∨ N=7) :
    (nsmulAddMonoidHom (α:=(C N).Point) 2).range.index ≤ 2*(divisors N).card := by
  let d : ℕ := if N=5 then 5 else 2
  have hns : ¬IsSquare (N:ℚ) := by rcases hn with rfl|rfl <;> norm_num
  have hS : CoversDual N {1,d} := by
    refine ⟨by simp,?_⟩
    intro x y hx he
    obtain ⟨t,_,ht⟩ := BSDQuarticDescent.small_dual_x_classes N (by omega) hx he
    rcases ht with ht|⟨rfl,ht⟩|⟨rfl,ht⟩
    · exact ⟨1,by simp,t,by simpa using ht⟩
    · exact ⟨5,by simp [d],t,by simpa using ht⟩
    · exact ⟨2,by simp [d],t,by simpa using ht⟩
  have hcard : ({1,d}:Finset ℕ).card=2 := by rcases hn with rfl|rfl <;> decide
  simpa [hcard] using index_bound_dual N hns hS

/-- The arithmetic ranks of the congruent-number curves of 5 and 7. -/
theorem ranks_C5_C7 : Module.finrank ℤ (C 5).Point=1 ∧ Module.finrank ℤ (C 7).Point=1 := by
  have rank_one (N : ℕ) [NeZero N] (hn : N=5 ∨ N=7) (hpos : 0<Module.finrank ℤ (C N).Point) :
      Module.finrank ℤ (C N).Point=1 := by
    have : AddGroup.FG (C N).Point := WeierstrassCurve.Affine.fg_point_of_numberField
    have h := index_bound_second N hn
    rw [AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero,two_torsion_card] at h
    have hd : (divisors N).card=4 := by rcases hn with rfl|rfl <;> decide +kernel
    rw [hd] at h
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega : 2^Module.finrank ℤ (C N).Point ≤ 2^1)) hpos
  exact ⟨rank_one 5 (Or.inl rfl) BSDLocalPrefixes.positive_rank_C5_C6_C7.1,
    rank_one 7 (Or.inr rfl) BSDLocalPrefixes.positive_rank_C5_C6_C7.2.2⟩

/-- Weak BSD on the two remaining simple-zero examples. -/
theorem weakBSD_C5_C7 : NumberField.WeakBSD (C 5) ∧ NumberField.WeakBSD (C 7) :=
  ⟨OMARN.leadN_weakBSD_C5 ranks_C5_C7.1,OMARN.leadN_weakBSD_C7 ranks_C5_C7.2⟩

/-- Weak BSD for each member of the four-model list. -/
theorem weakBSD_small_congruent_curves (N : ℕ) (h : N ∈ ({3,5,6,7} : Finset ℕ)) :
    NumberField.WeakBSD (congruentCurve N) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact weakBSD_C3_C6.1
  · exact weakBSD_C5_C7.1
  · exact weakBSD_C3_C6.2
  · exact weakBSD_C5_C7.2

end BSDCongruentDescent

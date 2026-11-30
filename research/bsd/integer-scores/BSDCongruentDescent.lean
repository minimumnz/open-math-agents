import BSDQuarticDescent
import BSDLocalPrefixes

/-! The rational ranks of the congruent-number curves of 3 and 6. -/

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
    let t := y/u+u^2
    have hw : (y/u)^2=u^4-(N:ℚ)^2 := by
      have he := curve_equation h.1
      rw [hu'] at he
      field_simp
      linear_combination he
    have ht : 2*t*u^2=t^2+(N:ℚ)^2 := by dsimp [t]; linear_combination -hw
    have hN : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have htn : t ≠ 0 := by
      intro hz
      rw [hz] at ht
      nlinarith [sq_pos_of_ne_zero hN]
    obtain ⟨v,hv⟩ := dual (2*t) (4*t*u) (mul_ne_zero (by norm_num) htn) (by
      push_cast; linear_combination (8*t)*ht)
    apply cm8Rn2_two_smul_of_param_t (W:=C N) rfl rfl h (u:=u) (t:=t) (s:=v/2) hu'
    · simpa [C,congruentCurve] using ht
    · exact htn
    · exact Or.inl (by linarith)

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

end BSDCongruentDescent

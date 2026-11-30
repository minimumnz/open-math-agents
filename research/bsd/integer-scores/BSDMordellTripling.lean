import BSDMordellCubicLift

/-! The two explicit cubic maps compose to multiplication by three. -/
namespace BSDMordellTripling
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellThreeChord
open BSDMordellThreeIsogeny BSDMordellCubicLift
noncomputable section

private theorem formula {b x y : ℚ} (hp : y^2=x^3+b) (hx : x≠0) (hy : y≠0) (hX : X b x≠0) :
    let m := 3*x^2/(2*y)
    let xx := m^2-2*x
    let yy := m*(x-xx)-y
    let n := (y-yy)/(x-xx)
    x≠xx ∧ X (-27*b) (X b x)=9*(n^2-x-xx) ∧
      Y (-27*b) (X b x) (Y b x y)=27*(n*(x-(n^2-x-xx))-y) := by
  let m := 3*x^2/(2*y)
  let xx := m^2-2*x
  have hc : x^3+4*b≠0 := fun h ↦ hX (by simp [X,h])
  have he : x-xx=3*x*(x^3+4*b)/(4*y^2) := by
    rw [show b=y^2-x^3 by linarith only [hp]]
    dsimp [xx,m]; field_simp [hy]; ring
  have hn : x≠xx := by
    apply sub_ne_zero.mp
    rw [he]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hc) (mul_ne_zero (by norm_num) (pow_ne_zero _ hy))
  refine ⟨hn,?_⟩
  change X _ _=9*((((y-(m*(x-xx)-y))/(x-xx))^2-x-xx)) ∧
    Y _ _ _=27*((y-(m*(x-xx)-y))/(x-xx)*(x-(((y-(m*(x-xx)-y))/(x-xx))^2-x-xx))-y)
  simp only [he]
  have hb : b=y^2-x^3 := by linarith only [hp]
  unfold X Y
  generalize hA : x^3+4*b=A at hc ⊢
  dsimp [xx,m]
  constructor <;> field_simp [hx,hy,hc] <;> rw [←hA,hb] <;> ring

private theorem some_at {E : Affine ℚ} {x y x' y' : ℚ} (hp : E.Nonsingular x y)
    (hx : x=x') (hy : y=y') : ∃ h, (.some x y hp : E.Point)=.some x' y' h := by
  subst x'; subst y'; exact ⟨hp,rfl⟩

private theorem add_at {b x u y v m : ℚ} (p : (curve b).toAffine.Nonsingular x y)
    (q : (curve b).toAffine.Nonsingular u v) (ha : ¬(x=u ∧ y=(curve b).toAffine.negY u v))
    (hm : (curve b).toAffine.slope x u y v=m) :
    ∃ h, (.some x y p : (curve b).toAffine.Point)+.some u v q=
      .some (m^2-x-u) (m*(x-(m^2-x-u))-y) h := by
  rw [Point.add_some ha]
  apply some_at _
  · rw [hm]; simp [Affine.addX,curve]
  · rw [hm]; simp [Affine.addY,Affine.negY,Affine.negAddY,Affine.addX,curve]; ring

private theorem generic {b x y : ℚ} (hb : b≠0) (p : (curve b).toAffine.Nonsingular x y)
    (hx : x≠0) (hy : y≠0) (hX : X b x≠0) [(curve (-27*b)).IsElliptic] :
    dualHom b hb (phi b (.some x y p))=3 • (.some x y p : (curve b).toAffine.Point) := by
  let B := -27*b
  let C := -27*B
  have := elliptic (b:=C) (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb))
  let e := tripleScale b hb
  let m := 3*x^2/(2*y)
  let xx := m^2-2*x
  let yy := m*(x-xx)-y
  let n := (y-yy)/(x-xx)
  have H := formula (equation.mp p.1) hx hy hX
  change x≠xx ∧ X B (X b x)=9*(n^2-x-xx) ∧ Y B (X b x) (Y b x y)=27*(n*(x-(n^2-x-xx))-y) at H
  have hny : y≠(curve b).toAffine.negY x y := by
    simp [Affine.negY,curve]
    intro h
    exact hy (by linarith)
  have hm : (curve b).toAffine.slope x x y y=m := by
    rw [slope_of_Y_ne rfl hny]; unfold m; simp [curve,Affine.negY]; ring
  obtain ⟨pp,hpp⟩ : ∃ h, (.some x y p : (curve b).toAffine.Point)+.some x y p=.some xx yy h := by
    simpa only [xx,yy,show m^2-x-x=m^2-2*x by ring] using add_at p p (fun h ↦ hny h.2) hm
  have hn : (curve b).toAffine.slope x xx y yy=n := slope_of_X_ne H.1
  obtain ⟨pq,hpq⟩ := add_at p pp (fun h ↦ H.1 h.1) hn
  have hs := scale_some (u:=(3:ℚ)) (b:=b) (c:=C) (by norm_num) (by dsimp [C,B]; ring) pq
  obtain ⟨pr,hr⟩ := hs
  apply e.injective
  change e (e.symm (phi B (phi b (.some x y p))))=e (3 • (.some x y p : (curve b).toAffine.Point))
  rw [e.apply_symm_apply,show ∀ P : (curve b).toAffine.Point, 3 • P=P+(P+P) by intro P; abel,hpp,hpq,
    show e (.some _ _ pq)=_ from hr]
  simp only [phi,dif_neg hx,dif_neg hX,Point.mk,Point.some.injEq]
  exact ⟨by norm_num; exact H.2.1,by norm_num; exact H.2.2⟩

open Filter

/-- On an infinite rational point group the two cubic maps compose to tripling.
The coordinate calculation holds off a finite set and both maps are additive. -/
theorem composite {b : ℚ} (hb : b≠0) [(curve (-27*b)).IsElliptic]
    [Infinite (curve b).toAffine.Point] (P : (curve b).toAffine.Point) :
    dualHom b hb (hom b hb P)=3 • P := by
  let E := (curve b).toAffine
  have avoid (c : ℚ) : ∀ᶠ Q : E.Point in cofinite, Q.xRep 0≠c :=
    (finite_preimage_xRep0 (W:=E) c).compl_mem_cofinite
  have avoidCube (c : ℚ) : ∀ᶠ Q : E.Point in cofinite, (Q.xRep 0)^3≠c := by
    by_cases h : ∃ t : ℚ, t^3=c
    · obtain ⟨t,rfl⟩ := h
      filter_upwards [avoid t] with Q hQ
      exact fun he ↦ hQ ((Odd.strictMono_pow (by decide : Odd 3)).injective he)
    · exact Eventually.of_forall fun Q he ↦ h ⟨_,he⟩
  have good : ∀ᶠ Q : E.Point in cofinite, dualHom b hb (hom b hb Q)=3 • Q := by
    filter_upwards [avoid 0,avoidCube (-b),avoidCube (-4*b)] with Q hx hy hX
    cases Q with
    | zero => change dualHom b hb (hom b hb 0)=3 • (0:E.Point); rw [map_zero,map_zero]; abel
    | some x y p =>
      change x≠0 at hx
      change x^3≠ -b at hy
      change x^3≠ -4*b at hX
      have hp := equation.mp p.1
      apply generic hb p hx
      · rintro rfl; apply hy; linarith only [hp]
      · exact div_ne_zero (fun h ↦ hX (by linarith only [h])) (pow_ne_zero _ hx)
  have tr : Tendsto (fun Q : E.Point ↦ P+Q) cofinite cofinite := (Equiv.addLeft P).injective.tendsto_cofinite
  obtain ⟨Q,hq,hpq⟩ := (good.and (tr.eventually good)).exists
  change dualHom b hb (hom b hb (P+Q))=3 • (P+Q) at hpq
  rw [map_add,map_add,show (3:ℕ) • (P+Q)=3 • P+3 • Q by abel,hq] at hpq
  exact add_right_cancel hpq

/-- Trivial cubic descent on both sides of the rational three-isogeny forces rank zero. -/
theorem rank_zero_of_cube_conditions {b : ℚ} (hb : b≠0)
    (h : CubeCondition b) (hpartner : CubeCondition (-27*b)) :
    Module.finrank ℤ (curve b).toAffine.Point=0 := by
  let B := -27*b
  have hB : B≠0 := mul_ne_zero (by norm_num) hb
  have := elliptic hB
  have := elliptic (b:= -27*B) (mul_ne_zero (by norm_num) hB)
  rw [rank_eq b hb]
  by_cases hf : Finite (curve B).toAffine.Point
  · exact OMACM8.cm8Rn1_finrank_int_of_finite _
  have : Infinite (curve B).toAffine.Point := not_finite_iff_infinite.mp hf
  have forward : Function.Surjective (hom B hB) := by
    intro Q
    obtain ⟨P,hP⟩ := surjective_dual hb h ((tripleScale b hb).symm Q)
    exact ⟨P,(tripleScale b hb).symm.injective hP⟩
  have surj : Function.Surjective (nsmulAddMonoidHom (α:=(curve B).toAffine.Point) 3) := by
    intro Q
    obtain ⟨R,hr⟩ := surjective_dual hB hpartner Q
    obtain ⟨P,hp⟩ := forward R
    exact ⟨P,(composite hB P).symm.trans ((congrArg (dualHom B hB) hp).trans hr)⟩
  let : AddGroup.FG (curve B).toAffine.Point := Affine.fg_point_of_numberField
  let : Module.Finite ℤ (curve B).toAffine.Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have idx := AddSubgroup.index_range_nsmul_of_fg (curve B).toAffine.Point (by decide : (3:ℕ)≠0)
  rw [AddMonoidHom.range_eq_top.mpr surj,AddSubgroup.index_top] at idx
  by_contra hn
  have hp := one_lt_pow₀ (by decide : 1<(3:ℕ)) hn
  have hd : 3^Module.finrank ℤ (curve B).toAffine.Point ∣ 1 := ⟨_,idx⟩
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) hd)) hp

end
end BSDMordellTripling

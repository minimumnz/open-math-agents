import BSDGoodTraces

/-! The rational two-isogeny with marked kernel point (0,0), and its effect
on rational rank and the order of the Hasse–Weil continuation. -/

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open BSDGoodTraces Filter

namespace BSDTwoIsogenyMap

abbrev M (a b : ℚ) := (markedEq a b).toAffine
abbrev Dual (a b : ℚ) := M (-2*a) (a^2-4*b)

private def X (a b x : ℚ) := x+a+b/x
private def Y (b x y : ℚ) := y*(1-b/x^2)

private theorem eq_point {a b x y : ℚ} (h : (M a b).Equation x y) : y^2=x^3+a*x^2+b*x := by
  simpa [Affine.equation_iff,markedEq] using h

private theorem mapped {a b x y : ℚ} (h : (M a b).Equation x y) (hx : x≠0) :
    (Dual a b).Equation (X a b x) (Y b x y) := by
  have hy := eq_point h
  simp only [Affine.equation_iff,markedEq,zero_mul,add_zero]
  unfold X Y; field_simp; rw [hy]; ring

def phi (a b : ℚ) [(Dual a b).IsElliptic] : (M a b).Point → (Dual a b).Point
  | .zero => 0
  | .some x _ h => if hx : x=0 then 0 else Point.mk (mapped h.1 hx)

private lemma generic_chord (a b x y u v m n w : ℚ) (hx : x≠0) (hu : u≠0) (hw : w≠0)
    (hxu : x≠u) (hy : y^2=x^3+a*x^2+b*x) (hv : v^2=u^3+a*u^2+b*u)
    (h1 : y=m*x+n) (h2 : v=m*u+n) (h3 : w=m^2-a-x-u) :
    ∃ L c : ℚ, Y b x y=L*X a b x+c ∧ Y b u v=L*X a b u+c ∧
      X a b w=L^2+2*a-X a b x-X a b u ∧ Y b w (-(m*w+n))= -(L*X a b w+c) := by
  let g (t : ℚ) := t^3+(a-m^2)*t^2+(b-2*m*n)*t-n^2
  have gx : g x=0 := by dsimp [g]; rw [h1] at hy; linear_combination -hy
  have gu : g u=0 := by dsimp [g]; rw [h2] at hv; linear_combination -hv
  have hs : x*u+x*w+u*w=b-2*m*n := by
    apply (mul_right_inj' (sub_ne_zero.mpr hxu)).mp
    dsimp [g] at gx gu; rw [h3]; linear_combination gu-gx
  have hp : x*u*w=n^2 := by
    dsimp [g] at gx; linear_combination gx + x*(hs) - x^2*h3
  have hn : n≠0 := fun hz ↦ (mul_ne_zero (mul_ne_zero hx hu) hw) (by simpa [hz] using hp)
  have gw : g w=0 := by dsimp [g]; linear_combination -w*hs + hp + w^2*h3
  let L := m-b/n
  let c := n-a*m+b*m^2/n
  have line (t : ℚ) (ht : t≠0) (hg : g t=0) : Y b t (m*t+n)=L*X a b t+c := by
    unfold Y L X c
    field_simp
    dsimp [g] at hg
    linear_combination b*hg
  refine ⟨L,c,h1 ▸ line x hx gx,h2 ▸ line u hu gu,?_,?_⟩
  · suffices H : X a b x+X a b u+X a b w=L^2+2*a by linarith
    calc
      _ = (x+u+w)+3*a+b*((x*u+x*w+u*w)/(x*u*w)) := by unfold X; field_simp; ring
      _ = L^2+2*a := by rw [hs,hp,show x+u+w=m^2-a by linarith]; dsimp [L]; field_simp; ring
  · rw [← line w hw gw]; unfold Y; ring

private lemma phi_add_generic {a b : ℚ} [(M a b).IsElliptic] [(Dual a b).IsElliptic]
    {x y u v : ℚ} (hx : x≠0) (hu : u≠0) (hxu : x≠u) (hX : X a b x≠X a b u)
    (P : (M a b).Nonsingular x y) (Q : (M a b).Nonsingular u v)
    (hw : (M a b).addX x u ((M a b).slope x u y v) ≠ 0) :
    phi a b (.some x y P + .some u v Q)=phi a b (.some x y P)+phi a b (.some u v Q) := by
  let m := (M a b).slope x u y v
  let n := y-m*x
  let w := (M a b).addX x u m
  have hm : m=(y-v)/(x-u) := slope_of_X_ne hxu
  have h1 : y=m*x+n := by dsimp [n]; ring
  have h2 : v=m*u+n := by dsimp [n]; have h := (eq_div_iff (sub_ne_zero.mpr hxu)).mp hm; linarith
  have h3 : w=m^2-a-x-u := by simp [w,Affine.addX,markedEq]
  obtain ⟨L,c,hl1,hl2,hxx,hyy⟩ := generic_chord a b x y u v m n w hx hu hw hxu
    (eq_point P.1) (eq_point Q.1) h1 h2 h3
  have hL : (Dual a b).slope (X a b x) (X a b u) (Y b x y) (Y b u v) = L := by
    rw [slope_of_X_ne hX,div_eq_iff (sub_ne_zero.mpr hX)]; linarith
  rw [Point.add_of_X_ne hxu,phi,dif_neg hw,phi,dif_neg hx,phi,dif_neg hu]
  change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
  rw [Point.add_of_X_ne hX,Point.some.injEq]
  have ht : (Dual a b).addX (X a b x) (X a b u) L = X a b w := by
    simp [Affine.addX,markedEq]; linarith
  rw [hL]
  refine ⟨ht.symm,?_⟩
  have hy3 : (M a b).addY x u y m= -(m*w+n) := by
    simp [Affine.addY,Affine.negY,Affine.negAddY,w,n,markedEq]; ring
  change Y b w ((M a b).addY x u y m) = _
  rw [hy3,hyy]
  simp only [Affine.addY,Affine.negY,Affine.negAddY]
  rw [ht,hl1]; change _ = -(_+_) - 0*_ - 0; ring


private lemma kernel_translate {a b : ℚ} [(M a b).IsElliptic] [(Dual a b).IsElliptic]
    (P : (M a b).Nonsingular 0 0) {u v : ℚ} (Q : (M a b).Nonsingular u v) (hu : u≠0) :
    phi a b (.some 0 0 P + .some u v Q)=phi a b (.some 0 0 P)+phi a b (.some u v Q) := by
  have hb : b≠0 := by
    intro h
    have hh := ((M a b).isElliptic_iff.mp (inferInstance : (M a b).IsElliptic)).ne_zero
    apply hh; simp [h,markedEq,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  let m := (M a b).slope 0 u 0 v
  have hm : m=v/u := by simp [m,slope_of_X_ne (Ne.symm hu)]
  have hv := eq_point Q.1
  have hw : (M a b).addX 0 u m = b/u := by
    simp [Affine.addX,markedEq,hm]; field_simp; linear_combination hv
  have hy : (M a b).addY 0 u 0 m = -(v*b/u^2) := by
    simp only [Affine.addY,Affine.negY,Affine.negAddY]
    rw [hw,hm]; change -(_+_) - 0*_ - 0=_; field_simp; ring
  have hne : (M a b).addX 0 u m≠0 := hw ▸ div_ne_zero hb hu
  rw [Point.add_of_X_ne (Ne.symm hu),phi,dif_neg hne,phi,dif_pos rfl,zero_add,phi,dif_neg hu]
  change Point.some _ _ _ = Point.some _ _ _
  rw [Point.some.injEq]
  change X a b ((M a b).addX 0 u m)=X a b u ∧ Y b ((M a b).addX 0 u m) ((M a b).addY 0 u 0 m)=Y b u v
  rw [hw,hy]; unfold X Y; constructor <;> field_simp <;> ring

private theorem phi_eventually_add (a b : ℚ) [(M a b).IsElliptic] [(Dual a b).IsElliptic] (P : (M a b).Point) :
    ∀ᶠ Q in cofinite, phi a b (P+Q)=phi a b P+phi a b Q := by
  cases P with
  | zero => exact Eventually.of_forall fun Q ↦ by change phi a b (0+Q)=0+phi a b Q; rw [zero_add,zero_add]
  | some x y P =>
    let U : (M a b).Point := .some x y P
    have hxavoid (c : ℚ) : ∀ᶠ Q : (M a b).Point in cofinite, Q.xRep 0 ≠ c :=
      (finite_preimage_xRep0 (W:=M a b) c).compl_mem_cofinite
    have hadd : Tendsto (fun Q ↦ U+Q) cofinite cofinite := (Equiv.addLeft U).injective.tendsto_cofinite
    filter_upwards [(Set.finite_singleton (0 : (M a b).Point)).compl_mem_cofinite,
      hxavoid 0,hxavoid x,hxavoid (b/x),hadd.eventually (hxavoid 0)] with Q hQ hu hxu hb hw
    cases Q with
    | zero => exact False.elim (hQ rfl)
    | some u v Q =>
      change u≠0 at hu
      change u≠x at hxu
      change u≠b/x at hb
      by_cases hx : x=0
      · subst x
        have hy : y=0 := by have h := eq_point P.1; simpa using h
        subst y; exact kernel_translate P Q hu
      have hX : X a b x≠X a b u := by
        intro he
        dsimp [X] at he
        field_simp at he
        have h0 : (x-u)*(u*x-b)=0 := by linear_combination he
        exact hb ((eq_div_iff hx).mpr (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hxu.symm))))
      apply phi_add_generic hx hu hxu.symm hX P Q
      change (U+Point.some u v Q).xRep 0 ≠ 0 at hw
      dsimp [U] at hw
      rw [Point.add_of_X_ne hxu.symm] at hw; exact hw

/-- Extend an identity valid away from finitely many translates to every
pair by adding a common auxiliary point and cancelling it. -/
theorem phi_add (a b : ℚ) [(M a b).IsElliptic] [(Dual a b).IsElliptic] [Infinite (M a b).Point]
    (P Q : (M a b).Point) : phi a b (P+Q)=phi a b P+phi a b Q := by
  have T : Tendsto (fun R ↦ Q+R) cofinite cofinite := (Equiv.addLeft Q).injective.tendsto_cofinite
  obtain ⟨R,h1,h2,h3⟩ := ((phi_eventually_add a b (P+Q)).and
    ((T.eventually (phi_eventually_add a b P)).and (phi_eventually_add a b Q))).exists
  exact add_right_cancel (b:=phi a b R) (by rw [← h1,add_assoc,h2,h3,add_assoc])

/-- At positive rational rank the explicit degree-two map is additive. -/
def hom (a b : ℚ) [(M a b).IsElliptic] [(Dual a b).IsElliptic] [Infinite (M a b).Point] :
    (M a b).Point →+ (Dual a b).Point where
  toFun := phi a b
  map_zero' := rfl
  map_add' := phi_add a b

private theorem rank_le (a b : ℚ) [(M a b).IsElliptic] [(Dual a b).IsElliptic] :
    Module.finrank ℤ (M a b).Point ≤ Module.finrank ℤ (Dual a b).Point := by
  classical
  rcases finite_or_infinite (M a b).Point with hfin|hinf
  · rw [OMACM8.cm8Rn1_finrank_int_of_finite _]; omega
  let f := (hom a b).toIntLinearMap
  have hf : (f.ker : Set (M a b).Point).Finite := by
    apply ((finite_preimage_xRep0 (W:=M a b) 0).union (Set.finite_singleton 0)).subset
    intro P hP
    change phi a b P=0 at hP
    cases P with
    | zero => exact Or.inr rfl
    | some x y P =>
      by_cases hx : x=0
      · exact Or.inl hx
      · rw [phi,dif_neg hx] at hP; cases hP
  have : Finite f.ker := hf.to_subtype
  have hker : Module.finrank ℤ f.ker=0 := OMACM8.cm8Rn1_finrank_int_of_finite _
  have : Module.Finite ℤ (M a b).Point := Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField
  have : Module.Finite ℤ (Dual a b).Point := Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField
  have hdim := f.ker.finrank_quotient_add_finrank
  rw [hker,add_zero,f.quotKerEquivRange.finrank_eq] at hdim
  rw [← hdim]; exact Submodule.finrank_le _

theorem rank_eq (a b : ℚ) [(M a b).IsElliptic] [(Dual a b).IsElliptic] :
    Module.finrank ℤ (M a b).Point = Module.finrank ℤ (Dual a b).Point := by
  let D : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num),0,0,0⟩
  have he : D • Dual (-2*a) (a^2-4*b) = M a b := by
    ext <;> simp [D,markedEq,variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆] <;> ring
  have hi : (D⁻¹ • M a b).IsElliptic := inferInstance
  have hback : D⁻¹ • M a b = Dual (-2*a) (a^2-4*b) := by rw [← he,inv_smul_smul]
  have : (Dual (-2*a) (a^2-4*b)).IsElliptic := hback ▸ hi
  have hr := (Point.equivVariableChange (M a b) D⁻¹).toIntLinearEquiv.finrank_eq
  rw [hback] at hr
  exact le_antisymm (rank_le a b) ((rank_le (-2*a) (a^2-4*b)).trans_eq hr)


private theorem localPoly_change (E : WeierstrassCurve ℚ) [E.IsElliptic] (D : VariableChange ℚ)
    (v : BSDFiniteEuler.Place ℚ) : BSDFiniteEuler.localPoly (D • E) v=BSDFiniteEuler.localPoly E v := by
  unfold BSDFiniteEuler.localPoly
  have : (E.baseChange (v.adicCompletion ℚ)).IsElliptic := by change (E.map _).IsElliptic; infer_instance
  rw [show (D • E).baseChange (v.adicCompletion ℚ) =
      D.map (algebraMap ℚ (v.adicCompletion ℚ)) • E.baseChange (v.adicCompletion ℚ) by
        exact (map_variableChange ..).symm,BSDModelInvariance.localPolynomial_change]

/-- Weak BSD is invariant under the rational two-isogeny with marked kernel,
at every rank and without integrality conditions on a and b. -/
theorem weakBSD_two_isogeny (a b : ℚ) [(M a b).IsElliptic] [(Dual a b).IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD (M a b) ↔
    WeierstrassCurve.Affine.NumberField.WeakBSD (Dual a b) := by
  let d : ℚ := (a.den:ℚ)*b.den
  have hd : d≠0 := mul_ne_zero (by exact_mod_cast a.den_ne_zero) (by exact_mod_cast b.den_ne_zero)
  let D : VariableChange ℚ := ⟨(Units.mk0 d hd)⁻¹,0,0,0⟩
  let A : ℤ := a.num*(a.den:ℤ)*b.den^2
  let B : ℤ := b.num*(a.den:ℤ)^4*b.den^3
  have hA : a*(a.den:ℚ)=a.num := (eq_div_iff (by exact_mod_cast a.den_ne_zero)).mp a.num_div_den.symm
  have hB : b*(b.den:ℚ)=b.num := (eq_div_iff (by exact_mod_cast b.den_ne_zero)).mp b.num_div_den.symm
  have h1 : (A:ℚ)=d^2*a := by dsimp [A,d]; push_cast; rw [← hA]; ring
  have h2 : (B:ℚ)=d^4*b := by dsimp [B,d]; push_cast; rw [← hB]; ring
  have hs : D • M a b=M (A:ℚ) (B:ℚ) := by
    ext <;> simp [D,markedEq,variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,h1,h2]
  have ht : D • Dual a b=Dual (A:ℚ) (B:ℚ) := by
    ext <;> simp [D,markedEq,variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,h1,h2] <;> ring
  have : (markedEq (A:ℚ) (B:ℚ)).IsElliptic := by change (M (A:ℚ) (B:ℚ)).IsElliptic; rw [← hs]; infer_instance
  have : (markedEq (-2*(A:ℚ)) ((A:ℚ)^2-4*B)).IsElliptic := by change (Dual (A:ℚ) (B:ℚ)).IsElliptic; rw [← ht]; infer_instance
  apply BSDFiniteEuler.weakBSD_iff_of_cofinite_localPoly _ _ _ (rank_eq a b)
  filter_upwards [two_isogeny_cofinite A B] with v hv
  exact calc
    _ = BSDFiniteEuler.localPoly (D • M a b) v := (localPoly_change _ _ _).symm
    _ = BSDFiniteEuler.localPoly (D • Dual a b) v := by rw [hs,ht]; exact hv
    _ = _ := localPoly_change _ _ _

end BSDTwoIsogenyMap

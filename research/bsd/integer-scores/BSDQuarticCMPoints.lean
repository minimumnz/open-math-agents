import BSDRankZeroIsogenyClass

/-! A uniform bound on rational points in the analytic rank-zero twists with j = 287496. -/
namespace BSDQuarticCMPoints
open WeierstrassCurve WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap BSDGoodTraces
open BSDRankZeroIsogenyClass
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2

private theorem no_triangle {n : ℕ} (hn : Squarefree n) (hr : Module.finrank ℤ (congruentCurve n).Point = 0) :
    ¬ ∃ a b c : ℚ, 0<a ∧ 0<b ∧ a^2+b^2=c^2 ∧ a*b=2*(n:ℚ) := by
  intro h
  obtain ⟨r,s,w,hs,hrs,_,hodd,he⟩ := exists_rs_of_isCongruent hn h
  exact BSDTriangleRankZero.no_triangle hn.ne_zero hr hs hrs hodd he

private theorem nonsquare_two (q : ℚ) : q^2 ≠ 2 := by
  intro he
  exact (by norm_num : ¬ IsSquare (2:ℚ)) ⟨q,by simpa [pow_two] using he.symm⟩

private theorem abscissa {n : ℕ} (hn : Squarefree n) (hr : Module.finrank ℤ (congruentCurve n).Point = 0)
    {t x y : ℚ} (ht : t^2=(n:ℚ)^2) (hx : x≠0) (h : y^2=x^3+6*t*x^2+t^2*x) :
    x=t ∨ x= -t := by
  have ht0 : t≠0 := by intro e; exact (pow_ne_zero 2 (by exact_mod_cast hn.ne_zero : (n:ℚ)≠0)) (by simpa [e] using ht.symm)
  let X := (x+t)^2/(4*x)
  let Y := y*(1-t^2/x^2)/8
  have he : Y^2 = X^3-(n:ℚ)^2*X := by
    dsimp [X,Y]
    rw [div_pow,mul_pow,h,←ht]
    field_simp
    ring
  have coords := ((four_points_affine (by exact_mod_cast hn.ne_zero.bot_lt) (no_triangle hn hr) X Y).mp he).2
  have hit : X=0 ∨ X=t ∨ X= -t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with ht' | ht' <;> rw [ht'] <;> aesop
  rcases hit with h0 | hp | hm
  · right
    have heq := (div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero (by norm_num) hx)
    exact add_eq_zero_iff_eq_neg.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp heq)
  · left
    have heq := (div_eq_iff (mul_ne_zero (by norm_num) hx)).mp hp
    have hz : (x-t)^2=0 := by linear_combination heq
    exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp hz)
  · have heq := (div_eq_iff (mul_ne_zero (by norm_num) hx)).mp hm
    exfalso
    apply nonsquare_two ((x+3*t)/(2*t))
    field_simp
    linear_combination heq

private theorem incompatible {t y z : ℚ} (ht : t≠0) (hy : y^2=8*t^3) (hz : z^2=4*t^3) : False := by
  have hz0 : z≠0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0)] at hz
    exact (mul_ne_zero (by norm_num : (4:ℚ)≠0) (pow_ne_zero 3 ht)) hz.symm
  apply nonsquare_two (y/z)
  field_simp
  linear_combination hy-2*hz

private theorem same_x {n : ℕ} (hn : Squarefree n) (hr : Module.finrank ℤ (congruentCurve n).Point=0)
    {t x y x' y' : ℚ} (ht : t^2=(n:ℚ)^2) (hx : x≠0) (hx' : x'≠0)
    (h : y^2=x^3+6*t*x^2+t^2*x) (h' : y'^2=x'^3+6*t*x'^2+t^2*x') : x=x' := by
  have ht0 : t≠0 := by intro e; exact (pow_ne_zero 2 (by exact_mod_cast hn.ne_zero : (n:ℚ)≠0)) (by simpa [e] using ht.symm)
  rcases abscissa hn hr ht hx h with rfl|rfl <;> rcases abscissa hn hr ht hx' h' with hpos|hneg
  · exact hpos.symm
  · rw [hneg] at h'
    exact (incompatible ht0 (y:=y) (z:=y') (by linear_combination h) (by linear_combination h')).elim
  · rw [hpos] at h'
    exact (incompatible ht0 (y:=y') (z:=y) (by linear_combination h') (by linear_combination h)).elim
  · exact hneg.symm

private def pointCode (t : ℚ) : (M (6*t) (t^2)).Point → Fin 4
  | .zero => 0
  | .some x y _ => if x=0 then 1 else if 0≤y then 2 else 3

private theorem equation {t x y : ℚ} (h : (M (6*t) (t^2)).Nonsingular x y) :
    y^2=x^3+6*t*x^2+t^2*x := by
  simpa [Affine.equation_iff,markedEq,sub_eq_add_neg,add_assoc] using h.1

private theorem code_injective {n : ℕ} (hn : Squarefree n) (hr : Module.finrank ℤ (congruentCurve n).Point=0)
    {t : ℚ} (ht : t^2=(n:ℚ)^2) : Function.Injective (pointCode t) := by
  intro P Q he
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h => simp [pointCode] at he; split_ifs at he <;> contradiction
  | some x y h =>
    cases Q with
    | zero => simp [pointCode] at he; split_ifs at he <;> contradiction
    | some x' y' h' =>
      have a := equation h
      have b := equation h'
      change (if x=0 then (1:Fin 4) else if 0≤y then 2 else 3) =
        (if x'=0 then 1 else if 0≤y' then 2 else 3) at he
      split_ifs at he with hx hy hx' hy' <;> try contradiction
      all_goals simp only [Point.some.injEq]
      all_goals first
        | exact ⟨by grind, by grind⟩
        | have eq := same_x hn hr ht (by assumption) (by assumption) a b
          subst x'
          exact ⟨rfl,by nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp (a.trans b.symm)]⟩

theorem four_point_bound_of_rank_zero (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496)
    (hE : Module.finrank ℤ E.Point=0) : Nonempty (E.Point ↪ Fin 4) := by
  obtain ⟨n,t,V,hn,ht,rfl⟩ := marked_model_of_j E hj
  have ht0 : (t:ℚ) ≠ 0 := by intro e; exact (pow_ne_zero 2 (by exact_mod_cast hn.ne_zero : (n:ℚ)≠0)) (by simpa [e] using ht.symm)
  haveI := marked_elliptic ht0
  have eq := (change _ V).trans (marked_representative hn t ht)
  have hr : Module.finrank ℤ (congruentCurve n).Point=0 := (congrArg Prod.fst eq).symm.trans hE
  exact ⟨(Point.equivVariableChange _ V).toEquiv.toEmbedding.trans
    ⟨pointCode _,code_injective hn hr ht⟩⟩

theorem four_point_bound (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) (h0 : meromorphicOrderAt L 1=0) :
    Nonempty (E.Point ↪ Fin 4) :=
  four_point_bound_of_rank_zero E hj (rank_zero_of_j E hj L hL h0)

theorem card_two_or_four_of_rank_zero (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496)
    (hr : Module.finrank ℤ E.Point=0) :
    Nat.card E.Point=2 ∨ Nat.card E.Point=4 := by
  obtain ⟨f⟩ := four_point_bound_of_rank_zero E hj hr
  haveI : Finite E.Point := Finite.of_injective f f.injective
  have hpos := Nat.card_pos (α:=E.Point)
  have hle : Nat.card E.Point≤4 := by simpa using Nat.card_le_card_of_injective f f.injective
  obtain ⟨n,t,V,hn,ht,h⟩ := marked_model_of_j E hj
  have ht0 : (t:ℚ)≠0 := by intro e; exact (pow_ne_zero 2 (by exact_mod_cast hn.ne_zero : (n:ℚ)≠0)) (by simpa [e] using ht.symm)
  haveI := marked_elliptic ht0
  let W := M (6*(t:ℚ)) ((t:ℚ)^2)
  have horigin : W.Equation 0 0 := by simp [W,markedEq,Affine.equation_iff]
  let P := Point.mk horigin
  have hp : P ≠ 0 := Point.some_ne_zero _
  have h2 : (2:ℕ) • P=0 := by
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [W,markedEq,Affine.negY]
  have hd := addOrderOf_dvd_natCard P
  rw [addOrderOf_eq_prime h2 hp] at hd
  have heq : Nat.card E.Point=Nat.card W.Point := by rw [h]; exact Nat.card_congr (Point.equivVariableChange W V).toEquiv
  rw [←heq] at hd
  omega

theorem card_two_or_four (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) (h0 : meromorphicOrderAt L 1=0) :
    Nat.card E.Point=2 ∨ Nat.card E.Point=4 :=
  card_two_or_four_of_rank_zero E hj (rank_zero_of_j E hj L hL h0)

theorem uniform_two_power_bound (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) (h0 : meromorphicOrderAt L 1=0)
    (m : ℕ) : Nonempty ((E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^m)).range) ↪ Fin 4) := by
  obtain ⟨f⟩ := four_point_bound E hj L hL h0
  exact ⟨(Function.Embedding.ofSurjective _ QuotientAddGroup.mk_surjective).trans f⟩

private theorem marked_card {n : ℕ} (hn : Squarefree n) (t : ℤ) (ht : (t:ℚ)^2=(n:ℚ)^2)
    (hr : Module.finrank ℤ (congruentCurve n).Point=0) :
    Nat.card (M (6*(t:ℚ)) ((t:ℚ)^2)).Point = if IsSquare (t:ℚ) ∨ IsSquare (2*(t:ℚ)) then 4 else 2 := by
  classical
  let d : ℚ := t
  have hd : d ≠ 0 := by intro e; exact (pow_ne_zero 2 (by exact_mod_cast hn.ne_zero : (n:ℚ)≠0)) (by change (t:ℚ)=0 at e; simpa [e] using ht.symm)
  let W := M (6*d) (d^2)
  haveI : W.IsElliptic := marked_elliptic hd
  have eq0 : W.Equation 0 0 := by simp [W,markedEq,Affine.equation_iff]
  let O := Point.mk eq0
  have hO : O≠0 := Point.some_ne_zero _
  have emb := code_injective hn hr ht
  haveI : Finite W.Point := Finite.of_injective (pointCode d) emb
  letI := Fintype.ofFinite W.Point
  change Nat.card W.Point = if IsSquare d ∨ IsSquare (2*d) then 4 else 2
  by_cases sq : IsSquare d ∨ IsSquare (2*d)
  · rw [if_pos sq]
    obtain ⟨x,y,hx,he⟩ : ∃ x y : ℚ, x≠0 ∧ W.Equation x y := by
      rcases sq with ⟨z,hz⟩ | ⟨z,hz⟩
      · refine ⟨-d,2*d*z,neg_ne_zero.mpr hd,?_⟩
        simp only [W,markedEq,Affine.equation_iff]
        rw [hz]; ring
      · refine ⟨d,2*d*z,hd,?_⟩
        simp only [W,markedEq,Affine.equation_iff]
        linear_combination -4*d^2*hz
    let Q := Point.mk he
    have hQ : Q≠0 := Point.some_ne_zero _
    have hQO : Q≠O := by intro h; exact hx (Point.some.inj h).1
    have three : 3 ≤ Nat.card W.Point := by
      rw [Nat.card_eq_fintype_card]
      have hcard : ({Q,O,0} : Finset W.Point).card=3 := by simp [hQO,hQ,hO]
      rw [←hcard]
      exact Finset.card_le_univ _
    have hJ : W.j=287496 := by
      haveI := cm_elliptic hd
      have hj := cm_j d
      simpa only [←marked_short, variableChange_j] using hj
    exact (card_two_or_four_of_rank_zero W hJ ((congrArg Prod.fst (marked_representative hn t ht)).trans hr)).resolve_left (by omega)
  · rw [if_neg sq,Nat.card_eq_fintype_card]
    have root (x y : ℚ) (he : W.Nonsingular x y) : x=0 ∧ y=0 := by
      have hy := equation he
      change y^2=x^3+6*d*x^2+d^2*x at hy
      by_cases hx : x=0
      · exact ⟨hx,by simpa [hx] using hy⟩
      exfalso
      rcases abscissa hn hr ht hx hy with hp|hp
      · apply sq
        right
        refine ⟨y/(2*d),?_⟩
        change x=d at hp
        rw [hp] at hy
        field_simp
        linear_combination -hy
      · apply sq
        left
        refine ⟨y/(2*d),?_⟩
        change x= -d at hp
        rw [hp] at hy
        field_simp
        linear_combination -hy
    have all : (Finset.univ : Finset W.Point) = {O,0} := by
      ext P
      cases P with
      | zero => simp [Point.zero_def]
      | some x y h =>
        obtain ⟨rfl,rfl⟩ := root x y h
        simp [O,Point.mk]
    change (Finset.univ : Finset W.Point).card = 2
    rw [all]
    simp [hO]

private theorem normalized_squares {n : ℕ} (hn : Squarefree n) (t : ℤ) (ht : (t:ℚ)^2=(n:ℚ)^2) :
    IsSquare (t:ℚ) ∨ IsSquare (2*(t:ℚ)) ↔ t=1 ∨ t=2 := by
  constructor
  · intro h
    have hnn : 0 ≤ (t:ℚ) := by
      rcases h with ⟨z,h⟩ | ⟨z,h⟩ <;> nlinarith [sq_nonneg z]
    have ht' : (t:ℚ)=(n:ℚ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
      · exact h
      · have : 0<(n:ℚ) := by exact_mod_cast hn.ne_zero.bot_lt
        linarith
    rw [ht'] at h
    rcases h with h | h
    · obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp h
      have hu := hn z (by rw [hz])
      have hz1 := Nat.isUnit_iff.mp hu
      have : n=1 := by simpa [hz1] using hz
      left; exact_mod_cast (show (t:ℚ)=1 by simpa [this] using ht')
    · have h' : IsSquare ((2*n:ℕ):ℚ) := by simpa using h
      obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp h'
      have hdiv : 2 ∣ z := or_self_iff.mp (Nat.prime_two.dvd_mul.mp (hz ▸ dvd_mul_right 2 n))
      obtain ⟨b,rfl⟩ := hdiv
      have he : 2*n=2*(2*(b*b)) := by rw [hz]; ring
      have hn' := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) he
      have hu := hn b (by rw [hn']; exact dvd_mul_left _ _)
      have hb := Nat.isUnit_iff.mp hu
      have : n=2 := by simpa [hb] using hn'
      right; exact_mod_cast (show (t:ℚ)=2 by simpa [this] using ht')
  · rintro (rfl|rfl) <;> norm_num

/-- With the signed squarefree parameter, the complete rational point count is explicit. -/
theorem rational_point_count (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) (h0 : meromorphicOrderAt L 1=0) :
    ∃ (n : ℕ) (t : ℤ) (V : VariableChange ℚ), Squarefree n ∧ (t:ℚ)^2=(n:ℚ)^2 ∧
      E=V • M (6*(t:ℚ)) ((t:ℚ)^2) ∧ Nat.card E.Point = if t=1 ∨ t=2 then 4 else 2 := by
  obtain ⟨n,t,V,hn,ht,he⟩ := marked_model_of_j E hj
  refine ⟨n,t,V,hn,ht,he,?_⟩
  have ht0 : (t:ℚ)≠0 := by intro e; exact (pow_ne_zero 2 (by exact_mod_cast hn.ne_zero : (n:ℚ)≠0)) (by simpa [e] using ht.symm)
  haveI := marked_elliptic ht0
  have hr := rank_zero_of_j E hj L hL h0
  rw [he] at hr ⊢
  have eq := (change _ V).trans (marked_representative hn t ht)
  have hc := (congrArg Prod.fst eq).symm.trans hr
  rw [Nat.card_congr (Point.equivVariableChange _ V).toEquiv,marked_card hn t ht hc]
  simp only [normalized_squares hn t ht]

end BSDQuarticCMPoints

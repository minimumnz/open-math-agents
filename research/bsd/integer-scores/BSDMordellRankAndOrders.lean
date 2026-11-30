import BSDMordellGoodPrimes
import BSDMordellThreeIsogeny

/-! Weak BSD and the full set of central orders transfer between a rational
Mordell curve and its degree-three partner. At j = 0 it suffices to treat the
positive integral coefficients with no prime sixth-power divisor. -/
namespace BSDMordellRankAndOrders
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDRankZeroIsogenyClass
open BSDPrimitiveModels BSDModelInvariance BSDFiniteEuler

theorem integral_partner (b : ℤ) (hb : b≠0) :
    rankAndOrders (curve (b:ℚ))=rankAndOrders (curve (-27*(b:ℚ))) := by
  classical
  refine Prod.ext (BSDMordellThreeIsogeny.rank_eq _ (by exact_mod_cast hb)) ?_
  have fin : {v | ¬localPoly (curve (b:ℚ)) v=localPoly (curve (-27*(b:ℚ))) v}.Finite :=
    BSDMordellGoodPrimes.cofinite_integer b hb
  have eq v (hv : v∉fin.toFinset) : localPoly (curve (b:ℚ)) v=localPoly (curve (-27*(b:ℚ))) v :=
    by simpa using hv
  ext k
  constructor
  · rintro ⟨L,hL,ho⟩
    obtain ⟨F,hF,he⟩ := transfer _ _ fin.toFinset eq hL
    exact ⟨F,hF,(he 1 (by norm_num)).trans ho⟩
  · rintro ⟨L,hL,ho⟩
    obtain ⟨F,hF,he⟩ := transfer _ _ fin.toFinset (fun v hv ↦ (eq v hv).symm) hL
    exact ⟨F,hF,(he 1 (by norm_num)).trans ho⟩

theorem rational_partner (b : ℚ) (hb : b≠0) :
    rankAndOrders (curve b)=rankAndOrders (curve (-27*b)) := by
  let t : ℤ := b.num*(b.den:ℤ)^5
  let d := (b.den:ℚ)
  have hd : d≠0 := by dsimp [d]; exact_mod_cast b.den_ne_zero
  have hnum := (eq_div_iff hd).mp b.num_div_den.symm
  have h : (t:ℚ)=d^6*b := by dsimp [t,d]; push_cast; rw [←hnum]; ring
  have ht : (t:ℚ)≠0 := h ▸ mul_ne_zero (pow_ne_zero _ hd) hb
  have := elliptic ht
  have := elliptic (b:= -27*(t:ℚ)) (mul_ne_zero (by norm_num) ht)
  have hc := dilation_curve hd h
  have hc' := dilation_curve (b:= -27*b) (c:= -27*(t:ℚ)) hd (by rw [h]; ring)
  have eq1 := BSDRankZeroIsogenyClass.change (curve (t:ℚ)) (dilation d hd)
  have eq2 := BSDRankZeroIsogenyClass.change (curve (-27*(t:ℚ))) (dilation d hd)
  rw [hc] at eq1
  rw [hc'] at eq2
  exact eq1.trans ((integral_partner t (by exact_mod_cast ht)).trans eq2.symm)

theorem weakBSD_partner (b : ℚ) (hb : b≠0) :
    NumberField.WeakBSD (curve b) ↔ NumberField.WeakBSD (curve (-27*b)) :=
  weakBSD_iff_of_rankAndOrders (rational_partner b hb)

private theorem positive_primitive (b : ℚ) (hb : 0<b) :
    ∃ n : ℤ, 0<n ∧ Primitive 0 n ∧ rankAndOrders (curve b)=rankAndOrders (curve (n:ℚ)) := by
  have := elliptic hb.ne'
  obtain ⟨D,a,n,hP,hD⟩ := exists_primitiveShort (curve b)
  have hc := congrArg WeierstrassCurve.c₄ hD
  rw [variableChange_c₄] at hc
  have ha : a=0 := by
    simp [curve,integralShort,WeierstrassCurve.c₄,b₂,b₄] at hc
    exact_mod_cast hc
  subst a
  have h6 := congrArg WeierstrassCurve.c₆ hD
  rw [variableChange_c₆] at h6
  have hr : (n:ℚ)=((D.u⁻¹:ℚˣ):ℚ)^6*b := by
    simp [curve,integralShort,WeierstrassCurve.c₆,b₂,b₄,b₆] at h6
    rw [Units.val_inv_eq_inv_val,inv_pow]
    linarith
  have hn : 0<(n:ℚ) := by rw [hr]; exact mul_pos (Even.pow_pos (by decide : Even 6) (D.u⁻¹).ne_zero) hb
  have he := BSDRankZeroIsogenyClass.change (curve b) D
  rw [hD] at he
  exact ⟨n,by exact_mod_cast hn,hP,he.symm⟩

theorem j_zero_representative (E : Affine ℚ) [E.IsElliptic] (hj : E.j=0) :
    ∃ n : ℤ, 0<n ∧ (∀ p : ℕ, p.Prime → ¬ (p:ℤ)^6 ∣ n) ∧
      rankAndOrders E=rankAndOrders (curve (n:ℚ)) := by
  obtain ⟨D,a,b,hP,hD⟩ := exists_primitiveShort E
  have hc := congrArg WeierstrassCurve.c₄ hD
  rw [variableChange_c₄,E.j_eq_zero_iff.mp hj,mul_zero] at hc
  have ha : a=0 := by
    simp [integralShort,WeierstrassCurve.c₄,b₂,b₄] at hc
    exact_mod_cast hc
  subst a
  have hi : (integralShort 0 b).IsElliptic := hD ▸ (inferInstance : (D • E).IsElliptic)
  have hb : (b:ℚ)≠0 := by
    intro hz
    have hd := (integralShort 0 b).isUnit_Δ.ne_zero
    apply hd
    simp [integralShort,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,hz]
  have hE := BSDRankZeroIsogenyClass.change E D
  rw [hD] at hE
  have rep : ∃ n : ℤ, 0<n ∧ Primitive 0 n ∧ rankAndOrders (curve (b:ℚ))=rankAndOrders (curve (n:ℚ)) := by
    rcases lt_or_gt_of_ne hb with hn|hp
    · obtain ⟨n,hn',hP',he⟩ := positive_primitive (-27*b) (mul_pos_of_neg_of_neg (by norm_num) hn)
      exact ⟨n,hn',hP',(rational_partner _ hb).trans he⟩
    · exact ⟨b,by exact_mod_cast hp,hP,rfl⟩
  obtain ⟨n,hn,hPn,hrep⟩ := rep
  exact ⟨n,hn,fun p hp h ↦ hPn p hp ⟨dvd_zero _,h⟩,hE.symm.trans hrep⟩

theorem j_zero_weakBSD_iff :
    (∀ (E : Affine ℚ) [E.IsElliptic], E.j=0 → NumberField.WeakBSD E) ↔
    (∀ n : ℤ, 0<n → (∀ p : ℕ, p.Prime → ¬ (p:ℤ)^6 ∣ n) → NumberField.WeakBSD (curve (n:ℚ))) := by
  constructor
  · intro H n hn _
    have := elliptic (b:=(n:ℚ)) (by exact_mod_cast hn.ne')
    apply H
    apply WeierstrassCurve.j_eq_zero
    simp [curve,WeierstrassCurve.c₄,b₂,b₄]
  · intro H E _ hj
    obtain ⟨n,hn,hp,he⟩ := j_zero_representative E hj
    exact (weakBSD_iff_of_rankAndOrders he).mpr (H n hn hp)

end BSDMordellRankAndOrders

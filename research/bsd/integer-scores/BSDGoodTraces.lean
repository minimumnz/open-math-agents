import BSDFiniteEuler
import BSDModelInvariance
import BSDTwoIsogenyDescent
import BSDTwoIsogenyTrace

/-! Good-prime point counts transfer complex orders. Application to the marked
two-isogeny y²=x(x²+ax+b) over the rationals. -/

open WeierstrassCurve Filter BSDFiniteEuler

namespace BSDGoodTraces

private theorem discr_ne_zero (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (D : VariableChange ℚ) (h : D • E = W.map (Int.castRingHom ℚ)) :
    W.Δ ≠ 0 := by
  have H : (W.map (Int.castRingHom ℚ)).IsElliptic := h ▸ (inferInstance : (D • E).IsElliptic)
  have hn := ((W.map (Int.castRingHom ℚ)).isElliptic_iff.mp H).ne_zero
  intro he; apply hn; rw [map_Δ,he,map_zero]

/-- Only ordinary finite-field point counts at sufficiently large good
rational primes are required. The integral models may differ from the
given rational equations. -/
theorem localPoly_eq_of_good_counts (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic]
    (W V : WeierstrassCurve ℤ) (D T : VariableChange ℚ)
    (hE : D • E = W.map (Int.castRingHom ℚ)) (hF : T • F = V.map (Int.castRingHom ℚ))
    (B : ℕ) (hc : ∀ p : Nat.Primes, B < p.val → ¬ (p.val:ℤ) ∣ W.Δ → ¬ (p.val:ℤ) ∣ V.Δ →
      Nat.card (W.map (Int.castRingHom (ZMod p.val))).toAffine.Point =
      Nat.card (V.map (Int.castRingHom (ZMod p.val))).toAffine.Point) :
    ∀ᶠ v in cofinite, localPoly E v=localPoly F v := by
  let p (v : Place ℚ) := (Rat.HeightOneSpectrum.primesEquiv v).val
  have hinj : Function.Injective p := Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  have hlim : Tendsto p cofinite atTop := Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite
  have ng (m : ℤ) (hm : m≠0) (q : ℕ) (hq : m.natAbs<q) : ¬ (q:ℤ) ∣ m := by
    intro hd
    have hd' : q ∣ m.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact hq.not_ge (Nat.le_of_dvd (by omega) hd')
  filter_upwards [hlim.eventually (eventually_gt_atTop (max B (max W.Δ.natAbs V.Δ.natAbs)))] with v hv
  let P := Rat.HeightOneSpectrum.primesEquiv v
  have hw := ng W.Δ (discr_ne_zero W E D hE) (p v) (by omega)
  have hv' := ng V.Δ (discr_ne_zero V F T hF) (p v) (by omega)
  have he := OMABridge.localPolynomial_at_prime E W D hE P hw
  have hf := OMABridge.localPolynomial_at_prime F V T hF P hv'
  have hs : Rat.HeightOneSpectrum.primesEquiv.symm P=v := Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v
  change localPoly E (Rat.HeightOneSpectrum.primesEquiv.symm P)=_ at he
  change localPoly F (Rat.HeightOneSpectrum.primesEquiv.symm P)=_ at hf
  rw [hs] at he hf
  rw [he,hf,hc P (by change B < p v; omega) hw hv']

/-- The marked Weierstrass equation over a general ring. -/
def markedEq {R : Type*} [Ring R] (a b : R) : WeierstrassCurve R := ⟨0,a,0,b,0⟩

private theorem map_marked {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    (markedEq a b).map f = markedEq (f a) (f b) := by ext <;> simp [markedEq]

private theorem marked_discr {R : Type*} [CommRing R] (a b : R) :
    (markedEq a b).Δ=16*b^2*(a^2-4*b) := by
  simp [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,markedEq]; ring

private theorem marked_count (p : ℕ) [Fact p.Prime] (hp2 : p≠2) (a b : ZMod p)
    [(markedEq a b).IsElliptic] :
    (Nat.card (markedEq a b).toAffine.Point:ℤ) =
      (p:ℤ)+1+ ∑ x : ZMod p, quadraticChar (ZMod p) (x*(x^2+a*x+b)) := by
  let W := markedEq a b
  have heq (x y : ZMod p) : W.toAffine.Nonsingular x y ↔ y^2=x*(x^2+a*x+b) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,WeierstrassCurve.Affine.equation_iff]
    simp [W,markedEq]; ring_nf
  let e := W.toAffine.nonsingularPointEquiv.trans
    (Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy ↦ heq xy.1 xy.2)))
  rw [Nat.card_congr e,Finite.card_option,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Nat.cast_add,Nat.cast_one,Finset.natCast_card_filter,Fintype.sum_prod_type]
  simp_rw [OMACM2.cm2C_sum_ite_sq_eq (OMACM2.cm2C_ringChar_ne_two p hp2)]
  rw [Finset.sum_add_distrib]; simp [ZMod.card]; ring

private theorem reduction_elliptic (p : Nat.Primes) (W : WeierstrassCurve ℤ)
    (h : ¬ (p.val:ℤ) ∣ W.Δ) : (W.map (Int.castRingHom (ZMod p.val))).IsElliptic := by
  have : Fact p.val.Prime := ⟨p.2⟩
  rw [WeierstrassCurve.isElliptic_iff,map_Δ,isUnit_iff_ne_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h

/-- Analytic comparison for every integral marked two-isogeny pair, with
the exceptions at 2 and the two model discriminants handled by the general
finite Euler factor theorem. -/
theorem two_isogeny_cofinite (a b : ℤ) [(markedEq (a:ℚ) (b:ℚ)).IsElliptic]
    [(markedEq (-2*(a:ℚ)) ((a:ℚ)^2-4*b)).IsElliptic] :
    ∀ᶠ v in cofinite, localPoly (markedEq (a:ℚ) (b:ℚ)) v =
      localPoly (markedEq (-2*(a:ℚ)) ((a:ℚ)^2-4*b)) v := by
  apply localPoly_eq_of_good_counts _ _ (markedEq a b) (markedEq (-2*a) (a^2-4*b)) 1 1
    (by simp [map_marked]) (by simp [map_marked]) 2
  intro p hp2 hW hV
  have : Fact p.val.Prime := ⟨p.2⟩
  have h1 := reduction_elliptic p _ hW
  have h2 := reduction_elliptic p _ hV
  simp only [map_marked,Int.coe_castRingHom,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_sub,Int.cast_pow] at h1 h2 ⊢
  have hb : (b : ZMod p.val) ≠ 0 := by
    intro hz
    have hd := ((markedEq (a:ZMod p.val) (b:ZMod p.val)).isElliptic_iff.mp h1).ne_zero
    exact hd (by rw [marked_discr,hz]; ring)
  apply Int.natCast_inj.mp
  rw [marked_count _ (by omega),marked_count _ (by omega)]
  rw [BSDTwoIsogeny.two_isogeny_sum (OMACM2.cm2C_ringChar_ne_two p.val (by omega)) (a:ZMod p.val) _ hb]
  congr 1; apply Finset.sum_congr rfl; intro x _; congr 1; ring

/-- A rank-zero proof of weak BSD transfers to the dual marked curve
without evaluating its bad-prime Euler factors individually. -/
theorem weakBSD_two_isogeny_rank_zero (a b : ℤ)
    [(markedEq (a:ℚ) (b:ℚ)).IsElliptic] [(markedEq (-2*(a:ℚ)) ((a:ℚ)^2-4*b)).IsElliptic]
    (h0 : Module.finrank ℤ (markedEq (a:ℚ) (b:ℚ)).toAffine.Point=0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (markedEq (a:ℚ) (b:ℚ)).toAffine ↔
    WeierstrassCurve.Affine.NumberField.WeakBSD (markedEq (-2*(a:ℚ)) ((a:ℚ)^2-4*b)).toAffine := by
  apply weakBSD_iff_of_cofinite_localPoly _ _ (two_isogeny_cofinite a b)
  have : (BSDTwoIsogeny.marked (a:ℚ) (b:ℚ)).IsElliptic := (inferInstance : (markedEq (a:ℚ) (b:ℚ)).IsElliptic)
  have : (BSDTwoIsogeny.marked (-2*(a:ℚ)) ((a:ℚ)^2-4*b)).IsElliptic :=
    (inferInstance : (markedEq (-2*(a:ℚ)) ((a:ℚ)^2-4*b)).IsElliptic)
  exact h0.trans (((BSDTwoIsogeny.two_isogeny_rank_zero_iff (a:ℚ) (b:ℚ)).mp h0).symm)

end BSDGoodTraces

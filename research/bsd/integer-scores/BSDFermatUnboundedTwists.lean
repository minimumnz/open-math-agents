import BSDFermatPolynomialTwists
import BSDFermatQuadraticCriterion
import BSDFermatRankDivisibility

/-! Unbounded squarefree positive twisting parameters in the even-sign
Fermat family with two independent rational descent classes. -/
namespace BSDFermatUnboundedTwists
open BSDFermatPolynomialTwists BSDFermatTwistParity BSDMordellScaling

private theorem normalized {v : ℕ} (hv : 0<v) (hm : v ≡ 1 [MOD 48]) :
    ∃ d m : ℕ, 0 < m ∧ Squarefree d ∧ d%12=1 ∧ D (v:ℤ)=(m:ℤ)^2*d := by
  have modv : (v:ZMod 48)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  have modD : ((D (v:ℤ):ℤ):ZMod 48)=4 := by unfold D F s; push_cast; rw [modv]; decide
  have hr : D (v:ℤ)%48=4 := (ZMod.intCast_eq_intCast_iff' (D (v:ℤ)) 4 48).mp modD
  have vp : (0:ℤ)<v := by exact_mod_cast hv
  have dp : 0<D (v:ℤ) := by unfold D; exact mul_pos (by positivity) (F_pos vp)
  let n := (D (v:ℤ)/4).toNat
  have hn : (n:ℤ)=D (v:ℤ)/4 := Int.toNat_of_nonneg (by omega)
  have ne : D (v:ℤ)=4*(n:ℤ) := by omega
  have nm : n%12=1 := by omega
  obtain ⟨d,b,eq,sf⟩ := Nat.sq_mul_squarefree n
  have rel : (b:ZMod 12)^2*d=1 := by
    have e := congrArg (fun i : ℕ ↦ (i:ZMod 12)) eq
    push_cast at e
    exact e.trans (by simpa using (ZMod.natCast_eq_natCast_iff' n 1 12).mpr nm)
  have inv : ∀ x y : ZMod 12, x^2*y=1 → y=1 := by decide
  have ed : d%12=1 := (ZMod.natCast_eq_natCast_iff' d 1 12).mp (by simpa using inv _ _ rel)
  have bp : 0<b := by
    by_contra! bad
    have e : b=0 := by omega
    rw [e] at eq
    norm_num at eq
    omega
  refine ⟨d,2*b,by omega,sf,ed,?_⟩
  rw [ne,←eq]; push_cast; ring

private theorem transfer {v d m : ℕ} (hv : 0<v) (hm : 0 < m) (h7 : v ≡ 1 [MOD 7])
    (h13 : v ≡ 1 [MOD 13]) (eq : D (v:ℤ)=(m:ℤ)^2*d) :
    2 ≤ Module.finrank ℤ (E (d:ℤ)).Point := by
  have vp : (0:ℤ)<v := by exact_mod_cast hv
  have dp : 0<D (v:ℤ) := by unfold D; exact mul_pos (by positivity) (F_pos vp)
  have bn : (16*D (v:ℤ)^3:ℤ)≠0 := by positivity
  let := elliptic (b:=((16*D (v:ℤ)^3:ℤ):ℚ)) (by exact_mod_cast bn)
  have iso := scale (b:=((16*(d:ℤ)^3:ℤ):ℚ)) (c:=((16*D (v:ℤ)^3:ℤ):ℚ)) (u:=(m:ℚ))
    (by exact_mod_cast hm.ne') (by rw [eq]; push_cast; ring)
  exact iso.toIntLinearEquiv.finrank_eq.symm ▸ rank_ge_two hv h7 h13

/-- Every prime p > 2 congruent to one modulo 4368 gives a positive squarefree
twist d = 1 modulo 12 of rank at least two, with p dividing d. -/
theorem of_prime {p : ℕ} (hp : p.Prime) (hp2 : 2<p) (cong : p ≡ 1 [MOD 4368]) :
    ∃ d m : ℕ, Squarefree d ∧ d%12=1 ∧ p∣d ∧ D (p:ℤ)=(m:ℤ)^2*d ∧
      2 ≤ Module.finrank ℤ (E (d:ℤ)).Point := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,m,pm,sf,dm,eq⟩ := normalized hp.pos (cong.of_dvd (by decide))
  refine ⟨d,m,sf,dm,?_,eq,transfer hp.pos pm (cong.of_dvd (by decide)) (cong.of_dvd (by decide)) eq⟩
  by_contra h
  have dn : d≠0 := by omega
  have hval := valuation hp2
  rw [eq] at hval
  push_cast at hval
  rw [padicValRat.mul (pow_ne_zero 2 (by exact_mod_cast pm.ne')) (by exact_mod_cast dn),padicValRat.pow] at hval
  have z : padicValRat p (d:ℚ)=0 := by
    change padicValRat p (((d:ℤ):ℚ))=0
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd (by exact_mod_cast h)]
    rfl
  rw [z] at hval
  omega

theorem unbounded (H : ℕ) : ∃ d : ℕ, H<d ∧ Squarefree d ∧ d%12=1 ∧
    2 ≤ Module.finrank ℤ (E (d:ℤ)).Point := by
  obtain ⟨p,hp,gt,cong⟩ := Nat.exists_prime_gt_modEq_one (k:=4368) (H+2) (by decide)
  obtain ⟨d,_,sf,dm,dvd,_,rank⟩ := of_prime hp (by omega) cong
  exact ⟨d,(show H<p by omega).trans_le (Nat.le_of_dvd (by omega) dvd),sf,dm,rank⟩

private theorem away {d : ℕ} (dm : d%12=1) : BSDFermatTwistCoefficients.Away d := by
  intro q qprime hdiv
  have qp := qprime.two_le
  by_contra! small
  have q4 : q≠4 := fun h ↦ (by decide : ¬Nat.Prime 4) (h ▸ qprime)
  have q23 : q=2 ∨ q=3 := by omega
  rcases q23 with rfl|rfl <;> omega

/-- The same unbounded set has entire Hasse–Weil continuations of finite even central order. -/
theorem unbounded_even_order (H : ℕ) : ∃ d : ℕ, H<d ∧ Squarefree d ∧ d%12=1 ∧
    2 ≤ Module.finrank ℤ (E (d:ℤ)).Point ∧ ∃ (L : ℂ → ℂ) (k : ℕ),
      Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (E (d:ℤ)) L ∧
      meromorphicOrderAt L 1=(2*k:ℕ) := by
  obtain ⟨d,gt,sf,dm,r⟩ := unbounded H
  have h4 : (d:ℤ)%4=1 := by omega
  obtain ⟨L,hol,hL,_⟩ := BSDFermatCentralTest.exists_magnitude h4 sf (away dm)
  obtain ⟨n,hn,odd⟩ := order h4 sf (away dm) hL
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp (fun h ↦ (by omega : d%3≠2) (odd.mp h))
  exact ⟨d,gt,sf,dm,r,L,k,hol,hL,by rw [hn,show n=2*k by omega]⟩

/-- The base point of the progression illustrates the limitation of counting
primes locally. All five prime factors contribute to that upper bound. -/
theorem seed : Squarefree (1935424705:ℕ) ∧
    2 ≤ Module.finrank ℤ (E 1935424705).Point ∧ BSDFermatTwistPowers.count 1935424705=5 := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  exact transfer (v:=1) (m:=2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- For this arithmetic family, the descent count, central value, and finite
quadratic test together imply the full rank-two weak BSD assertion. -/
theorem weakBSD {p d m : ℕ} (hp : p.Prime) (cong : p ≡ 1 [MOD 4368]) (hm : 0 < m)
    (eq : D (p:ℤ)=(m:ℤ)^2*d) (sf : Squarefree d) (dm : d%12=1)
    (count : BSDFermatTwistPowers.count d≤1) (central : BSDFermatCentralTest.score d=0)
    {N P : ℕ} (hd : 84≤d) (hN : d*BSDFermatMomentCutoff.blocks d≤N+1) (prec : 0<P)
    (a : ℕ → ℤ) (coeff : ∀ j<N, a (j+1)=BSDFermatTwistTheta.c d (j+1))
    (valid : (BSDQuadraticSpline.run P (BSDLogSplineMoment.adjusted a) N).valid) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (E (d:ℤ)) := by
  have low := transfer hp.pos hm (cong.of_dvd (by decide)) (cong.of_dvd (by decide)) eq
  have odd : Odd (d:ℤ) := ⟨(d:ℤ)/2,by omega⟩
  have up := BSDFermatRankDivisibility.rank_bound odd sf
  simp only [Int.natAbs_natCast] at up
  have rank : Module.finrank ℤ (E (d:ℤ)).Point=2 := by omega
  exact BSDFermatQuadraticCriterion.weakBSD (D:=(d:ℤ)) (by omega) sf (away dm) (by simpa using (show d%3=1 by omega))
    rank central hd hN prec a coeff valid

end BSDFermatUnboundedTwists

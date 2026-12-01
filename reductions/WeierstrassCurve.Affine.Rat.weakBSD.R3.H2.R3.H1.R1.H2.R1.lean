import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1
import Mathlib

/-!
# Bounding dyadic Selmer representatives by rational points and Sha

The global argument gives an injection into the product of rational points modulo
multiplication by the level and the locally trivial cohomology classes. The only
local inputs concern halves at odd and dyadic finite places. The real place is
proved by taking a norm over its Galois group and descending four-torsion.
Induction raises each input to any power of two. A local point is called fixed when every local Galois automorphism
fixes it.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1.R1.H2.R1
-- Credit: @minimumnz
-- The negation and division-cubic calculation follows hasTwo_iff_root in reduction
-- weakBSD.R1.H2.R3.H2.R1.H1.R2, commit 56c7fb57a6, crediting Michael Stoll and nijv.
-- Degree-one cohomology dictionary adapted by @ancientastronauttheorist from @carterleffen, merged commit 966e46d391.
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H2_R1

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical


/-- Halves descend modulo fixed points at finite places away from two. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (v : HeightOneSpectrum (𝓞 ℚ)), (2 : 𝓞 ℚ) ∉ v.asIdeal →
    let V := v.adicCompletion ℚ
    ∀ (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V) (P : Affine.Point (E⁄(AlgebraicClosure V))),
      (∀ τ : Field.absoluteGaloisGroup V,
        Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom ((2 : ℕ) • P) = 2 • P) →
      ∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), ∀ τ : Field.absoluteGaloisGroup V,
        let Q := P - Affine.Point.map (W' := E) j T
        Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q = Q

/-- Halves descend modulo fixed points at finite places above two. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (v : HeightOneSpectrum (𝓞 ℚ)), (2 : 𝓞 ℚ) ∈ v.asIdeal →
    let V := v.adicCompletion ℚ
    ∀ (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V) (P : Affine.Point (E⁄(AlgebraicClosure V))),
      (∀ τ : Field.absoluteGaloisGroup V,
        Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom ((2 : ℕ) • P) = 2 • P) →
      ∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), ∀ τ : Field.absoluteGaloisGroup V,
        let Q := P - Affine.Point.map (W' := E) j T
        Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q = Q

section Dict

universe u v


variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

open ConcreteCategory

-- `homologyπ 1` is onto, with kernel the image of `toCycles 0 1`.
theorem dH (C : CochainComplex (TopModuleCat k) ℕ) : Function.Surjective (C.homologyπ 1) ∧
    ∀ z, C.homologyπ 1 z = 0 → z ∈ (C.toCycles 0 1).hom.range := by
  have c := C.homologyIsCokernel 0 1 (by simp)
  have P := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  have he := congr_hom (P.comp_coconePointUniqueUpToIso_hom c .one)
  have hb := bijective_of_isIso (P.coconePointUniqueUpToIso c).hom
  exact ⟨fun x ↦ (hb.2.comp (Submodule.mkQ_surjective _) x).imp fun z ↦ (he z).symm.trans,
    fun z h ↦ (Submodule.Quotient.mk_eq_zero _).1 (hb.1 ((he z).trans (h.trans (map_zero _).symm)))⟩

-- The homogeneous cocycle in terms of the inhomogeneous one.
theorem dE {X : TopRep k G} (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      ((homogeneousCochains X).iCycles 1 z).1 1 y -
        ((homogeneousCochains X).iCycles 1 z).1 1 x :=
  sub_eq_zero.1 congr($(congr_hom (X.homogeneousCochains.iCycles_d 1 2) z).1 1 x y)

-- DICT. Every class has a cycle representative.
theorem dict_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  (dH _).1 x

-- DICT. The inhomogeneous cocycle is a crossed homomorphism.
theorem dict_mul {X : TopRep k G} (z : cocycles X 1) (σ τ : G) :
    ((homogeneousCochains X).iCycles 1 z).1 1 (σ * τ) =
      ((homogeneousCochains X).iCycles 1 z).1 1 σ +
        X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ) :=
  sub_eq_iff_eq_add'.1 (by simpa [dE z σ] using (DFunLike.congr_fun (DFunLike.congr_fun
    ((X.homogeneousCochains.iCycles 1 z).2 σ) σ) (σ * τ)).symm)

-- DICT. The inhomogeneous cocycle of a multiple.
theorem dict_nsmul {X : TopRep k G} (n : ℕ) (z : cocycles X 1) (σ : G) :
    ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ =
      n • ((homogeneousCochains X).iCycles 1 z).1 1 σ := by
  simp; rfl

-- DICT. A cycle whose class vanishes has a principal inhomogeneous cocycle.
theorem dict_principal_of_zero {X : TopRep k G} (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a := by
  obtain ⟨b, rfl⟩ := (dH _).2 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h := DFunLike.congr_fun (b.2 σ) σ
  simp at h
  exact congr($(congr_hom (X.homogeneousCochains.toCycles_i 0 1) b).1 1 σ).trans
    (congrArg (· - b.1 1) h.symm)

-- DICT. A cycle with principal inhomogeneous cocycle has vanishing class.
theorem dict_zero_of_principal {X : TopRep k G} (z : cocycles X 1) (a : X)
    (h : ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a) : π X 1 z = 0 := by
  let f := (X.homogeneousCochains.iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by simp [f, h]
  let b : X.homogeneousCochains.X 0 := ⟨f, fun g ↦ ContinuousMap.ext fun x ↦ by
    show X.ρ g (f (g⁻¹ * x)) = f x
    rw [hf, hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
  have hb : X.homogeneousCochains.toCycles 0 1 b = z := by
    refine (ModuleCat.mono_iff_injective _).1 ((forget₂ _ (ModuleCat k)).map_mono
      (X.homogeneousCochains.iCycles 1)) ((congr_hom
      (X.homogeneousCochains.toCycles_i 0 1) b).trans
      (Subtype.ext (ContinuousMap.ext fun x ↦ ContinuousMap.ext fun y ↦ ?_)))
    show f y - f x = _
    exact ((dE z x y).trans (by simp [h, hf])).symm
  exact hb ▸ congr_hom (X.homogeneousCochains.toCycles_comp_homologyπ 0 1) b

-- RES. The map on cohomology induced by `φ` and a morphism of coefficients, on cocycles.
theorem dict_map {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G)
    (f : res (φ : H →* G) X ⟶ Y) (z : cocycles X 1) :
    ∃ z' : cocycles Y 1, π Y 1 z' = ContinuousCohomology.map φ f 1 (π X 1 z) ∧
      ∀ τ : H, ((homogeneousCochains Y).iCycles 1 z').1 1 τ =
        f.hom (((homogeneousCochains X).iCycles 1 z).1 1 (φ τ)) := by
  refine ⟨cocyclesMap φ f 1 z, (congr_hom (π_map φ f 1) z).symm, fun τ ↦ ?_⟩
  rw [← map_one φ]
  exact congr($(congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) z).1 1 τ)

-- DICT. Restriction along `φ` with the same coefficients: the class of `z` restricts to zero
-- if and only if the inhomogeneous cocycle of `z` is principal along `φ`.
theorem dict_res_zero_iff {X : TopRep k G} (φ : H →ₜ* G) (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0 ↔
      ∃ a : X, ∀ τ : H, ((homogeneousCochains X).iCycles 1 z).1 1 (φ τ) = X.ρ (φ τ) a - a := by
  obtain ⟨z', h, e⟩ := dict_map φ (𝟙 _) z
  rw [← h]
  exact ⟨fun h ↦ (dict_principal_of_zero z' h).imp fun a ha τ ↦ (e τ).symm.trans (ha τ),
    fun ⟨a, ha⟩ ↦ dict_zero_of_principal z' a fun τ ↦ (e τ).trans (ha τ)⟩

end Dict

section Crossed
variable {k G : Type} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G)

/-- Recover a homogeneous cycle from a continuous crossed homomorphism. -/
theorem liftCrossed (c : G → X) (hc : Continuous c)
    (hadd : ∀ a b, c (a * b) = c a + X.ρ a (c b)) :
    ∃ z : cocycles X 1, ∀ g, ((homogeneousCochains X).iCycles 1 z).1 1 g = c g := by
  let C := homogeneousCochains X
  let f : C(G × G, X) := ⟨fun p ↦ c p.2 - c p.1, (hc.comp continuous_snd).sub (hc.comp continuous_fst)⟩
  let u : C.X 1 := ⟨f.curry, fun a ↦ ContinuousMap.ext fun x ↦ ContinuousMap.ext fun y ↦ by
    change X.ρ a (c (a⁻¹ * y) - c (a⁻¹ * x)) = c y - c x
    have h (g : G) := hadd a (a⁻¹ * g)
    simp only [mul_inv_cancel_left] at h
    rw [map_sub, h y, h x]
    abel⟩
  have hclosed : C.d 1 2 u = 0 := by
    apply Subtype.ext
    ext x y z
    change (c z - c y) - ((c z - c x) - (c y - c x)) = 0
    abel
  let e := Limits.IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer (C.d 1 2))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (C.d 1 2)) = C.iCycles 1 :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ Limits.WalkingParallelPair.zero
  let w : TopModuleCat.ker (C.d 1 2) := ⟨u,hclosed⟩
  obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 w
  have hvis : C.iCycles 1 z = u := by
    rw [← he, ConcreteCategory.comp_apply, hz]
    rfl
  have h1 := hadd 1 1
  have hc1 : c 1 = 0 := by simpa using h1
  refine ⟨z, fun g ↦ ?_⟩
  change (C.iCycles 1 z).1 1 g = _
  rw [hvis]
  change c g - c 1 = _
  rw [hc1, sub_zero]
end Crossed

/-- The classes above a single ambient cohomology class inject into rational points modulo m.
Two chosen primitives with the same label differ, up to a rational point, by m-torsion. -/
theorem kummerFiberBound {I G M A B : Type} [AddCommGroup M] [AddCommGroup A]
    (m : ℕ) (act : G → M →+ M) (ι : A →+ M)
    (fixed : ∀ g a, act g (ι a) = ι a)
    (descend : ∀ u, (∀ g, act g u = u) → ∃ a, ι a = u)
    (c : I → G → M) (torsion : ∀ i g, m • c i g = 0)
    (q : I → B)
    (principal : ∀ i j, q i = q j → ∃ t, ∀ g, c i g - c j g = act g t - t)
    (separate : ∀ i j, (∃ t, m • t = 0 ∧ ∀ g, c i g - c j g = act g t - t) → i = j) :
    Nonempty (I ↪ ((A ⧸ (nsmulAddMonoidHom (α := A) m).range) × B)) := by
  classical
  let b (i : I) : Set.range q := ⟨q i, i, rfl⟩
  let rep (y : Set.range q) : I := y.property.choose
  have hrep (i) : q i = q (rep (b i)) := (b i).property.choose_spec.symm
  choose t ht using fun i ↦ principal i (rep (b i)) (hrep i)
  have hfixed (i : I) (g : G) : act g (m • t i) = m • t i := by
    apply sub_eq_zero.mp
    rw [map_nsmul, ← nsmul_sub, ← ht, nsmul_sub, torsion, torsion, sub_self]
  choose a ha using fun i ↦ descend _ (hfixed i)
  refine ⟨⟨fun i ↦ (QuotientAddGroup.mk (a i), q i), ?_⟩⟩
  intro i j hij
  have hq : q i = q j := congrArg Prod.snd hij
  have hb : b i = b j := Subtype.ext hq
  have hmod : (QuotientAddGroup.mk (a i) : A ⧸ (nsmulAddMonoidHom (α := A) m).range) =
      QuotientAddGroup.mk (a j) := congrArg Prod.fst hij
  obtain ⟨p,hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hmod
  change m • p = a i - a j at hp
  apply separate
  refine ⟨t i - t j - ι p, ?_, fun g ↦ ?_⟩
  · rw [nsmul_sub, nsmul_sub, ← ha, ← ha, ← map_sub, ← hp, map_nsmul, sub_self]
  · have hi := ht i g
    have hj := ht j g
    rw [hb] at hi
    simp only [map_sub, fixed]
    abel_nf at hi hj ⊢
    linear_combination (norm := abel) hi - hj

/-- If global points are 2-divisible, approximation up to a fixed point for halves
implies approximation for division by every power of two. -/
theorem liftHalves {G M A : Type} [AddCommGroup M] [AddCommGroup A] (act : G → M →+ M)
    (j : A →+ M) (halve : ∀ t : A, ∃ u, (2 : ℕ) • u = t)
    (h : ∀ p : M, (∀ g, act g ((2 : ℕ) • p) = 2 • p) →
      ∃ t : A, ∀ g, act g (p - j t) = p - j t)
    (n : ℕ) (p : M) (hp : ∀ g, act g ((2 ^ n : ℕ) • p) = 2 ^ n • p) :
    ∃ t : A, ∀ g, act g (p - j t) = p - j t := by
  induction n generalizing p with
  | zero => exact ⟨0, fun g ↦ by simpa using hp g⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (2 • p) fun g ↦ by simpa only [pow_succ, mul_smul] using hp g
    obtain ⟨u, hu⟩ := halve t
    obtain ⟨v, hv⟩ := h (p - j u) fun g ↦ by
      simpa only [nsmul_sub, ← map_nsmul, hu] using ht g
    exact ⟨u + v, fun g ↦ by simpa only [map_add, ← sub_sub] using hv g⟩

/-- Translate a geometric local witness into a primitive for the restricted global
cocycle, assuming only the stated approximation property of the completion. -/
theorem localPrimitive {K : Type} [Field K] (E : Affine K) (V : Type) [Field V] [Algebra K V]
    (n : ℕ) (c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (ht : ∀ σ, 2 ^ n • c σ = 0)
    (hlocal : ∀ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V,
      ∃ P : Affine.Point (E⁄(AlgebraicClosure V)),
        ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup K),
          (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P - P)
    (halve : ∀ t : Affine.Point (E⁄(AlgebraicClosure K)), ∃ u, (2 : ℕ) • u = t)
    (happrox : ∀ (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V)
        (P : Affine.Point (E⁄(AlgebraicClosure V))),
      (∀ τ : Field.absoluteGaloisGroup V,
        Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom ((2 : ℕ) • P) = 2 • P) →
      ∃ T : Affine.Point (E⁄(AlgebraicClosure K)), ∀ τ : Field.absoluteGaloisGroup V,
        let Q := P - Affine.Point.map (W' := E) j T
        Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q = Q) :
    ∃ T : Affine.Point (E⁄(AlgebraicClosure K)), ∀ τ : Field.absoluteGaloisGroup V,
      let σ := Field.absoluteGaloisGroup.map (algebraMap K V) τ
      c σ = Affine.Point.map (W' := E) σ.toAlgHom T - T := by
  classical
  let φ := Field.absoluteGaloisGroup.map (algebraMap K V)
  obtain ⟨j, hj⟩ : ∃ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V,
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
      τ.toAlgHom (j x) = j ((φ τ).toAlgHom x) := by
    let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
    letI : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := j.toAlgebra
    exact ⟨j, fun τ x ↦ (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K)
      (AlgebraicClosure K) x).symm⟩
  obtain ⟨P, hP⟩ := hlocal j
  have hc (τ : Field.absoluteGaloisGroup V) := hP τ (φ τ) (hj τ)
  have hfix (τ : Field.absoluteGaloisGroup V) :
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom (2^n • P) = 2^n • P := by
    apply sub_eq_zero.mp
    rw [map_nsmul, ← nsmul_sub, ← hc, ← map_nsmul, ht, map_zero]
  obtain ⟨T,hT⟩ := liftHalves (fun τ : Field.absoluteGaloisGroup V ↦
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom)
    (Affine.Point.map (W' := E) j) halve (happrox j) n P hfix
  refine ⟨T, fun τ ↦ ?_⟩
  apply Affine.Point.map_injective (W' := E) j
  change Affine.Point.map (W' := E) j (c (φ τ)) = _
  rw [hc, map_sub]
  have hcomp : j.comp (φ τ).toAlgHom = (τ.restrictScalars K).toAlgHom.comp j :=
    AlgHom.ext fun x ↦ (hj τ x).symm
  have heq : Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) (φ τ).toAlgHom T) =
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom (Affine.Point.map (W' := E) j T) := by
    exact (Affine.Point.map_map (W' := E) (φ τ).toAlgHom j T).trans
      ((congrArg (fun f ↦ Affine.Point.map (W' := E) f T) hcomp).trans
        (Affine.Point.map_map (W' := E) j (τ.restrictScalars K).toAlgHom T).symm)
  rw [heq]
  have h := hT τ
  rw [map_sub] at h
  linear_combination (norm := abel) h

/-- Every point of order dividing two over a larger field already lies over an
algebraically closed coefficient field in characteristic zero. -/
theorem liftTwoTorsion {K F L : Type} [Field K] [Field F] [Field L] [CharZero F] [CharZero L]
    [Algebra K F] [Algebra K L] [IsAlgClosed F] (E : Affine K) (j : F →ₐ[K] L)
    (P : Affine.Point (E⁄L)) (hP : (2 : ℕ) • P = 0) :
    ∃ Q : Affine.Point (E⁄F), Affine.Point.map (W' := E) j Q = P := by
  classical
  have hn : -P = P := neg_eq_iff_add_eq_zero.mpr (by simpa only [two_nsmul] using hP)
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    let W := E.baseChange L
    have hy := (Point.some.inj (Point.neg_some h ▸ hn)).2
    change W.negY x y = y at hy
    simp only [negY] at hy
    have hroot : W.twoTorsionPolynomial.toPoly.IsRoot x := by
      have he := (equation_iff ..).mp h.1
      change y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ at he
      simp [Polynomial.IsRoot,WeierstrassCurve.twoTorsionPolynomial,Cubic.toPoly,
        WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
      linear_combination -4*he - (W.a₁*x+W.a₃+2*y)*hy
    let U := E.baseChange F
    have hmap : U.map j.toRingHom = W := by
      change (E.map (algebraMap K F)).map j.toRingHom = E.map (algebraMap K L)
      exact congrArg E.map j.comp_algebraMap
    have hpoly : U.twoTorsionPolynomial.toPoly.map j.toRingHom = W.twoTorsionPolynomial.toPoly := by
      rw [← hmap, ← Cubic.map_toPoly]
      congr 1
      norm_num [WeierstrassCurve.twoTorsionPolynomial, Cubic.map, map_ofNat]
    have hdeg : U.twoTorsionPolynomial.toPoly.natDegree = 3 :=
      Cubic.natDegree_of_a_ne_zero (by norm_num [WeierstrassCurve.twoTorsionPolynomial])
    obtain ⟨a, ha⟩ := (IsAlgClosed.splits U.twoTorsionPolynomial.toPoly).mem_range_of_isRoot
      (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < U.twoTorsionPolynomial.toPoly.natDegree))
      (i := j.toRingHom) (hpoly.symm ▸ hroot)
    change j a = x at ha
    let b := -(U.a₁ * a + U.a₃) / 2
    have hb : j b = y := by
      dsimp only [b]
      rw [map_div₀, map_neg, map_add, map_mul, map_ofNat, ha]
      have h1 : j U.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ hmap
      have h3 : j U.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ hmap
      rw [h1, h3, div_eq_iff (two_ne_zero : (2:L) ≠ 0)]
      linear_combination hy
    have hns : U.Nonsingular a b := (E.baseChange_nonsingular j.injective a b).mp (ha ▸ hb ▸ h)
    exact ⟨.some a b hns, by simp only [Point.map_some, Point.some.injEq]; exact ⟨ha,hb⟩⟩

theorem liftFourTorsion (E : Affine ℚ) [E.IsElliptic] {L : Type} [Field L] [CharZero L]
    [Algebra ℚ L] (j : AlgebraicClosure ℚ →ₐ[ℚ] L) (P : Affine.Point (E⁄L))
    (hP : (4 : ℕ) • P = 0) :
    ∃ T, Affine.Point.map (W' := E) j T = P := by
  let f := Affine.Point.map (W' := E) j
  obtain ⟨t, ht⟩ := liftTwoTorsion E j (2 • P) (by rw [← mul_smul]; exact hP)
  obtain ⟨u, hu⟩ := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3.div_two_pow E t 1
  have hu' : (2 : ℕ) • u = t := by simpa using hu
  have hz : (2 : ℕ) • (P - f u) = 0 := by rw [nsmul_sub, ← map_nsmul, hu']; exact sub_eq_zero.mpr ht.symm
  obtain ⟨v,hv⟩ := liftTwoTorsion E j _ hz
  exact ⟨v+u, by change f (v+u) = P; rw [map_add, show f v = _ from hv]; abel⟩

theorem realGaloisCard (v : InfinitePlace ℚ) : Nat.card (Field.absoluteGaloisGroup v.Completion) = 2 := by
  have hv : v.IsReal := (Subsingleton.elim v Rat.infinitePlace) ▸ Rat.isReal_infinitePlace
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let a := IsAlgClosure.equivOfEquiv (AlgebraicClosure v.Completion) ℂ e
  have hd : Module.finrank v.Completion (AlgebraicClosure v.Completion) = 2 :=
    (Algebra.finrank_eq_of_equiv_equiv e a (IsAlgClosure.equivOfEquiv_comp_algebraMap _ _ e).symm).trans
      Complex.finrank_real_complex
  have := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank v.Completion (AlgebraicClosure v.Completion))
  change Nat.card Gal(AlgebraicClosure v.Completion / v.Completion) = 2
  have : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap ℚ v.Completion).injective
  have : IsGalois v.Completion (AlgebraicClosure v.Completion) := IsGalois.mk
  exact (IsGalois.card_aut_eq_finrank _ _).trans hd

/-- Averaging a half over a group of order two gives a fixed point differing from
the original point by four-torsion. -/
theorem normOfHalf {G M : Type} [Group G] [Fintype G] [AddCommGroup M]
    (act : G → M →+ M) (hm : ∀ g h x, act g (act h x) = act (g*h) x)
    (hc : Fintype.card G = 2) (P Q : M) (hQ : (2 : ℕ) • Q = P)
    (hP : ∀ g, act g ((2 : ℕ) • P) = 2 • P) :
    ∃ T : M, (4 : ℕ) • T = 0 ∧ ∀ g, act g (P - T) = P - T := by
  classical
  let N := ∑ g : G, act g Q
  have hN (g : G) : act g N = N := by
    dsimp only [N]
    rw [map_sum]
    simp_rw [hm]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun t ↦ act t Q)
  have h4Q : (4 : ℕ) • Q = 2 • P := by rw [← hQ, ← mul_smul]; rfl
  have h4N : (4 : ℕ) • N = 4 • P := calc
    _ = ∑ g : G, act g ((4 : ℕ) • Q) := by simp only [N, Finset.smul_sum, map_nsmul]
    _ = ∑ _g : G, (2 : ℕ) • P := by simp_rw [h4Q, hP]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, hc, ← mul_smul]; rfl
  exact ⟨P - N, by rw [nsmul_sub, h4N, sub_self], fun g ↦ by simpa only [sub_sub_cancel] using hN g⟩

/-- Rational local halves at the real place descend modulo fixed points. -/
theorem realHalf (E : Affine ℚ) [E.IsElliptic] (v : InfinitePlace ℚ) :
    let V := v.Completion
    ∀ (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V) (P : Affine.Point (E⁄(AlgebraicClosure V))),
      (∀ τ : Field.absoluteGaloisGroup V,
        Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom ((2 : ℕ) • P) = 2 • P) →
      ∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), ∀ τ : Field.absoluteGaloisGroup V,
        let Q := P - Affine.Point.map (W' := E) j T
        Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q = Q := by
  classical
  dsimp only
  intro j P hP
  letI : Algebra ℚ (AlgebraicClosure v.Completion) := AlgebraicClosure.instAlgebra v.Completion
  let G := Field.absoluteGaloisGroup v.Completion
  have hc : Nat.card G = 2 := realGaloisCard v
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype G := Fintype.ofFinite G
  let act (g : G) := Affine.Point.map (W' := E) (g.restrictScalars ℚ).toAlgHom
  have hcomp (g h : G) (x : Affine.Point (E⁄(AlgebraicClosure v.Completion))) :
      act g (act h x) = act (g*h) x :=
    Affine.Point.map_map (W' := E) (h.restrictScalars ℚ).toAlgHom (g.restrictScalars ℚ).toAlgHom x
  have : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap ℚ v.Completion).injective
  have hEll : (E⁄(AlgebraicClosure v.Completion)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure v.Completion))).IsElliptic
  obtain ⟨Q,hQ⟩ := @OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3.div2_two_nsmul_eq
    _ _ _ (E⁄(AlgebraicClosure v.Completion)) hEll two_ne_zero P
  obtain ⟨T,hT,hfixed⟩ := normOfHalf act hcomp (Fintype.card_eq_nat_card.trans hc) P Q hQ hP
  obtain ⟨t,ht⟩ := liftFourTorsion E j T hT
  exact ⟨t, fun g ↦ by simpa only [ht] using hfixed g⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1.H2 := by
  classical
  intro hodd hdyadic E _ hA hB n S hS hsep
  letI : TopologicalSpace (E⁄(AlgebraicClosure ℚ)).Point := ⊥
  let X := E.galoisRepresentation
  let c (i : S) : Field.absoluteGaloisGroup ℚ → X := i.val
  have hcont (i : S) : Continuous (c i) :=
    (IsLocallyConstant.iff_isOpen_fiber.mpr (hS i.val i.property).1).continuous
  choose z hz using fun i : S ↦
    liftCrossed X (c i) (hcont i) (hS i.val i.property).2.1
  have halve (t : Affine.Point (E⁄(AlgebraicClosure ℚ))) : ∃ u, (2 : ℕ) • u = t := by
    simpa using OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3.div_two_pow E t 1
  have hSha (i : S) : π X 1 (z i) ∈ E.tateShafarevich := by
    rw [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf,
      ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich]
    have hi := (hS i.val i.property).2.2
    constructor
    · intro v
      obtain ⟨T, hT⟩ := localPrimitive E v.Completion n i.val hi.1 (hi.2.1 v) halve (realHalf E v)
      exact (dict_res_zero_iff _ (z i)).mpr ⟨T, fun τ ↦ (hz i _).trans (hT τ)⟩
    · intro v
      obtain ⟨T, hT⟩ := localPrimitive E (v.adicCompletion ℚ) n i.val hi.1 (hi.2.2 v) halve (by
        by_cases h : (2 : 𝓞 ℚ) ∈ v.asIdeal
        · exact hdyadic E v h
        · exact hodd E v h)
      exact (dict_res_zero_iff _ (z i)).mpr ⟨T, fun τ ↦ (hz i _).trans (hT τ)⟩
  let q (i : S) : E.tateShafarevich := ⟨π X 1 (z i), hSha i⟩
  obtain ⟨ι, _, fixed, descend⟩ := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3.exists_iota E
  let act (g : Field.absoluteGaloisGroup ℚ) := Affine.Point.map (W' := E) g.toAlgHom
  have hp (i j : S) (h : q i = q j) :
      ∃ t, ∀ g, c i g - c j g = act g t - t := by
    have hzero : π X 1 (z i - z j) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    obtain ⟨t, ht⟩ := dict_principal_of_zero _ hzero
    refine ⟨t, fun g ↦ ?_⟩
    have hd := ht g
    rw [map_sub] at hd
    change ((homogeneousCochains X).iCycles 1 (z i)).1 1 g -
      ((homogeneousCochains X).iCycles 1 (z j)).1 1 g = _ at hd
    rw [hz, hz] at hd
    exact hd
  obtain ⟨inj⟩ := kummerFiberBound (2^n) act ι fixed descend c
    (fun i ↦ (hS i.val i.property).2.2.1) q hp
    (fun i j hab ↦ Subtype.ext (hsep i.val i.property j.val j.property hab))
  let N := (nsmulAddMonoidHom (α := E.Point) (2^n)).range
  have hq : Nat.card (E.Point ⧸ N) ≤ Nat.card E.Point :=
    Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk_surjective (s := N))
  calc
    S.card = Nat.card S := by simp
    _ ≤ Nat.card ((E.Point ⧸ N) × E.tateShafarevich) := Nat.card_le_card_of_injective inj inj.injective
    _ = Nat.card (E.Point ⧸ N) * Nat.card E.tateShafarevich := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul_right _ hq
end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H2_R1

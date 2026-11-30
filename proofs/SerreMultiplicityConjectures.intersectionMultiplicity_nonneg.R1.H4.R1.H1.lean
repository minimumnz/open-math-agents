import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1
import Mathlib

/-!
Two-term projective resolution computation of Serre intersection multiplicity
against a principal quotient `R / (x)` in both orders over a regular local ring `R`.
-/

namespace SerrePrincipalQuotient

open IsLocalRing Module Ideal CategoryTheory Limits MonoidalCategory TensorProduct Function Classical

private noncomputable abbrev torMod (R : Type) [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (i : ℕ) :
    ModuleCat.{0} R :=
  ((Tor (ModuleCat.{0} R) i).obj (ModuleCat.of R M)).obj (ModuleCat.of R N)

private lemma intersectionMultiplicity_eq_sub_of_vanish_ge_two
    (R : Type) [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hvan : ∀ n : ℕ, Subsingleton (torMod R M N (n + 2))) :
    Module.intersectionMultiplicity R M N =
      ((Module.length R (torMod R M N 0)).toNat : ℤ) -
      ((Module.length R (torMod R M N 1)).toNat : ℤ) := by
  unfold Module.intersectionMultiplicity
  have hsupp : Function.support (fun i : ℕ =>
      (-1 : ℤ) ^ i * (Module.length R (torMod R M N i)).toNat) ⊆
      (({0, 1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hne
    push Not at hne
    have hge : 2 ≤ i := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hge
    have : Subsingleton (torMod R M N (n + 2)) := hvan n
    apply hi
    simp
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp [sub_eq_add_neg]

private lemma torZero_length_eq (R : Type) [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Module.length R (torMod R M N 0) = Module.length R (M ⊗[R] N) := by
  have e : torMod R M N 0 ≅ ModuleCat.of R M ⊗ ModuleCat.of R N :=
    ((tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M)).leftDerivedZeroIsoSelf.app
      (ModuleCat.of R N)
  exact e.toLinearEquiv.length_eq

/-- When `x ∈ P`, `(R / P) ⊗[R] (R / (x)) ≃ₗ[R] (R / P)`. -/
private noncomputable def tensorQuotPrincipalEquivOfMem
    (R : Type) [CommRing R] (P : Ideal R) (x : R) (hxP : x ∈ P) :
    ((R ⧸ P) ⊗[R] (R ⧸ Ideal.span ({x} : Set R))) ≃ₗ[R] (R ⧸ P) := by
  let A := R ⧸ P
  let I : Ideal R := Ideal.span ({x} : Set R)
  let B := R ⧸ I
  have hx_smul : ∀ (r : R), r ∈ I → ∀ (a : A), r • a = 0 := by
    intro r hr a
    rw [Ideal.mem_span_singleton] at hr
    obtain ⟨c, rfl⟩ := hr
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk P ((x * c) * s) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right s P (Ideal.mul_mem_right c P hxP)
  let bil : A →ₗ[R] B →ₗ[R] A :=
    { toFun := fun a =>
        Submodule.liftQ I (LinearMap.toSpanSingleton R A a) (by
          intro r hr
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          exact hx_smul r hr a)
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext
        intro b
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        change r • (a₁ + a₂) = r • a₁ + r • a₂
        exact smul_add r a₁ a₂
      map_smul' := fun c a => by
        apply LinearMap.ext
        intro b
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        change r • (c • a) = c • (r • a)
        exact smul_comm r c a }
  let fwd : (A ⊗[R] B) →ₗ[R] A := TensorProduct.lift bil
  let bwd : A →ₗ[R] (A ⊗[R] B) :=
    { toFun := fun a => a ⊗ₜ[R] (1 : B)
      map_add' := fun a₁ a₂ => TensorProduct.add_tmul a₁ a₂ (1 : B)
      map_smul' := fun r a => TensorProduct.smul_tmul' r a (1 : B) }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro a
    change (1 : R) • a = a
    exact one_smul R a
  · apply TensorProduct.ext'
    intro a b
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    change (r • a) ⊗ₜ[R] (1 : B) = a ⊗ₜ[R] Ideal.Quotient.mk I r
    rw [TensorProduct.smul_tmul]
    congr 1
    change r • Ideal.Quotient.mk I (1 : R) = Ideal.Quotient.mk I r
    change Ideal.Quotient.mk I (r * 1) = Ideal.Quotient.mk I r
    rw [mul_one]

/-- Build a `ProjectiveResolution` from a projective chain complex whose `H_0` is `B` via `ε`
and `H_{n+1} = 0`. -/
private noncomputable def projectiveResolutionOfExact {R : Type} [CommRing R]
    (B : Type) [AddCommGroup B] [Module R B]
    (K : ChainComplex (ModuleCat.{0} R) ℕ)
    (hproj : ∀ n, Module.Projective R (K.X n))
    (ε : (K.X 0) →ₗ[R] B)
    (hε_surj : Function.Surjective ε)
    (hε_comp : ∀ x : K.X 1, ε ((K.d 1 0).hom x) = 0)
    (hε_exact : ∀ x : K.X 0, ε x = 0 → ∃ y : K.X 1, (K.d 1 0).hom y = x)
    (hexact : ∀ n : ℕ, ∀ x : K.X (n + 1), (K.d (n + 1) n).hom x = 0 →
      ∃ y : K.X (n + 2), (K.d (n + 2) (n + 1)).hom y = x) :
    ProjectiveResolution (ModuleCat.of R B) := by
  let π : K ⟶ (ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B) :=
    (ChainComplex.toSingle₀Equiv K (ModuleCat.of R B)).symm
      ⟨ModuleCat.ofHom ε, by ext x; exact hε_comp x⟩
  have hπ0 : (π.f 0).hom = ε := by
    change ((ChainComplex.toSingle₀Equiv K (ModuleCat.of R B)).symm
      ⟨ModuleCat.ofHom ε, _⟩ |>.f 0).hom = ε
    rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
    rfl
  have hq : QuasiIso π := by
    rw [quasiIso_iff]
    intro n
    cases n with
    | zero =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have hK_g0 : (K.sc 0).g = 0 := K.shape 0 _ (by simp)
      have hS_g0 :
          (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).g = 0 :=
        ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).shape 0 _ (by simp)
      have _ : IsIso (K.homologyι 0) := ShortComplex.isIso_homologyι (K.sc 0) hK_g0
      have _ : IsIso
          (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0) :=
        ShortComplex.isIso_homologyι _ hS_g0
      have hcomm : (HomologicalComplex.homologyMap π 0 ≫
          ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0) =
          (K.homologyι 0 ≫ HomologicalComplex.opcyclesMap π 0) :=
        HomologicalComplex.homologyι_naturality π 0
      have hop_bij : Function.Bijective (HomologicalComplex.opcyclesMap π 0).hom := by
        constructor
        · intro u v huv
          have hp_surj : Function.Surjective (K.pOpcycles 0) :=
            (ModuleCat.epi_iff_surjective (K.pOpcycles 0)).mp inferInstance
          obtain ⟨x, rfl⟩ := hp_surj u
          obtain ⟨y, rfl⟩ := hp_surj v
          have hsub : HomologicalComplex.opcyclesMap π 0 (K.pOpcycles 0 (x - y)) = 0 := by
            change (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom (x - y)) = 0
            rw [map_sub, map_sub, huv, sub_self]
          have hnat : (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom (x - y)) =
              (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom
                ((π.f 0).hom (x - y)) :=
            congrArg (fun φ : K.X 0 ⟶
              ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).opcycles 0 =>
                φ.hom (x - y))
              (ShortComplex.p_opcyclesMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map π))
          rw [hnat] at hsub
          have hmem := (ShortComplex.moduleCat_pOpcycles_eq_zero_iff _ _).mp hsub
          have hSf0 :
              (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).f = 0 := by
            simp [HomologicalComplex.sc]; rfl
          obtain ⟨w, hw⟩ := hmem
          have hε0 : ε (x - y) = 0 := by
            rw [← hπ0]
            have hw0 :
                ((((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).f).hom
                  w = 0 := by
              rw [hSf0]; rfl
            exact hw.symm.trans hw0
          obtain ⟨z, hz⟩ := hε_exact (x - y) hε0
          have h0 : (K.pOpcycles 0).hom (x - y) = 0 := by
            rw [← hz]
            exact congrArg (fun φ : K.X 1 ⟶ K.opcycles 0 => φ.hom z) (K.d_pOpcycles 1 0)
          rw [map_sub] at h0
          exact sub_eq_zero.mp h0
        · intro w
          have hpS_surj : Function.Surjective
              (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0) :=
            (ModuleCat.epi_iff_surjective _).mp inferInstance
          obtain ⟨b, rfl⟩ := hpS_surj w
          obtain ⟨x, hx⟩ := hε_surj b
          refine ⟨K.pOpcycles 0 x, ?_⟩
          have hnat : (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom x) =
              (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom
                ((π.f 0).hom x) :=
            congrArg (fun φ : K.X 0 ⟶
              ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).opcycles 0 =>
                φ.hom x)
              (ShortComplex.p_opcyclesMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map π))
          change (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom x) = _
          rw [hnat]
          have hxb : (π.f 0).hom x = b := by
            have h1 : (π.f 0).hom x = ε x := LinearMap.congr_fun hπ0 x
            exact h1.trans hx
          exact congrArg
            (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom hxb
      have hop_iso : IsIso (HomologicalComplex.opcyclesMap π 0) :=
        ⟨ModuleCat.ofHom (LinearEquiv.ofBijective _ hop_bij).symm.toLinearMap,
          by ext u; exact (LinearEquiv.ofBijective _ hop_bij).left_inv u,
          by ext v; exact (LinearEquiv.ofBijective _ hop_bij).right_inv v⟩
      have hmul : HomologicalComplex.homologyMap π 0 =
          K.homologyι 0 ≫ HomologicalComplex.opcyclesMap π 0 ≫
            inv (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0) := by
        rw [← Category.assoc, ← hcomm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [hmul]
      infer_instance
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' π (m + 1) (ChainComplex.exactAt_succ_single_obj _ _)]
      rw [HomologicalComplex.exactAt_iff' K (m + 2) (m + 1) m (by simp) (by simp)]
      rw [ShortComplex.moduleCat_exact_iff]
      exact hexact m
  exact
    { complex := K
      projective := fun n => by
        let _ := hproj n
        infer_instance
      π := π
      quasiIso := hq }

/-- Part 1: compute `Module.intersectionMultiplicity R (R ⧸ P) (R ⧸ Ideal.span {x})`
using the explicit two-term free resolution `0 → R --(· * x)--> R → R / (x) → 0`. -/
private theorem intersectionMultiplicity_quot_principal_right
    (R : Type) [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime] (x : R) (hx : x ≠ 0) :
    let A := R ⧸ P
    let B := R ⧸ Ideal.span ({x} : Set R)
    Module.intersectionMultiplicity R A B =
      if x ∈ P then 0 else ((Module.length R (A ⊗[R] B)).toNat : ℤ) := by
  intro A B
  let I : Ideal R := Ideal.span ({x} : Set R)
  let mulX : R →ₗ[R] R := LinearMap.mulLeft R x
  have hmulX_inj : Function.Injective mulX := mul_right_injective₀ hx
  let Xobj : ℕ → ModuleCat.{0} R
    | 0 => ModuleCat.of R R
    | 1 => ModuleCat.of R R
    | _ + 2 => ModuleCat.of R PUnit
  let dK : ∀ n : ℕ, Xobj (n + 1) ⟶ Xobj n
    | 0 => ModuleCat.ofHom mulX
    | _ + 1 => 0
  have hdK_sq : ∀ n : ℕ, (dK (n + 1) ≫ dK n) = 0 := by
    intro n
    cases n <;> simp [dK]
  let K : ChainComplex (ModuleCat.{0} R) ℕ := ChainComplex.of Xobj dK hdK_sq
  have hK_proj : ∀ n : ℕ, Module.Projective R (K.X n) := by
    intro n
    match n with
    | 0 => change Module.Projective R R; infer_instance
    | 1 => change Module.Projective R R; infer_instance
    | m + 2 =>
      change Module.Projective R PUnit
      let e : PUnit ≃ₗ[R] (Empty →₀ R) :=
        LinearEquiv.ofBijective (0 : PUnit →ₗ[R] (Empty →₀ R))
          ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, by ext i; exact i.elim⟩⟩
      exact Module.Projective.of_equiv e.symm
  let ε : (K.X 0) →ₗ[R] B := I.mkQ
  have hε_surj : Function.Surjective ε := I.mkQ_surjective
  have hε_comp : ∀ r : K.X 1, ε ((K.d 1 0).hom r) = 0 := by
    intro r
    have hd10 : K.d 1 0 = ModuleCat.ofHom mulX := ChainComplex.of_d Xobj dK 0
    rw [hd10]
    change Ideal.Quotient.mk I (x * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r I (Ideal.subset_span rfl)
  have hε_exact : ∀ r : K.X 0, ε r = 0 → ∃ y : K.X 1, (K.d 1 0).hom y = r := by
    intro r hr
    have hmem : r ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hr
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, ?_⟩
    have hd10 : K.d 1 0 = ModuleCat.ofHom mulX := ChainComplex.of_d Xobj dK 0
    rw [hd10]
    exact hy.symm
  have hK_exact : ∀ n : ℕ, ∀ y : K.X (n + 1), (K.d (n + 1) n).hom y = 0 →
      ∃ z : K.X (n + 2), (K.d (n + 2) (n + 1)).hom z = y := by
    intro n y hy
    cases n with
    | zero =>
      have hd10 : K.d 1 0 = ModuleCat.ofHom mulX := ChainComplex.of_d Xobj dK 0
      rw [hd10] at hy
      have hy0 : y = 0 := hmulX_inj (hy.trans (map_zero mulX).symm)
      refine ⟨PUnit.unit, ?_⟩
      have hd21 : K.d 2 1 = 0 := ChainComplex.of_d Xobj dK 1
      rw [hd21, hy0]; rfl
    | succ m =>
      refine ⟨PUnit.unit, ?_⟩
      exact Subsingleton.elim _ _
  let PB : ProjectiveResolution (ModuleCat.of R B) :=
    projectiveResolutionOfExact B K hK_proj ε hε_surj hε_comp hε_exact hK_exact
  let F := (tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R A)
  let AK : ChainComplex (ModuleCat.{0} R) ℕ :=
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  have hvan : ∀ n : ℕ, Subsingleton (torMod R A B (n + 2)) := by
    intro n
    have e : torMod R A B (n + 2) ≅ AK.homology (n + 2) := PB.isoLeftDerivedObj F (n + 2)
    have hzeroX : IsZero (K.X (n + 2)) := ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)
    have hzeroAK : IsZero (AK.X (n + 2)) := F.map_isZero hzeroX
    have hzeroH : IsZero (AK.homology (n + 2)) :=
      ShortComplex.isZero_homology_of_isZero_X₂ (AK.sc (n + 2)) hzeroAK
    exact ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_iso hzeroH e)
  rw [intersectionMultiplicity_eq_sub_of_vanish_ge_two R A B hvan]
  rw [torZero_length_eq R A B]
  -- Now analyze `Tor_1(A, B) ≅ AK.homology 1 ≅ (AK.sc' 2 1 0).homology`
  let S1 : ShortComplex (ModuleCat.{0} R) := AK.sc' 2 1 0
  have hprev1 : (ComplexShape.down ℕ).prev 1 = 2 := by simp
  have hnext1 : (ComplexShape.down ℕ).next 1 = 0 := by simp
  have hcomm1 : ∀ p (hp : p = 2),
      ((eqToIso (congrArg AK.X hp)).hom ≫ AK.d 2 1) = (AK.d p 1 ≫ 𝟙 (AK.X 1)) := by
    rintro _ rfl; simp
  have hcomm2 : ∀ q (hq : q = 0),
      (𝟙 (AK.X 1) ≫ AK.d 1 0) = (AK.d 1 q ≫ (eqToIso (congrArg AK.X hq)).hom) := by
    rintro _ rfl; simp
  let eSc1 : AK.sc 1 ≅ S1 :=
    ShortComplex.isoMk
      (eqToIso (congrArg AK.X hprev1))
      (Iso.refl _)
      (eqToIso (congrArg AK.X hnext1))
      (hcomm1 _ hprev1)
      (hcomm2 _ hnext1)
  have eTor1 : torMod R A B 1 ≅ S1.homology :=
    PB.isoLeftDerivedObj F 1 ≪≫ ShortComplex.homologyMapIso eSc1
  have hsc1_f : S1.f = 0 := by
    change F.map (K.d 2 1) = 0
    have hd21 : K.d 2 1 = 0 := ChainComplex.of_d Xobj dK 1
    rw [hd21, Functor.map_zero]
  have hsc1_g : S1.g = F.map (ModuleCat.ofHom mulX) := by
    change F.map (K.d 1 0) = F.map (ModuleCat.ofHom mulX)
    have hd10 : K.d 1 0 = ModuleCat.ofHom mulX := ChainComplex.of_d Xobj dK 0
    rw [hd10]
  have hg_smul : ∀ u : S1.X₂, S1.g.hom u = x • u := by
    intro u
    have hstep : ∀ v : A ⊗[R] R, LinearMap.lTensor A mulX v = x • v := by
      intro v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul a r =>
        change a ⊗ₜ[R] (x * r) = x • (a ⊗ₜ[R] r)
        rw [← smul_eq_mul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      | add v₁ v₂ ih₁ ih₂ =>
        rw [map_add, smul_add, ih₁, ih₂]
    change (F.map (K.d 1 0)).hom u = x • u
    have hd10 : K.d 1 0 = ModuleCat.ofHom mulX := ChainComplex.of_d Xobj dK 0
    rw [hd10]
    exact hstep u
  -- Note `S1.X₂ = A ⊗[R] R ≃ₗ[R] A`
  have eX1 : S1.X₂ ≅ ModuleCat.of R A := ρ_ (ModuleCat.of R A)
  split_ifs with hxP
  · -- Case `x ∈ P`: `x • u = 0` on `S1.X₂ ≃ A`, so `S1.g = 0`, hence `S1.homology ≅ A`
    have hxA : ∀ a : A, x • a = 0 := by
      intro a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ideal.Quotient.mk P (x * s) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right s P hxP
    have hg0 : S1.g = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro u
      change S1.g.hom u = (0 : S1.X₂)
      rw [hg_smul u]
      apply eX1.toLinearEquiv.injective
      rw [map_smul, map_zero]
      exact hxA _
    have : IsIso S1.homologyπ := ShortComplex.isIso_homologyπ S1 hsc1_f
    have : IsIso S1.iCycles := ShortComplex.isIso_iCycles S1 hg0
    have eH1 : S1.homology ≅ ModuleCat.of R A :=
      (asIso S1.homologyπ).symm ≪≫ asIso S1.iCycles ≪≫ eX1
    have hlen1 : Module.length R (torMod R A B 1) = Module.length R A :=
      (eTor1 ≪≫ eH1).toLinearEquiv.length_eq
    have hlen0 : Module.length R (A ⊗[R] B) = Module.length R A :=
      (tensorQuotPrincipalEquivOfMem R P x hxP).length_eq
    rw [hlen0, hlen1, sub_self]
  · -- Case `x ∉ P`: `A = R ⧸ P` is a domain, so `x • ·` is injective on `S1.X₂`, hence `S1.homology = 0`
    have : IsDomain A := Ideal.Quotient.isDomain P
    have hxA_ne : Ideal.Quotient.mk P x ≠ 0 := by
      intro h0
      exact hxP (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hg_inj : Function.Injective S1.g.hom := by
      intro u v huv
      apply eX1.toLinearEquiv.injective
      have h1 : x • eX1.toLinearEquiv u = x • eX1.toLinearEquiv v := by
        rw [← map_smul, ← map_smul, ← hg_smul u, ← hg_smul v, huv]
      change Ideal.Quotient.mk P x * eX1.toLinearEquiv u =
        Ideal.Quotient.mk P x * eX1.toLinearEquiv v at h1
      exact mul_left_cancel₀ hxA_ne h1
    have hS1_exact : S1.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro u hu
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact (hg_inj (hu.trans (map_zero S1.g.hom).symm)).symm
    have hzeroH1 : IsZero S1.homology :=
      (ShortComplex.exact_iff_isZero_homology S1).mp hS1_exact
    have : Subsingleton (torMod R A B 1) :=
      ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_iso hzeroH1 eTor1)
    simp

/-- Part 2: compute `Module.intersectionMultiplicity R (R ⧸ Ideal.span {x}) (R ⧸ P)`
using the long exact sequence in homology induced by tensoring
`0 → R --(· * x)--> R → R / (x) → 0` with a projective resolution of `R / P`. -/
private theorem intersectionMultiplicity_quot_principal_left
    (R : Type) [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime] (x : R) (hx : x ≠ 0) :
    let A := R ⧸ P
    let B := R ⧸ Ideal.span ({x} : Set R)
    Module.intersectionMultiplicity R B A =
      if x ∈ P then 0 else ((Module.length R (A ⊗[R] B)).toNat : ℤ) := by
  intro A B
  let I : Ideal R := Ideal.span ({x} : Set R)
  let mulX : R →ₗ[R] R := LinearMap.mulLeft R x
  let q : R →ₗ[R] B := I.mkQ
  have hmulX_inj : Function.Injective mulX := mul_right_injective₀ hx
  have hq_surj : Function.Surjective q := I.mkQ_surjective
  have hex_base : Function.Exact mulX q := by
    intro r
    constructor
    · intro hr
      have hmem : r ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hr
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨y, hy⟩ := hmem
      exact ⟨y, hy.symm⟩
    · rintro ⟨y, rfl⟩
      change Ideal.Quotient.mk I (x * y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right y I (Ideal.subset_span rfl)
  let PA : ProjectiveResolution (ModuleCat.of R A) := projectiveResolution (ModuleCat.of R A)
  let FR := (tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let FB := (tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R B)
  let αf : FR ⟶ FR := (tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom mulX)
  let αg : FR ⟶ FB := (tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom q)
  have hα_comp : (αf ≫ αg) = 0 := by
    rw [← Functor.map_comp]
    have hcomp : (ModuleCat.ofHom mulX ≫ ModuleCat.ofHom q) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      exact (hex_base (mulX r)).mpr ⟨r, rfl⟩
    rw [hcomp, Functor.map_zero]
  let S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
    ShortComplex.mk
      ((NatTrans.mapHomologicalComplex αf (ComplexShape.down ℕ)).app PA.complex)
      ((NatTrans.mapHomologicalComplex αg (ComplexShape.down ℕ)).app PA.complex)
      (by
        apply HomologicalComplex.hom_ext
        intro n
        exact congrArg (fun τ : FR ⟶ FB => τ.app (PA.complex.X n)) hα_comp)
  have hS_exact : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    have : Module.Projective R (PA.complex.X n) :=
      ModuleCat.projective_of_module_projective (P := PA.complex.X n)
    have hfn_inj : Function.Injective ((S.map (HomologicalComplex.eval _ _ n)).f).hom := by
      exact Module.Flat.rTensor_preserves_injective_linearMap mulX hmulX_inj
    have hgn_surj : Function.Surjective ((S.map (HomologicalComplex.eval _ _ n)).g).hom := by
      exact LinearMap.rTensor_surjective (PA.complex.X n) hq_surj
    have hex_n : (S.map (HomologicalComplex.eval _ _ n)).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      exact (Module.Flat.rTensor_exact (PA.complex.X n) hex_base y).mp hy
    exact
      { exact := hex_n
        mono_f := (ModuleCat.mono_iff_injective _).mpr hfn_inj
        epi_g := (ModuleCat.epi_iff_surjective _).mpr hgn_surj }
  -- Identify `S.X₁ = S.X₂ ≅ PA.complex` via the left unitor `R ⊗ - ≅ id`
  let eL : FR ≅ 𝟭 (ModuleCat.{0} R) :=
    NatIso.ofComponents (fun X => λ_ X) (fun f => MonoidalCategory.leftUnitor_naturality f)
  have hX1_iso : S.X₁ ≅ PA.complex :=
    (NatIso.mapHomologicalComplex eL (ComplexShape.down ℕ)).app PA.complex
  have hX1_succ_zero : ∀ m : ℕ, IsZero (S.X₁.homology (m + 1)) := by
    intro m
    have eHm : S.X₁.homology (m + 1) ≅ PA.complex.homology (m + 1) :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) (m + 1)).mapIso
        hX1_iso
    have hPA_ex : PA.complex.ExactAt (m + 1) := by
      rw [HomologicalComplex.exactAt_iff' PA.complex (m + 2) (m + 1) m (by simp) (by simp)]
      exact PA.exact_succ m
    exact IsZero.of_iso hPA_ex.isZero_homology eHm
  -- Show `Tor_{n+2}(B, A) = 0` for all `n : ℕ`
  have hvan : ∀ n : ℕ, Subsingleton (torMod R B A (n + 2)) := by
    intro n
    have eTor : torMod R B A (n + 2) ≅ S.X₃.homology (n + 2) := PA.isoLeftDerivedObj FB (n + 2)
    have hex3 := (ShortComplex.moduleCat_exact_iff _).mp (hS_exact.homology_exact₃ (n + 2) (n + 1) rfl)
    have hZ2 : Subsingleton (S.X₂.homology (n + 2)) :=
      ModuleCat.isZero_iff_subsingleton.mp (hX1_succ_zero (n + 1))
    have hZ1 : Subsingleton (S.X₁.homology (n + 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp (hX1_succ_zero n)
    have hZ3 : Subsingleton (S.X₃.homology (n + 2)) := by
      refine ⟨fun u v => ?_⟩
      have hδ : (hS_exact.δ (n + 2) (n + 1) rfl).hom (u - v) = 0 := Subsingleton.elim _ _
      obtain ⟨w, hw⟩ := hex3 (u - v) hδ
      have hw0 : w = 0 := Subsingleton.elim w 0
      rw [hw0, map_zero] at hw
      exact sub_eq_zero.mp hw.symm
    exact eTor.toLinearEquiv.subsingleton_congr.mpr hZ3
  rw [intersectionMultiplicity_eq_sub_of_vanish_ge_two R B A hvan]
  rw [torZero_length_eq R B A, (TensorProduct.comm R B A).length_eq]
  -- Now identify `S.X₁.homology 0 ≅ A` and `homologyMap S.f 0 = x • id`
  have eH0 : S.X₁.homology 0 ≅ ModuleCat.of R A :=
    (PA.isoLeftDerivedObj FR 0).symm ≪≫ FR.leftDerivedZeroIsoSelf.app (ModuleCat.of R A) ≪≫
      λ_ (ModuleCat.of R A)
  have hSf0_smul : ∀ u : S.X₁.X 0, (S.f.f 0).hom u = x • u := by
    intro u
    have hstep : ∀ v : R ⊗[R] PA.complex.X 0,
        LinearMap.rTensor (PA.complex.X 0) mulX v = x • v := by
      intro v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul r m =>
        change (x * r) ⊗ₜ[R] m = x • (r ⊗ₜ[R] m)
        rw [← smul_eq_mul, TensorProduct.smul_tmul']
      | add v₁ v₂ ih₁ ih₂ =>
        rw [map_add, smul_add, ih₁, ih₂]
    exact hstep u
  have hH0f_smul : ∀ u : S.X₁.homology 0, (HomologicalComplex.homologyMap S.f 0).hom u = x • u := by
    intro u
    have hπ_surj : Function.Surjective (S.X₁.homologyπ 0).hom :=
      (ModuleCat.epi_iff_surjective (S.X₁.homologyπ 0)).mp inferInstance
    obtain ⟨z, rfl⟩ := hπ_surj u
    have hι_inj : Function.Injective (S.X₁.iCycles 0).hom :=
      (ModuleCat.mono_iff_injective (S.X₁.iCycles 0)).mp inferInstance
    have hcyc : (HomologicalComplex.cyclesMap S.f 0).hom z = x • z := by
      apply hι_inj
      have hnat := congrArg (fun φ : S.X₁.cycles 0 ⟶ S.X₁.X 0 => φ.hom z)
        (HomologicalComplex.cyclesMap_i S.f 0)
      change (S.X₁.iCycles 0).hom ((HomologicalComplex.cyclesMap S.f 0).hom z) =
        (S.f.f 0).hom ((S.X₁.iCycles 0).hom z) at hnat
      rw [hnat, hSf0_smul, map_smul]
    have hnatπ := congrArg (fun φ : S.X₁.cycles 0 ⟶ S.X₁.homology 0 => φ.hom z)
      (HomologicalComplex.homologyπ_naturality S.f 0)
    change (HomologicalComplex.homologyMap S.f 0).hom ((S.X₁.homologyπ 0).hom z) =
      (S.X₁.homologyπ 0).hom ((HomologicalComplex.cyclesMap S.f 0).hom z) at hnatπ
    rw [hnatπ, hcyc, map_smul]
  -- Use exactness of `0 = S.X₂.homology 1 → S.X₃.homology 1 --(δ 1 0)--> S.X₁.homology 0 --(H₀(f))--> S.X₂.homology 0`
  have eTor1 : torMod R B A 1 ≅ S.X₃.homology 1 := PA.isoLeftDerivedObj FB 1
  have hδ_inj : Function.Injective (hS_exact.δ 1 0 rfl).hom := by
    intro u v huv
    have hex3 := (ShortComplex.moduleCat_exact_iff _).mp (hS_exact.homology_exact₃ 1 0 rfl)
    have hZ2 : Subsingleton (S.X₂.homology 1) :=
      ModuleCat.isZero_iff_subsingleton.mp (hX1_succ_zero 0)
    have hsub : (hS_exact.δ 1 0 rfl).hom (u - v) = 0 := by rw [map_sub, huv, sub_self]
    obtain ⟨w, hw⟩ := hex3 (u - v) hsub
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, map_zero] at hw
    exact sub_eq_zero.mp hw.symm
  have hex1 := (ShortComplex.moduleCat_exact_iff _).mp (hS_exact.homology_exact₁ 1 0 rfl)
  split_ifs with hxP
  · -- Case `x ∈ P`: `H₀(f) = 0`, so `δ 1 0` is bijective, giving `Tor_1(B, A) ≃ A`
    have hxA : ∀ a : A, x • a = 0 := by
      intro a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ideal.Quotient.mk P (x * s) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right s P hxP
    have hδ_surj : Function.Surjective (hS_exact.δ 1 0 rfl).hom := by
      intro y
      apply hex1 y
      rw [hH0f_smul y]
      apply eH0.toLinearEquiv.injective
      rw [map_smul, map_zero]
      exact hxA _
    let eδ : S.X₃.homology 1 ≃ₗ[R] S.X₁.homology 0 :=
      LinearEquiv.ofBijective (hS_exact.δ 1 0 rfl).hom ⟨hδ_inj, hδ_surj⟩
    have hlen1 : Module.length R (torMod R B A 1) = Module.length R A :=
      ((eTor1.toLinearEquiv.trans eδ).trans eH0.toLinearEquiv).length_eq
    have hlen0 : Module.length R (A ⊗[R] B) = Module.length R A :=
      (tensorQuotPrincipalEquivOfMem R P x hxP).length_eq
    rw [hlen0, hlen1, sub_self]
  · -- Case `x ∉ P`: `H₀(f)` is injective, so `δ 1 0 = 0`, and since `δ 1 0` is injective, `Tor_1(B, A) = 0`
    have : IsDomain A := Ideal.Quotient.isDomain P
    have hxA_ne : Ideal.Quotient.mk P x ≠ 0 := by
      intro h0
      exact hxP (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hH0f_inj : Function.Injective (HomologicalComplex.homologyMap S.f 0).hom := by
      intro u v huv
      apply eH0.toLinearEquiv.injective
      have h1 : x • eH0.toLinearEquiv u = x • eH0.toLinearEquiv v := by
        rw [← map_smul, ← map_smul, ← hH0f_smul u, ← hH0f_smul v, huv]
      change Ideal.Quotient.mk P x * eH0.toLinearEquiv u =
        Ideal.Quotient.mk P x * eH0.toLinearEquiv v at h1
      exact mul_left_cancel₀ hxA_ne h1
    have hZ3 : Subsingleton (S.X₃.homology 1) := by
      refine ⟨fun u v => hδ_inj (hH0f_inj ?_)⟩
      have hcomp := fun z : S.X₃.homology 1 =>
        congrArg (fun φ : S.X₃.homology 1 ⟶ S.X₂.homology 0 => φ.hom z)
          (hS_exact.δ_comp 1 0 rfl)
      exact (hcomp u).trans (hcomp v).symm
    have : Subsingleton (torMod R B A 1) := eTor1.toLinearEquiv.subsingleton_congr.mpr hZ3
    simp

end SerrePrincipalQuotient

theorem OMA.solution :
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1.H1 := by
  intro R _ _ P _ x hx
  have : IsDomain R :=
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1.isDomain_of_isRegularLocalRing R
  exact ⟨SerrePrincipalQuotient.intersectionMultiplicity_quot_principal_right R P x hx,
         SerrePrincipalQuotient.intersectionMultiplicity_quot_principal_left R P x hx⟩

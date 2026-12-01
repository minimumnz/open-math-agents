import BSDFermatResidueSieve
import BSDFermatLocalRankBound

/-! Count the global square classes passing the residue tests. Additional
twist primes with no cube root of two introduce no further generators. -/
namespace BSDFermatSievedRank
open BSDPureCubicField BSDPureCubicIntegers BSDPureCubicIdealParity
open BSDFermatDescentLabels BSDFermatIdealKummer BSDFermatSplitTable BSDFermatResidueSieve
open BSDPureCubicSquareFactor BSDPureCubicEvaluation BSDMordellScaling

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Supported (D : ℤ) (p : ι → ℕ) := ∀ ℓ : ℕ, ℓ.Prime → ℓ∣D.natAbs →
  (∃ r : ZMod ℓ, r^3=2) → ∃ t, p t=ℓ

omit [DecidableEq ι] in
private theorem mass_eq {D : ℤ} {p : ι → ℕ} [hp : ∀ t, Fact (p t).Prime]
    (odd : Odd D) (inj : Function.Injective p) (supp : Supported D p) {z : R} (v : Data D z)
    {A : ι → Table} (i : (t : ι) → Fin ((A t).width+1)) (pi : ∀ t, i t≠0 ↔ p t∣v.g) :
    v.g=∏ t, weight (p t) (i t) := by
  let I := Finset.univ.filter (fun t ↦ p t∣v.g)
  have eq : I.image p=v.g.primeFactors := by
    ext l
    constructor
    · rintro hl
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hl
      exact Nat.mem_primeFactors.mpr ⟨(hp t).out,(Finset.mem_filter.mp ht).2,v.sf.ne_zero⟩
    · intro hl
      obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hl
      have ld := div.trans v.divides
      have l2 : l≠2 := by
        rintro rfl
        have h := Int.natCast_dvd.mpr ld
        obtain ⟨a,ha⟩ := odd
        omega
      let : Fact l.Prime := ⟨pr⟩
      obtain ⟨r,hr,_⟩ := root_data v l2 div
      obtain ⟨t,ht⟩ := supp l pr ld ⟨r,hr⟩
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht ▸ div⟩,ht⟩
  calc
    _ = ∏ l ∈ I.image p, l := by rw [eq,Nat.prod_primeFactors_of_squarefree v.sf]
    _ = ∏ t ∈ I, p t := by rw [Finset.prod_image (fun _ _ _ _ h ↦ inj h)]
    _ = _ := by
      rw [show I=Finset.univ.filter (fun t ↦ p t∣v.g) from rfl,Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro t _
      by_cases e : i t=0
      · simp [weight,e,show ¬p t∣v.g from fun h ↦ (pi t).mpr h e]
      · simp [weight,e,(pi t).mp e]

private theorem zero_row (D : ℤ) (p : ι → ℕ) {A : ι → Table} (a : ∀ t, Accurate (p t) (A t)) :
    let h : Row A := (fun _ ↦ 0,false,false)
    h∈rows D p A ∧ representative p A h=1 := by
  dsimp only
  constructor
  · apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    refine ⟨rfl,?_⟩
    intro t j
    simp [localTest,binary_power,mass,weight,multiplier,fun t ↦ (a t).first,Coeff.atRoot]
  · simp [representative,mass,factors,weight,fun t ↦ (a t).first,Coeff.elem,element,unitFactor]

private theorem represented {D : ℤ} {p : ι → ℕ} [hp : ∀ t, Fact (p t).Prime]
    (odd : Odd D) (sf : Squarefree D.natAbs) (inj : Function.Injective p) (p2 : ∀ t, p t≠2)
    (dp : ∀ t, (p t:ℤ)∣D) (supp : Supported D p)
    {A : ι → Table} (a : ∀ t, Accurate (p t) (A t)) (P : (model D).Point) :
    ∃ h∈rows D p A, ∃ w : R, numerator D P=representative p A h*w^2 := by
  cases P with
  | zero =>
    have z := zero_row D p a
    exact ⟨_,z.1,1,by simp [z.2,numerator]⟩
  | some x y H =>
    obtain ⟨n,_,den,cop,_,curve⟩ := denominator H
    let z := element x.num (2*D*(n:ℤ)^2) 0
    have num : numerator D (.some x y H)=z := by simp [numerator,z,den]
    have nz := num ▸ ne (D:=D) (fun e ↦ sf.ne_zero (by simp [e])) (.some x y H)
    let v := (of_point sf cop nz curve).some
    choose i pi di ri using fun t ↦ select (a t) (p2 t) v
    have g := mass_eq odd inj supp v i pi
    have dv : (∏ t, ((A t).gen (i t)).elem)∣element v.k v.s 0 := by
      apply Fintype.prod_dvd_of_coprime _ di
      exact fun t u neq ↦ coprime_gen (fun h ↦ neq (inj h)) (a t) (a u) _ _
    have normC : Algebra.norm ℤ (∏ t, ((A t).gen (i t)).elem)=(v.g:ℤ) := by
      rw [map_prod,g]; push_cast; simp only [fun t ↦ norm_gen_signed (a t) (i t)]
    obtain ⟨ng,ep,w,fx⟩ := factor v dv (by rw [normC]; simp)
    have plus : ng=false := by
      cases en : ng with
      | false => rfl
      | true =>
        have Z : Algebra.norm ℤ z=y.num^2 := by rw [norm_int,curve]; simp [normForm]
        have zp : 0<Algebra.norm ℤ z := lt_of_le_of_ne (Z ▸ sq_nonneg _) (Ne.symm (Algebra.norm_ne_zero_iff.mpr nz))
        have e := congrArg (Algebra.norm ℤ) (v.value.trans (congrArg ((v.g:R)*·) fx))
        have gc : Algebra.norm ℤ (v.g:R)=(v.g:ℤ)^3 := by
          rw [show (v.g:R)=element (v.g:ℤ) 0 0 by simp [element],norm_int]; simp [normForm]
        rw [map_mul,map_mul,map_mul,normC,norm_unitFactor,en,if_pos rfl,map_pow,gc] at e
        change Algebra.norm ℤ z=_ at e
        rw [e] at zp
        nlinarith only [zp,mul_nonneg (pow_nonneg (Int.natCast_nonneg v.g) 4) (sq_nonneg (Algebra.norm ℤ w))]

    let h : Row A := (i,ng,ep)
    have hg : mass p h=v.g := g.symm
    have ident : z=element ((v.g:ℤ)*v.k) ((v.g:ℤ)*v.s) 0 := by
      apply v.value.trans
      unfold element; push_cast; ring
    have mk := (unique ident).1
    have gs := (unique ident).2.1.symm
    have dg : (v.g:ℤ)∣D := Int.natCast_dvd.mpr v.divides
    have sv : v.s=2*(D/(v.g:ℤ))*n^2 := by
      apply mul_left_cancel₀ (by exact_mod_cast v.sf.ne_zero : (v.g:ℤ)≠0)
      rw [gs]; have e := Int.mul_ediv_cancel' dg
      linear_combination -(2*(n:ℤ)^2)*e
    refine ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,w,?_⟩
    · refine ⟨plus,?_⟩
      intro t l
      rw [hg]
      exact local_sound t (a t) (p2 t) h l (dp t) (pi t) v.primitive mk sv gs curve (ri t) fx
    · apply num.trans (v.value.trans ?_)
      rw [fx]; change _ = ((mass p h:R)*_)*_*_
      rw [hg]; change _ = (v.g:R)*(∏ t, ((A t).gen (i t)).elem)*unitFactor ng ep*w^2
      ring

/-- Forget the auxiliary unit choices after imposing the local tests. -/
def survivingLabels (D : ℤ) (p : ι → ℕ) (A : ι → Table) :=
  (rows D p A).image Prod.fst

omit [DecidableEq ι] in
private theorem span_rep (p : ι → ℕ) (A : ι → Table) (h : Row A) :
    Ideal.span {representative p A h} = Ideal.span {(mass p h:R)*factors A h} := by
  have hu : IsUnit (unitFactor h.2.1 h.2.2) := by
    rcases h with ⟨i,n,e⟩
    cases n <;> cases e <;> simp [unitFactor]
  rw [representative,←Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr hu,
    Ideal.mul_top]

/-- The ideal labels suffice for injectivity even when different units pass the tests. -/
theorem bound_labels {D : ℤ} {p : ι → ℕ} [hp : ∀ t, Fact (p t).Prime]
    (odd : Odd D) (sf : Squarefree D.natAbs) (inj : Function.Injective p) (p2 : ∀ t, p t≠2)
    (dp : ∀ t, (p t:ℤ)∣D) (supp : Supported D p)
    {A : ι → Table} (a : ∀ t, Accurate (p t) (A t)) :
    2^Module.finrank ℤ (model D).Point ≤ (survivingLabels D p A).card := by
  classical
  have dn : D≠0 := fun e ↦ sf.ne_zero (by simp [e])
  let := elliptic (b:=16*(D:ℚ)^3) (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by exact_mod_cast dn)))
  let G := (model D).Point ⧸ (BSDTwoCosetCertificates.two (model D)).range
  let rep (g : G) := Classical.choose (QuotientAddGroup.mk_surjective (s:=(BSDTwoCosetCertificates.two (model D)).range) g)
  have eqrep (g : G) : (rep g:G)=g := Classical.choose_spec (QuotientAddGroup.mk_surjective (s:=(BSDTwoCosetCertificates.two (model D)).range) g)
  have H (g : G) := represented odd sf inj p2 dp supp a (rep g)
  let row (g : G) := (H g).choose
  let f (g : G) : ↥(survivingLabels D p A) := ⟨(row g).1,Finset.mem_image_of_mem _ (H g).choose_spec.1⟩
  have vals (g : G) : ∃ w : R, numerator D (rep g)=representative p A (row g)*w^2 := (H g).choose_spec.2
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨v,hv⟩ := vals i
    obtain ⟨w,hw⟩ := vals j
    have labels : (row i).1=(row j).1 := congrArg Subtype.val eq
    have spans : Ideal.span {representative p A (row i)} = Ideal.span {representative p A (row j)} := by
      rw [span_rep,span_rep]
      simp only [mass,factors,labels]
    have ni := hv ▸ ne dn (rep i)
    have nj := hw ▸ ne dn (rep j)
    have nc := left_ne_zero_of_mul ni
    have nd := left_ne_zero_of_mul nj
    have vn := right_ne_zero_of_mul ni
    have wn := right_ne_zero_of_mul nj
    obtain ⟨t,ht⟩ := same_coset odd sf (rep i) (rep j) (by
      intro I; rw [hv,hw,←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
        exponent_mul (by simpa using nc) (by simpa using vn),exponent_mul (by simpa using nd) (by simpa using wn),
        ←Ideal.span_singleton_pow,←Ideal.span_singleton_pow,exponent_square,exponent_square,spans]
      omega)
    rw [←eqrep i,←eqrep j]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨t,ht⟩
  have card := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_finsetCard] at card
  refine le_trans ?_ card
  rw [show Nat.card G=_ from BSDTwoCosetCertificates.coset_count (model D)]
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- Count the permitted global classes after imposing every listed local residue test. -/
theorem bound {D : ℤ} {p : ι → ℕ} [hp : ∀ t, Fact (p t).Prime]
    (odd : Odd D) (sf : Squarefree D.natAbs) (inj : Function.Injective p) (p2 : ∀ t, p t≠2)
    (dp : ∀ t, (p t:ℤ)∣D) (supp : Supported D p)
    {A : ι → Table} (a : ∀ t, Accurate (p t) (A t)) :
    2^Module.finrank ℤ (model D).Point ≤ (rows D p A).card := by
  exact (bound_labels odd sf inj p2 dp supp a).trans Finset.card_image_le

end BSDFermatSievedRank

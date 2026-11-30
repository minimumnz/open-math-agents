import BSDFermatCuspModThree
import BSDFermatCentralTest

/-! Both coordinates of the primitive twisted period are multiples of three away from conductor one. -/
namespace BSDFermatSymbolDivisibility
open BSDFermatEisensteinSymbol BSDFermatCuspModThree BSDIteratedBirch BSDFermatCentralTest
open BSDFermatThirdPeriods BSDFermatTwistParity BSDFermatTwistCoefficients

abbrev Residues (m : ℕ) := QuadraticAlgebra (ZMod m) (-1) (-1)

noncomputable def reduce (m : ℕ) : Eis →+* Residues m where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem cusp_three (a b : ℤ) (hb : (b:ZMod 3)≠0) : reduce 3 (cusp ((a:ℚ)/b))=1 := by
  obtain ⟨h1,h2⟩ := coordinates a b hb
  exact QuadraticAlgebra.ext h1 h2

theorem sum_weight (p : ℕ) (hp : p.Prime) (hp2 : p≠2) : ∑ i : Fin p, weight p i.val=0 := by
  have : Fact p.Prime := ⟨hp⟩
  simp_rw [weight_eq]
  exact (Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ legendreSym p (a:ℤ)) p).trans
    (BSDMordellPrior.OMABL.leadB_sum_legendre p hp2)

private theorem transform_three (ps : List ℕ) (h : ∀ p∈ps, p.Prime ∧ 5≤p) (a b : ℤ) (hb : (b:ZMod 3)≠0) :
    reduce 3 (transform cusp ps ((a:ℚ)/b))=if ps=[] then 1 else 0 := by
  induction ps generalizing a b with
  | nil => simpa [transform] using cusp_three a b hb
  | cons p ps ih =>
    obtain ⟨hp,h5⟩ := h p (by simp)
    have hpm : (p:ZMod 3)≠0 := by
      intro hz; have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      rcases (Nat.dvd_prime hp).mp hd with hi|hi <;> omega
    have hpq : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    have hbq : (b:ℚ)≠0 := by exact_mod_cast (show b≠0 from fun he ↦ hb (by simp [he]))
    have hr (j : Fin p) : (a:ℚ)/b+(j.val:ℚ)/p=((a*(p:ℤ)+(j.val:ℤ)*b:ℤ):ℚ)/((b*(p:ℤ):ℤ):ℚ) := by
      push_cast; field_simp
    simp only [transform,map_sum,map_mul,map_intCast,hr]
    have hb' : ((b*(p:ℤ):ℤ):ZMod 3)≠0 := by push_cast; exact mul_ne_zero hb hpm
    simp_rw [ih (fun q hq ↦ h q (by simp [hq])) _ _ hb']
    rw [←Finset.sum_mul,←Int.cast_sum,sum_weight p hp (by omega)]; simp

theorem symbol_three {d : ℕ} (h : Away d) (hn : 1<d) : reduce 3 (symbol d 0)=0 := by
  have hp : ∀ p∈d.primeFactorsList, p.Prime ∧ 5≤p := fun p he ↦
    ⟨Nat.prime_of_mem_primeFactorsList he,h p (Nat.prime_of_mem_primeFactorsList he) (Nat.dvd_of_mem_primeFactorsList he)⟩
  have hne : d.primeFactorsList≠[] := by
    intro e; have hprod := Nat.prod_primeFactorsList (by omega : d≠0); rw [e,List.prod_nil] at hprod; omega
  simpa [symbol,hne] using transform_three d.primeFactorsList hp 0 1 (by decide)

theorem div_three {d : ℕ} (ha : Away d) (hn : 1<d) : 3∣(symbol d 0).re ∧ 3∣(symbol d 0).im := by
  have H := symbol_three ha hn
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuadraticAlgebra.re H),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuadraticAlgebra.im H)⟩

theorem nine_dvd_score {d : ℕ} (h : Away d) (hn : 1<d) : 9∣score d := by
  unfold score; split_ifs
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := div_three h hn
    use x^2-x*y+y^2; rw [normForm,hx,hy]; ring
  · exact dvd_zero _

/-- For a nontrivial twist, a normalized squared magnitude below nine forces vanishing. -/
theorem nine_gap {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (hn : 1<D.natAbs) {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L)
    (hc : ContinuousAt L 1) : L 1=0 ↔ (D.natAbs:ℝ)*‖L 1‖^2<9*ω^2 := by
  have H := magnitude hD hs ha hL hc
  have hp := sq_pos_of_pos omega_pos
  constructor
  · intro e; simp [e,hp]
  · intro e
    rw [H] at e
    have bound : (score D.natAbs:ℝ)<9 := by nlinarith
    have hi : score D.natAbs<9 := by exact_mod_cast bound
    obtain ⟨k,hk⟩ := nine_dvd_score ha hn
    have hz : score D.natAbs=0 := by have := nonneg D.natAbs; omega
    apply (gap hD hs ha hL hc).mpr
    rwa [H,hz,Int.cast_zero,mul_zero]

end BSDFermatSymbolDivisibility

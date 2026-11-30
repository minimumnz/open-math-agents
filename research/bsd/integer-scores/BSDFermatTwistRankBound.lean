import BSDFermatKummerImage
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! A rank bound from the class numbers of Q(√D) and Q(√−3D). -/
namespace BSDFermatTwistRankBound
open QuadraticNumberFields BSDMordellHalfOrder BSDFermatKummerImage BSDMordellScaling
open NumberField.InfinitePlace
open scoped NumberField
noncomputable section

private theorem powers {G : Type*} [CommGroup G] (g : G) (hg : g^3=1) (n : ℤ) :
    g^n=1 ∨ g^n=g ∨ g^n=g^2 := by
  have hz : g^(3:ℤ)=1 := by exact_mod_cast hg
  have e : g^n=g^(n%3) := by
    nth_rw 1 [show n=n%3+3*(n/3) by omega]
    rw [zpow_add,zpow_mul,hz,one_zpow,mul_one]
  rw [e]
  have h : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases h with h|h|h <;> simp [h]

set_option backward.isDefEq.respectTransparency false in
private theorem real_torsion {F : Type*} [Field F] [NumberField F] (h : 0<nrRealPlaces F)
    (x : NumberField.Units.torsion F) : (x : (𝓞 F)ˣ)=1 ∨ (x : (𝓞 F)ˣ)= -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 F)ˣ)
  · rw [←orderOf_units,←orderOf_submonoid] at hc
    exact (h.ne' (IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1:F)))).elim
  · interval_cases hi : orderOf (x : (𝓞 F)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.inl (orderOf_eq_one_iff.1 hi)
    · rw [←orderOf_units,CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [←Units.val_inj,←Units.val_inj,Units.val_neg,Units.val_one,hi]

variable (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]

private theorem sign_unit (u : (S k)ˣ) (hu : u=1 ∨ u= -1) : unitMap k u=1 := by
  rcases hu with rfl|rfl
  · exact map_one _
  · have h := exponent (unitMap k (-1))
    rwa [←map_pow,show (-1:(S k)ˣ)^3= -1 by norm_num] at h

theorem real_unit_cover (hp : 0<D k) : ∃ g : BSDMordellKummer.C (b k),
    ∀ u, unitMap k u=1 ∨ unitMap k u=g ∨ unitMap k u=g^2 := by
  classical
  have hcplx := Qsqrtd.nrComplexPlaces_eq_zero_of_pos (D k) hp
  have hreal := card_add_two_mul_card_eq_rank (K k)
  rw [hcplx,Qsqrtd.finrank_ratAlgebra_eq_two] at hreal
  have hr : NumberField.Units.rank (K k)=1 := by
    rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,hcplx]
    omega
  let i : Fin (NumberField.Units.rank (K k)) := ⟨0,by omega⟩
  let g := unitMap k (NumberField.Units.fundSystem (K k) i)
  refine ⟨g,?_⟩
  intro u
  obtain ⟨⟨ζ,e⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod (K k) u
  have hprod : (∏ j, NumberField.Units.fundSystem (K k) j ^ e j)=NumberField.Units.fundSystem (K k) i ^ e i :=
    Finset.prod_eq_single i (fun j _ hj ↦ (hj (Fin.ext (by dsimp [i]; have := j.isLt; omega))).elim)
      (fun h ↦ (h (Finset.mem_univ i)).elim)
  have hz := sign_unit k ζ.val (real_torsion (show 0<nrRealPlaces (K k) by omega) ζ)
  change u=ζ.val*∏ j, NumberField.Units.fundSystem (K k) j ^ e j at he
  rw [he,hprod,map_mul,hz,one_mul,map_zpow]
  exact powers g (exponent g) (e i)

theorem real_image (hp : 0<D k) (hb : ¬IsSquare (b k))
    (hc : Nat.Coprime 3 (NumberField.classNumber (K k))) :
    Nat.card (BSDMordellKummer.hom hb).range ≤ 3 := by
  classical
  obtain ⟨g,hg⟩ := real_unit_cover k hp
  apply le_trans (size_le k hb hc {1,g,g^2} (by simp) ?_) Finset.card_le_three
  intro u; rcases hg u with h|h|h <;> simp [h]

theorem imaginary_units (hk : k≤ -2) (u : (S k)ˣ) : unitMap k u=1 := by
  have h := (Units.isUnit_zOnePlusSqrtOverTwo_iff_of_le_neg_two hk _).mp (u.isUnit.map (basisEquiv k).toRingHom)
  have h' : u=1 ∨ u= -1 := h.imp
    (fun he ↦ Units.ext ((basisEquiv k).injective (by simpa using he)))
    (fun he ↦ Units.ext ((basisEquiv k).injective (by simpa using he)))
  exact sign_unit k u h'

theorem imaginary_image (hk : k≤ -2) (hb : ¬IsSquare (b k))
    (hc : Nat.Coprime 3 (NumberField.classNumber (K k))) :
    Nat.card (BSDMordellKummer.hom hb).range ≤ 1 := by
  classical
  exact le_trans (size_le k hb hc {1} (by simp) (by simp [imaginary_units k hk])) (by simp)

def partner (k : ℤ) := -3*k-1

omit [Fact (Squarefree (D k))] [Fact (D k≠1)] in
theorem partner_D : D (partner k)= -3*D k := by unfold D partner; ring

theorem nonsquare (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)] : ¬IsSquare (b k) := by
  intro ⟨s,hs⟩
  have he := (Fact.out : Squarefree (D k)).ne_zero
  have hd : (D k:ℚ)≠0 := by exact_mod_cast he
  have hn : ¬ IsSquare ((D k:ℤ):ℚ) := Fact.out
  apply hn
  refine ⟨s/(4*(D k:ℚ)),?_⟩
  unfold b at hs
  field_simp
  linear_combination hs

/-- If both quadratic class numbers are prime to three, the rational rank is at most one. -/
theorem rank_le_one [Fact (Squarefree (D (partner k)))] [Fact (D (partner k)≠1)]
    (hk : 0<k) (hc : Nat.Coprime 3 (NumberField.classNumber (K k)))
    (hc' : Nat.Coprime 3 (NumberField.classNumber (K (partner k)))) :
    Module.finrank ℤ (curve (b k)).toAffine.Point ≤ 1 := by
  have he : b (partner k)= -27*b k := by unfold b; rw [partner_D]; push_cast; ring
  have hB : ¬IsSquare (-27*b k) := he ▸ nonsquare (partner k)
  have A := real_image k (by unfold D; omega) (nonsquare k) hc
  have B := imaginary_image (partner k) (by unfold partner; omega) (nonsquare (partner k)) hc'
  have transB (n : ℚ) (e : n=b (partner k)) (h : ¬IsSquare n) : Nat.card (BSDMordellKummer.hom h).range≤1 := by
    subst n; exact B
  have H := BSDMordellKummer.rank_from_classes (nonsquare k) hB
  have hu := (Nat.mul_le_mul A (transB _ he.symm hB))
  rw [H] at hu
  by_contra! bad
  have lb := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤Module.finrank ℤ (curve (b k)).toAffine.Point by omega)
  omega

end
end BSDFermatTwistRankBound

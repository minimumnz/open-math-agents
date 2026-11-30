import BSDFermatTwistRankBound
import BSDFermatTwistParity

/-! Rank-one weak BSD on odd-sign Fermat twists with both quadratic class numbers prime to three. -/
namespace BSDFermatTwistCriterion
open BSDMordellHalfOrder BSDFermatKummerImage BSDFermatTwistRankBound BSDMordellScaling
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellDescentImage BSDMordellKummer BSDMordellCubicLift BSDEisensteinCentralModel BSDMordellFiniteMoments
noncomputable section

def pointTest (b : ℚ) := ∃ x y : ℚ, y^2=x^3+b ∧ ¬IsCubeAt b y

private theorem image_nontrivial {b : ℚ} (hb : ¬IsSquare b) (hB : ¬IsSquare (-27*b)) :
    1<Nat.card (hom hb).range ↔ pointTest b := by
  have := elliptic (b:=b) (fun he ↦ hb (he ▸ ⟨0,by ring⟩))
  constructor
  · intro hn
    by_contra! bad
    have all (P : (curve b).toAffine.Point) : hom hb P=0 := by
      cases P with
      | zero => rfl
      | some x y hp =>
        apply (value_one_iff hb).mpr
        by_contra nz
        exact bad ⟨x,y,equation.mp hp.1,nz⟩
    have bot : (hom hb).range=⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨P,rfl⟩; exact all P
    rw [bot] at hn; simpa using hn
  · rintro ⟨x,y,hp,hw⟩
    let P := WeierstrassCurve.Affine.Point.mk (equation.mpr hp)
    have H : hom hb P≠0 := fun he ↦ hw ((value_one_iff hb).mp he)
    let G := (hom hb).range
    have : Nontrivial G := ⟨⟨⟨_,P,rfl⟩,0,fun he ↦ H (congrArg Subtype.val he)⟩⟩
    have : Finite G := (finite_image hb hB).1
    exact Finite.one_lt_card

variable (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]
  [Fact (Squarefree (D (partner k)))] [Fact (D (partner k)≠1)]

theorem rank_one_iff_point (hk : 0<k) (hc : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K k)))
    (hc' : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K (partner k)))) :
    Module.finrank ℤ (curve (b k)).toAffine.Point=1 ↔ pointTest (b k) := by
  have he : b (partner k)= -27*b k := by unfold b; rw [partner_D]; push_cast; ring
  have hB : ¬IsSquare (-27*b k) := he ▸ nonsquare (partner k)
  have B := imaginary_image (partner k) (by unfold partner; omega) (nonsquare (partner k)) hc'
  have transB (n : ℚ) (e : n=b (partner k)) (h : ¬IsSquare n) : Nat.card (hom h).range≤1 := by
    subst n; exact B
  have H := rank_from_classes (nonsquare k) hB
  have : Finite (hom hB).range := (finite_image (nonsquare k) hB).2
  have h1 := Nat.le_antisymm (transB _ he.symm hB) (Nat.card_pos (α:=(hom hB).range))
  rw [h1,mul_one] at H
  rw [←image_nontrivial (nonsquare k) hB,H]
  have hu := rank_le_one k hk hc hc'
  interval_cases e : Module.finrank ℤ (curve (b k)).toAffine.Point <;> norm_num

omit [Fact (D k≠1)] [Fact (Squarefree (D (partner k)))] [Fact (D (partner k)≠1)] in
private theorem family_data (hk : 0<k) (h3 : (D k)%3=2) :
    (D k)%4=1 ∧ Squarefree (D k).natAbs ∧ BSDFermatTwistCoefficients.Away (D k).natAbs ∧ (D k).natAbs%3=2 := by
  have hp : 0<D k := by unfold D; omega
  have he : ((D k).natAbs:ℤ)=D k := by rw [Int.natCast_natAbs,abs_of_pos hp]
  have h4 : (D k)%4=1 := by unfold D; omega
  refine ⟨h4,Int.squarefree_natAbs.mpr Fact.out,?_,by omega⟩
  intro p hpr hdiv
  have hd : (p:ℤ)∣D k := he ▸ (Int.natCast_dvd_natCast.mpr hdiv)
  by_contra! hn
  have hnon4 : p≠4 := by rintro rfl; norm_num at hpr
  have H : p=2 ∨ p=3 := by have hp2 := hpr.two_le; omega
  rcases H with rfl|rfl <;> omega

/-- On this branch a rational point representing a noncube and one finite analytic inequality
are jointly necessary and sufficient. -/
theorem weakBSD_iff_point_and_sum (hk : 0<k) (h3 : (D k)%3=2)
    (hc : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K k)))
    (hc' : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K (partner k))))
    (V : Model (BSDFermatTwistParity.E (D k))) :
    NumberField.WeakBSD (BSDFermatTwistParity.E (D k)) ↔
      pointTest (b k) ∧ ∃ H j, Separates V 1 H j := by
  obtain ⟨h4,hs,ha,h3'⟩ := family_data k hk h3
  have e : BSDFermatTwistParity.E (D k)=curve (b k) := by simp [BSDFermatTwistParity.E,b]
  have H := rank_one_iff_point k hk hc hc'
  have hu := rank_le_one k hk hc hc'
  rw [←e] at H hu
  constructor
  · intro h
    obtain ⟨L,hL,ho⟩ := h
    obtain ⟨r,hr,hodd⟩ := BSDFermatTwistParity.order h4 hs ha hL
    have eq : r=Module.finrank ℤ (BSDFermatTwistParity.E (D k)).Point := by exact_mod_cast hr.symm.trans ho
    obtain ⟨n,hn⟩ := hodd.mpr h3'
    have rank1 : Module.finrank ℤ (BSDFermatTwistParity.E (D k)).Point=1 := le_antisymm hu (by rw [←eq,hn]; omega)
    exact ⟨H.mp rank1,(BSDFermatTwistParity.rank_one_iff h4 hs ha h3' V rank1).mp ⟨L,hL,ho⟩⟩
  · rintro ⟨hw,hi⟩
    exact (BSDFermatTwistParity.rank_one_iff h4 hs ha h3' V (H.mpr hw)).mpr hi

/-- One inequality of weak BSD on the odd-sign branch under the two class-number conditions. -/
theorem rational_rank_le_order (hk : 0<k) (h3 : (D k)%3=2)
    (hc : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K k)))
    (hc' : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K (partner k))))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (BSDFermatTwistParity.E (D k)) L) :
    ∃ r : ℕ, meromorphicOrderAt L 1=r ∧ Module.finrank ℤ (BSDFermatTwistParity.E (D k)).Point≤r := by
  obtain ⟨h4,hs,ha,h3'⟩ := family_data k hk h3
  obtain ⟨r,hr,ho⟩ := BSDFermatTwistParity.order h4 hs ha hL
  obtain ⟨n,hn⟩ := ho.mpr h3'
  have e : BSDFermatTwistParity.E (D k)=curve (b k) := by simp [BSDFermatTwistParity.E,b]
  refine ⟨r,hr,?_⟩
  rw [e]
  exact (rank_le_one k hk hc hc').trans (by omega)

/-- The same rank-one characterization using the explicit lattice model of period 144·16D³. -/
theorem explicit_iff (hk : 0<k) (h3 : (D k)%3=2)
    (hc : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K k)))
    (hc' : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K (partner k)))) :
    let V := BSDMordellCentralByCubes.model (16*(D k)^3)
      (by have hp : 0<D k := by unfold D; omega
          positivity)
      (BSDFermatTwistCoefficients.free (by unfold D; omega) (Int.squarefree_natAbs.mpr Fact.out))
    NumberField.WeakBSD (BSDFermatTwistParity.E (D k)) ↔
      pointTest (b k) ∧ ∃ H j, Separates V 1 H j := by
  apply weakBSD_iff_point_and_sum k hk h3 hc hc'

end
end BSDFermatTwistCriterion

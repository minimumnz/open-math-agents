import BSDFermatLocalRankBound
import BSDShortRankWitness
import BSDFermatTwistMomentModel

/-! Exact rank one and a finite analytic certificate from local two-descent
and one rational point on an odd-sign Fermat twist. -/
namespace BSDFermatLocalRankOne
open WeierstrassCurve WeierstrassCurve.Affine BSDRankZeroIsogenyClass BSDMordellScaling BSDFermatIdealKummer
open BSDFermatTwistParity BSDFermatTwistCoefficients BSDShortHalvingTest BSDShortRankWitness

theorem positive {B : ℤ} (hB : B≠0) (x y : ℚ) (he : y^2=x^3+B) (p q : ℕ)
    (hc : ∀ t : ZMod p, t^3+(B:ZMod p)≠0)
    (ht : ∀ t : ZMod q, evaluate (coeffA 0 x y:ZMod q) (coeffX 0 x y:ZMod q) (coeffY 0 x y:ZMod q) t≠0) :
    0<Module.finrank ℤ (curve (B:ℚ)).toAffine.Point := by
  let : (short 0 (B:ℚ)).IsElliptic := elliptic (by exact_mod_cast hB)
  have eq : (short 0 (B:ℚ)).Nonsingular x y :=
    equation_iff_nonsingular.mp (BSDShortTwoDivision.equation.mpr (by simpa using he))
  exact rank_pos (no_root_mod (a:=0) (b:=B) p (by simpa using hc)) eq (obstruct eq q ht)

theorem rank_le_one {D : ℤ} (ho : Odd D) (hs : Squarefree D.natAbs) (h : BSDFermatLocalRankBound.bound D.natAbs≤2) :
    Module.finrank ℤ (model D).Point≤1 := by
  have upper := (BSDFermatLocalRankBound.rank_bound ho hs).trans h
  have exp : (2:ℕ)^Module.finrank ℤ (model D).Point≤2^1 := by simpa using upper
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp exp

theorem rank_one {D : ℤ} (ho : Odd D) (hs : Squarefree D.natAbs) (h : BSDFermatLocalRankBound.bound D.natAbs≤2)
    (lo : 0<Module.finrank ℤ (model D).Point) : Module.finrank ℤ (model D).Point=1 :=
  le_antisymm (rank_le_one ho hs h) (by omega)

theorem finite_iff {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=2) (hi : BSDFermatLocalRankBound.bound D.natAbs≤2)
    (lo : 0<Module.finrank ℤ (model D).Point) : NumberField.WeakBSD (E D) ↔
    ∃ H j, BSDMordellFiniteMoments.Separates (BSDFermatTwistMomentModel.model hD hs ha) 1 H j := by
  apply rank_one_iff hD hs ha h3
  have eq : E D=model D := by simp [E,model]
  rw [eq]
  exact rank_one ⟨D/2,by omega⟩ hs hi lo

theorem no_root {D : ℤ} (hd : D≠0) (x : ℚ) : x^3+(0:ℚ)*x+16*(D:ℚ)^3≠0 := by
  have nd : (D:ℚ)≠0 := by exact_mod_cast hd
  intro e
  apply no_root_mod (a:=0) (b:= -2) 7 (by decide +kernel) (-x/(2*D))
  push_cast; field_simp; linear_combination -e

theorem positive_iff {D : ℤ} (hd : D≠0) : 0<Module.finrank ℤ (model D).Point ↔
    ∃ x y : ℚ, y^2=x^3+16*(D:ℚ)^3 ∧ test 0 x y=false := by
  let b := 16*(D:ℚ)^3
  have nd : (D:ℚ)≠0 := by exact_mod_cast hd
  let : (short 0 b).IsElliptic := elliptic (mul_ne_zero (by norm_num) (pow_ne_zero 3 nd))
  constructor
  · intro pos
    by_contra! H
    have surj : Function.Surjective (nsmulAddMonoidHom (α:=(short 0 b).Point) 2) := by
      intro P
      cases P with
      | zero => exact ⟨0,nsmul_zero _⟩
      | some x y h =>
        have eq := BSDShortTwoDivision.equation.mp h.1
        have nf := H x y (by simpa [b] using eq)
        exact (test_iff h).mp (by cases e : test 0 x y <;> simp_all)
    let : AddGroup.FG (short 0 b).Point := Affine.fg_point_of_numberField
    let : Module.Finite ℤ (short 0 b).Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
    have idx := AddSubgroup.index_range_nsmul_of_fg (short 0 b).Point (by decide : (2:ℕ)≠0)
    rw [AddMonoidHom.range_eq_top.mpr surj,AddSubgroup.index_top] at idx
    have dv : 2^Module.finrank ℤ (short 0 b).Point∣1 := ⟨_,idx⟩
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) dv)) (one_lt_pow₀ (by decide) (Nat.ne_of_gt pos))
  · rintro ⟨x,y,he,hn⟩
    have ns : (short 0 b).Nonsingular x y := equation_iff_nonsingular.mp (BSDShortTwoDivision.equation.mpr (by simpa [b] using he))
    exact rank_pos (no_root hd) ns (fun e ↦ by have h := (test_iff ns).mpr e; simp_all)

theorem weakBSD_iff_witnesses {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=2) (hi : BSDFermatLocalRankBound.bound D.natAbs≤2) :
    NumberField.WeakBSD (E D) ↔ (∃ x y : ℚ, y^2=x^3+16*(D:ℚ)^3 ∧ test 0 x y=false) ∧
      ∃ H j, BSDMordellFiniteMoments.Separates (BSDFermatTwistMomentModel.model hD hs ha) 1 H j := by
  have hd : D≠0 := by omega
  constructor
  · intro h
    obtain ⟨L,hL,hr⟩ := h
    obtain ⟨r,er,sign⟩ := order hD hs ha hL
    have eq : E D=model D := by simp [E,model]
    have rk : r=Module.finrank ℤ (model D).Point := by rw [eq] at hr; exact_mod_cast er.symm.trans hr
    have lo : 0<Module.finrank ℤ (model D).Point := by obtain ⟨a,e⟩ := sign.mpr h3; omega
    exact ⟨(positive_iff hd).mp lo,(finite_iff hD hs ha h3 hi lo).mp ⟨L,hL,hr⟩⟩
  · rintro ⟨point,sep⟩
    exact (finite_iff hD hs ha h3 hi ((positive_iff hd).mpr point)).mpr sep

end BSDFermatLocalRankOne

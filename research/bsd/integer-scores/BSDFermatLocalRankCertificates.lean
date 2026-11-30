import BSDFermatLocalRankOne
import BSDFermatSecondOrderTest

/-! Exact algebraic ranks from lists of separated rational points.
For even sign and a vanishing central symbol, the rank-two case also
admits finite arithmetic and analytic witnesses. -/
namespace BSDFermatLocalRankCertificates
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDRankZeroIsogenyClass
open BSDFermatIdealKummer BSDTwoCosetCertificates BSDFermatTwistParity BSDFermatTwistCoefficients
open BSDFermatCentralTest BSDFermatSecondOrderTest BSDMordellFiniteMoments
noncomputable section

private theorem roots_empty {D : ℤ} (hd : D≠0) : (roots (model D)).card=0 := by
  let b := 16*(D:ℚ)^3
  let : Fact (Irreducible (BSDShortCubicField.f 0 b)) := ⟨BSDShortCubicField.irreducible (BSDFermatLocalRankOne.no_root hd)⟩
  let : (model D).IsElliptic := elliptic (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by exact_mod_cast hd)))
  have hker : (two (model D)).ker=⊥ := BSDShortCubicRank.double_kernel 0 b
  have h := torsion_card (model D)
  rw [hker] at h
  simpa using h.symm

theorem rank_iff {D : ℤ} (ho : Odd D) (hs : Squarefree D.natAbs) (r : ℕ)
    (h : BSDFermatLocalRankBound.bound D.natAbs<2^(r+1)) :
    Module.finrank ℤ (model D).Point=r ↔
    ∃ S : Finset (model D).Point, Separated (model D) S ∧ S.card=2^r := by
  have hd : D≠0 := fun e ↦ hs.ne_zero (by simp [e])
  let : (model D).IsElliptic := elliptic (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by exact_mod_cast hd)))
  have up := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp ((BSDFermatLocalRankBound.rank_bound ho hs).trans_lt h)
  constructor
  · intro hr
    obtain ⟨S,h₁,h₂⟩ := exists_representatives (model D)
    exact ⟨S,h₁,by simpa [hr,roots_empty hd] using size_eq (model D) h₁ h₂⟩
  · rintro ⟨S,sep,sz⟩
    have lb := size_le (model D) sep
    rw [sz,roots_empty hd,Nat.zero_add,mul_one] at lb
    have lo := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp lb
    omega

theorem weakBSD_rank_two_iff {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=1) (hi : BSDFermatLocalRankBound.bound D.natAbs<8) (hz : score D.natAbs=0) :
    NumberField.WeakBSD (E D) ↔ (∃ S : Finset (model D).Point, Separated (model D) S ∧ S.card=4) ∧
      ∃ H j, Separates (BSDFermatTwistMomentModel.model hD hs ha) 2 H j := by
  have eq : E D=model D := by simp [E,model]
  have cert := rank_iff (D:=D) ⟨D/2,by omega⟩ hs 2 hi
  let V := BSDFermatTwistMomentModel.model hD hs ha
  constructor
  · rintro ⟨L,hL,hr⟩
    have H := (BSDFermatCentralExamples.order_ge_two_iff hD hs ha h3 hL).mpr hz
    rw [hr] at H
    have lo : 2≤Module.finrank ℤ (model D).Point := by rw [←eq]; exact_mod_cast H
    have up := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
      ((BSDFermatLocalRankBound.rank_bound (D:=D) ⟨D/2,by omega⟩ hs).trans_lt (show BSDFermatLocalRankBound.bound D.natAbs<2^3 from hi))
    have rk : Module.finrank ℤ (model D).Point=2 := by omega
    refine ⟨cert.mp rk,((order_two_finite_iff hD hs ha h3 V hL).mp ?_).2⟩
    rw [eq,rk] at hr; exact hr
  · rintro ⟨pts,sep⟩
    obtain ⟨L,_,hL,_⟩ := exists_magnitude hD hs ha
    refine ⟨L,hL,?_⟩
    rw [eq,cert.mpr pts]
    exact (order_two_finite_iff hD hs ha h3 V hL).mpr ⟨hz,sep⟩

end
end BSDFermatLocalRankCertificates

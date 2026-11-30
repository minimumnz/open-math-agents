import BSDTunnellPeriods
import BSDQuarticInfinite8
import OddCWStatements0
import CW_T_R1_H2_R1_H2_R1_H1

/-! Assemble the triangle criterion from the even Coates–Wiles theorem
and its odd analogue for the rational Gaussian zeta trace. -/
namespace BSDTunnellTriangle
open WeierstrassCurve.Affine BSDRankSampling BSDCentralValueAlgorithm BSDQuarticInfinite8

private theorem triangle {n : ℕ} {r s w : ℤ} (hs : 0<s) (hr : s<r)
    (he : r*s*(r-s)*(r+s)=(n:ℤ)*w^2) : CongruentNumber.congruentNumber n := by
  have hpos : 0<r*s*(r-s)*(r+s) := by
    have : 0<r := by omega
    have : 0<r-s := by omega
    positivity
  have hw : (w:ℚ)≠0 := by
    exact_mod_cast (show w≠0 from fun e ↦ by simp [e] at he; omega)
  have hQ : (r:ℚ)*s*(r-s)*(r+s)=(n:ℚ)*(w:ℚ)^2 := by exact_mod_cast he
  refine ⟨((r:ℚ)^2-s^2)/w,2*r*s/w,((r:ℚ)^2+s^2)/w,?_,?_⟩
  · field_simp; ring
  · field_simp; linear_combination -hQ

private theorem nontorsion {n : ℕ} (hn : n≠0) {r s w : ℤ} (hs : 0<s) (hr : s<r)
    (ho : Odd (r-s)) (he : r*s*(r-s)*(r+s)=(n:ℤ)*w^2) :
    ∃ P : (curve (n:ℚ)).Point, ¬ IsOfFinAddOrder P := by
  have hE := elliptic (m:=(n:ℚ)) (by exact_mod_cast hn)
  have hfg : Module.Finite ℤ (curve (n:ℚ)).Point := Module.Finite.iff_addGroup_fg.mpr fg_point_of_numberField
  apply (not_isAddTorsion_iff _).mp
  intro h
  exact (not_finite_iff_infinite.mpr (infinite_of_quartic hn hs hr ho he))
    (Module.finite_of_fg_torsion _ (isAddTorsion_iff_isTorsion_int.mp h))

theorem of_traces (evenCW : OMA.R_CongruentNumber_Tunnell_even_R1.H2) (oddCW : OddCW.Level0.H2) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 := by
  apply BSDCentralReductionCertificate.arithmetic_iff.mpr
  intro n hn hfamily r s w hs hr _ hpar he
  rcases Nat.even_or_odd n with hEven | hOdd
  · exact BSDTunnellEuler.even_triangle_of_coates evenCW hn hEven (triangle hs hr he)
  by_cases hneg : n%8=5 ∨ n%8=7
  · rcases hneg with h | h <;> simp [orderZero,h]
  have hmod : n%8=1 ∨ n%8=3 := by have := Nat.odd_iff.mp hOdd; omega
  have hne : n≠1 := by rintro rfl; simp at hfamily
  have hlarge : 2<n := by have := Nat.odd_iff.mp hOdd; omega
  obtain ⟨P,hP⟩ := nontorsion hn.ne_zero hs hr hpar he
  obtain ⟨q,hq⟩ := BSDTunnellPeriods.odd_central_rational hn hmod
  obtain ⟨hd,hL⟩ := BSDPrimeAbel.continuation_even hn hOdd hmod
  have traceEq := VerifiedCW.CW_T_R1_H2_R1_H2_R1_H1 n (by omega) (BSDPrimeAbel.canonical n)
    (fun z _ ↦ hd.analyticAt z) (fun x hx ↦ by rw [hL.2 x (by change 3/2<x; linarith)]; exact BSDTunnellEuler.hasProd hn x hx)
  rw [hq] at traceEq
  have zero := oddCW n (by omega) ⟨hOdd,hn,by omega⟩ hlarge P hP q traceEq
  have hv : BSDPrimeAbel.canonical n 1=0 := by simp [hq,zero]
  cases h : orderZero n with
  | false => rfl
  | true => exact ((hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
      ((correct_order hn _ hL).mp h) hv).elim
end BSDTunnellTriangle

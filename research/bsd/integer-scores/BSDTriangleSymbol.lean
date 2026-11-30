import BSDCentralReductionCertificate
import BSDTriangleRankZero

/-! A two-parameter arithmetic formulation of the triangle hypothesis in project PR 144303.
The parity of the prime exponents recovers the unique squarefree area class of the
triangle. Its finite Gaussian sum then depends only on the two Euclidean parameters. -/
namespace BSDTriangleSymbol
open BSDCentralValueAlgorithm

def squarefreePart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (m.primeFactorsList.count p % 2)

theorem squarefreePart_mul_square {n w : ℕ} (hn : Squarefree n) (hw : w ≠ 0) :
    squarefreePart (n*w^2) = n := by
  have hnw := mul_ne_zero hn.ne_zero (pow_ne_zero 2 hw)
  calc
    squarefreePart (n*w^2) = ∏ p ∈ (n*w^2).primeFactors, p^(n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p _
      congr 1
      have := hn.natFactorization_le_one p
      simp only [Nat.primeFactorsList_count_eq, Nat.factorization_mul hn.ne_zero (pow_ne_zero _ hw),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      omega
    _ = n.factorization.prod (· ^ ·) := by
      symm
      apply Finsupp.prod_of_support_subset _ (Nat.primeFactors_mono (dvd_mul_right _ _) hnw)
      simp
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne_zero

def areaClass (r s : ℤ) : ℕ := squarefreePart (r*s*(r-s)*(r+s)).natAbs

private theorem quartic_pos {r s : ℤ} (hs : 0 < s) (hr : s < r) :
    0 < r*s*(r-s)*(r+s) := by
  have : 0 < r := by omega
  have : 0 < r-s := by omega
  positivity

private theorem rational_triangle {r s : ℤ} {w n : ℕ} (hs : 0 < s) (hr : s < r)
    (hw : 0 < w) (he : r*s*(r-s)*(r+s) = (n:ℤ)*(w:ℤ)^2) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a^2+b^2=c^2 ∧ a*b=2*(n:ℚ) := by
  have hS : (0:ℚ) < s := by exact_mod_cast hs
  have hR : (s:ℚ) < r := by exact_mod_cast hr
  have hRpos : (0:ℚ) < r := hS.trans hR
  have hW : (0:ℚ) < w := by exact_mod_cast hw
  have hN : (r:ℚ)*s*(r-s)*(r+s) = (n:ℚ)*(w:ℚ)^2 := by exact_mod_cast he
  refine ⟨((r:ℚ)-s)*(r+s)/w, 2*r*s/w, ((r:ℚ)^2+s^2)/w, ?_, ?_, ?_, ?_⟩
  · exact div_pos (mul_pos (sub_pos.mpr hR) (by linarith)) hW
  · exact div_pos (by positivity) hW
  · field_simp; ring
  · field_simp; linear_combination hN

/-- The only remaining arithmetic obligation is the vanishing of one computable
test for each pair r > s > 0. Primitive parametrization and the ordered family are discharged by
the previously merged Iskra descent. -/
theorem arithmetic_iff_pairs :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 ↔
    ∀ r s : ℤ, 0 < s → s < r → orderZero (areaClass r s) = false := by
  rw [BSDCentralReductionCertificate.arithmetic_iff]
  constructor
  · intro H r s hs hr
    have hpos := quartic_pos hs hr
    have hnat := Int.natAbs_pos.mpr hpos.ne'
    obtain ⟨n,w,_,hw,he,hn⟩ := Nat.sq_mul_squarefree_of_pos hnat
    have hnw : (r*s*(r-s)*(r+s)).natAbs = n*w^2 := by rw [← he]; ring
    have heq : r*s*(r-s)*(r+s) = (n:ℤ)*(w:ℤ)^2 := by
      have he' := congrArg (Nat.cast : ℕ → ℤ) hnw
      simpa [Int.natCast_natAbs, abs_of_pos hpos] using he'
    have hfamily : ¬ ((∀ p ∈ n.primeFactors, p%8=3) ∧
        ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p<q → IsSquare (p : ZMod q)) := by
      intro hf
      have hp := Nat.prod_primeFactors_of_squarefree hn
      have h := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.ordered_not_congruent
        n.primeFactors (fun p h ↦ Nat.prime_of_mem_primeFactors h) hf.1 hf.2 (by rwa [hp])
      rw [hp] at h
      exact h (rational_triangle hs hr hw heq)
    rw [areaClass,hnw,squarefreePart_mul_square hn hw.ne']
    obtain ⟨R,S,W,hS,hSR,hc,ho,he⟩ :=
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.exists_rs_of_isCongruent hn
        (rational_triangle hs hr hw heq)
    exact H n hn hfamily R S W hS hSR hc ho he
  · intro H n hn _ r s w hs hr hc ho he
    have hp := quartic_pos hs hr
    have hw : w ≠ 0 := by rintro rfl; simp at he; omega
    have he' := congrArg Int.natAbs he
    have hclass : areaClass r s = n := by
      unfold areaClass
      rw [he',Int.natAbs_mul,Int.natAbs_pow]
      exact squarefreePart_mul_square hn (Int.natAbs_ne_zero.mpr hw)
    simpa only [hclass] using H r s hs hr
/-- Test the squarefree class of the triangle with Euclidean parameters
`r = a+b+2` and `s = b+1`. Every pair `r > s > 0` is represented exactly once. -/
def test (a b : ℕ) : Bool := orderZero (areaClass ((a:ℤ)+b+2) ((b:ℤ)+1))

/-- The exact shared arithmetic hypothesis, expressed entirely by a total
function on pairs of natural numbers. An input returning true would refute it. -/
theorem arithmetic_iff_test :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 ↔
      ∀ a b : ℕ, test a b = false := by
  rw [arithmetic_iff_pairs]
  constructor
  · intro H a b
    exact H _ _ (by omega) (by omega)
  · intro H r s hs hr
    have h := H (r-s-1).toNat (s-1).toNat
    unfold test at h
    have hS : ((s-1).toNat:ℤ)+1 = s := by omega
    have hR : ((r-s-1).toNat:ℤ)+(s-1).toNat+2 = r := by omega
    simpa only [hS,hR] using h

open BSDRankSampling WeierstrassCurve.Affine
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2 in
/-- The universal finite test is precisely the analytic-rank-zero case of weak BSD
for every squarefree congruent-number parameter, including the ordered family. -/
theorem test_iff_rank_zero_weakBSD :
    (∀ a b : ℕ, test a b = false) ↔
      ∀ n : ℕ, Squarefree n → orderZero n = true → NumberField.WeakBSD (congruentCurve n) := by
  rw [← arithmetic_iff_test,BSDCentralReductionCertificate.arithmetic_iff]
  constructor
  · intro H n hn htest
    have noTriangle : ¬ (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a^2+b^2=c^2 ∧ a*b=2*(n:ℚ)) := by
      by_cases ordered : (∀ p ∈ n.primeFactors, p%8=3) ∧
        ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p<q → IsSquare (p : ZMod q)
      · have eqn := Nat.prod_primeFactors_of_squarefree hn
        simpa only [eqn] using ordered_not_congruent n.primeFactors
          (fun _ h ↦ Nat.prime_of_mem_primeFactors h) ordered.1 ordered.2 (by rwa [eqn])
      · intro tri
        obtain ⟨r,s,w,hs,hr,hc,ho,he⟩ := exists_rs_of_isCongruent hn tri
        simpa [htest] using H n hn ordered r s w hs hr hc ho he
    apply (weakBSD_of_rank_zero hn ?_).mpr htest
    apply Module.IsTorsion.finrank_eq_zero
    apply isAddTorsion_iff_isTorsion_int.mp
    have hcurve : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ) = congruentCurve n := by
      unfold congruentCurve; push_cast; rfl
    have hk := twist_killed_by_two n (Nat.pos_of_ne_zero hn.ne_zero) noTriangle 1
    rw [one_smul,hcurve] at hk
    intro P
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,hk P⟩
  · intro H n hn _ r s w hs hr _ ho he
    cases ht : orderZero n with
    | false => rfl
    | true =>
      obtain ⟨L,hL,hrank⟩ := H n hn ht
      have horder := (correct_order hn L hL).mp ht
      rw [hrank] at horder
      have hz : Module.finrank ℤ (congruentCurve n).Point = 0 := by exact_mod_cast horder
      exact (BSDTriangleRankZero.no_triangle hn.ne_zero hz hs hr ho he).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- The 36 pairs with 0 < s < r ≤ 9 include both root-number signs. The
pair (9,8) has squarefree area 34 and requires cancellation in the finite sum. -/
theorem test_small : ∀ a b : Fin 8, a.val+b.val≤7 → test a.val b.val = false := by
  decide +kernel

end BSDTriangleSymbol

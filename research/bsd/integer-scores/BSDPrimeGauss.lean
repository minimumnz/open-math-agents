import BSDAntisymmetricPeriods
import BSDCentralCertificate
import Mathlib.Analysis.Fourier.ZMod

/-! Gauss and Abel comparison for prime twists of the conductor-32 elliptic curve. -/

namespace BSDPrimeGauss

open Complex Filter
open scoped Topology

noncomputable def chi (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

noncomputable def gauss (p : ℕ) [Fact p.Prime] := gaussSum (chi p) ZMod.stdAddChar

theorem chi_jacobi (p : ℕ) [Fact p.Prime] (n : ℤ) :
    chi p (n:ZMod p) = (jacobiSym n p : ℂ) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl

theorem gauss_ne_zero (p : ℕ) [Fact p.Prime] (h : p≠2) : gauss p≠0 := by
  unfold gauss
  apply gaussSum_ne_zero_of_nontrivial _ _ (ZMod.isPrimitive_stdAddChar p)
  · rw [ZMod.card]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  · exact (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr
      (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))

theorem transform (p : ℕ) [Fact p.Prime] (h : p≠2) (n : ZMod p) :
    (∑ a : ZMod p, chi p a * ZMod.stdAddChar (n*a)) = chi p n * gauss p := by
  by_cases hn : n=0
  · subst n; simp only [zero_mul,AddChar.map_zero_eq_one,mul_one]
    have H := quadraticChar_sum_zero (F:=ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    change (∑ a : ZMod p, ((quadraticChar (ZMod p) a:ℤ):ℂ))=
      ((quadraticChar (ZMod p) 0:ℤ):ℂ)*_
    rw [← Int.cast_sum,H,quadraticChar_zero,Int.cast_zero,zero_mul]
  · let u : (ZMod p)ˣ := Units.mk0 n hn
    have hG := gaussSum_mulShift (chi p) ZMod.stdAddChar u
    have hs : (chi p n)^2=1 := by
      change (((quadraticChar (ZMod p) n):ℤ):ℂ)^2=1
      exact_mod_cast quadraticChar_sq_one (F:=ZMod p) hn
    change chi p n * (∑ a : ZMod p, chi p a * ZMod.stdAddChar (n*a))=gauss p at hG
    rw [← hG,← mul_assoc,← pow_two,hs,one_mul]

theorem coeff (p : ℕ) [Fact p.Prime] (ho : Odd p) (n : ℕ) :
    OMATW.twCoeff 1 (p:ℤ) n = jacobiSym n p * OMATW.baseCoeff 1 n := by
  by_cases hn : n%4=1
  · simp only [OMATW.twCoeff,jacobiSym.quadratic_reciprocity_one_mod_four' ho hn]
  · have h0 := OMARN.leadN_twCoeff_supp 1 (Or.inl rfl) (1:ℤ) hn
    have h1 : OMATW.baseCoeff 1 n=0 := by simpa [OMATW.twCoeff] using h0
    simp [OMATW.twCoeff,h1]

noncomputable def term (p : ℕ) [Fact p.Prime] (a : ZMod p) (q : ℝ) (n : ℕ) : ℂ :=
  ((OMATW.baseCoeff 1 n:ℂ)/n*(q:ℂ)^n)*ZMod.stdAddChar ((n:ZMod p)*a)
noncomputable def ray (p : ℕ) [Fact p.Prime] (a : ZMod p) (q : ℝ) := ∑' n, term p a q n
noncomputable def twisted (p : ℕ) (q : ℝ) : ℂ :=
  ∑' n : ℕ, (OMATW.twCoeff 1 (p:ℤ) n:ℂ)/n*(q:ℂ)^n

theorem summable_term (p : ℕ) [Fact p.Prime] (a : ZMod p) (q : ℝ) (hq : |q|<1) :
    Summable (term p a q) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left 3)
  intro n
  have hb : |OMATW.baseCoeff 1 n| ≤ 3*n := OMACM8.abs_cmTw_le n
  have hh : ‖(OMATW.baseCoeff 1 n:ℂ)/(n:ℂ)‖ ≤ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    · rw [norm_div,div_le_iff₀ (by exact norm_pos_iff.mpr (by exact_mod_cast hn.ne') : 0<‖(n:ℂ)‖)]
      simpa using (show (|(OMATW.baseCoeff 1 n:ℝ)|) ≤ 3*(n:ℝ) by exact_mod_cast hb)
  simp only [term,norm_mul,norm_pow,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg (abs_nonneg _) _)

/-- Exact finite Fourier decomposition at every positive height. -/
theorem finite_abel (p : ℕ) [Fact p.Prime] (ho : Odd p) (q : ℝ) (hq : |q|<1) :
    (∑ a : ZMod p, chi p a*ray p a q)=gauss p*twisted p q := by
  have h2 : p≠2 := fun he ↦ by obtain ⟨k,hk⟩ := ho; omega
  have H := hasSum_sum (s:=Finset.univ) (fun (a : ZMod p) _ ↦ ((summable_term p a q hq).hasSum).mul_left (chi p a))
  unfold ray; rw [← H.tsum_eq]; unfold twisted; rw [← tsum_mul_left]; apply tsum_congr; intro n
  calc
    _ = ((OMATW.baseCoeff 1 n:ℂ)/n*(q:ℂ)^n)*
        (∑ a : ZMod p, chi p a*ZMod.stdAddChar ((n:ZMod p)*a)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; unfold term; ring
    _ = _ := by
      rw [transform _ h2,coeff p ho,show (n:ZMod p)=((n:ℤ):ZMod p) by norm_cast,chi_jacobi]
      push_cast; ring

end BSDPrimeGauss

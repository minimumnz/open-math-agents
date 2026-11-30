import BSDEighthReciprocity
import BSDSplitHecke
import BSDDescentFamilies
import BSDMarkedPartners

/-! Nonvanishing at every twice-prime twist with p = 5 modulo 8, combined with the
Genocchi rank-zero descent from the shared project. -/
namespace BSDEvenPrimeFamily
open BSDJacobiPeriods BSDCuspEvaluator BSDEighthReciprocity BSDCentralValueAlgorithm
open BSDReflectedCusps OMACM8 OMABL Complex
open scoped BigOperators

private theorem base_trace {p : ℕ} (hp : p.Prime) (h4 : p%4=1) : (OMACM.cmCoeff p)%8=2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,hAB,hN⟩ := (OMACM.card_point_mod p (by omega)).2 h4
  have h8 := OMACM.card_point_mod_eight p h4
  rw [hN] at h8
  have hA : A%4=1 := by omega
  have hB : B%2=0 := by
    have h : (A^2+B^2)%2=1 := by rw [hAB]; omega
    by_contra H
    have ha : A%2=1 := by omega
    have hb : B%2=1 := by omega
    rw [Int.add_emod,pow_two,pow_two,Int.mul_emod,Int.mul_emod B,ha,hb] at h
    contradiction
  rw [OMACM.cmCoeff_prime_one hp h4 A B hA hB hAB]; omega

theorem trace_mod {p : ℕ} (hp : p.Prime) (h5 : p%8=5) : (cmTw p)%8=6 := by
  have h := base_trace hp (by omega)
  rw [cmTw,cm8CntB_chi8Z_five _ h5,neg_one_mul]; omega

theorem trace_mod_one {p : ℕ} (hp : p.Prime) (h1 : p%8=1) : (cmTw p)%8=2 := by
  rw [cmTw,cm8CntB_chi8Z_one _ h1,one_mul]
  exact base_trace hp (by omega)

def raw (p : ℕ) (a : ZMod p) : ℤ := (evaluate (1/8+(a.val:ℚ)/p)).re

private theorem raw_mod {p : ℕ} [hp : Fact p.Prime] (h5 : p%8=5) {a : ZMod p} (ha : a≠0) :
    raw p a % 4 = 3 := by
  have hv : a.val≠0 := by simpa using ha
  have hc : Nat.Coprime a.val p := (hp.out.coprime_iff_not_dvd.mpr (by
    intro hd; exact hv (Nat.eq_zero_of_dvd_of_lt hd a.val_lt))).symm
  exact real_mod_four_five (n:=(p:ℤ)) (a:=(a.val:ℤ)) (by omega) hc.isCoprime

theorem unsigned {p : ℕ} [Fact p.Prime] (h5 : p%8=5) :
    ∑ a : ZMod p, raw p a = -cmTw p-1 := by
  have he := BSDSplitHecke.distribution (p:=p) (by omega) (1/8)
  have hsq : p^2%8=1 := by rw [Nat.pow_mod,h5]
  have reduce (m j : ℕ) (h : m%8=j) :
      value ((m:ℚ)*(1/8))=value ((j:ℚ)/8) := by
    have hh : (m:ℚ)=(j:ℚ)+8*(m/8:ℕ) := by
      exact_mod_cast (show m=j+8*(m/8) by omega)
    rw [show (m:ℚ)*(1/8)=(j:ℚ)/8+(((m/8:ℕ):ℤ):ℚ) by simp only [Int.cast_natCast]; linear_combination hh/8,periodic]
  rw [reduce _ _ h5,← Nat.cast_pow,reduce _ _ hsq] at he
  have v₁ : value (1/8)=1+I := by
    rw [← correct,show evaluate (1/8)=⟨1,1⟩ by decide +kernel,GaussianInt.toComplex_def']; simp
  have v₅ : value (5/8)= -1-I := by
    rw [← correct,show evaluate (5/8)=⟨-1,-1⟩ by decide +kernel,GaussianInt.toComplex_def']; simp; ring
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at he
  rw [v₁,v₅] at he
  have H := congrArg Complex.re he
  simp only [Complex.re_sum,Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.neg_re,
    Complex.one_re,Complex.I_re,Complex.intCast_re,Complex.intCast_im,zero_mul,
    sub_zero,add_zero,mul_neg,mul_one] at H
  have hv (x : ZMod p) : (value (1/8+(x.val:ℚ)/p)).re = (raw p x:ℝ) := by
    rw [← correct,← GaussianInt.intCast_re]; rfl
  simp only [hv] at H
  exact_mod_cast H

theorem character_sum {p : ℕ} [Fact p.Prime] :
    integerSum false p (1/8) = ∑ x : ZMod p, quadraticChar (ZMod p) x*raw p x := by
  unfold integerSum
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ jacobiSym (a:ℤ) p *
    coord false (evaluate (1/8+(a:ℚ)/p))) p,← leadB_sum_range_zmod]
  apply Finset.sum_congr rfl; intro a ha
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym,Int.cast_natCast,raw,ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
  rfl

theorem signed {p : ℕ} [ip : Fact p.Prime] (h5 : p%8=5) :
    integerSum false p (1/8) % 8 = 4 := by
  let χ := quadraticChar (ZMod p)
  have zeroχ : (∑ x : ZMod p, χ x)=0 :=
    quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hsum : (∑ x : ZMod p, (χ x+1)*raw p x) ≡
      (∑ x : ZMod p, ((χ x+1)*3 - (if x=0 then 2 else 0))) [ZMOD 8] := by
    apply Int.ModEq.sum; intro x _
    by_cases hx : x=0
    · subst x
      have hz : raw p 0=1 := by
        simp only [raw,ZMod.val_zero,Nat.cast_zero,zero_div,add_zero]
        decide +kernel
      simp [χ,hz]
    · rw [if_neg hx,sub_zero]
      have hR := raw_mod h5 hx
      have hC := quadraticChar_dichotomy (F:=ZMod p) hx
      change χ x=1 ∨ χ x= -1 at hC
      rcases hC with h|h <;> rw [h] <;> change _%8=_%8 <;> omega
  simp only [add_mul,one_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.sum_mul,zeroχ,zero_mul,
    zero_add,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hsum
  rw [character_sum]
  change (∑ x, χ x * raw p x)%8=4
  have hT := unsigned h5
  have htr := trace_mod ip.out h5
  change _%8=_%8 at hsum
  omega

/-- The finite central certificate is 4 modulo 8 for every twice-prime parameter
in this family. -/
theorem nonvanishing {p : ℕ} (hp : p.Prime) (h5 : p%8=5) :
    integerCertificate (2*p)%8=4 := by
  have : Fact p.Prime := ⟨hp⟩
  have he : 2*p%8=2 := by omega
  simpa [integerCertificate,he] using signed h5

private theorem twice_squarefree {p : ℕ} (hp : p.Prime) (h5 : p%8=5) : Squarefree (2*p) := by
  exact Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega),Nat.prime_two.squarefree,hp.squarefree⟩

theorem rank_order {p : ℕ} (hp : p.Prime) (h5 : p%8=5) :
    Module.finrank ℤ (BSDRankSampling.congruentCurve (2*p)).Point = 0 ∧
      ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve (2*p)) L →
        meromorphicOrderAt L 1 = 0 := by
  have hc : BSDRankSampling.congruentCurve (2*p) =
      (⟨0,0,0,-(2*(p:ℚ))^2,0⟩ : WeierstrassCurve ℚ) := by
    unfold BSDRankSampling.congruentCurve; push_cast; rfl
  have hs := twice_squarefree hp h5
  refine ⟨hc ▸ OMARS.finrank_two_prime hp h5,?_⟩
  intro L hL
  apply (correct_order hs L hL).mp
  apply (integer_criterion hs).mp
  have := nonvanishing hp h5; omega

theorem weakBSD {p : ℕ} (hp : p.Prime) (h5 : p%8=5) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve (2*p)) := by
  obtain ⟨L,_,_,hL,_⟩ := OMATW.hasseWeil_congruentNumberCurve (2*p) (twice_squarefree hp h5)
  obtain ⟨hr,ho⟩ := rank_order hp h5
  exact ⟨L,hL,by rw [hr,ho L hL]; rfl⟩

open WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap in
theorem four_models {p : ℕ} (hp : p.Prime) (h5 : p%8=5) :
    NumberField.WeakBSD (congruentCurve (2*p)) ∧
    NumberField.WeakBSD (M 0 (4*(2*(p:ℚ))^2)) ∧
    NumberField.WeakBSD (M (-6*(2*(p:ℚ))) ((2*(p:ℚ))^2)) ∧
    NumberField.WeakBSD (M (6*(2*(p:ℚ))) ((2*(p:ℚ))^2)) := by
  have : NeZero (2*p) := ⟨mul_ne_zero two_ne_zero hp.ne_zero⟩
  have H := weakBSD hp h5
  exact ⟨H,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (BSDMarkedPartners.congruent_partners _).mp H⟩

theorem infinite_parameters :
    {p : ℕ | p.Prime ∧ p%8=5 ∧
      WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve (2*p))}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro n
  obtain ⟨p,hpn,hp,hc⟩ := Nat.forall_exists_prime_gt_and_eq_mod (show IsUnit ((5:ℕ):ZMod 8) by decide) n
  have H := (ZMod.natCast_eq_natCast_iff' p 5 8).mp hc
  have h5 : p%8=5 := by omega
  exact ⟨p,⟨hp,h5,weakBSD hp h5⟩,hpn⟩

end BSDEvenPrimeFamily

import BSDSemiprimeCharacters
import BSDDoubleBirch

/-! Unconditional analytic rank zero for the congruent-number curves at products of two
distinct primes congruent to three modulo eight. -/
namespace BSDSemiprimeCentral
noncomputable section
open BSDSemiprimeCuspSum BSDSemiprimeCharacters BSDReflectedCusps BSDPrimeAbel OMABL

private theorem fin_sum {n : ℕ} [NeZero n] (f : ZMod n → ℤ) :
    (∑ a : Fin n, f (a.val:ZMod n))=∑ x, f x := by
  exact (Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ f (a:ZMod n)) n).trans (leadB_sum_range_zmod n f)

theorem central {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q) (hp : p%8=3) (hq : q%8=3) :
    canonical (p*q) 1≠0 := by
  have : Fact p.Prime := ⟨ip⟩
  have : Fact q.Prime := ⟨iq⟩
  have hs := (Nat.squarefree_mul ((Nat.coprime_primes ip iq).mpr hne)).mpr ⟨ip.squarefree,iq.squarefree⟩
  apply BSDDoubleBirch.nonvanishing_of_sum (by omega) (by omega) hs (denom_mod hp hq)
  let f (x : ZMod p) (y : ZMod q) := quadraticChar (ZMod p) x*quadraticChar (ZMod q) y*reInt (pt p x+pt q y)
  have leg {n : ℕ} [Fact n.Prime] (a : Fin n) : quadraticChar (ZMod n) (a.val:ZMod n)=legendreSym n (a.val:ℤ) := by
    unfold legendreSym; simp
  have he (a : Fin p) (b : Fin q) : f a.val b.val=legendreSym p a.val*legendreSym q b.val*
      reInt ((a.val:ℚ)/p+(b.val:ℚ)/q) := by
    simp only [f,leg,pt,ZMod.val_natCast,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]
  have H := signed hne hp hq
  intro h
  simp_rw [← he,fin_sum] at h
  rw [fin_sum (fun x ↦ ∑ y, f x y)] at h
  change (∑ x, ∑ y, f x y)%32=16 at H
  rw [h] at H; contradiction

theorem order_zero {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q) (hp : p%8=3) (hq : q%8=3) :
    Differentiable ℂ (canonical (p*q)) ∧
    HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve (p*q)) (canonical (p*q)) ∧
    ∀ L, HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve (p*q)) L →
      meromorphicOrderAt L 1=0 := by
  have hs := (Nat.squarefree_mul ((Nat.coprime_primes ip iq).mpr hne)).mpr ⟨ip.squarefree,iq.squarefree⟩
  have ho := (ip.odd_of_ne_two (by omega)).mul (iq.odd_of_ne_two (by omega))
  obtain ⟨hd,hL⟩ := continuation_even hs ho (.inl (denom_mod hp hq))
  refine ⟨hd,hL,fun L hM ↦ ?_⟩
  rw [← meromorphicOrderAt_congr (hL.unique hM 1)]
  exact (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (central ip iq hne hp hq)
end
end BSDSemiprimeCentral

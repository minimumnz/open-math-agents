import BSDSemiprimeCentral
import BSDSemiprimeRank
import BSDMarkedPartners

/-! Weak BSD for an infinite family with two distinct, freely varying prime factors. -/
namespace BSDSemiprimeModels
open WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap BSDPrimeAbel

theorem weakBSD {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q) (hp : p%8=3) (hq : q%8=3) :
    NumberField.WeakBSD (congruentCurve (p*q)) := by
  obtain ⟨_,hL,h⟩ := BSDSemiprimeCentral.order_zero ip iq hne hp hq
  refine ⟨canonical (p*q),hL,?_⟩
  rw [BSDSemiprimeRank.rank_zero ip iq hne hp hq]; exact h _ hL

theorem four_models {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q) (hp : p%8=3) (hq : q%8=3) :
    let n : ℚ := (p*q:ℕ)
    NumberField.WeakBSD (congruentCurve (p*q)) ∧ NumberField.WeakBSD (M 0 (4*n^2)) ∧
    NumberField.WeakBSD (M (-6*n) (n^2)) ∧ NumberField.WeakBSD (M (6*n) (n^2)) := by
  have : NeZero (p*q) := ⟨Nat.mul_ne_zero ip.ne_zero iq.ne_zero⟩
  have h := weakBSD ip iq hne hp hq
  exact ⟨h,(BSDMarkedPartners.congruent_partners (p*q)).mp h⟩

theorem infinite_multiples {p : ℕ} (ip : p.Prime) (hp : p%8=3) :
    {n : ℕ | ∃ q : ℕ, q.Prime ∧ q%8=3 ∧ p≠q ∧ n=p*q ∧ NumberField.WeakBSD (congruentCurve n)}.Infinite := by
  have hi := OMAINF.infinite_primes_three_mod_eight.sdiff (Set.finite_singleton p)
  apply (hi.image (f:=fun q : ℕ ↦ p*q) (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left ip.pos h)).mono
  rintro _ ⟨q,⟨hq,hn⟩,rfl⟩
  have hd : p≠q := fun he ↦ hn (by simp [he])
  exact ⟨q,hq.1,hq.2,hd,rfl,weakBSD ip hq.1 hd hp hq.2⟩
end BSDSemiprimeModels

import BSDFermatResidueSieve
import Mathlib.NumberTheory.LucasPrimality

/-! Binary modular powers certify large prime values used in Fermat descent tables. -/
namespace BSDFermatLucas

theorem check {p : ℕ} (a : ZMod p) (fs : List ℕ) (prod : p-1=fs.prod)
    (pr : ∀ f ∈ fs, Nat.Prime f) (full : npowBinRec (p-1) a=1)
    (divs : ∀ f ∈ fs, npowBinRec ((p-1)/f) a≠1) : p.Prime := by
  apply lucas_primality p a (by rwa [←BSDFermatResidueSieve.binary_power])
  intro q hq hd
  rw [prod] at hd
  have mem (l : List ℕ) (h : q∣l.prod) (hp : ∀ f∈l, Nat.Prime f) : q∈l := by
    induction l with
    | nil => exact (hq.not_dvd_one h).elim
    | cons t l ih =>
      rcases hq.dvd_mul.mp h with ht | hl
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp t (by simp))).mp ht))
      · exact List.mem_cons_of_mem _ (ih hl (fun f hf ↦ hp f (List.mem_cons_of_mem _ hf)))
  rw [←BSDFermatResidueSieve.binary_power]
  exact divs _ (mem fs hd pr)

theorem noncube {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (n : 3*k=p-1)
    (test : npowBinRec k (2:ZMod p)≠1) : ∀ x : ZMod p, x^3≠2 := by
  intro x hx
  have k0 : k≠0 := by intro e; rw [e] at n; have := hp.out.two_le; omega
  have x0 : x≠0 := by
    intro e
    rw [e] at hx
    have h2 : (2:ZMod p)≠0 := by
      change ((2:ℕ):ZMod p)≠0
      exact fun h ↦ (show ¬p≤2 by omega) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp h))
    exact h2 (by simpa using hx.symm)
  apply test
  rw [BSDFermatResidueSieve.binary_power,←hx,←pow_mul,n,ZMod.pow_card_sub_one_eq_one x0]

end BSDFermatLucas

import FormalConjecturesUtil
/-! For a power of two B and 1 ≤ t ≤ 6B, B*t fails to be practical exactly when
t is a prime greater than 2B. The binary and smoothness lemmas below are reused from
the merged reduction reductions/OeisA5153.conjecture.R1.H2.R1.lean. -/
namespace OMA.R_OeisA5153_conjecture_R1_H2_R1
open Finset

/-- Binary digits use only divisors of the base power of two. -/
private theorem binary (k x : ℕ) (hx : x < 2^(k+1)) :
    x ∈ subsetSums ((2^k : ℕ).divisors : Set ℕ) := by
  induction k generalizing x with
  | zero =>
    interval_cases x <;> first | exact zero_mem_subsetSums _ | exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have hp : 0 < 2^k := by positivity
    let t := 2^(k+1)
    have ht : 0<t := by dsimp [t]; positivity
    have lift : (((2^k : ℕ).divisors : Finset ℕ) : Set ℕ) ⊆ (t.divisors : Set ℕ) := by
      intro i hi
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hi).1.trans (by dsimp [t]; exact pow_dvd_pow _ (by omega)),ht.ne'⟩
    by_cases low : x < t
    · exact subsetSums_mono lift (ih x low)
    · rw [pow_succ] at hx
      obtain ⟨B,hB,hx'⟩ := ih (x-t) (by change x < t*2 at hx; omega)
      have out : t ∉ B := by
        intro h
        have hle := Nat.le_of_dvd hp (Nat.mem_divisors.mp (hB h)).1
        dsimp [t] at hle
        rw [pow_succ] at hle
        omega
      refine ⟨insert t B, ?_, ?_⟩
      · rw [coe_insert,Set.insert_subset_iff]
        exact ⟨Nat.mem_divisors_self _ ht.ne', hB.trans lift⟩
      · rw [sum_insert out, ← hx']; omega

/-- Bounded odd prime factors can be adjoined repeatedly, even if they
already divide the current number. The binary remainder uses no multiple of p. -/
private theorem extend {k q p : ℕ} (hq : 0 < q) (base : 2^k ∣ q)
    (pr : p.Prime) (odd : p ≠ 2) (lim : p ≤ 2^(k+1))
    (good : Nat.IsPractical q) : Nat.IsPractical (p*q) := by
  intro x hx
  obtain ⟨A,hA,ha⟩ := binary k (x%p) ((Nat.mod_lt _ pr.pos).trans_le lim)
  obtain ⟨B,hB,hb⟩ := good (x/p) ((Nat.div_le_div_right hx).trans (by rw [Nat.mul_div_cancel_left _ pr.pos]))
  let T := B.image (p*·)
  have nz : p*q ≠ 0 := Nat.mul_ne_zero pr.ne_zero hq.ne'
  have inj : Set.InjOn (p*·) (B : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pr.pos h
  have dis : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro i hi ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    have dp : p ∣ 2^k := (dvd_mul_right p j).trans (Nat.mem_divisors.mp (hA hi)).1
    exact odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dp))
  refine ⟨A ∪ T, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hA h)).1.trans (base.trans (dvd_mul_left ..)),nz⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hB hj)).1,nz⟩
  · rw [sum_union dis, show (∑ i ∈ T,i) = p*(x/p) by dsimp [T]; rw [sum_image inj, ← Finset.mul_sum, ← hb]]
    rw [← ha, Nat.mod_add_div]

theorem practical_smooth {k m : ℕ} (hm : 0 < m) (ho : Odd m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^(k+1)) :
    Nat.IsPractical (2^k*m) := by
  let L := m.primeFactorsList
  have prodL : L.prod=m := Nat.prod_primeFactorsList hm.ne'
  have all : ∀ p ∈ L, p.Prime ∧ p≠2 ∧ p≤2^(k+1) := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactorsList hp
    have dvd := Nat.dvd_of_mem_primeFactorsList hp
    exact ⟨prime,fun he => by subst p; obtain ⟨b,hb⟩ := ho; omega, smooth p prime dvd⟩
  rw [← prodL]
  suffices aux : ∀ l : List ℕ, (∀ p ∈ l, p.Prime ∧ p≠2 ∧ p≤2^(k+1)) →
      Nat.IsPractical (2^k*l.prod) from aux L all
  intro l
  induction l with
  | nil =>
    intro _
    simp only [List.prod_nil,mul_one]
    intro x hx
    apply binary
    rw [pow_succ]; have : 0 < 2^k := by positivity
    omega
  | cons p l ih =>
    intro props
    obtain ⟨hp,h2,hle⟩ := props p (by simp)
    have good := ih (fun t ht => props t (List.mem_cons_of_mem _ ht))
    have hpos : 0 < l.prod := List.prod_pos (fun t ht => (props t (List.mem_cons_of_mem _ ht)).1.pos)
    simpa only [List.prod_cons, mul_left_comm] using
      extend (k:=k) (q:=2^k*l.prod) (by positivity) (dvd_mul_right ..) hp h2 hle good
end OMA.R_OeisA5153_conjecture_R1_H2_R1
namespace PracticalWindow
open Finset OMA.R_OeisA5153_conjecture_R1_H2_R1

private theorem large_prime {k p : ℕ} (hp : p.Prime) (big : 2*2^k < p) :
    ¬ Nat.IsPractical (2^k*p) := by
  let B := 2^k
  have hB : 0 < B := by dsimp [B]; positivity
  change 2*B < p at big
  intro practical
  obtain ⟨S,hS,hs⟩ := practical (2*B) (by change 2*B ≤ B*p; nlinarith [hp.two_le])
  have sub : S ⊆ B.divisors := by
    intro d hd
    have small : d ≤ 2*B := hs ▸ single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    have hpos := Nat.pos_of_mem_divisors (hS hd)
    have cop := (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hpos h; omega)).symm
    exact Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_right (Nat.mem_divisors.mp (hS hd)).1,hB.ne'⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := id) sub (by intros; omega)
  change (∑ d ∈ S,d) ≤ ∑ d ∈ (2^k : ℕ).divisors,d at bound
  rw [← hs, Nat.sum_divisors_prime_pow (f := fun x : ℕ => x) Nat.prime_two] at bound
  have geo (j : ℕ) : (∑ i ∈ range (j+1), (2:ℕ)^i)+1 = 2*2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [sum_range_succ, pow_succ]; omega
  have := geo k
  dsimp [B] at bound
  omega

/-- Within this entire window the exceptional cofactors are precisely the large primes. -/
theorem classify (t k : ℕ) (ht : 0<t) (win : t ≤ 6*2^k) :
    Nat.IsPractical (2^k*t) ↔ ¬ (t.Prime ∧ 2*2^k<t) := by
  constructor
  · rintro h ⟨hp,hl⟩
    exact large_prime hp hl h
  · intro ok
    induction t using Nat.strong_induction_on generalizing k with
    | h t ih =>
      by_cases ho : Odd t
      · apply practical_smooth ht ho
        intro p hp dvd
        by_contra! big
        rw [pow_succ] at big
        obtain ⟨a,ha⟩ := dvd
        have ha3 : 3 ≤ a := by
          obtain ⟨v,hv⟩ := ho
          by_contra! small
          interval_cases a
          · simp_all
          · simp only [mul_one] at ha
            exact ok ⟨ha ▸ hp, by rw [ha]; omega⟩
          · rw [ha] at hv
            omega
        nlinarith [Nat.mul_le_mul_left p ha3]
      · have even := Nat.not_odd_iff_even.mp ho
        obtain ⟨u,hu⟩ := even
        have eq : 2^k*t = 2^(k+1)*u := by rw [hu,pow_succ]; ring
        rw [eq]
        apply ih u (by omega) (k+1) (by omega)
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
#print axioms classify
end PracticalWindow

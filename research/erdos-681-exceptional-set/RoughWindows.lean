import Mathlib

namespace RoughWindows
open Finset

/-- A prime-band survivor yields precisely the type of composite shift required by A389680. -/
theorem band_witness {n H Z j : ℕ} (hs : j < H) (hz : Z ≤ n)
    (lo : (H+1)^2 < (n+(j+2)).minFac) (hi : (n+(j+2)).minFac ≤ Z) :
    1 < j+2 ∧ ¬ (n+(j+2)).Prime ∧ (j+2)^2 < (n+(j+2)).minFac := by
  refine ⟨by omega,?_,lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) lo⟩
  intro prime
  rw [prime.minFac_eq] at hi
  omega

/-- There is no fixed finite list of shifts which would work for every large starting value. -/
theorem arbitrarily_long_initial_obstructions (H B : ℕ) :
    ∃ n > B, ∀ i : ℕ, 2 ≤ i → i ≤ H → (n+i).minFac ≤ i := by
  let n := (B+1)*H.factorial
  refine ⟨n,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)),?_⟩
  intro i hi hiH
  have hd : i ∣ n := dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hiH) _
  exact (Nat.minFac_le_of_dvd (by omega) (dvd_add hd (dvd_refl i)))

def companions (H r i : ℕ) : Finset ℕ :=
  (range H).filter (fun j => j ≠ i ∧ j%r=i%r)

/-- At most floor((H-1)/r) other points in a block of length H are congruent to i. -/
theorem companions_bound {H r i : ℕ} (_hr : 0 < r) (hi : i < H) :
    (companions H r i).card ≤ (H-1)/r := by
  let A := companions H r i
  let Q := (H-1)/r
  have hiq : i/r < Q+1 := by
    have := Nat.div_le_div_right (c:=r) (by omega : i ≤ H-1)
    omega
  have same {j : ℕ} (hj : j ∈ A) : j%r=i%r := (mem_filter.mp hj).2.2
  have recover {j k : ℕ} (hj : j%r=i%r) (hk : k%r=i%r) (eq : j/r=k/r) : j=k := by
    calc
      j = j%r + r*(j/r) := (Nat.mod_add_div j r).symm
      _ = k%r + r*(k/r) := by rw [hj,hk,eq]
      _ = k := Nat.mod_add_div k r
  have inc : A.image (fun j => j/r) ⊆ (range (Q+1)).erase (i/r) := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have hjH := mem_range.mp (mem_filter.mp hj).1
    have hq := Nat.div_le_div_right (c:=r) (by omega : j ≤ H-1)
    exact mem_erase.mpr ⟨fun sameQ => (mem_filter.mp hj).2.1 (recover (same hj) rfl sameQ),
      mem_range.mpr (by omega)⟩
  have cinj : Set.InjOn (fun j : ℕ => j/r) (A : Set ℕ) :=
    fun _ hj _ hk eq => recover (same hj) (same hk) eq
  have bnd := card_le_card inc
  rw [card_image_iff.mpr cinj,card_erase_of_mem (mem_range.mpr hiq),card_range] at bnd
  simpa [A,Q] using bnd

def pairCount (H r : ℕ) : ℕ := ∑ i ∈ range H, (companions H r i).card

theorem pairCount_le (H r : ℕ) (hr : 0 < r) : (pairCount H r : ℝ) ≤ (H:ℝ)^2/r := by
  have bnd : pairCount H r ≤ H*((H-1)/r) := by
    calc
      _ ≤ ∑ _i ∈ range H, (H-1)/r := sum_le_sum (fun i hi => companions_bound hr (mem_range.mp hi))
      _ = _ := by simp
  have b' := Nat.mul_le_mul_left H (Nat.div_mul_le_self (H-1) r)
  have hHR : (pairCount H r)*r ≤ H^2 := by
    calc
      _ ≤ (H*((H-1)/r))*r := Nat.mul_le_mul_right _ bnd
      _ = H*(((H-1)/r)*r) := Nat.mul_assoc _ _ _
      _ ≤ H*(H-1) := b'
      _ ≤ H^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  apply (le_div_iff₀ (by exact_mod_cast hr : (0:ℝ)<r)).mpr
  exact_mod_cast hHR

noncomputable def density (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-(p:ℝ)⁻¹)
def modulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
noncomputable def weight (P S : Finset ℕ) : ℝ := (∏ p ∈ S, (p:ℝ)⁻¹) * ∏ p ∈ P \ S, (1-2*(p:ℝ)⁻¹)

/-- The averaged CRT weights add up to exactly the square of the one-point survival density. -/
theorem weight_identity (P : Finset ℕ) :
    ∑ S ∈ P.powerset, weight P S / modulus S = (density P)^2 := by
  simp only [weight,modulus,Nat.cast_prod,div_eq_mul_inv,← Finset.prod_inv_distrib]
  simp_rw [mul_right_comm (∏ p ∈ _, (_:ℝ)⁻¹), ← Finset.prod_mul_distrib]
  rw [← Finset.prod_add]
  unfold density
  rw [← Finset.prod_pow]
  apply prod_congr rfl
  intro p hp
  ring

/-- A second-factorial-moment bound for the CRT mixture over a complete prime period. -/
theorem factorial_moment_bound (H : ℕ) (P : Finset ℕ) (good : ∀ p ∈ P, 2 ≤ p) :
    ∑ S ∈ P.powerset, weight P S * pairCount H (modulus S) ≤ ((H:ℝ)*density P)^2 := by
  have pos {S : Finset ℕ} (h : S ⊆ P) : 0 < modulus S :=
    Finset.prod_pos (fun p hp => lt_of_lt_of_le (by decide : 0<2) (good p (h hp)))
  have nonneg (S : Finset ℕ) : 0 ≤ weight P S := by
    apply mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast good p (mem_sdiff.mp hp).1
    rw [← div_eq_mul_inv,sub_nonneg]
    exact (div_le_one (by linarith)).mpr hp2
  calc
    _ ≤ ∑ S ∈ P.powerset, weight P S * ((H:ℝ)^2 / modulus S) := by
      exact sum_le_sum (fun S hs => mul_le_mul_of_nonneg_left (pairCount_le _ _ (pos (mem_powerset.mp hs))) (nonneg _))
    _ = (H:ℝ)^2 * ∑ S ∈ P.powerset, weight P S / modulus S := by
      rw [mul_sum]; apply sum_congr rfl; intro S hs; ring
    _ = _ := by rw [weight_identity]; ring

private theorem congruences {i j : ℕ} (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    j % modulus S = i % modulus S ↔ ∀ p ∈ S, j%p=i%p := by
  induction S using Finset.induction_on with
  | empty => simp [modulus,Nat.mod_one]
  | @insert p S hp ih =>
    have prS : ∀ q ∈ S, Nat.Prime q := fun q h => pr q (mem_insert_of_mem h)
    have prime := pr p (mem_insert_self _ _)
    have cp : p.Coprime (modulus S) := Nat.coprime_prod_right_iff.mpr (fun q h =>
      (Nat.coprime_primes prime (prS q h)).mpr (fun eq => hp (eq ▸ h)))
    change (j ≡ i [MOD modulus (insert p S)]) ↔ _
    rw [show modulus (insert p S)=p*modulus S by simp [modulus,hp],
      ← Nat.modEq_and_modEq_iff_modEq_mul cp]
    change (j%p=i%p ∧ j % modulus S = i % modulus S) ↔ _
    simp [ih prS]

noncomputable def pairProb (P : Finset ℕ) (i j : ℕ) : ℝ :=
  ∏ p ∈ P, ((if j%p=i%p then (p:ℝ)⁻¹ else 0) + (1-2*(p:ℝ)⁻¹))

private theorem expand_prob (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) (i j : ℕ) :
    pairProb P i j = ∑ S ∈ P.powerset, if j % modulus S = i % modulus S then weight P S else 0 := by
  unfold pairProb
  rw [prod_add]
  apply sum_congr rfl
  intro S hS
  have cc := congruences (i:=i) (j:=j) S (fun p hp => pr _ (mem_powerset.mp hS hp))
  by_cases eq : j % modulus S = i % modulus S
  · rw [if_pos eq]
    unfold weight
    congr 1
    exact prod_congr rfl (fun p hp => if_pos (cc.mp eq p hp))
  · rw [if_neg eq]
    have missing := mt cc.mpr eq
    push Not at missing
    obtain ⟨p,hp,diff⟩ := missing
    rw [Finset.prod_eq_zero hp (if_neg diff),zero_mul]

/-- Joint survival in the CRT model summed over distinct ordered shifts. -/
theorem pair_probability_bound (H : ℕ) (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) :
    ∑ i ∈ range H, ∑ j ∈ (range H).erase i, pairProb P i j ≤ ((H:ℝ)*density P)^2 := by
  let f := fun S : Finset ℕ => fun i j : ℕ =>
    if j % modulus S = i % modulus S then weight P S else 0
  have expand (i j : ℕ) : pairProb P i j = ∑ S ∈ P.powerset, f S i j := expand_prob P pr i j
  simp_rw [expand]
  calc
    _ = ∑ i ∈ range H, ∑ S ∈ P.powerset, ∑ j ∈ (range H).erase i, f S i j :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ S ∈ P.powerset, ∑ i ∈ range H, ∑ j ∈ (range H).erase i, f S i j := sum_comm
    _ = ∑ S ∈ P.powerset, weight P S * pairCount H (modulus S) := by
      apply sum_congr rfl
      intro S _
      simp only [pairCount,Nat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      change (∑ j ∈ (range H).erase i, (if j%modulus S=i%modulus S then weight P S else 0)) = _
      rw [← Finset.sum_filter]
      have eq : ((range H).erase i).filter (fun j => j%modulus S=i%modulus S) =
          companions H (modulus S) i := by
        ext j; simp [companions,and_assoc,and_left_comm]
      rw [eq,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := factorial_moment_bound H P (fun p hp => (pr p hp).two_le)

/-- The closed integer interval attached to a composite is exactly its set of witnesses. -/
theorem covering_interval {n m : ℕ} (hm : 2 ≤ m) (hnm : n ≤ m) :
    (1 < m-n ∧ (m-n)^2 < m.minFac) ↔
      m-(m.minFac-1).sqrt ≤ n ∧ n ≤ m-2 := by
  have ppos := Nat.minFac_pos m
  have sq : (m-n)^2 < m.minFac ↔ m-n ≤ (m.minFac-1).sqrt := by
    rw [Nat.le_sqrt']; omega
  rw [sq]
  omega

/-- For n at most X, the enumeration may stop before the first b with b^4-b ≥ X. -/
theorem census_cutoff {n i b X : ℕ} (hn : n ≤ X) (hb : X ≤ b^4-b) (hX : 0 < X)
    (hi : 1 < i) (hc : ¬ (n+i).Prime) (w : i^2 < (n+i).minFac) : i < b := by
  have hu : i^4 < n+i := calc
    i^4 = (i^2)^2 := by ring
    _ < (n+i).minFac^2 := Nat.pow_lt_pow_left w (by decide)
    _ ≤ n+i := Nat.minFac_sq_le_self (by omega) hc
  have bpos : 0 < b := by
    by_contra! hz
    have : b=0 := by omega
    simp [this] at hb
    omega
  have mono : ∀ j ≥ b, b^4-b ≤ j^4-j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have suc : j^4+1 ≤ (j+1)^4 := Nat.pow_lt_pow_left (Nat.lt_succ_self j) (by decide)
      omega
  by_contra! large
  have := mono i large
  omega

#print axioms covering_interval
#print axioms census_cutoff
#print axioms band_witness
#print axioms arbitrarily_long_initial_obstructions
#print axioms pair_probability_bound
end RoughWindows

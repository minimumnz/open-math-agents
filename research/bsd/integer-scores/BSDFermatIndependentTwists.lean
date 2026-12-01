import BSDFermatCongruentProducts

/-! Independent squarefree twist parameters all of whose finite products have rank zero. -/
namespace BSDFermatIndependentTwists
open BSDFermatCongruentProducts BSDMordellCompanions

private theorem blocks {m : ℕ} (hm : 0 < m) (H : ℕ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i, 1 < a i ∧ a i ≡ 1 [MOD m] ∧ Squarefree (a i) ∧
        ∀ p ∈ (a i).primeFactors, H < p ∧ GoodPrime p) ∧
      ∀ i j, i ≠ j → (a i).Coprime (a j) := by
  classical
  choose next hnext using (fun h : ℕ ↦ product hm (max h (max H 1)) 1)
  let a : ℕ → ℕ := fun n ↦ next^[n+1] 1
  have eq (i : ℕ) : a (i+1) = next (a i) := Function.iterate_succ_apply' ..
  have all (i : ℕ) : ∃ b, a i = next b := by
    cases i with
    | zero => exact ⟨1,rfl⟩
    | succ i => exact ⟨a i,eq i⟩
  have mon : StrictMono a := strictMono_nat_of_lt_succ fun i ↦ by
    rw [eq]; exact lt_of_le_of_lt (le_max_left ..) (hnext (a i)).1
  have sf (i : ℕ) : Squarefree (a i) := by
    obtain ⟨b, hb⟩ := all i
    exact hb ▸ (hnext b).2.2.1
  have cop {i j : ℕ} (ij : i < j) : (a i).Coprime (a j) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    apply Nat.coprime_of_dvd
    intro p hp di dj
    have pj := Nat.mem_primeFactors.mpr ⟨hp,dj,(sf _).ne_zero⟩
    rw [eq] at pj
    have lower := ((hnext (a j)).2.2.2.2 p pj).1
    have upper := (Nat.le_of_dvd (sf i).ne_zero.bot_lt di).trans (mon.monotone (by omega : i≤j))
    exact (not_lt_of_ge upper) (lt_of_le_of_lt (le_max_left ..) lower)
  refine ⟨a, mon, ?_, fun i j h ↦ (lt_or_gt_of_ne h).elim cop (fun h ↦ (cop h).symm)⟩
  intro i
  obtain ⟨b, hb⟩ := all i
  rw [hb]
  have hs := hnext b
  refine ⟨lt_of_le_of_lt ((le_max_right H 1).trans (le_max_right ..)) hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro p hp
  obtain ⟨gt,hp⟩ := hs.2.2.2.2 p hp
  exact ⟨lt_of_le_of_lt ((le_max_left H 1).trans (le_max_right ..)) gt, hp⟩

/-- There is a single increasing sequence with independent prime supports. Every finite
subproduct is a distinct squarefree parameter congruent to one modulo m, and both
three-isogenous elliptic curves satisfy weak BSD with rank zero on that parameter. -/
theorem family {m : ℕ} (hm : 0 < m) (H : ℕ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i j, i ≠ j → (a i).Coprime (a j)) ∧
      Function.Injective (fun s : Finset ℕ ↦ ∏ i ∈ s, a i) ∧
      ∀ s : Finset ℕ, let d := ∏ i ∈ s, a i
        Squarefree d ∧ d ≡ 1 [MOD m] ∧ (∀ p ∈ d.primeFactors, H < p ∧ GoodPrime p) ∧
          AtRank (16*(d:ℚ)^3) 0 ∧ AtRank (-432*(d:ℚ)^3) 0 := by
  classical
  obtain ⟨a, inc, ha, cop⟩ := blocks (m:=4*m) (by positivity) H
  have det (i : ℕ) (s : Finset ℕ) : (a i).minFac ∣ (∏ j ∈ s, a j) ↔ i ∈ s := by
    have prime := Nat.minFac_prime (show a i ≠ 1 by have := (ha i).1; omega)
    constructor
    · intro d
      obtain ⟨j, hj, dj⟩ := (prime.prime.dvd_finsetProd_iff _).mp d
      by_contra hi
      have cp := cop i j (fun eq ↦ hi (eq ▸ hj))
      exact prime.not_dvd_one (cp ▸ Nat.dvd_gcd (Nat.minFac_dvd _) dj)
    · intro hi
      exact (Nat.minFac_dvd _).trans (Finset.dvd_prod_of_mem a hi)
  refine ⟨a,inc,cop,?_,?_⟩
  · intro s t eq
    change (∏ j ∈ s, a j) = ∏ j ∈ t, a j at eq
    exact Finset.ext (fun i ↦ by rw [←det i s,←det i t,eq])
  intro s
  let d := ∏ i ∈ s, a i
  have square (t : Finset ℕ) : Squarefree (∏ i ∈ t, a i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Nat.squarefree_mul_iff]
      refine ⟨Nat.coprime_of_dvd ?_, (ha i).2.2.1, ih⟩
      intro p hp hd hj
      obtain ⟨j, hmem, hdj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hj
      have cp := cop i j (fun eq ↦ hi (eq ▸ hmem))
      exact hp.not_dvd_one (cp ▸ Nat.dvd_gcd hd hdj)
  have modl : d ≡ 1 [MOD 4*m] := Finset.prod_induction a (fun x : ℕ ↦ x ≡ 1 [MOD 4*m])
    (fun _ _ h h' ↦ by simpa using h.mul h') (Nat.ModEq.refl _) (fun i _ ↦ (ha i).2.1)
  have sf : Squarefree d := square s
  have good (p : ℕ) (h : p ∈ d.primeFactors) : H < p ∧ GoodPrime p := by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨i, _, di⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact (ha i).2.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,di,(ha i).2.2.1.ne_zero⟩)
  have h4 := modl.of_dvd (dvd_mul_right 4 m)
  change d%4=1 at h4
  have ranks := BSDFermatNoncubeBSD.family (D:=(d:ℤ)) (by omega) (by simpa using sf) (by
    intro p hp
    have h : p ∈ d.primeFactorsList := by simpa using hp
    exact (good p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactorsList h,Nat.dvd_of_mem_primeFactorsList h,sf.ne_zero⟩)).2.2)
  exact ⟨sf,modl.of_dvd (dvd_mul_left m 4),good,by simpa [d] using ranks⟩

end BSDFermatIndependentTwists

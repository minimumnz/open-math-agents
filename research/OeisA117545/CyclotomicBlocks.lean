import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-! Simultaneous large prime divisors in blocks of cyclotomic values. -/
namespace CyclotomicBlocks
open Polynomial Finset
noncomputable def V (k n : ℕ) := ((cyclotomic k ℤ).eval (n:ℤ)).natAbs

private theorem transfer {k x y p : ℕ} (eq : x ≡ y [MOD p]) (hx : p ∣ V k x) : p ∣ V k y := by
  have diff := eq.dvd.trans (sub_dvd_eval_sub (y:ℤ) x (cyclotomic k ℤ))
  have cast (z : ℤ) : p ∣ z.natAbs ↔ (p:ℤ) ∣ z := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact (cast _).mpr ((dvd_sub_left (cast _ |>.mp hx)).mp diff)

private theorem at_zero {k : ℕ} (hk : 0 < k) : V k 0 = 1 := by
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with h|h
  · subst k; simp [V,cyclotomic_one]
  · simp [V, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ h]

/-- A root modulo a new prime, beyond any prescribed bound and offset. -/
private theorem fresh {k : ℕ} (hk : 0 < k) (D i : ℕ) :
    ∃ p x : ℕ, p.Prime ∧ D < p ∧ i ≤ x ∧ p ∣ V k x := by
  let x := (D+i+4).factorial
  have big : D+i+4 ≤ x := Nat.self_le_factorial _
  have vx : 1 < V k x := by
    rcases eq_or_lt_of_le (show 1 ≤ k from hk) with h|h
    · subst k
      have hx : (x:ℤ)-1 = (↑(x-1):ℤ) := by rw [Nat.cast_sub (by omega : 1≤x)]; simp
      simp [V,cyclotomic_one,hx]; omega
    · have := sub_one_lt_natAbs_cyclotomic_eval h (by omega : x ≠ 1)
      change x-1 < V _ _ at this
      omega
  let p := (V k x).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dvd : p ∣ V k x := Nat.minFac_dvd _
  refine ⟨p,x,hp,?_,by omega,dvd⟩
  by_contra! small
  have px : p ∣ x := Nat.dvd_factorial hp.pos (by omega)
  have one := transfer (Nat.modEq_zero_iff_dvd.mpr px) dvd
  rw [at_zero hk] at one
  exact hp.not_dvd_one one

/-- Impose one new prime factor for the shifted value, while preserving an existing progression. -/
private theorem refine_class {k : ℕ} (hk : 0 < k) (i a M D : ℕ) (hm : 0 < M) :
    ∃ b N p : ℕ, 0<N ∧ p.Prime ∧ max D M < p ∧ p ∣ N ∧ M ∣ N ∧
      (∀ n, n ≡ b [MOD N] → n ≡ a [MOD M]) ∧
      ∀ n, n ≡ b [MOD N] → p ∣ V k (n+i) := by
  obtain ⟨p,x,pr,large,hi,dvd⟩ := fresh hk (max D M) i
  have cop : M.Coprime p := (pr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hm h; omega)).symm
  let b := Nat.chineseRemainder cop a (x-i)
  refine ⟨b,M*p,p,Nat.mul_pos hm pr.pos,pr,large,dvd_mul_left ..,dvd_mul_right ..,?_,?_⟩
  · intro n hn
    exact (hn.of_dvd (dvd_mul_right ..)).trans b.property.1
  · intro n hn
    have h := ((hn.of_dvd (dvd_mul_left ..)).trans b.property.2).add_right i
    rw [Nat.sub_add_cancel hi] at h
    exact transfer h.symm dvd

/-- Every finite indexed family of shifted cyclotomic values can be assigned mutually
distinct large prime factors on a subprogression of any given progression. Repeated
members of the family are allowed and receive different primes. -/
theorem force {ι : Type*} [DecidableEq ι] (s : Finset ι) (k i : ι → ℕ)
    (hk : ∀ j ∈ s, 0 < k j) (a₀ M₀ D : ℕ) (hM₀ : 0<M₀) :
    ∃ a M : ℕ, 0<M ∧ (∀ n, n ≡ a [MOD M] → n ≡ a₀ [MOD M₀]) ∧
    ∃ P : ι → ℕ, Set.InjOn P (s : Set ι) ∧ ∀ j ∈ s,
      (P j).Prime ∧ D < P j ∧ P j ∣ M ∧
      ∀ n, n ≡ a [MOD M] → P j ∣ V (k j) (n+i j) := by
  induction s using Finset.induction with
  | empty => exact ⟨a₀,M₀,hM₀,fun _ h => h,fun _ => 0,by simp,by simp⟩
  | insert j s out ih =>
    obtain ⟨a,M,pos,hold,P,inj,old⟩ := ih (fun l hl => hk l (mem_insert_of_mem hl))
    obtain ⟨b,N,p,hN,pr,large,pN,MN,keep,fix⟩ := refine_class (hk j (mem_insert_self ..)) (i j) a M D pos
    have ltold (l) (hl : l ∈ s) : P l < p :=
      (Nat.le_of_dvd pos (old l hl).2.2.1).trans_lt ((le_max_right D M).trans_lt large)
    refine ⟨b,N,hN,fun n h => hold n (keep n h),Function.update P j p,?_,?_⟩
    · intro u hu v hv eq
      by_cases eu : u = j
      · subst u
        by_cases ev : v = j
        · exact ev.symm
        · have hv' := (mem_insert.mp hv).resolve_left ev
          have he : p = P v := by simpa [ev] using eq
          exact False.elim ((ltold v hv').ne he.symm)
      · have hu' := (mem_insert.mp hu).resolve_left eu
        by_cases ev : v = j
        · subst v
          have he : P u = p := by simpa [eu] using eq
          exact False.elim ((ltold u hu').ne he)
        · exact inj hu' ((mem_insert.mp hv).resolve_left ev) (by simpa [eu,ev] using eq)
    · intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · simpa using And.intro pr (And.intro ((le_max_left D M).trans_lt large) (And.intro pN fix))
      · have ne : l ≠ j := fun e => out (e ▸ hl)
        rw [Function.update_of_ne ne]
        obtain ⟨q,hD,div,h⟩ := old l hl
        exact ⟨q,hD,div.trans MN,fun n hn => h n (keep n hn)⟩


/-- In any residue class, an entire progression of starting points has H consecutive
bases where each of the first K indices has r distinct prime divisors above D.
The selected primes are even distinct across different bases and indices. -/
theorem blocks (H K r D a₀ M₀ : ℕ) (hm : 0<M₀) :
    ∃ a M : ℕ, 0<M ∧ ∀ t : ℕ, (a+M*t) ≡ a₀ [MOD M₀] ∧
      ∃ P : Fin H × Fin K × Fin r → ℕ, Function.Injective P ∧
        ∀ j, (P j).Prime ∧ D < P j ∧ P j ∣ V (j.2.1.val+1) (a+M*t+j.1.val) := by
  obtain ⟨a,M,hM,sub,P,inj,factors⟩ := force (ι := Fin H × Fin K × Fin r) univ
    (fun j => j.2.1.val+1) (fun j => j.1.val) (by simp) a₀ M₀ D hm
  refine ⟨a,M,hM,fun t => ?_⟩
  have same : a+M*t ≡ a [MOD M] := by simp [Nat.ModEq]
  refine ⟨sub _ same,P,fun _ _ h => inj (mem_univ _) (mem_univ _) h,fun j => ?_⟩
  obtain ⟨pr,large,_,dv⟩ := factors j (mem_univ _)
  exact ⟨pr,large,dv _ same⟩

#print axioms blocks
end CyclotomicBlocks

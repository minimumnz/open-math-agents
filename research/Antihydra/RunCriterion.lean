import Excursion
namespace Antihydra

/-- Even cutoffs. The last two indices count completed odd runs and their total length. -/
inductive Boundary (a : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Boundary a 0 0 0
  | evenStep {t m l} : Boundary a t m l → Even (a (t+1)) → Boundary a (t+1) m l
  | oddRun {t m l r u} : Boundary a t m l → Odd u → a (t+1)=1+2^(r+1)*u →
      Boundary a ((t+1)+(r+1)) (m+1) (l+(r+1))

theorem boundary_credit {a : ℕ → ℕ} (init : a 0=8) (step : ∀ i, a (i+1)=3*a i/2)
    {t m l} (h : Boundary a t m l) :
    Even (a t) ∧ switchCredit a t = 3*(m:ℤ)-l := by
  induction h with
  | start => norm_num [init,switchCredit,Nat.even_iff]
  | @evenStep t m l prev next ih =>
    refine ⟨next,?_⟩
    rw [switch_step,ih.2]
    have he := Nat.even_iff.mp ih.1
    simp [switchCounter,he,show a t%4≠3 by omega]
  | @oddRun t m l r u prev hu hx ih =>
    obtain ⟨val,_,gain⟩ := odd_run a step r (t+1) u hu hx
    have he := Nat.even_iff.mp ih.1
    have zero : switchCounter (a t)=0 := by simp [switchCounter,he,show a t%4≠3 by omega]
    constructor
    · rw [val]
      exact (Odd.add_odd (by decide : Odd 1) (((by decide : Odd 3).pow).mul hu))
    · rw [gain,switch_step,zero,ih.2]
      push_cast
      ring

theorem even_cutoff_reached {a : ℕ → ℕ} (init : a 0=8) (step : ∀ i, a (i+1)=3*a i/2)
    (n : ℕ) (hend : Even (a n)) : ∃ m l, Boundary a n m l := by
  have large (i : ℕ) : 8 ≤ a i := by
    induction i with
    | zero => omega
    | succ i ih => rw [step]; omega
  suffices advance : ∀ gap t m l, n=t+gap → Boundary a t m l → ∃ m' l', Boundary a n m' l' by
    exact advance n 0 0 0 (by omega) .start
  intro gap
  induction gap using Nat.strong_induction_on with
  | h gap ih =>
    intro t m l endtime prev
    by_cases same : gap=0
    · obtain rfl : n=t := by omega
      exact ⟨m,l,prev⟩
    by_cases next : Even (a (t+1))
    · exact ih (gap-1) (by omega) (t+1) m l (by omega) (.evenStep prev next)
    obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (n := a (t+1)-1) (by have := large (t+1); omega)
    cases k with
    | zero =>
      simp only [pow_zero,one_mul] at eq
      have := Nat.odd_iff.mp odd
      have := Nat.even_iff.not.mp next
      have := large (t+1)
      omega
    | succ r =>
      have hx : a (t+1)=1+2^(r+1)*u := by have := large (t+1); omega
      have fits : (t+1)+(r+1) ≤ n := by
        by_contra! early
        have off : n=(t+1)+(n-(t+1)) := by omega
        have oddAt := (odd_run a step r (t+1) u odd hx).2.1 (n-(t+1)) (by omega)
        rw [←off] at oddAt
        exact (Nat.not_even_iff_odd.mpr oddAt) hend
      exact ih (n-((t+1)+(r+1))) (by omega) _ _ _ (by omega) (.oddRun prev odd hx)

theorem run_length_criterion {a : ℕ → ℕ} (init : a 0=8) (step : ∀ i, a (i+1)=3*a i/2) :
    (∀ n, Even (a n) → Nat.count (fun i => Odd (a i)) n ≤ 3*Nat.count (fun i => a i%4=3) n) ↔
    ∀ t m l, Boundary a t m l → l ≤ 3*m := by
  constructor
  · intro bound t m l reached
    obtain ⟨he,eq⟩ := boundary_credit init step reached
    have := bound t he
    unfold switchCredit at eq
    omega
  · intro bound t he
    obtain ⟨m,l,reached⟩ := even_cutoff_reached init step t he
    have := bound t m l reached
    have eq := (boundary_credit init step reached).2
    unfold switchCredit at eq
    omega

#print axioms run_length_criterion
end Antihydra

import OMAStatements.S_oeis_a373623
import Mathlib

namespace Shannon
open OMA.S_oeis_a373623 Filter

noncomputable abbrev v (k : ℕ) := (terms k).headD 0
noncomputable abbrev t (k : ℕ) := target (terms k)
noncomputable abbrev chosen (l : List ℕ) := OMA.S_oeis_a373623.next l

private theorem belowSum {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

private theorem target_insert (b u : ℕ) (r : List ℕ) :
    target (b::u::r) = if b%2 = u%2 then target (u::r) else u := by
  by_cases h : b%2=u%2
  · simp [target,h]
  · have hh : u%2 ≠ b%2 := Ne.symm h
    simp [target,h,hh]

theorem vstep (k : ℕ) : v (k+1) = chosen (terms k) := rfl

theorem tstep (k : ℕ) :
    t (k+1) = if v (k+1)%2 = v k%2 then t k else v k := by
  cases k with
  | zero => exact target_insert _ _ _
  | succ k => exact target_insert _ _ _

def valid (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ 1 < m.gcd (target l)

theorem least {l : List ℕ} (ht : 1 < target l) :
    IsLeast {m : ℕ | valid l m} (chosen l) := by
  let b := (l.sum+1)*target l
  have hb : l.sum < b := by exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by omega))
  have hd : target l ∣ b := dvd_mul_left _ _
  have hv : valid l b := ⟨by omega,fun h => (Nat.not_le_of_lt hb) (belowSum h),by
    simpa [Nat.gcd_eq_right hd] using ht⟩
  exact ⟨Nat.sInf_mem ⟨b,hv⟩, fun _ h => Nat.sInf_le h⟩

theorem invariant (k : ℕ) : 1 < v k ∧ 1 < t k ∧ v k%2 ≠ t k%2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc := (least ih.2.1).1.2.2
    have hh : 1 < v (k+1) := lt_of_lt_of_le hc (Nat.gcd_le_left _ (least ih.2.1).1.1)
    rw [tstep]
    split <;> omega

theorem selected (k : ℕ) : IsLeast {m : ℕ | valid (terms k) m} (v (k+1)) :=
  least (invariant k).2.1

theorem past {i j : ℕ} (h : i ≤ j) : v i ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => cases i <;> simp [v,terms]
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

theorem v_inj : Function.Injective v := by
  suffices h : ∀ i j : ℕ, i < j → v i ≠ v j by
    intro i j he
    rcases lt_trichotomy i j with h' | h' | h'
    · exact False.elim (h i j h' he)
    · exact h'
    · exact False.elim (h j i h' he.symm)
  intro i j h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro eqv
  exact (selected j).1.2.1 (eqv ▸ past (show i ≤ j by omega))

theorem large (B : ℕ) : ∃ K, ∀ k ≥ K, B < v k :=
  eventually_atTop.mp (v_inj.nat_tendsto_atTop.eventually_gt_atTop B)

theorem mem_terms {m k : ℕ} : m ∈ terms k ↔ m=1 ∨ m=2 ∨ ∃ j ≤ k, v j=m := by
  induction k with
  | zero => simp [terms,v]; tauto
  | succ k ih =>
    change (m ∈ v (k+1) :: terms k) ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h|h|h|⟨j,hj,h⟩)
      · exact Or.inr (Or.inr ⟨_,le_rfl,h.symm⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j,by omega,h⟩)
    · rintro (h|h|⟨j,hj,h⟩)
      · tauto
      · tauto
      · rcases Nat.eq_or_lt_of_le hj with rfl|hj
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inr ⟨j,by omega,h⟩))

theorem head_hits_parity (K e : ℕ) (he : e < 2) : ∃ j ≥ K, v j%2 = e := by
  by_contra! no
  have constParity (j : ℕ) (hj : K ≤ j) : v j%2=v K%2 := by
    have := no j hj
    have := no K le_rfl
    omega
  have constant (j : ℕ) (hj : K ≤ j) : t j=t K := by
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [tstep, if_pos ((constParity _ (by omega)).trans (constParity j hj).symm), ih]
  let m := (2*(terms K).sum+1)*t K
  have mlarge : (terms K).sum < m := by
    have := invariant K
    exact lt_of_lt_of_le (by omega : (terms K).sum < 2*(terms K).sum+1)
      (Nat.le_mul_of_pos_right _ (by omega))
  have mp : m%2=e := by
    have h := invariant K
    have := no K le_rfl
    dsimp [m]
    rw [Nat.mul_mod]
    simp
    omega
  have notUsed (k : ℕ) (hk : K ≤ k) : m ∉ terms k := by
    induction k,hk using Nat.le_induction with
    | base => exact fun h => (Nat.not_le_of_lt mlarge) (belowSum h)
    | succ k hk ih =>
      change m ∉ v (k+1) :: terms k
      rw [List.mem_cons]
      have := no (k+1) (by omega)
      rintro (heq | h)
      · exact this (heq ▸ mp)
      · exact ih h
  obtain ⟨N,hN⟩ := large m
  let k := max K N
  have hk : K ≤ k := le_max_left _ _
  have hn : m < v (k+1) := hN _ (by dsimp [k]; omega)
  have hd : t k ∣ m := by rw [constant k hk]; exact dvd_mul_left _ _
  have hx : v (k+1) ≤ m := (selected k).2 ⟨by omega,notUsed k hk,by
    simpa [Nat.gcd_eq_right hd] using (invariant k).2.1⟩
  omega

theorem a_tail (k : ℕ) : a (k+3) = v k := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold a
    rw [if_neg (by omega),show k+1+3-3=k+1 by omega]

theorem historical {k m : ℕ} (h : m ∈ terms k) : ∃ n ≥ 1, a n=m := by
  rcases mem_terms.mp h with rfl|rfl|⟨j,_,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨j+3,by omega,a_tail j⟩

theorem force_multiple {p m : ℕ} (hp : 1 < p) (hpm : p ∣ m) (hm : 0 < m)
    (active : ∀ K, ∃ k ≥ K, p ∣ t k) : ∃ n ≥ 1, a n=m := by
  by_contra no
  obtain ⟨N, hN⟩ := large m
  obtain ⟨k,hk,hkt⟩ := active N
  have gd := Nat.dvd_gcd hpm hkt
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) gd
  have hn := hN (k+1) (by omega)
  have hs := (selected k).2 (show valid (terms k) m from
    ⟨hm, fun h => no (historical h),lt_of_lt_of_le hp hg⟩)
  omega

theorem all_even {m : ℕ} (hm : 0 < m) (e : Even m) : ∃ n ≥ 1, a n=m := by
  refine force_multiple (p:=2) (by decide) (even_iff_two_dvd.mp e) hm ?_
  intro K
  obtain ⟨k,hk,hodd⟩ := head_hits_parity K 1 (by decide)
  have := (invariant k).2.2
  exact ⟨k,hk,Nat.dvd_of_mod_eq_zero (by omega)⟩

theorem head_gt_two (k : ℕ) : 2 < v k := by
  cases k with
  | zero => decide
  | succ k =>
    have h := (selected k).1.2.1
    have h2 : 2 ∈ terms k := mem_terms.mpr (Or.inr (Or.inl rfl))
    have neq : v (k+1) ≠ 2 := fun eq => h (eq ▸ h2)
    have := (invariant (k+1)).1
    omega

private theorem split_index {n : ℕ} (hn : 1 ≤ n) :
    n=1 ∨ n=2 ∨ ∃ j, n=j+3 := by
  by_cases h : n<3
  · omega
  · exact Or.inr (Or.inr ⟨n-3,by omega⟩)

theorem a_positive {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rcases split_index hn with rfl|rfl|⟨j,rfl⟩
  · decide
  · decide
  · rw [a_tail]; exact le_of_lt (invariant j).1

theorem a_injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n hn m hm eq
  rcases split_index hn with rfl|rfl|⟨i,rfl⟩ <;>
    rcases split_index hm with rfl|rfl|⟨j,rfl⟩ <;> try rfl
  all_goals try simp only [a_tail] at eq
  all_goals try change 1 = 2 at eq
  all_goals try change 2 = 1 at eq
  all_goals try change 1 = v _ at eq
  all_goals try change 2 = v _ at eq
  all_goals try change v _ = 1 at eq
  all_goals try change v _ = 2 at eq
  all_goals first | exact congrArg (·+3) (v_inj eq) | have := head_gt_two (by assumption : ℕ); omega | omega

theorem even_half :
    (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧ Set.InjOn a {n : ℕ | 1 ≤ n} ∧
      ∀ m : ℕ, 1 ≤ m → Even m → ∃ n ≥ 1, a n=m :=
  ⟨fun _ h => a_positive h,a_injective,fun _ h e => all_even h e⟩

theorem pure_activation {p j k : ℕ} (hp : p.Prime) (h : v (k+1)=p^j) : p ∣ t k := by
  by_contra no
  have hcop := (hp.coprime_iff_not_dvd.mpr no).pow_left j
  have hgt : 1 < (v (k+1)).gcd (t k) := (selected k).1.2.2
  rw [h,hcop.gcd_eq_one] at hgt
  omega

theorem double_activation {p j k : ℕ} (hp : p.Prime) (hj : 0 < j)
    (val : v (k+1) = 2*p^j)
    (localPattern : Even (v k) ∨ Odd (v (k+2))) : p ∣ t k ∨ p ∣ t (k+2) := by
  rcases localPattern with he|ho
  · left
    have oddTarget : t k%2=1 := by
      have := (invariant k).2.2
      have := Nat.even_iff.mp he
      omega
    by_contra no
    have h2 : Nat.Coprime 2 (t k) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega)
    have hcop := h2.mul_left ((hp.coprime_iff_not_dvd.mpr no).pow_left j)
    have hgt : 1 < (v (k+1)).gcd (t k) := (selected k).1.2.2
    rw [val,hcop.gcd_eq_one] at hgt
    omega
  · right
    have diff : v (k+2)%2 ≠ v (k+1)%2 := by
      rw [val]
      have := Nat.odd_iff.mp ho
      omega
    rw [tstep (k+1),if_neg diff,val]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : j ≠ 0)) _

theorem later_index {m K : ℕ} (big : (terms K).sum < m) (hm : 2 < m)
    (hit : ∃ n ≥ 1, a n=m) : ∃ k ≥ K, v (k+1)=m := by
  obtain ⟨n,hn,hmn⟩ := hit
  rcases split_index hn with rfl|rfl|⟨j,rfl⟩
  · change 1=m at hmn; omega
  · change 2=m at hmn; omega
  rw [a_tail] at hmn
  have hj : K < j := by
    by_contra! small
    have := belowSum (past small)
    omega
  exact ⟨j-1,by omega,by simpa [show j-1+1=j by omega] using hmn⟩

theorem surj_of_active
    (activate : ∀ p : ℕ, p.Prime → Odd p → ∀ K, ∃ k ≥ K, p ∣ t k) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun n hn => a_positive hn,a_injective,?_⟩
  intro m hm
  change 1 ≤ m at hm
  rcases Nat.even_or_odd m with he|ho
  · exact all_even hm he
  by_cases h1 : m=1
  · exact ⟨1,by decide,by subst m; rfl⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have po : Odd p := by
    rcases hp.eq_two_or_odd with rfl|h
    · have := (even_iff_two_dvd.mpr hd); exact False.elim ((Nat.not_even_iff_odd.mpr ho) this)
    · exact Nat.odd_iff.mpr h
  exact force_multiple hp.one_lt hd hm (activate p hp po)

/-- It suffices to see unbounded pure powers of each odd prime. -/
theorem prime_powers_iff :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
    ∀ p : ℕ, p.Prime → Odd p → ∀ B : ℕ,
      ∃ j n : ℕ, B < p^j ∧ 1 ≤ n ∧ a n=p^j := by
  constructor
  · intro full p hp _ B
    have pl : B < p^B := Nat.lt_pow_self hp.one_lt
    obtain ⟨n,hn,hnm⟩ := full.2.2 (show p^B ∈ {m : ℕ | 1 ≤ m} by
      change 0 < p^B; exact pow_pos hp.pos _)
    exact ⟨B,n,pl,hn,hnm⟩
  · intro powers
    apply surj_of_active
    intro p hp po K
    obtain ⟨j,n,b,hn,val⟩ := powers p hp po ((terms K).sum+2)
    obtain ⟨k,hk,hv⟩ := later_index (by omega : (terms K).sum < p^j) (by omega) ⟨n,hn,val⟩
    exact ⟨k,hk,pure_activation hp hv⟩

/-- A local sufficient condition involving the positions of doubled powers. -/
theorem doubled_powers_suffice
    (evenHit : ∀ m : ℕ, 1 ≤ m → Even m → ∃ n ≥ 1, a n=m)
    (escape : ∀ p : ℕ, p.Prime → Odd p → ∀ B : ℕ, ∃ j : ℕ, 0 < j ∧ B < 2*p^j ∧
      ∀ n : ℕ, 2 ≤ n → a n=2*p^j → Even (a (n-1)) ∨ Odd (a (n+1))) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  apply surj_of_active
  intro p hp po K
  obtain ⟨j,hj,b,pat⟩ := escape p hp po ((terms K).sum+2)
  obtain ⟨k,hk,hv⟩ := later_index (by omega : (terms K).sum < 2*p^j) (by omega)
    (evenHit _ (by omega) (by simp))
  have va : a ((k+1)+3)=2*p^j := (a_tail _).trans hv
  have loc := pat _ (by omega) va
  rw [show k+1+3-1=k+3 by omega,show k+1+3+1=(k+2)+3 by omega,a_tail,a_tail] at loc
  rcases double_activation hp hj hv loc with h|h
  · exact ⟨k,hk,h⟩
  · exact ⟨k+2,by omega,h⟩

theorem target_in_history (k : ℕ) : t k ∈ terms k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [tstep]
    split
    · exact List.mem_cons_of_mem _ ih
    · exact List.mem_cons_of_mem _ (past (le_refl k))

/-- At the first appearance of a new prime factor p, the term is q*p and every
positive multiple q*r for r<p is already present. -/
theorem entry_of_prime {p k : ℕ} (hp : p.Prime) (divides : p ∣ v (k+1))
    (fresh : ∀ x ∈ terms k, ¬ p ∣ x) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ t k ∧ v (k+1)=q*p ∧
      ∀ r : ℕ, 0 < r → r < p → q*r ∈ terms k := by
  have hg : 1 < (v (k+1)).gcd (t k) := (selected k).1.2.2
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : (v (k+1)).gcd (t k) ≠ 1)
  have dq := dvd_trans hd (Nat.gcd_dvd_left (v (k+1)) (t k))
  have dt := dvd_trans hd (Nat.gcd_dvd_right (v (k+1)) (t k))
  have neq : q ≠ p := fun eq => fresh _ (target_in_history k) (eq ▸ dt)
  have dprod := ((Nat.coprime_primes hq hp).mpr neq).mul_dvd_of_dvd_of_dvd dq divides
  have lower := Nat.le_of_dvd (selected k).1.1 dprod
  have elig {r : ℕ} (hr : 0 < r) (unused : q*r ∉ terms k) : v (k+1) ≤ q*r := by
    have hdiv := Nat.dvd_gcd (dvd_mul_right q r) dt
    have leq := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos hr)) hdiv
    exact (selected k).2 ⟨Nat.mul_pos hq.pos hr,unused,lt_of_lt_of_le hq.one_lt leq⟩
  have upper := elig hp.pos (fun h => fresh _ h (dvd_mul_left _ _))
  refine ⟨q,hq,neq,dt,le_antisymm upper lower,?_⟩
  intro r hr hrp
  by_contra unused
  have c := elig hr unused
  have := Nat.mul_lt_mul_of_pos_left hrp hq.pos
  omega

#print axioms even_half
#print axioms prime_powers_iff
#print axioms doubled_powers_suffice
#print axioms entry_of_prime
end Shannon

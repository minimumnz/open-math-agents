import OMAReductions.R_oeis_a395056_R1
import Mathlib

namespace GordonOmissions
open OMA.S_oeis_a395056 OMA.R_oeis_a395056_R1 Finset

private theorem factor_three_mod_four (n : ℕ) (hr : n%4=3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p%4=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n.Prime
    · exact ⟨n,hn,dvd_rfl,hr⟩
    obtain ⟨a,da,ha,an⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n)).mp hn
    obtain ⟨b,rfl⟩ := da
    have bpos : 0<b := by by_contra! he; simp [show b=0 by omega] at hr
    have blt : b<a*b := by nlinarith
    have hcase : a%4=3 ∨ b%4=3 := by
      rw [Nat.mul_mod] at hr
      have h1 := Nat.mod_lt a (by decide : 0<4)
      have h2 := Nat.mod_lt b (by decide : 0<4)
      interval_cases a%4 <;> interval_cases b%4 <;> simp_all
    rcases hcase with h|h
    · obtain ⟨p,hp,hd,hr⟩ := ih a an h
      exact ⟨p,hp,dvd_mul_of_dvd_left hd b,hr⟩
    · obtain ⟨p,hp,hd,hr⟩ := ih b blt h
      exact ⟨p,hp,dvd_mul_of_dvd_right hd a,hr⟩

private theorem double_distinct {m p q : ℕ} (hm : 8 ≤ m) (h4 : 4 ∣ m)
    (hp : p.Prime) (hs : p+q=m) : p≠q := by
  rintro rfl
  rcases hp.eq_two_or_odd with h|h <;> omega

private theorem triple_sum {d v p q : ℕ} (hv : v=1 ∨ v.Prime) (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (np : v≠p) (nq : v≠q) (eqn : v+p+q=d) :
    ∃ D : Finset ℕ, D.card ≤ 3 ∧ (∀ z∈D, (z=1 ∨ z.Prime) ∧ z ≤ d) ∧ ∑ z∈D,z=d := by
  refine ⟨{v,p,q},?_,?_,?_⟩
  · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨hv,by omega⟩
    · exact ⟨Or.inr hp,by omega⟩
    · exact ⟨Or.inr hq,by omega⟩
  · simpa [np,nq,ne,add_assoc] using eqn

theorem bounded_deficits {B d : ℕ} (gold : ∀ m : ℕ, 8 ≤ m → m ≤ B → 4 ∣ m →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) (hd : d ≤ B) :
    ∃ D : Finset ℕ, D.card ≤ 3 ∧ (∀ v∈D, (v=1 ∨ v.Prime) ∧ v ≤ d) ∧ ∑ v∈D,v=d := by
  by_cases small : d<8
  · interval_cases d
    · exact ⟨∅,by decide⟩
    · exact ⟨{1},by decide⟩
    · exact ⟨{2},by decide⟩
    · exact ⟨{3},by decide⟩
    · exact ⟨{1,3},by decide⟩
    · exact ⟨{5},by decide⟩
    · exact ⟨{1,2,3},by decide⟩
    · exact ⟨{7},by decide⟩
  by_cases dp : d.Prime
  · exact ⟨{d},by simp,by simpa using Or.inr (a:=d=1) dp,by simp⟩
  by_cases h0 : d%4=0
  · obtain ⟨p,q,pp,pq,he⟩ := gold d (by omega) hd (by omega)
    have ne := double_distinct (by omega : 8 ≤ d) (by omega) pp he
    refine ⟨{p,q},(card_insert_le ..).trans (by simp),?_,by simp [ne,he]⟩
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨Or.inr pp,by omega⟩
    · exact ⟨Or.inr pq,by omega⟩
  have hv : ∃ v : ℕ, (v=1 ∨ v.Prime) ∧ v ≤ d ∧ 8 ≤ d-v ∧ 4 ∣ d-v ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p+q=d-v → v≠p := by
    by_cases h1 : d%4=1
    · exact ⟨1,Or.inl rfl,by omega,by omega,by omega,fun p _ hp _ _ => hp.ne_one.symm⟩
    by_cases h2 : d%4=2
    · refine ⟨2,Or.inr Nat.prime_two,by omega,by omega,by omega,?_⟩
      intro p q _ hq he eqn
      rcases hq.eq_two_or_odd with h|h <;> omega
    obtain ⟨v,pv,vd,vr⟩ := factor_three_mod_four d (by omega)
    have vlt : v<d := (Nat.le_of_dvd (by omega) vd).lt_of_ne (fun h => dp (h ▸ pv))
    obtain ⟨s,es⟩ := vd
    have sodd : s%4=1 := by
      have hr : d%4=3 := by omega
      rw [es,Nat.mul_mod,vr] at hr
      omega
    have sg : 5 ≤ s := by
      by_contra! h
      have : s=1 := by omega
      simp [this] at es
      omega
    have gap : 5*v ≤ d := by rw [es]; nlinarith
    refine ⟨v,Or.inr pv,vlt.le,by omega,by omega,?_⟩
    intro p q _ pq eqn vpeq
    have dv : v  ∣  q := by
      have he : v+v+q=d := by omega
      have : v ∣ v+v+q := he ▸ (show v ∣ d from ⟨s,es⟩)
      exact (Nat.dvd_add_right (dvd_add dvd_rfl dvd_rfl)).mp this
    have veq := (Nat.prime_dvd_prime_iff_eq pv pq).mp dv
    omega
  obtain ⟨v,hv,vd,h8,h4,avoid⟩ := hv
  obtain ⟨p,q,pp,pq,he⟩ := gold (d-v) h8 (by omega) h4
  exact triple_sum hv pp pq (double_distinct h8 h4 pp he)
    (avoid p q pp pq he) (avoid q p pq pp (by omega)) (by omega)

theorem verified_prefix {B n : ℕ} (hB : 1 ≤ B) (gold : ∀ m : ℕ, 8 ≤ m → m ≤ B → 4 ∣ m →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) (hn : 2 ≤ n)
    (hbound : n ≤ ∑ i ∈ range (Nat.primeCounting B+1), h i) :
    ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S,h i=n := by
  obtain ⟨j,lo,hi⟩ := first_prefix (show 0<n by omega)
  have ind : j < Nat.primeCounting B+1 := prefix_strict.lt_iff_lt.mp (lo.trans_le hbound)
  have hj : h j ≤ B := by
    cases j with
    | zero => exact hB
    | succ i =>
      have hi : i < Nat.count Nat.Prime (B+1) := by change i+1 < Nat.count Nat.Prime (B+1)+1 at ind; omega
      exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hi)
  have hd := deficit_lt lo
  obtain ⟨D,card,mem,sum⟩ := bounded_deficits gold (hd.le.trans hj)
  exact omit_deficit hi card (fun v hv => ⟨(mem v hv).1,(mem v hv).2.trans hd.le⟩) sum

#print axioms verified_prefix
end GordonOmissions

import Shannon

namespace Shannon
open OMA.S_oeis_a373623 Finset

noncomputable def oddHistory (k : ℕ) : Finset ℕ :=
  (terms k).toFinset.filter (fun x => x%2=1)

private theorem history_mono {i k x : ℕ} (hik : i ≤ k) (h : x ∈ terms i) : x ∈ terms k := by
  induction k,hik using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact List.mem_cons_of_mem _ ih

private theorem odd_mem {x k : ℕ} : x ∈ oddHistory k ↔ x ∈ terms k ∧ x%2=1 := by
  simp [oddHistory]

private theorem selected_le {m k : ℕ} (hm : 0 < m) (he : Even m) (miss : m ∉ terms k)
    {i : ℕ} (hik : i ≤ k) (hi : v i%2=1) : v (i+1) ≤ m := by
  have notIn : m ∉ terms i := fun h => miss (history_mono hik h)
  have hd : 2 ∣ t i := Nat.dvd_of_mod_eq_zero (by have := (invariant i).2.2; omega)
  have hdiv := Nat.dvd_gcd (even_iff_two_dvd.mp he) hd
  exact (selected i).2 ⟨hm,notIn,Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hdiv⟩

private theorem odd_count {m k : ℕ} (hm : 0 < m) (he : Even m) (miss : m ∉ terms k) :
    (oddHistory k).card ≤ m+2 := by
  let I := (range k).filter (fun i => v i%2=1)
  have rangeNext : I.image (fun i => v (i+1)) ⊆ Icc 1 m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨ib,io⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(invariant _).1.le,selected_le hm he miss (mem_range.mp ib).le io⟩
  have inj : Function.Injective (fun i => v (i+1)) := by
    intro i j e
    exact Nat.succ.inj (v_inj e)
  have ib := card_le_card rangeNext
  rw [card_image_of_injective _ inj,Nat.card_Icc] at ib
  have subset : oddHistory k ⊆ insert 1 (insert (v k) (I.image v)) := by
    intro x hx
    obtain ⟨hist,odd⟩ := odd_mem.mp hx
    rcases mem_terms.mp hist with rfl|rfl|⟨i,hi,rfl⟩
    · simp
    · omega
    by_cases eq : i=k
    · simp [eq]
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),odd⟩,rfl⟩
  have hb := card_le_card subset
  have h1 := card_insert_le 1 (insert (v k) (I.image v))
  have h2 := card_insert_le (v k) (I.image v)
  have h3 : (I.image v).card ≤ I.card := card_image_le
  omega

private theorem even_step {i k : ℕ} (hik : i ≤ k) (prev : Even (v i)) (curr : Even (v (i+1))) :
    ∃ s ∈ oddHistory k, ∃ b ≤ Nat.log 2 (oddHistory k).card, v (i+1)=2^(b+1)*s := by
  obtain ⟨e,s,hs,hval⟩ := Nat.exists_eq_two_pow_mul_odd (by have := (invariant (i+1)).1; omega : v (i+1) ≠ 0)
  have sp : 0 < s := by have := Nat.odd_iff.mp hs; omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by
    rintro rfl
    simp only [pow_zero,one_mul] at hval
    exact (Nat.not_even_iff_odd.mpr hs) (hval ▸ curr))
  have tg : t i%2=1 := by have := (invariant i).2.2; have := Nat.even_iff.mp prev; omega
  have hg : 1 < (v (i+1)).gcd (t i) := (selected i).1.2.2
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : (v (i+1)).gcd (t i) ≠ 1)
  have qt := dvd_trans hqd (Nat.gcd_dvd_right _ _)
  have qx := dvd_trans hqd (Nat.gcd_dvd_left _ _)
  rw [hval] at qx
  have qs : q ∣ s := (hq.dvd_mul.mp qx).resolve_left (by
    intro hpow
    have q2 := hq.dvd_of_dvd_pow hpow
    have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2
    subst q
    have := Nat.mod_eq_zero_of_dvd qt
    omega)
  let f := fun r : ℕ => (2*r+1)*s
  have used (r : ℕ) (small : r < 2^b) : f r ∈ oddHistory k := by
    have coef : 2*r+1 < 2^(b+1) := by rw [pow_succ]; omega
    have less : f r < v (i+1) := by rw [hval]; exact Nat.mul_lt_mul_of_pos_right coef sp
    have pos : 0 < f r := Nat.mul_pos (by omega) sp
    have qf : q ∣ f r := dvd_mul_of_dvd_right qs _
    have gd := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd qf qt)
    have hist : f r ∈ terms i := by
      by_contra absent
      exact less.not_ge ((selected i).2 ⟨pos,absent,lt_of_lt_of_le hq.one_lt gd⟩)
    exact odd_mem.mpr ⟨history_mono hik hist,Nat.odd_iff.mp ((show Odd (2*r+1) from ⟨r,rfl⟩).mul hs)⟩
  have inc : (range (2^b)).image f ⊆ oddHistory k := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact used _ (mem_range.mp hr)
  have inj : Function.Injective f := by
    intro a b h
    have := Nat.eq_of_mul_eq_mul_right sp h
    omega
  have cnt := card_le_card inc
  rw [card_image_of_injective _ inj,card_range] at cnt
  have seed := used 0 (by positivity)
  exact ⟨s,by simpa [f] using seed,b,Nat.le_log_of_pow_le (by decide) cnt,hval⟩

private theorem card_history (k : ℕ) : (terms k).toFinset.card = k+3 := by
  have unique : (terms k).Nodup := by
    induction k with
    | zero => decide
    | succ k ih => exact List.nodup_cons.mpr ⟨(selected k).1.2.1,ih⟩
  rw [List.toFinset_card_of_nodup unique]
  clear unique
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem missing_bound {k m : ℕ} (hm : 0 < m) (he : Even m) (miss : m ∉ terms k) :
    k+3 < (m+2)*(Nat.log 2 (m+2)+3) := by
  let O := oddHistory k
  let L := Nat.log 2 (m+2)
  let T := ((range (L+1)) ×ˢ O).image (fun z : ℕ × ℕ => 2^(z.1+1)*z.2)
  have oc : O.card ≤ m+2 := odd_count hm he miss
  have incl : (terms k).toFinset ⊆ (range (m+1) ∪ O) ∪ T := by
    intro x hx
    have hist := List.mem_toFinset.mp hx
    by_cases odd : x%2=1
    · exact mem_union_left _ (mem_union_right _ (odd_mem.mpr ⟨hist,odd⟩))
    by_cases small : x ≤ m
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    rcases mem_terms.mp hist with rfl|rfl|⟨j,hj,rfl⟩
    · omega
    · have := Nat.even_iff.mp he; omega
    cases j with
    | zero => exact False.elim (odd (by decide))
    | succ i =>
      by_cases prev : v i%2=1
      · exact False.elim (small (selected_le hm he miss (by omega) prev))
      have hi : Even (v i) := Nat.even_iff.mpr (by omega)
      have hj' : Even (v (i+1)) := Nat.even_iff.mpr (by omega)
      obtain ⟨s,hs,b,hb,hv⟩ := even_step (by omega : i ≤ k) hi hj'
      apply mem_union_right
      apply mem_image.mpr
      have hlog : Nat.log 2 O.card ≤ L := Nat.log_mono_right oc
      change b ≤ Nat.log 2 O.card at hb
      exact ⟨(b,s),mem_product.mpr ⟨mem_range.mpr (by omega),hs⟩,hv.symm⟩
  have hb := card_le_card incl
  rw [card_history] at hb
  have h1 := card_union_le (range (m+1) ∪ O) T
  have h2 := card_union_le (range (m+1)) O
  have ht : T.card ≤ (L+1)*O.card := by
    exact card_image_le.trans (by rw [card_product,card_range])
  have hh := Nat.mul_le_mul_left (L+1) oc
  rw [card_range] at h2
  change k+3 < (m+2)*(L+3)
  nlinarith only [hb,h1,h2,ht,oc,hh]

/-- Upper bound for the position of every positive even integer in Shannon's sequence. -/
theorem even_index {m : ℕ} (hm : 0 < m) (he : Even m) :
    ∃ n ≥ 1, n ≤ (m+2)*(Nat.log 2 (m+2)+3) ∧ a n=m := by
  let B := (m+2)*(Nat.log 2 (m+2)+3)
  have B3 : 3 ≤ B := by dsimp [B]; nlinarith
  let k := B-3
  have eq : k+3=B := by dsimp [k]; omega
  have used : m ∈ terms k := by
    by_contra miss
    have := missing_bound hm he miss
    change k+3 < B at this
    omega
  rcases mem_terms.mp used with rfl|rfl|⟨j,hj,rfl⟩
  · exact ⟨1,by decide,by change 1 ≤ B; omega,rfl⟩
  · exact ⟨2,by decide,by change 2 ≤ B; omega,rfl⟩
  · exact ⟨j+3,by omega,by change j+3 ≤ B; omega,a_tail j⟩

#print axioms even_index
end Shannon

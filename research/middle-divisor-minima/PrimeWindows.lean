import OMAStatements.S_oeis_a354385

/-! Discrete divisor windows for the growth argument for OEIS A354385. -/

namespace MiddleDivisorMinima

/-- The shifted middle-divisor count at the midpoint of a grid cell of width 1/(2s). -/
def window (s k : ℕ) : Finset ℕ :=
  s.divisors.filter (fun d => d^2 ≤ k ∧ k < 4*d^2)

/-- Moving one grid cell to the right loses at most one divisor. -/
theorem window_drop (s k : ℕ) : (window s k).card ≤ (window s (k+1)).card+1 := by
  classical
  let lost := (window s k).filter (fun d => k+1 = 4*d^2)
  have unique : lost.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ea := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2
    have eq : a^2 = b^2 := by omega
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eq
  have cover : window s k ⊆ window s (k+1) ∪ lost := by
    intro d hd
    obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hd
    by_cases boundary : k+1 = 4*d^2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,boundary⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,by omega,by omega⟩)
  have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

theorem window_terminal (s : ℕ) : window s (4*s^2) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨mem,_,hi⟩ := Finset.mem_filter.mp hd
  have le := Nat.le_of_dvd ((Nat.mem_divisors.mp mem).2.bot_lt) (Nat.dvd_of_mem_divisors mem)
  have := Nat.pow_le_pow_left le 2
  omega

/-- Starting at any occupied grid cell and sweeping to the right realizes every
smaller count, even when the sweep temporarily increases the count. -/
theorem window_intermediate {s b k : ℕ} (hk : k ≤ 4*s^2) (hb : b ≤ (window s k).card) :
    ∃ j ∈ Finset.Icc k (4*s^2), (window s j).card = b := by
  classical
  let candidates := (Finset.Icc k (4*s^2)).filter (fun j => b ≤ (window s j).card)
  have mem : k ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hk⟩,hb⟩
  let j := candidates.max' ⟨k,mem⟩
  have hj : j ∈ candidates := candidates.max'_mem _
  obtain ⟨range,lb⟩ := Finset.mem_filter.mp hj
  refine ⟨j,range,?_⟩
  by_contra! different
  have high := (Finset.mem_Icc.mp range).2
  have last : j ≠ 4*s^2 := by
    rintro eq
    rw [eq,window_terminal,Finset.card_empty] at lb different
    omega
  have drop := window_drop s j
  have succ : j+1 ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp range).1;omega,by omega⟩,by omega⟩
  have impossible : j+1 ≤ j := Finset.le_max' _ _ succ
  omega

/-- A rational shift u/v in the interior of the cell yields exactly its divisor set. -/
theorem rational_window {s k u v : ℕ} (lo : k*v < 2*s*u) (hi : 2*s*u < (k+1)*v) :
    window s k = s.divisors.filter (fun d => s*u ≤ 2*d^2*v ∧ d^2*v < 2*s*u) := by
  ext d
  simp only [window,Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨left,right⟩
    have a := Nat.mul_le_mul_right v left
    have b := Nat.mul_le_mul_right v (show k+1 ≤ 4*d^2 by omega)
    constructor <;> nlinarith only [lo,hi,a,b]
  · rintro ⟨left,right⟩
    constructor
    · by_contra! bad
      have a := Nat.mul_le_mul_right v (show k+1 ≤ d^2 by omega)
      omega
    · by_contra! bad
      have b := Nat.mul_le_mul_right v bad
      nlinarith only [lo,left,b]

/-- At an odd integer shift, neither boundary is attained. -/
theorem odd_integer_window {s t : ℕ} (os : Odd s) (ot : Odd t) :
    window s (2*(s*t)) = s.divisors.filter (fun d => s*t ≤ 2*d^2 ∧ d^2 < 2*(s*t)) := by
  ext d
  simp only [window,Finset.mem_filter]
  apply and_congr_right
  intro mem
  have ds : Odd d := os.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
  obtain ⟨a,ha⟩ := os.mul ot
  obtain ⟨b,hb⟩ := ds.pow (n:=2)
  omega

/-- The grid cell immediately right of 2s gives the central count for odd s. -/
theorem central_window {s : ℕ} (od : Odd s) :
    (window s (2*s)).card = OMA.S_oeis_a354385.midCount s := by
  simpa [OMA.S_oeis_a354385.midCount] using
    congrArg Finset.card (odd_integer_window od (by decide : Odd 1))


/-- The divisors in the window shifted by the ratio u/v. -/
def shifted (s u v : ℕ) : Finset ℕ :=
  s.divisors.filter (fun d => s*u ≤ 2*d^2*v ∧ d^2*v < 2*s*u)

private lemma pair_bounds {d e u v : ℕ} (dp : 0 < d) :
    (d*e*u ≤ 2*d^2*v ∧ d^2*v < 2*(d*e)*u) ↔ (e*u ≤ 2*d*v ∧ d*v < 2*e*u) := by
  rw [show d*e*u=d*(e*u) by ring,show 2*d^2*v=d*(2*d*v) by ring,
    show d^2*v=d*(d*v) by ring,show 2*(d*e)*u=d*(2*e*u) by ring]
  exact and_congr (Nat.mul_le_mul_left_iff dp) (mul_lt_mul_iff_right₀ dp)

private lemma swap_mem {s u v d : ℕ} (os : Odd s) (ou : Odd u) (_ov : Odd v)
    (hd : d ∈ shifted s u v) : s/d ∈ shifted s v u ∧ s/(s/d)=d := by
  obtain ⟨mem,h⟩ := Finset.mem_filter.mp hd
  obtain ⟨e,eq⟩ := (Nat.mem_divisors.mp mem).1
  have sp := (Nat.mem_divisors.mp mem).2.bot_lt
  have dp := Nat.pos_of_mem_divisors mem
  have ep : 0 < e := by by_contra! bad;simp [show e=0 by omega] at eq;omega
  have div : s/d=e := by rw [eq,Nat.mul_div_cancel_left _ dp]
  have inv : s/e=d := by rw [eq,Nat.mul_div_cancel _ ep]
  rw [div,inv]
  have ⟨od,oe⟩ := Nat.odd_mul.mp (eq ▸ os)
  have ⟨j,hj⟩ := oe.mul ou
  rw [eq] at h
  obtain ⟨a,b⟩ := (pair_bounds dp).mp h
  refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d,eq.trans (Nat.mul_comm _ _)⟩,sp.ne'⟩,?_⟩,rfl⟩
  rw [eq.trans (Nat.mul_comm _ _)]
  exact (pair_bounds ep).mpr ⟨b.le,by rw [show 2*d*v=2*(d*v) by ring] at a ⊢;omega⟩

theorem shifted_swap {s u v : ℕ} (os : Odd s) (ou : Odd u) (ov : Odd v) :
    (shifted s u v).card = (shifted s v u).card := by
  apply Finset.card_bij (fun d _ => s/d) (fun _ h => (swap_mem os ou ov h).1)
  · intro a ha b hb eq
    have h := congrArg (fun x => s/x) eq
    exact (swap_mem os ou ov ha).2.symm.trans (h.trans (swap_mem os ou ov hb).2)
  · intro d hd
    exact ⟨s/d,(swap_mem os ov ou hd).1,(swap_mem os ov ou hd).2⟩

theorem shifted_scale (s u v c : ℕ) (hc : 0 < c) : shifted s (c*u) (c*v) = shifted s u v := by
  ext d
  simp only [shifted,Finset.mem_filter]
  apply and_congr_right
  intro _
  rw [show s*(c*u)=c*(s*u) by ring,show 2*d^2*(c*v)=c*(2*d^2*v) by ring,
    show d^2*(c*v)=c*(d^2*v) by ring,show 2*s*(c*u)=c*(2*s*u) by ring]
  exact and_congr (Nat.mul_le_mul_left_iff hc) (mul_lt_mul_iff_right₀ hc)

/-- Split divisors according to whether they contain a copy of the prime p. -/
theorem shifted_prime_step {p s : ℕ} (hp : p.Prime) (sp : 0 < s) (miss : ¬p ∣ s) (e u v : ℕ) :
    (shifted (p^(e+1)*s) u v).card =
      (shifted s (p^(e+1)*u) v).card + (shifted (p^e*s) u (p*v)).card := by
  classical
  let A := shifted s (p^(e+1)*u) v
  let B := shifted (p^e*s) u (p*v)
  let n := p^e*s
  have np : 0 < n := Nat.mul_pos (pow_pos hp.pos _) sp
  have fac : p^(e+1)*s=p*n := by dsimp [n];rw [pow_succ];ring
  have middle (x : ℕ) : (p*n*u ≤ 2*(p*x)^2*v ∧ (p*x)^2*v < 2*(p*n)*u) ↔
      (n*u ≤ 2*x^2*(p*v) ∧ x^2*(p*v) < 2*n*u) := by
    rw [show p*n*u=p*(n*u) by ring,show 2*(p*x)^2*v=p*(2*x^2*(p*v)) by ring,
      show (p*x)^2*v=p*(x^2*(p*v)) by ring,show 2*(p*n)*u=p*(2*n*u) by ring]
    exact and_congr (Nat.mul_le_mul_left_iff hp.pos) (mul_lt_mul_iff_right₀ hp.pos)
  have old (d : ℕ) : (p^(e+1)*s*u ≤ 2*d^2*v ∧ d^2*v < 2*(p^(e+1)*s)*u) ↔
      (s*(p^(e+1)*u) ≤ 2*d^2*v ∧ d^2*v < 2*s*(p^(e+1)*u)) := by
    rw [show p^(e+1)*s*u=s*(p^(e+1)*u) by ring,
      show 2*(p^(e+1)*s)*u=2*s*(p^(e+1)*u) by ring]
  have sets : shifted (p^(e+1)*s) u v = A ∪ B.image (fun x => p*x) := by
    ext d
    constructor
    · intro hd
      obtain ⟨mem,cond⟩ := Finset.mem_filter.mp hd
      have dvd := (Nat.mem_divisors.mp mem).1
      by_cases pd : p ∣ d
      · obtain ⟨x,rfl⟩ := pd
        rw [fac] at dvd cond
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp dvd,np.ne'⟩,
          (middle x).mp cond⟩,rfl⟩)
      · have cop := (hp.coprime_iff_not_dvd.mpr pd).symm.pow_right (e+1)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_left dvd,sp.ne'⟩,(old d).mp cond⟩)
    · intro hd
      rcases Finset.mem_union.mp hd with ha|hb
      · obtain ⟨mem,cond⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors mem) _,(Nat.mul_pos (pow_pos hp.pos _) sp).ne'⟩,(old d).mpr cond⟩
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨mem,cond⟩ := Finset.mem_filter.mp hx
        rw [fac]
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors mem),(Nat.mul_pos hp.pos np).ne'⟩,(middle x).mpr cond⟩
  have disjoint : Disjoint A (B.image (fun x => p*x)) := by
    apply Finset.disjoint_left.mpr
    intro d ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    exact miss (dvd_trans (dvd_mul_right p x) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1))
  rw [sets,Finset.card_union_of_disjoint disjoint,Finset.card_image_of_injective]
  exact fun _ _ eq => Nat.eq_of_mul_eq_mul_left hp.pos eq

/-- Number of divisors at the shift u/v. -/
def shiftedCount (s u v : ℕ) : ℕ := (shifted s u v).card

theorem count_one (s : ℕ) : shiftedCount s 1 1 = OMA.S_oeis_a354385.midCount s := by
  simp [shiftedCount,shifted,OMA.S_oeis_a354385.midCount]

private lemma count_swap {s u v : ℕ} (os : Odd s) (ou : Odd u) (ov : Odd v) :
    shiftedCount s u v = shiftedCount s v u := shifted_swap os ou ov

private lemma count_scale (s u v c : ℕ) (hc : 0 < c) :
    shiftedCount s (c*u) (c*v) = shiftedCount s u v := congrArg Finset.card (shifted_scale s u v c hc)

private lemma count_prime {p s : ℕ} (hp : p.Prime) (sp : 0 < s) (miss : ¬p ∣ s) (u v : ℕ) :
    shiftedCount (p*s) u v = shiftedCount s (p*u) v + shiftedCount s u (p*v) := by
  simpa [shiftedCount] using shifted_prime_step hp sp miss 0 u v

private lemma count_square {p s : ℕ} (hp : p.Prime) (sp : 0 < s) (miss : ¬p ∣ s) (u v : ℕ) :
    shiftedCount (p^2*s) u v = shiftedCount s (p^2*u) v + shiftedCount s u v + shiftedCount s u (p^2*v) := by
  calc
    _ = shiftedCount s (p^2*u) v + shiftedCount (p*s) u (p*v) := by
      simpa [shiftedCount] using shifted_prime_step hp sp miss 1 u v
    _ = _ := by rw [count_prime hp sp miss,count_scale _ _ _ _ hp.pos,
                    show p*(p*v)=p^2*v by ring,Nat.add_assoc]

private lemma count_far {s u v : ℕ} (large : 2*s*v < u) : shiftedCount s u v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨mem,lo,_⟩ := Finset.mem_filter.mp hd
  have sp : 0 < s := (Nat.mem_divisors.mp mem).2.bot_lt
  have le := Nat.le_of_dvd sp (Nat.dvd_of_mem_divisors mem)
  have sq := Nat.mul_le_mul_right v (Nat.pow_le_pow_left le 2)
  have gap := Nat.mul_lt_mul_of_pos_left large sp
  nlinarith only [lo,sq,gap]

/-- The exact increase on adjoining a new prime square to an odd base. -/
theorem prime_square_growth {s q : ℕ} (os : Odd s) (hq : q.Prime) (oq : Odd q) (miss : ¬q ∣ s) :
    OMA.S_oeis_a354385.midCount (q^2*s) = OMA.S_oeis_a354385.midCount s +
      2*(window s (2*(s*q^2))).card := by
  have sp : 0 < s := by obtain ⟨j,h⟩ := os;omega
  have w : (window s (2*(s*q^2))).card = shiftedCount s (q^2) 1 := by
    simpa [shiftedCount,shifted,Nat.mul_assoc] using congrArg Finset.card (odd_integer_window os (oq.pow (n:=2)))
  rw [←count_one, count_square hq sp miss, w, ←count_one s]
  simp only [mul_one]
  rw [count_swap os (by decide : Odd 1) (oq.pow (n:=2))]
  omega

/-- Counts in both auxiliary-prime constructions. -/
theorem auxiliary_layers {s p q : ℕ} (os : Odd s) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (small : s < p) (pq : p < q) :
    OMA.S_oeis_a354385.midCount (p*(q*s)) = 2*shiftedCount s q p ∧
    OMA.S_oeis_a354385.midCount (p^2*(q^2*s)) =
      OMA.S_oeis_a354385.midCount s + 2*shiftedCount s (q^2) (p^2) := by
  have sp : 0 < s := by obtain ⟨j,h⟩ := os;omega
  have ps : ¬p ∣ s := fun h => small.not_ge (Nat.le_of_dvd sp h)
  have qs : ¬q ∣ s := fun h => (small.trans pq).not_ge (Nat.le_of_dvd sp h)
  have no : ¬p ∣ q := fun h => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have miss : ¬p ∣ q*s := fun h => (hp.dvd_mul.mp h).elim no ps
  have miss₂ : ¬p ∣ q^2*s := fun h => (hp.dvd_mul.mp h).elim (fun z => no (hp.dvd_of_dvd_pow z)) ps
  have far (t : ℕ) (odd : Odd t) (large : 2*s < t) :
      shiftedCount s t 1 = 0 ∧ shiftedCount s 1 t = 0 := by
    have z := count_far (v:=1) (by simpa using large)
    exact ⟨z,(count_swap os (by decide) odd).trans z⟩
  have p2 := hp.two_le
  have le₁ : 2*s < p^2 := by nlinarith only [small,Nat.mul_le_mul_left p p2]
  have le₂ : p^2 ≤ q*p := by nlinarith only [Nat.mul_le_mul_right p pq.le]
  have le₃ : p^2 ≤ q^2 := Nat.pow_le_pow_left pq.le 2
  have le₄ : p^2 ≤ q^2*p^2 := Nat.le_mul_of_pos_left _ (pow_pos hq.pos _)
  obtain ⟨pq₁,pq₂⟩ := far (q*p) (oq.mul op) (le₁.trans_le le₂)
  obtain ⟨p₁,p₂⟩ := far (p^2) op.pow le₁
  obtain ⟨q₁,q₂⟩ := far (q^2) oq.pow (le₁.trans_le le₃)
  obtain ⟨pq₃,pq₄⟩ := far (q^2*p^2) (oq.pow.mul op.pow) (le₁.trans_le le₄)
  constructor
  · rw [←count_one, count_prime hp (Nat.mul_pos hq.pos sp) miss]
    simp only [count_prime hq sp qs,mul_one,pq₁,pq₂,zero_add,add_zero]
    rw [count_swap os op oq];omega
  · rw [←count_one, count_square hp (Nat.mul_pos (pow_pos hq.pos _) sp) miss₂]
    simp only [count_square hq sp qs,mul_one,p₁,p₂,q₁,q₂,pq₃,pq₄,zero_add,add_zero]
    rw [count_swap os (op.pow (n:=2)) (oq.pow (n:=2)),count_one]
    omega

/-- Only the eventual prime-between-consecutive-cubes theorem is needed. -/
def CubePrimesFrom (B : ℕ) : Prop := ∀ a ≥ B, ∃ p : ℕ, p.Prime ∧ a^3 < p ∧ p < (a+1)^3

private lemma power_margin {y c j k : ℕ} (cy : c < y) (jk : j < k) : c*y^j < y^k := calc
  _ < y*y^j := Nat.mul_lt_mul_of_pos_right cy (pow_pos (by omega) _)
  _ = y^(j+1) := (pow_succ' _ _).symm
  _ ≤ _ := Nat.pow_le_pow_right (by omega) jk

private lemma cube_step {y z p r : ℕ} (hy : 5000 ≤ y) (zp : z+1 ≤ y^9)
    (pl : y^24 ≤ p) (er : r=1 ∨ r=2) :
    2*y^2*((z+2)^3)^r < 2*y^2*(z^3)^r+p^r := by
  rcases er with rfl|rfl
  · simp only [pow_one]
    have diff : (z+2)^3 ≤ z^3+26*(z+1)^2 := by nlinarith only [Nat.zero_le (z^2),Nat.zero_le z]
    have zz : (z+1)^2 ≤ y^18 := by simpa only [←pow_mul] using Nat.pow_le_pow_left zp 2
    have m := power_margin (show 52 < y by omega) (by decide : 18+2 < 24)
    have bound := Nat.mul_le_mul_left (2*y^2) diff
    have part := Nat.mul_le_mul_left (52*y^2) zz
    rw [pow_add] at m
    nlinarith only [bound,part,m,pl]
  · simp only [←pow_mul,show 3*2=6 by decide]
    have diff : (z+2)^6 ≤ z^6+1000*(z+1)^5 := by
      nlinarith only [Nat.zero_le z,Nat.zero_le (z^2),Nat.zero_le (z^3),
        Nat.zero_le (z^4),Nat.zero_le (z^5)]
    have zz : (z+1)^5 ≤ y^45 := by simpa only [←pow_mul] using Nat.pow_le_pow_left zp 5
    have m := power_margin (show 2000 < y by omega) (by decide : 45+2 < 48)
    have pp : y^48 ≤ p^2 := by simpa only [←pow_mul] using Nat.pow_le_pow_left pl 2
    have bound := Nat.mul_le_mul_left (2*y^2) diff
    have part := Nat.mul_le_mul_left (2000*y^2) zz
    rw [pow_add] at m
    nlinarith only [bound,part,m,pp]

theorem primes_in_cell {B y k r : ℕ} (cubes : CubePrimesFrom B) (by' : B ≤ y) (hy : 5000 ≤ y)
    (kl : 2*y^2 ≤ k) (kh : k ≤ 4*(y^2)^2) (er : r=1 ∨ r=2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y^2 < p ∧ p < q ∧ p ≤ 2*y^24 ∧
      q ≤ 3*y^2*p ∧ k*p^r < 2*y^2*q^r ∧ 2*y^2*q^r < (k+1)*p^r := by
  have yp : 0 < y := by omega
  have y8 : y ≤ y^8 := Nat.le_pow (by decide)
  obtain ⟨p,hp,pl,ph⟩ := cubes (y^8) (by omega)
  have pl' : y^24 < p := by simpa only [←pow_mul] using pl
  have ph' : p ≤ 2*y^24 := by
    have a : 8 ≤ y^8 := by omega
    have a2 := Nat.mul_le_mul_left (y^8) a
    have a3 := Nat.mul_le_mul_left ((y^8)^2) a
    change p < (y^8+1)^3 at ph
    rw [show y^24=(y^8)^3 by rw [←pow_mul]]
    nlinarith only [ph,a,a2,a3]
  have bound : k*p^r < 2*y^2*((y^9)^3)^r := by
    rcases er with rfl|rfl
    · simp only [pow_one]
      have prod := Nat.mul_le_mul kh ph'
      have slack := power_margin (show 8 < y by omega) (by decide : 28 < 29)
      nlinarith only [prod,slack,pow_pos yp 29]
    · have prod := Nat.mul_le_mul kh (Nat.pow_le_pow_left ph' 2)
      have slack := power_margin (show 16 < y by omega) (by decide : 52 < 56)
      nlinarith only [prod,slack,pow_pos yp 56]
  let Good (a : ℕ) := k*p^r < 2*y^2*(a^3)^r
  have existsGood : ∃ a, Good a := ⟨y^9,bound⟩
  let a := Nat.find existsGood
  have good : Good a := Nat.find_spec existsGood
  have small : a ≤ y^9 := Nat.find_min' existsGood bound
  have exp : r ≠ 0 := by omega
  have ap : 0 < a := by
    by_contra! zero
    have eq : a=0 := by omega
    simp [Good,eq,zero_pow exp] at good
  obtain ⟨z,hz⟩ : ∃ z, a=z+1 := ⟨a-1,by omega⟩
  have pred : 2*y^2*(z^3)^r ≤ k*p^r := Nat.le_of_not_lt (Nat.find_min existsGood (show z < a by omega))
  have ga : k*p^r < 2*y^2*(a^3)^r := good
  have pa : p < a^3 := by
    by_contra! bad
    have opp := Nat.mul_le_mul kl (Nat.pow_le_pow_left bad r)
    omega
  have ya : y^8 < a := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 3
    omega
  obtain ⟨q,hq,ql,qh⟩ := cubes a (by omega)
  have lower := ga.trans (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ql exp) (by positivity))
  have upper : 2*y^2*q^r < (k+1)*p^r := calc
    _ ≤ 2*y^2*((a+1)^3)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qh.le _)
    _ < 2*y^2*(z^3)^r+p^r := by rw [hz];exact cube_step hy (by omega) pl'.le er
    _ ≤ _ := by rw [Nat.add_mul,one_mul];omega
  have qcap : q ≤ 3*y^2*p := by
    have step : k+1 ≤ 2*y^2*(3*y^2) := by nlinarith only [kh,Nat.one_le_pow 4 y yp]
    have hh := upper.trans_le (Nat.mul_le_mul_right _ step)
    have inner : q^r < 3*y^2*p^r := Nat.lt_of_mul_lt_mul_left (show (2*y^2)*q^r < (2*y^2)*(3*y^2*p^r) by simpa only [Nat.mul_assoc] using hh)
    by_contra! bad
    have high := Nat.pow_lt_pow_left bad exp
    have mul := Nat.mul_le_mul_right (p^r) (Nat.le_pow (a:=3*y^2) (show 0 < r by omega))
    rw [mul_pow] at high
    omega
  exact ⟨p,q,hp,hq,(Nat.pow_le_pow_right yp (by decide : 2 ≤ 24)).trans_lt pl',
    pa.trans ql,ph',qcap,lower,upper⟩


/-- A prime ratio (or its square) realizes every count encountered by a divisor-window sweep.
The only analytic premise is the classical eventual prime-between-cubes theorem. -/
theorem realize_window {B y k b : ℕ} (cubes : CubePrimesFrom B) (by' : B ≤ y) (hy : 5000 ≤ y)
    (oy : Odd y) (kl : 2*y^2 ≤ k) (kh : k ≤ 4*(y^2)^2) (hb : b ≤ (window (y^2) k).card) :
    (∃ n : ℕ, Odd n ∧ OMA.S_oeis_a354385.midCount n = 2*b ∧ n ≤ (y^2)^52) ∧
    (∃ n : ℕ, Odd n ∧ IsSquare n ∧
      OMA.S_oeis_a354385.midCount n = OMA.S_oeis_a354385.midCount (y^2)+2*b ∧ n ≤ (y^2)^52) := by
  obtain ⟨j,hj,w⟩ := window_intermediate kh hb
  obtain ⟨jl,jh⟩ := Finset.mem_Icc.mp hj
  let s := y^2
  have sp : 0 < s := by dsimp [s];positivity
  have os : Odd s := oy.pow
  have big : 144 ≤ s := by dsimp [s];nlinarith only [hy,Nat.mul_le_mul hy hy]
  have build (r : ℕ) (er : r=1 ∨ r=2) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      s < p ∧ p < q ∧ shiftedCount s (q^r) (p^r) = b ∧ p^2*(q^2*s) ≤ s^52 := by
    obtain ⟨p,q,hp,hq,ps,pq,pc,qc,lo,hi⟩ := primes_in_cell cubes by' hy (kl.trans jl) jh er
    have op := hp.odd_of_ne_two (by change s < p at ps;omega)
    have oq := hq.odd_of_ne_two (by change s < p at ps;omega)
    have match' : shiftedCount s (q^r) (p^r) = b :=
      (congrArg Finset.card (rational_window lo hi)).symm.trans w
    have pcap : p ≤ 2*s^12 := by simpa only [s,←pow_mul] using pc
    have qcap : q ≤ 6*s^13 := qc.trans (by
      change 3*s*p ≤ 6*s^13
      have cap := Nat.mul_le_mul_left (3*s) pcap
      nlinarith only [cap])
    have bound := Nat.mul_le_mul (Nat.pow_le_pow_left pcap 2) (Nat.mul_le_mul_right s (Nat.pow_le_pow_left qcap 2))
    refine ⟨p,q,hp,hq,op,oq,ps,pq,match',bound.trans ?_⟩
    calc
      _ = 144*s^51 := by ring
      _ ≤ s*s^51 := Nat.mul_le_mul_right _ big
      _ = _ := (pow_succ' s 51).symm
  constructor
  · obtain ⟨p,q,hp,hq,op,oq,ps,pq,hit,cap⟩ := build 1 (Or.inl rfl)
    simp only [pow_one] at hit
    have eq := (auxiliary_layers os hp hq op oq ps pq).1
    refine ⟨p*(q*s),op.mul (oq.mul os),by rwa [hit] at eq,?_⟩
    exact (Nat.mul_le_mul (Nat.le_pow (by decide : 0 < 2)) (Nat.mul_le_mul_right s (Nat.le_pow (by decide : 0 < 2)))).trans cap
  · obtain ⟨p,q,hp,hq,op,oq,ps,pq,hit,cap⟩ := build 2 (Or.inr rfl)
    have eq := (auxiliary_layers os hp hq op oq ps pq).2
    refine ⟨p^2*(q^2*s),op.pow.mul (oq.pow.mul os),⟨p*q*y,?_⟩,by rwa [hit] at eq,cap⟩
    dsimp [s];ring

/-- All even targets below twice the central count are attainable. -/
theorem realize_even {B y b : ℕ} (cubes : CubePrimesFrom B) (by' : B ≤ y) (hy : 5000 ≤ y)
    (oy : Odd y) (hb : b ≤ OMA.S_oeis_a354385.midCount (y^2)) :
    ∃ n : ℕ, Odd n ∧ OMA.S_oeis_a354385.midCount n = 2*b ∧ n ≤ (y^2)^52 := by
  rw [←central_window oy.pow] at hb
  exact (realize_window cubes by' hy oy le_rfl (by nlinarith only [Nat.le_pow (a:=y^2) (by decide : 0<2)]) hb).1

/-- All odd targets crossed when a fresh prime square is adjoined to y² are attainable
within the same polynomial bound in the original base y². -/
theorem realize_odd_jump {B y q m : ℕ} (cubes : CubePrimesFrom B) (by' : B ≤ y) (hy : 5000 ≤ y)
    (oy : Odd y) (hq : q.Prime) (oq : Odd q) (miss : ¬q ∣ y^2)
    (om : Odd m) (base : OMA.S_oeis_a354385.midCount (y^2) ≤ m)
    (top : m ≤ OMA.S_oeis_a354385.midCount (q^2*y^2))
    (oddCenter : Odd (OMA.S_oeis_a354385.midCount (y^2))) :
    ∃ n : ℕ, Odd n ∧ IsSquare n ∧ OMA.S_oeis_a354385.midCount n=m ∧ n ≤ (y^2)^52 := by
  let s := y^2
  let c := OMA.S_oeis_a354385.midCount s
  let b := (m-c)/2
  have exactCount : c+2*b=m := by
    obtain ⟨u,hu⟩ := om
    obtain ⟨v,hv⟩ := oddCenter
    change c=2*v+1 at hv
    change c ≤ m at base
    dsimp [b];omega
  by_cases same : m=c
  · exact ⟨s,oy.pow,⟨y,pow_two _⟩,same.symm,Nat.le_pow (by decide)⟩
  rw [prime_square_growth oy.pow hq oq miss] at top
  change m ≤ c+2*(window s (2*(s*q^2))).card at top
  have room : b ≤ (window s (2*(s*q^2))).card := by omega
  have pos : 0 < (window s (2*(s*q^2))).card := by omega
  obtain ⟨d,hd⟩ := Finset.card_pos.mp pos
  obtain ⟨mem,_,large⟩ := Finset.mem_filter.mp hd
  have ds := Nat.le_of_dvd (Nat.mem_divisors.mp mem).2.bot_lt (Nat.dvd_of_mem_divisors mem)
  have kh : 2*(s*q^2) ≤ 4*s^2 := by
    have a := Nat.pow_le_pow_left ds 2
    omega
  have kl : 2*s ≤ 2*(s*q^2) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  obtain ⟨n,on,sq,eq,cap⟩ := (realize_window cubes by' hy oy kl kh room).2
  exact ⟨n,on,sq,eq.trans exactCount,cap⟩
end MiddleDivisorMinima

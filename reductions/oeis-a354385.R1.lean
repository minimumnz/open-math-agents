import OMAStatements.S_oeis_a354385

-- Reduction of OEIS A354385. Credit: @minimumnz
namespace OMA.R_oeis_a354385_R1
open OMA.S_oeis_a354385

private lemma balance {x y : ℕ} (hx : 0 < x) :
    (x * y ≤ 2 * x ^ 2 ∧ x ^ 2 < 2 * (x * y)) ↔ (y ≤ 2 * x ∧ x < 2 * y) := by
  rw [show 2 * x ^ 2 = x * (2 * x) by ring, show x ^ 2 = x * x by ring,
    show 2 * (x * y) = x * (2 * y) by ring]
  exact and_congr (Nat.mul_le_mul_left_iff hx) (mul_lt_mul_iff_right₀ hx)

-- Middle divisors differ by a factor strictly smaller than two. Consequently
-- at most one power of p above each divisor of s can contribute to the count.
theorem cofactor_bound {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (e : ℕ) :
    midCount (p ^ e * s) ≤ s.divisors.card := by
  classical
  let n := p ^ e * s
  let D := n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)
  have decomp (d : ℕ) (hd : d ∈ D) : ∃ u ∈ s.divisors, ∃ j, d = p ^ j * u := by
    obtain ⟨x,u,hx,hu,eq⟩ := exists_dvd_and_dvd_of_dvd_mul
      ((Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 : d ∣ p ^ e * s)
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
    exact ⟨u,Nat.mem_divisors.mpr ⟨hu,by omega⟩,j,eq⟩
  let f (d : ℕ) := if h : d ∈ D then (decomp d h).choose else 0
  have spec (d : ℕ) (h : d ∈ D) : f d ∈ s.divisors ∧ ∃ j, d = p ^ j * f d := by
    simpa [f,h] using (decomp d h).choose_spec
  have close {d b : ℕ} (hd : d ∈ D) (hb : b ∈ D) : b < 2 * d := by
    have h := (Finset.mem_filter.mp hd).2.1
    have g := (Finset.mem_filter.mp hb).2.2
    by_contra! hbad
    have large := Nat.mul_le_mul hbad hbad
    nlinarith
  apply Finset.card_le_card_of_injOn (s:=D) f (fun d hd => (spec d hd).1)
  intro d hd b hb equal
  obtain ⟨j,hj⟩ := (spec d hd).2
  obtain ⟨k,hk⟩ := (spec b hb).2
  rw [equal] at hj
  have grow {i l : ℕ} (h : i < l) : 2 * (p ^ i * f b) ≤ p ^ l * f b := by
    have a := Nat.mul_le_mul_left (p ^ i) hp.two_le
    have c := Nat.pow_le_pow_right hp.pos (show i + 1 ≤ l by omega)
    rw [pow_succ] at c
    calc
      2 * (p ^ i * f b) = (p ^ i * 2) * f b := by ring
      _ ≤ p ^ l * f b := Nat.mul_le_mul_right _ (a.trans c)
  rcases lt_trichotomy j k with less|eq|greater
  · have h := grow less
    rw [←hj,←hk] at h
    exact False.elim ((close hd hb).not_ge h)
  · exact hj.trans (eq ▸ hk.symm)
  · have h := grow greater
    rw [←hj,←hk] at h
    exact False.elim ((close hb hd).not_ge h)


-- If the prime power exceeds twice the cofactor, both members of every
-- middle divisor pair contain p. Each member can be divided by p.
private lemma forced_pair {p e s d b : ℕ} (hp : p.Prime) (hs : 0 < s)
    (big : 2 * s < p ^ e) (eq : p ^ e * s = d * b) (bal : b ≤ 2 * d ∧ d < 2 * b) :
    p ∣ d ∧ p ∣ b := by
  have huge := Nat.mul_lt_mul_of_pos_right big hs
  rw [eq] at huge
  have small (a : ℕ) (h : a ∣ p ^ e * s) (miss : ¬ p ∣ a) : a ≤ s := by
    have cop := (hp.coprime_iff_not_dvd.mpr miss).symm.pow_right e
    exact Nat.le_of_dvd hs (cop.dvd_of_dvd_mul_left h)
  constructor
  · by_contra miss
    have l := small d ⟨b,eq⟩ miss
    have bound := Nat.mul_le_mul l (le_trans bal.1 (Nat.mul_le_mul_left 2 l))
    nlinarith
  · by_contra miss
    have l := small b ⟨d,by simpa [Nat.mul_comm] using eq⟩ miss
    have bound := Nat.mul_le_mul (le_trans bal.2.le (Nat.mul_le_mul_left 2 l)) l
    nlinarith

private lemma single_empty {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (gap : 2 * s < p) :
    midCount (p * s) = 0 := by
  unfold midCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨mem,hm⟩ := Finset.mem_filter.mp hd
  obtain ⟨b,eq⟩ := (Nat.mem_divisors.mp mem).1
  have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 (Nat.mul_pos hp.pos hs)
  rw [eq] at hm
  obtain ⟨⟨a,da⟩,⟨c,bc⟩⟩ := forced_pair (e:=1) hp hs (by simpa using gap)
    (by simpa only [pow_one] using eq) ((balance dp).mp hm)
  have es : s = p * (a * c) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [eq,da,bc]; ring
  have le := Nat.le_of_dvd hs (show p ∣ s from ⟨_,es⟩)
  omega

theorem strip_square {p s t : ℕ} (hp : p.Prime) (hs : 0 < s) (big : 2 * s < p ^ (t + 2)) :
    midCount (p ^ (t + 2) * s) = midCount (p ^ t * s) := by
  let m := p ^ t * s
  let D := m.divisors.filter (fun u => m ≤ 2 * u ^ 2 ∧ u ^ 2 < 2 * m)
  have mpos : 0 < m := Nat.mul_pos (pow_pos hp.pos _) hs
  have scale : p ^ (t + 2) * s = p ^ 2 * m := by dsimp [m]; rw [pow_add];ring
  have image_eq : ((p ^ (t + 2) * s).divisors.filter (fun d => p ^ (t + 2) * s ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * (p ^ (t + 2) * s))) = 
      D.image (fun a => p * a) := by
    ext d
    constructor
    · intro h
      obtain ⟨hd,hm⟩ := Finset.mem_filter.mp h
      obtain ⟨hdvd,hne⟩ := Nat.mem_divisors.mp hd
      obtain ⟨b,eq⟩ := hdvd
      have dp : 0 < d := Nat.pos_of_dvd_of_pos ⟨b,eq⟩ (Nat.pos_of_ne_zero hne)
      rw [eq] at hm
      have bal := (balance dp).mp hm
      obtain ⟨⟨a,da⟩,⟨c,bc⟩⟩ := forced_pair hp hs big eq bal
      have reduced : m = a * c := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        rw [←scale,eq,da,bc]; ring
      have ap : 0 < a := by by_contra! ha; simp [show a = 0 by omega] at da; omega
      rw [da,bc] at bal
      have low := Nat.le_of_mul_le_mul_left (show p * c≤p * (2 * a) by simpa [Nat.mul_left_comm] using bal.1) hp.pos
      have high := Nat.lt_of_mul_lt_mul_left (show p * a < p * (2 * c) by simpa [Nat.mul_left_comm] using bal.2)
      refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨c,reduced⟩,mpos.ne'⟩,?_⟩,da.symm⟩
      rw [reduced]
      exact (balance ap).mpr ⟨low,high⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨mem,hm⟩ := Finset.mem_filter.mp ha
      obtain ⟨c,eq⟩ := (Nat.mem_divisors.mp mem).1
      have ap := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 mpos
      rw [eq] at hm
      obtain ⟨low,high⟩ := (balance ap).mp hm
      have full : p ^ (t + 2) * s = (p * a) * (p * c) := by rw [scale,eq];ring
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_,full⟩,(Nat.mul_pos (pow_pos hp.pos _) hs).ne'⟩,?_⟩
      rw [full]
      apply (balance (Nat.mul_pos hp.pos ap)).mpr
      exact ⟨by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left p low,
        by simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left high hp.pos⟩
  unfold midCount
  rw [image_eq,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]

private lemma prime_power_card {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by simp [Nat.divisors_prime_pow hp]

private lemma small_support {n : ℕ} (hn : 0 < n) (hm : 2 ≤ midCount n)
    (few : n.primeFactors.card < 3) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ e * q ^ f ∧
      midCount n ≤ e + 1 ∧ midCount n ≤ f + 1 := by
  have fac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have card : n.primeFactors.card = 2 := by
    by_contra! h
    have hlow : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
    rcases hlow with h0|h1
    · rw [Finset.card_eq_zero.mp h0] at fac
      have en : n = 1 := by simpa using fac.symm
      rw [en] at hm
      have one : midCount 1 = 1 := by decide +kernel
      omega
    · obtain ⟨p,ep⟩ := Finset.card_eq_one.mp h1
      have prime := Nat.prime_of_mem_primeFactors (ep ▸ Finset.mem_singleton_self p)
      rw [ep,Finset.prod_singleton] at fac
      have cb := cofactor_bound prime (by decide : 0 < 1) (n.factorization p)
      simp [fac] at cb
      omega
  obtain ⟨p,q,pq,ef⟩ := Finset.card_eq_two.mp card
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (ef ▸ (by simp : p ∈ ({p,q} : Finset ℕ)))
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (ef ▸ (by simp : q ∈ ({p,q} : Finset ℕ)))
  rw [ef,Finset.prod_insert (by simpa using pq),Finset.prod_singleton] at fac
  have right := cofactor_bound hp (pow_pos hq.pos (n.factorization q)) (n.factorization p)
  have left := cofactor_bound hq (pow_pos hp.pos (n.factorization p)) (n.factorization q)
  rw [Nat.mul_comm,fac,prime_power_card hp] at left
  rw [fac,prime_power_card hq] at right
  exact ⟨p,q,_,_,hp,hq,pq,fac.symm,left,right⟩

private lemma minimal_restriction {n : ℕ} (odd : Odd n) (hm : 2 ≤ midCount n)
    (least : ∀ y, Odd y → midCount y = midCount n → n ≤ y)
    {p e s : ℕ} (hp : p.Prime) (he : 0 < e) (eq : n = p ^ e * s) :
    p ^ e ≤ 2 * s ∧ midCount n ≤ s.divisors.card := by
  have hn : n ≠ 0 := by obtain ⟨t,ht⟩ := odd; omega
  have hs : 0 < s := by by_contra! h; simp [show s = 0 by omega] at eq; omega
  refine ⟨?_,eq ▸ cofactor_bound hp hs e⟩
  by_contra! gap
  rcases e with _|e
  · omega
  rcases e with _|t
  · have h := single_empty hp hs (by simpa using gap)
    rw [eq,pow_one,h] at hm
    omega
  · have same := strip_square hp hs gap
    rw [←eq] at same
    have whole : n = p ^ 2 * (p ^ t * s) := by rw [eq,pow_add]; ring
    have os := (Nat.odd_mul.mp (whole ▸ odd)).2
    have le := least _ os same.symm
    have big : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    have gt := Nat.mul_lt_mul_of_pos_right big (Nat.mul_pos (pow_pos hp.pos t) hs)
    rw [←whole] at gt
    omega



private lemma middle_pair {x y : ℕ} (hx : 0 < x) :
    (x*y ≤ 2*x^2 ∧ x^2 < 2*(x*y)) ↔ (y ≤ 2*x ∧ x < 2*y) := by
  rw [show 2*x^2=x*(2*x) by ring, show x^2=x*x by ring, show 2*(x*y)=x*(2*y) by ring]
  exact and_congr (Nat.mul_le_mul_left_iff hx) (mul_lt_mul_iff_right₀ hx)


private lemma complement {n d : ℕ} (odd : Odd n) (hd : d ∈ (n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n))) :
    n/d ∈ (n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n)) ∧ n/(n/d)=d ∧ n=d*(n/d) := by
  have hn : 0 < n := by obtain ⟨i,hi⟩ := odd; omega
  obtain ⟨mem,h⟩ := Finset.mem_filter.mp hd
  obtain ⟨c,eq⟩ := (Nat.mem_divisors.mp mem).1
  have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 hn
  have cp : 0 < c := by by_contra! hz; simp [show c=0 by omega] at eq; omega
  have div : n/d=c := by rw [eq,Nat.mul_div_cancel_left _ dp]
  have inv : n/c=d := by rw [eq,Nat.mul_div_cancel _ cp]
  rw [div,inv]
  rw [eq] at h
  obtain ⟨cd,dc⟩ := (middle_pair dp).mp h
  obtain ⟨j,oj⟩ := (Nat.odd_mul.mp (eq ▸ odd)).2
  refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d,by simpa [Nat.mul_comm] using eq⟩,hn.ne'⟩,?_⟩,rfl,eq⟩
  rw [show n=c*d by simpa [Nat.mul_comm] using eq]
  exact (middle_pair cp).mpr ⟨dc.le,by omega⟩

private lemma paired {n : ℕ} {D : Finset ℕ}
    (swap : ∀ d ∈ D, n/d ∈ D ∧ n/(n/d)=d ∧ n/d ≠ d) : Even D.card := by
  let L := D.filter (fun d => d < n/d)
  let R := D.filter (fun d => ¬d < n/d)
  have same : L.card=R.card := by
    apply Finset.card_bij' (fun d _ => n/d) (fun c _ => n/c)
    · intro d hd
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hd
      obtain ⟨m,i,_⟩ := swap _ mem
      exact Finset.mem_filter.mpr ⟨m,by rw [i];omega⟩
    · intro c hc
      obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hc
      obtain ⟨m,i,ne⟩ := swap _ mem
      exact Finset.mem_filter.mpr ⟨m,by rw [i];omega⟩
    · intro d hd
      exact (swap _ (Finset.mem_filter.mp hd).1).2.1
    · intro c hc
      exact (swap _ (Finset.mem_filter.mp hc).1).2.1
  have total : L.card+R.card=D.card := Finset.card_filter_add_card_filter_not _
  exact ⟨L.card,by omega⟩

theorem odd_count_iff_square {n : ℕ} (odd : Odd n) : Odd (midCount n) ↔ IsSquare n := by
  change Odd ((n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n))).card ↔ _
  constructor
  · intro hm
    by_contra nonsquare
    apply (Nat.not_odd_iff_even.mpr (paired (n:=n) (D:=(n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n))) ?_)) hm
    intro d hd
    obtain ⟨mem,fl,prod⟩ := complement odd hd
    refine ⟨mem,fl,?_⟩
    intro eq
    exact nonsquare ⟨d,by simpa only [eq] using prod⟩
  · rintro ⟨s,eq⟩
    have sp : 0 < s := by
      by_contra! h
      simp [show s=0 by omega] at eq
      obtain ⟨j,hj⟩ := odd
      omega
    have center : s ∈ (n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n)) := by
      rw [eq]
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos sp sp).ne'⟩,?_⟩
      exact (middle_pair sp).mpr ⟨by omega,by omega⟩
    have even : Even (((n.divisors.filter (fun d => n ≤ 2*d^2 ∧ d^2 < 2*n))).erase s).card := by
      apply paired (n:=n)
      intro d hd
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
      obtain ⟨fl,back,prod⟩ := complement odd mem
      have distinct : n/d ≠ d := by
        intro h
        rw [h,eq] at prod
        exact ne (by nlinarith [sq_nonneg ((s:ℤ)-(d:ℤ))])
      have off : n/d ≠ s := by
        intro h
        rw [h,eq] at prod
        exact ne (Nat.eq_of_mul_eq_mul_right sp prod.symm)
      exact ⟨Finset.mem_erase.mpr ⟨off,fl⟩,back,distinct⟩
    obtain ⟨u,hu⟩ := even
    have size := Finset.card_erase_add_one center
    exact ⟨u,by omega⟩

-- Divide the divisors of x into bins according to the binary order of d².
-- Dividing all members of one bin by a chosen divisor in that bin and then
-- multiplying by x injects the whole bin into the middle divisors of x².
theorem translated_bound {u v : ℕ} (up : 0 < u) (uv : u ∣ v)
    (ratio₁ : u^2 ≤ v) (ratio₂ : v ≤ 2*u^2) {x h : ℕ} (hx : 0 < x) (top : x ^ 2 ≤ 2 ^ h) :
    x.divisors.card ≤ (h + 1) * midCount (v * x ^ 2) := by
  classical
  let bin (d : ℕ) := Nat.log 2 (d ^ 2)
  let D := (v*x^2).divisors.filter (fun z => v*x^2 ≤ 2*z^2 ∧ z^2 < 2*(v*x^2))
  have vp : 0 < v := lt_of_lt_of_le (pow_pos up 2) ratio₁
  have close {a b : ℕ} (hb : 0 < b) (eq : bin a = bin b) : a ^ 2 < 2 * b ^ 2 := by
    have up := Nat.lt_pow_succ_log_self (b := 2) (by decide) (a ^ 2)
    have low := Nat.pow_log_le_self 2 (pow_ne_zero 2 hb.ne')
    change Nat.log 2 (a ^ 2) = Nat.log 2 (b ^ 2) at eq
    rw [eq,pow_succ 2 (Nat.log 2 (b ^ 2))] at up
    omega
  have bins {d : ℕ} (hd : d ∈ x.divisors) : bin d ∈ Finset.range (h + 1) := by
    have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hx
    have le := Nat.le_of_dvd hx (Nat.mem_divisors.mp hd).1
    have bound := (Nat.pow_log_le_self 2 (pow_ne_zero 2 dp.ne')).trans
      ((Nat.pow_le_pow_left le 2).trans top)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound))
  have fiber (i : ℕ) : (x.divisors.filter (fun d => bin d = i)).card ≤ D.card := by
    let F := x.divisors.filter (fun d => bin d = i)
    by_cases nonempty : F.Nonempty
    · let c := F.min' nonempty
      have hc := F.min'_mem nonempty
      obtain ⟨cd,ci⟩ := Finset.mem_filter.mp hc
      obtain ⟨t,eq⟩ := (Nat.mem_divisors.mp cd).1
      have tp : 0 < t := by by_contra! hz; simp [show t=0 by omega] at eq; omega
      have cp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp cd).1 hx
      apply Finset.card_le_card_of_injOn (s:=F) (fun d => (u*d)*t) ?_ (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left up (Nat.eq_of_mul_eq_mul_right tp hab))
      intro d hd
      obtain ⟨dd,di⟩ := Finset.mem_filter.mp hd
      have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp dd).1 hx
      have cd_le : c ≤ d := F.min'_le d hd
      have low := Nat.mul_le_mul ratio₂ (Nat.pow_le_pow_left cd_le 2)
      have high := Nat.mul_lt_mul_of_pos_left (close cp (di.trans ci.symm)) (pow_pos up 2)
      have cap := Nat.mul_le_mul_right (2*c^2) ratio₁
      have high' : u^2*d^2 < 2*(v*c^2) := by nlinarith only [high,cap]
      have dvd := Nat.mul_dvd_mul (Nat.mem_divisors.mp dd).1 (show t ∣ x from ⟨c,by simpa [Nat.mul_comm] using eq⟩)
      have muldvd := Nat.mul_dvd_mul uv dvd
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by simpa [pow_two,Nat.mul_assoc] using muldvd,
        (Nat.mul_pos vp (pow_pos hx 2)).ne'⟩,?_⟩
      rw [eq]
      constructor
      · nlinarith only [Nat.mul_le_mul_right (t^2) low]
      · nlinarith only [Nat.mul_lt_mul_of_pos_right high' (pow_pos tp 2)]

    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      change F.card ≤ _
      simp [empty]
  calc
    x.divisors.card = ∑ i ∈ Finset.range (h+1), (x.divisors.filter (fun d => bin d = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hd => bins hd)
    _ ≤ ∑ _i ∈ Finset.range (h+1), D.card := Finset.sum_le_sum (fun i _ => fiber i)
    _ = _ := by simp [D,midCount]

private lemma many_primes (r : ℕ) : ∃ c : ℕ, Odd c ∧ r ≤ c.primeFactors.card := by
  induction r with
  | zero => exact ⟨1,by decide,Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨c,oc,hc⟩ := ih
    have cp : 0 < c := by obtain ⟨j,hj⟩ := oc;omega
    obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (c+3)
    have no : p ∉ c.primeFactors := by
      intro mem
      have b := Nat.le_of_dvd cp (Nat.mem_primeFactors.mp mem).2.1
      omega
    refine ⟨p*c,(hp.odd_of_ne_two (by omega)).mul oc,?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero cp.ne',hp.primeFactors]
    simpa [no] using Nat.succ_le_succ hc

private lemma power_divisors_lower {c L : ℕ} (hc : 0 < c) (hL : 0 < L) :
    (L+1) ^ c.primeFactors.card ≤ (c ^ L).divisors.card := by
  rw [Nat.card_divisors (pow_ne_zero _ hc.ne'),Nat.primeFactors_pow _ hL.ne']
  calc
    _ = ∏ _p ∈ c.primeFactors, (L+1) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have pos := prime.factorization_pos_of_dvd hc.ne' (Nat.mem_primeFactors.mp hp).2.1
      have h := Nat.mul_le_mul_left L pos
      simpa [Nat.factorization_pow] using (show L+1 ≤ L*c.factorization p+1 by omega)

private lemma divisors_upper {y h r : ℕ} (hy : 0 < y) (top : y ≤ 2^h)
    (few : y.primeFactors.card ≤ r) : y.divisors.card ≤ (h+1)^r := by
  rw [Nat.card_divisors hy.ne']
  calc
    _ ≤ ∏ _p ∈ y.primeFactors, (h+1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have bound := (Nat.pow_le_pow_left pp.two_le (y.factorization p)).trans
        ((Nat.le_of_dvd hy (Nat.ordProj_dvd y p)).trans top)
      exact Nat.add_le_add_right ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound) _
    _ ≤ _ := by simpa using Nat.pow_le_pow_right (by omega : 0 < h+1) few

-- Both the index and the number of distinct prime factors are unbounded.
theorem translated_support {u v : ℕ} (up : 0 < u) (uv : u ∣ v)
    (ratio₁ : u^2 ≤ v) (ratio₂ : v ≤ 2*u^2) (vo : Odd v) (r B : ℕ) :
    ∃ m x : ℕ, B ≤ m ∧ r < (a m).primeFactors.card ∧ Odd x ∧ m = midCount (v*x^2) := by
  obtain ⟨c,oc,hc⟩ := many_primes (r+3)
  have cp : 0 < c := by obtain ⟨j,hj⟩ := oc;omega
  let L := max B ((2*c+v+1)^(r+2))+1
  let x := c^L
  let h := (2*c+v)*L
  let m := midCount (v*x^2)
  have Lpos : 0 < L := by dsimp [L];omega
  have xp : 0 < x := pow_pos cp L
  have xodd : Odd (x^2) := (oc.pow (n:=L)).pow
  have basic : x^2 ≤ 2^(2*c*L) := by
    dsimp [x]
    calc
      (c^L)^2 ≤ ((2^c)^L)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring
  have vp : 0 < v := lt_of_lt_of_le (pow_pos up 2) ratio₁
  have ceiling : v*x^2 ≤ 2^h := by
    have a := Nat.mul_le_mul (Nat.lt_two_pow_self.le : v ≤ 2^v) basic
    rw [←pow_add] at a
    exact a.trans (Nat.pow_le_pow_right (by decide) (by dsimp [h]; nlinarith [Nat.mul_le_mul_left v Lpos]))
  have count := translated_bound (h:=h) up uv ratio₁ ratio₂ xp (le_trans basic (Nat.pow_le_pow_right (by decide) (by dsimp [h]; nlinarith)))
  have lower := (Nat.pow_le_pow_right (by omega : 0 < L+1) hc).trans (power_divisors_lower cp Lpos)
  have gap : (h+1)^(r+1) < m := by
    by_contra! small
    have cap : h+1 ≤ (2*c+v+1)*(L+1) := by dsimp [h];nlinarith
    have calc₁ : (L+1)^(r+3) ≤ ((2*c+v+1)*(L+1))^(r+2) := calc
      _ ≤ (h+1)*m := lower.trans count
      _ ≤ (h+1)*(h+1)^(r+1) := Nat.mul_le_mul_left _ small
      _ = (h+1)^(r+2) := (pow_succ' (h+1) (r+1)).symm
      _ ≤ _ := Nat.pow_le_pow_left cap _
    rw [pow_succ (L+1) (r+2),mul_pow] at calc₁
    have cancel : L+1 ≤ (2*c+v+1)^(r+2) := Nat.le_of_mul_le_mul_left
      (by simpa only [Nat.mul_comm ((2*c+v+1)^(r+2))] using calc₁) (pow_pos (by omega : 0<L+1) _)
    dsimp [L] at cancel
    omega
  have mem : v*x^2 ∈ {y : ℕ | Odd y ∧ midCount y=m} := ⟨vo.mul xodd,rfl⟩
  have least : a m ≤ v*x^2 := Nat.sInf_le mem
  have spec : Odd (a m) ∧ midCount (a m)=m := Nat.sInf_mem (s:={y : ℕ | Odd y ∧ midCount y=m}) ⟨_,mem⟩
  have yp : 0 < a m := by obtain ⟨j,hj⟩ := spec.1;omega
  have bl : B ≤ L := by dsimp [L];omega
  have lh : L ≤ h := by dsimp [h];nlinarith
  have hh : h+1 ≤ (h+1)^(r+1) := Nat.le_pow (by omega)
  refine ⟨m,x,by omega,?_,oc.pow,rfl⟩
  by_contra! few
  have upper := divisors_upper yp (least.trans ceiling) (show (a m).primeFactors.card ≤ r+1 by omega)
  have sub : midCount (a m) ≤ (a m).divisors.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

theorem odd_indices (r B : ℕ) :
    ∃ m : ℕ, B ≤ m ∧ Odd m ∧ r < (a m).primeFactors.card := by
  obtain ⟨m,x,lb,support,xo,eq⟩ := translated_support (u:=1) (v:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) r B
  have sq : IsSquare (x^2) := ⟨x,pow_two _⟩
  refine ⟨m,lb,?_,support⟩
  rw [eq,one_mul]
  exact (odd_count_iff_square xo.pow).mpr sq

theorem even_indices (r B : ℕ) :
    ∃ m : ℕ, B ≤ m ∧ Even m ∧ r < (a m).primeFactors.card := by
  obtain ⟨m,x,lb,support,xo,eq⟩ := translated_support (u:=3) (v:=15)
    (by decide) (by decide) (by decide) (by decide) (by decide) r B
  refine ⟨m,lb,Nat.not_odd_iff_even.mp ?_,support⟩
  rw [eq, odd_count_iff_square ((by decide : Odd 15).mul xo.pow)]
  rintro ⟨z,hz⟩
  have rem (k : ℕ) : (k*k)%4=0 ∨ (k*k)%4=1 := by
    rw [Nat.mul_mod]
    have a := Nat.mod_lt k (by decide : 0<4)
    interval_cases k%4 <;> decide
  obtain ⟨j,xj⟩ := xo
  have xx : x^2%4=1 := by rw [xj];ring_nf;omega
  have h := congrArg (fun n : ℕ => n%4) hz
  change (15*x^2)%4=(z*z)%4 at h
  rw [Nat.mul_mod 15,xx] at h
  rcases rem z with he|he <;> omega


-- Multiplying a two-prime integer by a prime square introduces at most
-- one new complementary pair. A member of every new pair is a q-power.
theorem two_prime_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (e f : ℕ) :
    midCount (p^(e+2)*q^f) ≤ midCount (p^e*q^f) + 2 := by
  classical
  let n := p^e*q^f
  let N := p^(e+2)*q^f
  let D (x : ℕ) := x.divisors.filter (fun d => x ≤ 2*d^2 ∧ d^2 < 2*x)
  let F := (D N).filter (fun d => ¬p ∣ d)
  have scale : N = p^2*n := by dsimp [N,n];rw [pow_add];ring
  have pos : 0 < n := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have onum : Odd N := op.pow.mul oq.pow
  have ispow {d : ℕ} (hd : d ∈ F) : ∃ j, d=q^j := by
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp hd
    have dvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp mem).1).1
    have cop := (hp.coprime_iff_not_dvd.mpr miss).symm.pow_right (e+2)
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hq).mp (cop.dvd_of_dvd_mul_left dvd)
    exact ⟨j,hj⟩
  have unique : F.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro d hd b hb
    obtain ⟨i,di⟩ := ispow hd
    obtain ⟨j,bj⟩ := ispow hb
    have close {u v : ℕ} (hu : u ∈ F) (hv : v ∈ F) : v < 2*u := by
      have l := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
      by_contra! bad
      have := Nat.mul_le_mul bad bad
      nlinarith
    have apart {a b : ℕ} (lt : a < b) : 2*q^a ≤ q^b := by
      calc
        _ ≤ q*q^a := Nat.mul_le_mul_right _ hq.two_le
        _ = q^(a+1) := (pow_succ' _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right hq.pos lt
    rcases lt_trichotomy i j with h|h|h
    · have bad := close hd hb
      rw [di,bj] at bad
      exact False.elim (bad.not_ge (apart h))
    · simp [di,bj,h]
    · have bad := close hb hd
      rw [di,bj] at bad
      exact False.elim (bad.not_ge (apart h))
  have cover : D N ⊆ ((D n).image (fun a => p*a) ∪ F) ∪ F.image (fun b => N/b) := by
    intro d hd
    obtain ⟨mem,inv,prod⟩ := complement onum hd
    by_cases left : p ∣ d
    · by_cases right : p ∣ N/d
      · obtain ⟨u,eu⟩ := left
        obtain ⟨v,ev⟩ := right
        have eq : n=u*v := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
          calc
            p^2*n = N := scale.symm
            _ = d*(N/d) := prod
            _ = _ := by rw [ev,eu];ring
        have up : 0 < u := by by_contra! z;simp [show u=0 by omega] at eq;omega
        have old := (Finset.mem_filter.mp hd).2
        obtain ⟨le,lt⟩ := (middle_pair (Nat.mul_pos hp.pos up)).mp
          (show (p*u)*(p*v) ≤ 2*(p*u)^2 ∧ (p*u)^2 < 2*((p*u)*(p*v)) by
            rwa [prod,ev,eu] at old)
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨v,eq⟩,pos.ne'⟩,?_⟩,eu.symm⟩
        rw [eq]
        apply (middle_pair up).mpr
        exact ⟨Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_left_comm] using le) hp.pos,
          Nat.lt_of_mul_lt_mul_left (by simpa [Nat.mul_left_comm] using lt : p*u < p*(2*v))⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨N/d,Finset.mem_filter.mpr ⟨mem,right⟩,inv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,left⟩))
  change (D N).card ≤ (D n).card+2
  exact (Finset.card_le_card cover).trans (le_trans (Finset.card_union_le _ _)
    (by have a := Finset.card_union_le ((D n).image (fun a => p*a)) F
        have b := Finset.card_image_le (s:=D n) (f:=fun a => p*a)
        have c := Finset.card_image_le (s:=F) (f:=fun b => N/b)
        omega))

private lemma square_scale {p n : ℕ} (hp : p.Prime) : IsSquare (p^2*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨d,eq⟩
    have dvd : p ∣ d*d := by rw [←eq]; exact ⟨p*n,by ring⟩
    obtain ⟨b,db⟩ := (hp.dvd_mul.mp dvd).elim id id
    refine ⟨b,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) ?_⟩
    rw [eq,db]
    ring
  · rintro ⟨d,rfl⟩
    exact ⟨p*d,by ring⟩

private lemma interpolate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (f m : ℕ) (hm : 0 < m) (e : ℕ) (bound : m ≤ midCount (p^e*q^f))
    (par : Odd m ↔ Odd (midCount (p^e*q^f))) : ∃ i ≤ e, midCount (p^i*q^f)=m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases eq : midCount (p^e*q^f)=m
    · exact ⟨e,le_rfl,eq⟩
    have gap : m+2 ≤ midCount (p^e*q^f) := by simp only [Nat.odd_iff] at par; omega
    have co := cofactor_bound hq (pow_pos hp.pos e) f
    rw [Nat.mul_comm,prime_power_card hp] at co
    match e with
    | 0 | 1 => omega
    | t+2 =>
      have step := two_prime_step hp hq op oq t f
      have scale : p^(t+2)*q^f = p^2*(p^t*q^f) := by rw [pow_add];ring
      have both : Odd (midCount (p^(t+2)*q^f)) ↔ Odd (midCount (p^t*q^f)) := by
        rw [odd_count_iff_square (op.pow.mul oq.pow),odd_count_iff_square (op.pow.mul oq.pow),
          scale,square_scale hp]
      obtain ⟨i,hi,ci⟩ := ih t (by omega) (by omega) (par.trans both)
      exact ⟨i,by omega,ci⟩

private lemma smooth_endpoint {u v : ℕ} (up : 0 < u) (uv : u ∣ v) (lo : u^2 ≤ v)
    (hi : v ≤ 2*u^2) (m : ℕ) (hm : 0 < m) : m ≤ midCount (v*((15:ℕ)^(8*m))^2) := by
  let L := 8*m
  have lb := power_divisors_lower (c:=15) (L:=L) (by decide) (by dsimp [L];omega)
  rw [show (15:ℕ).primeFactors.card=2 by
    rw [show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors,(by decide : Nat.Prime 5).primeFactors];decide] at lb
  have top : ((15:ℕ)^L)^2 ≤ 2^(8*L) := calc
    _ = (15^2)^L := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (2^8)^L := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm
  have count := translated_bound up uv lo hi (pow_pos (by decide : 0 < 15) L) top
  change m ≤ midCount (v*(15^L)^2)
  by_contra! small
  have opp := Nat.mul_le_mul_left (8*L+1) small.le
  have h := lb.trans (count.trans opp)
  dsimp [L] at h
  nlinarith

theorem smooth_realization (m : ℕ) (hm : 0 < m) :
    ∃ i j : ℕ, i ≤ 16*m+1 ∧ j ≤ 16*m+1 ∧ midCount (3^i*5^j)=m := by
  let x := (15:ℕ)^(8*m)
  have xo : Odd x := (by decide : Odd 15).pow
  have split : x^2 = 3^(16*m)*5^(16*m) := by
    calc
      _ = 15^(16*m) := by dsimp [x];rw [←pow_mul];congr 1; omega
      _ = _ := mul_pow 3 5 _
  by_cases om : Odd m
  · have bound := smooth_endpoint (u:=1) (v:=1) (by decide) (by decide) (by decide) (by decide) m hm
    change m ≤ midCount (1*x^2) at bound
    rw [one_mul,split] at bound
    have par : Odd (midCount (3^(16*m)*5^(16*m))) := by
      rw [←split,odd_count_iff_square xo.pow]
      exact ⟨x,pow_two _⟩
    obtain ⟨i,hi,ci⟩ := interpolate (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
      (by decide) (by decide) _ m hm _ bound (iff_of_true om par)
    exact ⟨i,16*m,by omega,by omega,ci⟩
  · have eq : 15*x^2 = 3^(16*m+1)*5^(16*m+1) := by rw [split,pow_succ,pow_succ];ring
    have bound := smooth_endpoint (u:=3) (v:=15) (by decide) (by decide) (by decide) (by decide) m hm
    change m ≤ midCount (15*x^2) at bound
    rw [eq] at bound
    have par : ¬Odd (midCount (3^(16*m+1)*5^(16*m+1))) := by
      rw [←eq,odd_count_iff_square ((by decide : Odd 15).mul xo.pow)]
      rintro ⟨z,hz⟩
      have rem (k : ℕ) : (k*k)%4=0 ∨ (k*k)%4=1 := by
        rw [Nat.mul_mod]
        have a := Nat.mod_lt k (by decide : 0 < 4)
        interval_cases k%4 <;> decide
      obtain ⟨j,xj⟩ := xo
      have xx : x^2%4=1 := by rw [xj];ring_nf;omega
      have h := congrArg (fun n : ℕ => n%4) hz
      change (15*x^2)%4=(z*z)%4 at h
      rw [Nat.mul_mod 15,xx] at h
      rcases rem z with he|he <;> omega
    obtain ⟨i,hi,ci⟩ := interpolate (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
      (by decide) (by decide) _ m hm _ bound (iff_of_false om par)
    exact ⟨i,16*m+1,hi,le_rfl,ci⟩

theorem least_spec {m : ℕ} (hm : 0 < m) :
    Odd (a m) ∧ midCount (a m)=m ∧ a m ≤ 15^(16*m+1) := by
  obtain ⟨i,j,hi,hj,eq⟩ := smooth_realization m hm
  have mem : 3^i*5^j ∈ {y : ℕ | Odd y ∧ midCount y=m} :=
    ⟨(by decide : Odd 3).pow.mul (by decide : Odd 5).pow,eq⟩
  have spec := Nat.sInf_mem (s:={y : ℕ | Odd y ∧ midCount y=m}) ⟨_,mem⟩
  refine ⟨spec.1,spec.2,(Nat.sInf_le mem).trans ?_⟩
  calc
    _ ≤ 3^(16*m+1)*5^(16*m+1) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
      (Nat.pow_le_pow_right (by decide) hj)
    _ = _ := (mul_pow 3 5 _).symm


private lemma base_bound {p q e f c : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : 18 ≤ c)
    (ep : c ≤ e+1) (fq : c ≤ f+1) (upper : p^e*q^f ≤ 15^(16*c+1)) : p*q ≤ 15^17 := by
  have bound : (p*q)^(c-1) ≤ (15^17)^(c-1) := calc
    _ = _ := mul_pow p q _
    _ ≤ p^e*q^f := Nat.mul_le_mul (Nat.pow_le_pow_right hp (by omega))
      (Nat.pow_le_pow_right hq (by omega))
    _ ≤ _ := upper
    _ ≤ 15^(17*(c-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := pow_mul 15 17 (c-1)
  by_contra! bad
  have h := Nat.pow_lt_pow_left bad (show c-1 ≠ 0 by omega)
  omega

-- Compare counts of the same parity, keeping square and nonsquare witnesses
-- separate. Each parity class has arbitrarily late indices with large support.
def H1 : Prop := ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
  3 ≤ (a m).primeFactors.card → ∀ p q e f : ℕ,
  p.Prime → q.Prime → p ≠ q → p*q ≤ 15^17 → Odd (p ^ e * q ^ f) →
  p ^ e * q ^ f ≤ 15^(16*(m+2)+1) →
  midCount (p ^ e * q ^ f) = m + 2 → m + 1 ≤ e → m + 1 ≤ f →
  ∃ y < p ^ e * q ^ f, Odd y ∧ midCount y = m + 2

-- In the remaining case every prime-power cofactor has enough divisors.
-- Every full prime power exceeding twice its cofactor has already been removed.
def H2 : Prop := ∀ i : ℕ, ∃ B : ℕ, ∀ n : ℕ,
  Odd n → 3 ≤ n.primeFactors.card → B ≤ midCount n → n ≤ 15^(16*midCount n+1) →
  (∀ p e s : ℕ, p.Prime → 0 < e → n = p ^ e * s →
    p ^ e ≤ 2 * s ∧ midCount n ≤ s.divisors.card) →
  ¬ Nat.nth Nat.Prime (i + 1) ∣ n →
  ∃ y < n, Odd y ∧ midCount y = midCount n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354385.main := by
  intro h₁ h₂ k
  obtain ⟨b₁,replace⟩ := h₁
  let Good (m : ℕ) := 3 ≤ (a m).primeFactors.card
  have advance (m : ℕ) (hm : max 18 b₁ ≤ m) (previous : Good m) : Good (m+2) := by
    change 3 ≤ (a (m+2)).primeFactors.card
    by_contra! few
    let n := a (m+2)
    obtain ⟨od,cm,cap⟩ := least_spec (m:=m+2) (by omega)
    change Odd n at od
    change midCount n = m+2 at cm
    obtain ⟨p,q,e,f,hp,hq,pq,eq,left,right⟩ := small_support
      (by obtain ⟨t,ht⟩ := od; omega : 0 < n) (by omega : 2 ≤ midCount n) few
    have eqc : midCount (p ^ e * q ^ f) = m+2 := eq ▸ cm
    have bounded : p^e*q^f ≤ 15^(16*(m+2)+1) := eq ▸ cap
    have bases := base_bound hp.pos hq.pos (c:=m+2) (by omega) (by omega) (by omega) bounded
    obtain ⟨y,lt,oy,ey⟩ := replace m (by omega) previous p q e f hp hq pq bases (eq ▸ od) bounded
      eqc (by omega) (by omega)
    have le : n ≤ y := Nat.sInf_le (s:={z : ℕ | Odd z ∧ midCount z = m+2}) ⟨oy,ey⟩
    omega
  have ray (x : ℕ) (hbase : max 18 b₁ ≤ x) (good : Good x) (j : ℕ) : Good (x+2*j) := by
    induction j with
    | zero => simpa using good
    | succ j ih =>
      have step := advance (x+2*j) (by omega) ih
      simpa only [Nat.mul_succ,Nat.add_assoc] using step
  obtain ⟨ev,be,evenEv,manyEv⟩ := even_indices 2 (max 18 b₁)
  obtain ⟨od,bo,oddOd,manyOd⟩ := odd_indices 2 (max 18 b₁)
  let seed := max ev od
  have seed_ge : max 18 b₁ ≤ seed := le_trans be (le_max_left _ _)
  have wide (m : ℕ) (bound : seed ≤ m) : Good m := by
    change max ev od ≤ m at bound
    rcases Nat.even_or_odd m with em|om
    · obtain ⟨t,et⟩ := em
      obtain ⟨j,ej⟩ := evenEv
      have eq : m = ev+2*((m-ev)/2) := by omega
      simpa only [←eq] using ray ev (by omega) manyEv ((m-ev)/2)
    · obtain ⟨t,ot⟩ := om
      obtain ⟨j,oj⟩ := oddOd
      have eq : m = od+2*((m-od)/2) := by omega
      simpa only [←eq] using ray od (by omega) manyOd ((m-od)/2)
  have eventual_prime (i : ℕ) :
      ∃ N : ℕ, ∀ m ≥ N, Nat.nth Nat.Prime (i+1) ∣ a m := by
    obtain ⟨b₂,hlarge⟩ := h₂ i
    refine ⟨max seed b₂,?_⟩
    intro m bound
    by_contra missing
    obtain ⟨od,cm,cap⟩ := least_spec (m:=m) (by omega)
    have least (y : ℕ) (oy : Odd y) (eq : midCount y = midCount (a m)) : a m ≤ y :=
      Nat.sInf_le (s:={z : ℕ | Odd z ∧ midCount z = m}) ⟨oy,eq.trans cm⟩
    have many : 2 ≤ midCount (a m) := by omega
    obtain ⟨y,lt,oy,ey⟩ := hlarge (a m) od (wide m (by omega))
      (by omega) (by rwa [cm]) (fun _ _ _ => minimal_restriction od many least) missing
    exact lt.not_ge (least y oy ey)
  induction k with
  | zero => exact ⟨1,by decide,fun _ _ i hi => by omega⟩
  | succ k ih =>
    obtain ⟨a₀,ha,prev⟩ := ih
    obtain ⟨b,step⟩ := eventual_prime k
    refine ⟨max a₀ b,by omega,?_⟩
    intro m hm i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with less|rfl
    · exact prev m (by omega) i less
    · exact step m (by omega)

end OMA.R_oeis_a354385_R1

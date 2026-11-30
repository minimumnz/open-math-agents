import OMAReductions.R_oeis_a354385_R1
import PrimeWindows

/-! Quantitative bounds for OEIS A354385 from primes between consecutive cubes. -/

namespace MiddleDivisorMinima
open OMA.S_oeis_a354385 OMA.R_oeis_a354385_R1

private lemma exponential_dominates (c d : ℕ) : ∃ J : ℕ, ∀ j ≥ J, c*j^d < 2^j := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)
  have eps : (0:ℝ) < 1/(c+1:ℝ) := by positivity
  obtain ⟨J,bound⟩ := Filter.eventually_atTop.mp (lim.eventually_lt_const eps)
  refine ⟨J,fun j hj => ?_⟩
  have h := bound j hj
  change (j:ℝ)^d/2^j < 1/(c+1:ℝ) at h
  have op := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  have real : (c:ℝ)*j^d < 2^j := by nlinarith only [op,pow_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) d]
  exact_mod_cast real

private lemma prime_chain {B : ℕ} (cubes : CubePrimesFrom B) :
    ∃ A : ℕ, ∃ y p : ℕ → ℕ, Monotone y ∧
      (∀ j, B ≤ y j ∧ 5000 ≤ y j ∧ Odd (y j) ∧ 2^j ≤ (y j).divisors.card ∧
        y j ≤ (A+j)^(3*(j+1))) ∧
      (∀ j, (p j).Prime ∧ Odd (p j) ∧ ¬p j ∣ y j ∧ y (j+1)=p j*y j) := by
  let seed := 2*(B+5000)+1
  let A := seed+1
  have sl : 5000 ≤ seed := by dsimp [seed];omega
  have sb : B ≤ seed := by dsimp [seed];omega
  have sa (j : ℕ) : seed < A+j := (Nat.lt_succ_self seed).trans_le (Nat.le_add_right A j)
  have all (j : ℕ) := cubes (A+j) (sb.trans (sa j).le)
  choose p prime lower upper using all
  have growing : StrictMono p := strictMono_nat_of_lt_succ (fun j => by
    have lo := lower (j+1)
    have hi := upper j
    rw [←Nat.add_assoc] at lo
    omega)
  have pbig (j : ℕ) : seed < p j := calc
    seed < A+j := sa j
    _ ≤ (A+j)^3 := Nat.le_pow (by decide)
    _ < p j := lower j
  let y (j : ℕ) := seed * ∏ i ∈ Finset.range j, p i
  have start : y 0=seed := by simp [y]
  have step (j : ℕ) : y (j+1)=p j*y j := by simp only [y,Finset.prod_range_succ];ring
  have mono : Monotone y := monotone_nat_of_le_succ (fun j => by
    rw [step j];exact Nat.le_mul_of_pos_left _ (prime j).pos)
  have positive (j : ℕ) : seed ≤ y j := start ▸ mono (Nat.zero_le j)
  have oddp (j : ℕ) : Odd (p j) := (prime j).odd_of_ne_two (by have := pbig j;omega)
  have fresh (j k : ℕ) (jk : j ≤ k) : ¬p k ∣ y j := by
    induction j with
    | zero => rw [start];exact fun h => (pbig k).not_ge (Nat.le_of_dvd (by omega) h)
    | succ j ih =>
      rw [step]
      intro bad
      rcases (prime k).dvd_mul.mp bad with hs|hs
      · exact (growing (show j < k by omega)).not_ge (Nat.le_of_dvd (prime j).pos hs)
      · exact ih (by omega) hs
  have many (j : ℕ) : 2^j ≤ (y j).divisors.card := by
    induction j with
    | zero =>
      rw [start,pow_zero]
      exact Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
    | succ j ih =>
      have cop := (prime j).coprime_iff_not_dvd.mpr (fresh j j le_rfl)
      rw [step,cop.card_divisors_mul,(prime j).divisors]
      have two : ({1,p j} : Finset ℕ).card=2 := by
        rw [Finset.card_insert_of_notMem (by simpa using (prime j).ne_one.symm),Finset.card_singleton]
      rw [two,pow_succ']
      omega
  have odd (j : ℕ) : Odd (y j) := by
    induction j with
    | zero => rw [start];exact ⟨B+5000,rfl⟩
    | succ j ih => rw [step];exact (oddp j).mul ih
  refine ⟨A,y,p,mono,fun j => ⟨sb.trans (positive j),sl.trans (positive j),odd j,many j,?_⟩,
    fun j => ⟨prime j,oddp j,fresh j j le_rfl,step j⟩⟩
  have prod : (∏ i ∈ Finset.range j, p i) ≤ ((A+j)^3)^j := by
    calc
      _ ≤ ∏ _i ∈ Finset.range j, (A+j)^3 := by
        apply Finset.prod_le_prod'
        intro i hi
        have bound := Finset.mem_range.mp hi
        exact (upper i).le.trans (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by simp
  have sy : seed ≤ (A+j)^3 := (sa j).le.trans (Nat.le_pow (by decide))
  calc
    y j ≤ (A+j)^3*((A+j)^3)^j := Nat.mul_le_mul sy prod
    _ = _ := by rw [←pow_succ',←pow_mul]


/-- A natural-number upper bound of order log(m) log(log(m)) for the logarithm
of the least representative, assuming primes between sufficiently large cubes. -/
theorem small_representatives {B : ℕ} (cubes : CubePrimesFrom B) :
    ∃ M : ℕ, ∀ m ≥ M, a m ≤ (3*(Nat.log 2 m+1))^(936*(Nat.log 2 m+1)) := by
  classical
  obtain ⟨A,y,p,mono,spec,step⟩ := prime_chain cubes
  obtain ⟨T,dom⟩ := exponential_dominates 55 2
  let C (i : ℕ) := midCount ((y i)^2)
  refine ⟨max (C 0+1) (2^(max A T)),?_⟩
  intro m large
  have ml : 2^(max A T) ≤ m := (le_max_right _ _).trans large
  have loglo := Nat.le_log_of_pow_le (by decide : 1 < 2) ml
  let R := Nat.log 2 m+1
  let j := 2*R
  have ar : A ≤ R := by dsimp only [R];omega
  have tr : T ≤ R := by dsimp only [R];omega
  have rp : 0 < R := by dsimp only [R];omega
  have mcap : m ≤ 2^R := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have grow : y j ≤ (3*R)^(9*R) := calc
    _ ≤ (A+j)^(3*(j+1)) := (spec j).2.2.2.2
    _ ≤ (3*R)^(3*(j+1)) := Nat.pow_le_pow_left (by dsimp only [j];omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp only [j];omega)
  have expSize : (y j)^2 ≤ 2^(54*R^2) := calc
    _ ≤ ((3*R)^(9*R))^2 := Nat.pow_le_pow_left grow 2
    _ ≤ ((2^(3*R))^(9*R))^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (3*R).lt_two_pow_self.le _) _
    _ = _ := by rw [←pow_mul,←pow_mul];congr 1;ring
  have yp (i : ℕ) : 0 < y i := by have := (spec i).2.1;omega
  have count := translated_bound (u:=1) (v:=1) (by decide) (by decide) (by decide) (by decide)
    (yp j) expSize
  simp only [one_mul] at count
  have wide : 54*R^2+1 ≤ 2^R := by have := dom R tr;omega
  have lower : 2^R*2^R ≤ 2^R*C j := calc
    _ = 2^j := by rw [←pow_add];congr 1;dsimp only [j];omega
    _ ≤ (y j).divisors.card := (spec j).2.2.2.1
    _ ≤ (54*R^2+1)*C j := count
    _ ≤ _ := Nat.mul_le_mul_right _ wide
  have hit : m ≤ C j := mcap.trans (Nat.le_of_mul_le_mul_left lower (by positivity))
  have existsHit : ∃ i, m ≤ C i := ⟨j,hit⟩
  have witness : ∃ n : ℕ, Odd n ∧ midCount n=m ∧ n ≤ ((y j)^2)^52 := by
    rcases Nat.even_or_odd m with ⟨v,hv⟩|om
    · obtain ⟨n,on,eq,cap⟩ := realize_even cubes (spec j).1 (spec j).2.1 (spec j).2.2.1
        (b:=v) (by change v ≤ C j;omega)
      exact ⟨n,on,by omega,cap⟩
    · let ix := Nat.find existsHit
      have atHit : m ≤ C ix := Nat.find_spec existsHit
      have ixj : ix ≤ j := Nat.find_min' existsHit hit
      have zero : ix ≠ 0 := by intro h;rw [h] at atHit;omega
      obtain ⟨i,ii⟩ : ∃ i, ix=i+1 := ⟨ix-1,by omega⟩
      have prev : C i < m := Nat.lt_of_not_ge (Nat.find_min existsHit (show i < ix by omega))
      obtain ⟨prime,odd,miss,succ⟩ := step i
      have fresh : ¬p i ∣ (y i)^2 := fun h => miss (prime.dvd_of_dvd_pow h)
      have peak : m ≤ midCount ((p i)^2*(y i)^2) := by
        rw [ii] at atHit
        simpa only [C,succ,mul_pow] using atHit
      have oc := (odd_count_iff_square ((spec i).2.2.1.pow (n:=2))).mpr ⟨y i,pow_two _⟩
      obtain ⟨n,on,_,eq,cap⟩ := realize_odd_jump cubes (spec i).1 (spec i).2.1
        (spec i).2.2.1 prime odd fresh om prev.le peak oc
      exact ⟨n,on,eq,cap.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (mono (show i ≤ j by omega)) 2) 52)⟩
  obtain ⟨n,on,eq,cap⟩ := witness
  have least : a m ≤ n := Nat.sInf_le (s:={v : ℕ | Odd v ∧ midCount v=m}) ⟨on,eq⟩
  calc
    a m ≤ ((y j)^2)^52 := least.trans cap
    _ ≤ (((3*R)^(9*R))^2)^52 := Nat.pow_le_pow_left (Nat.pow_le_pow_left grow 2) 52
    _ = _ := by rw [←pow_mul,←pow_mul];congr 1;dsimp only [R];ring


private lemma divisor_support {n m h R : ℕ} (np : 0 < n) (rp : 8 ≤ R) (hp : 0 < h)
    (ml : 2^(R-1) ≤ m) (md : m ≤ n.divisors.card) (upper : n ≤ 2^(3000*h*R))
    (exps : 3000*h*R+1 ≤ 2^(4*h)) (mass : 16*h*2^h ≤ R) :
    R ≤ 64*n.primeFactors.card ∧ n.primeFactors.card ≤ 3001*R ∧
    h*R ≤ 64*Nat.log 2 n ∧ Nat.log 2 n ≤ 3000*h*R := by
  classical
  let small := n.primeFactors.filter (fun p => p < 2^h)
  let large := n.primeFactors.filter (fun p => ¬p < 2^h)
  let e (p : ℕ) := n.factorization p
  let E := ∑ p ∈ large, e p
  let D := ∑ p ∈ large, e p/16384
  have split (f : ℕ → ℕ) : (∏ p ∈ small, f p)*(∏ p ∈ large, f p) = ∏ p ∈ n.primeFactors, f p :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have splitCard : small.card+large.card=n.primeFactors.card := Finset.card_filter_add_card_filter_not _
  have sc : small.card ≤ 2^h := calc
    _ ≤ (Finset.range (2^h)).card := Finset.card_le_card (fun p mem => Finset.mem_range.mpr (Finset.mem_filter.mp mem).2)
    _ = _ := Finset.card_range _
  have prim {p : ℕ} (mem : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors mem
  have factorPos {p : ℕ} (mem : p ∈ n.primeFactors) : 0 < e p :=
    (prim mem).factorization_pos_of_dvd np.ne' (Nat.mem_primeFactors.mp mem).2.1
  have prodLower : 2^(h*E) ≤ n := calc
    _ = ∏ p ∈ large, (2^h)^(e p) := by rw [Finset.prod_pow_eq_pow_sum,←pow_mul]
    _ ≤ ∏ p ∈ large, p^(e p) := Finset.prod_le_prod' (fun p mem =>
      Nat.pow_le_pow_left (Nat.le_of_not_gt (Finset.mem_filter.mp mem).2) _)
    _ ≤ (∏ p ∈ small, p^(e p))*(∏ p ∈ large, p^(e p)) := Nat.le_mul_of_pos_left _ <|
      Finset.prod_pos (fun p mem => pow_pos (prim (Finset.mem_filter.mp mem).1).pos _)
    _ = n := (split _).trans (Nat.prod_factorization_pow_eq_self np.ne')
  have expTotal : E ≤ 3000*R := Nat.le_of_mul_le_mul_left (by
    calc h*E ≤ 3000*h*R := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (prodLower.trans upper)
         _ = h*(3000*R) := by ring) hp
  have lc : large.card ≤ E := calc
    _ = ∑ _p ∈ large, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun p mem => factorPos (Finset.mem_filter.mp mem).1)
  have divTotal : 16384*D ≤ E := by
    dsimp only [D,E]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => by omega)
  have little : (∏ p ∈ small, (e p+1)) ≤ 2^(4*h*small.card) := calc
    _ ≤ ∏ _p ∈ small, 2^(4*h) := by
      apply Finset.prod_le_prod'
      intro p mem
      have pp := prim (Finset.mem_filter.mp mem).1
      have g := (Nat.pow_le_pow_left pp.two_le (e p)).trans
        ((Nat.le_of_dvd np (Nat.ordProj_dvd n p)).trans upper)
      exact (Nat.add_le_add_right ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp g) 1).trans exps
    _ = _ := by simp [pow_mul]
  have big : (∏ p ∈ large, (e p+1)) ≤ 2^(14*large.card+D) := calc
    _ ≤ ∏ p ∈ large, 2^(14+e p/16384) := by
      apply Finset.prod_le_prod'
      intro p _
      have ecap : e p+1 ≤ 16384*(e p/16384+1) := by omega
      have t := (e p/16384).lt_two_pow_self
      rw [pow_add]
      exact ecap.trans (Nat.mul_le_mul_left _ t)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib];simp [D,Nat.mul_comm]
  have global : R-1 ≤ 4*h*small.card+(14*large.card+D) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2^(R-1) ≤ n.divisors.card := ml.trans md
      _ = (∏ p ∈ small, (e p+1))*(∏ p ∈ large, (e p+1)) := (Nat.card_divisors np.ne').trans (split _).symm
      _ ≤ _ := (Nat.mul_le_mul little big).trans_eq (pow_add _ _ _).symm
  have ms : 16*h*small.card ≤ R := (Nat.mul_le_mul_left (16*h) sc).trans mass
  have smallBudget : 4*(4*h*small.card) ≤ R := by simpa only [←Nat.mul_assoc] using ms
  have needed : R ≤ 64*large.card := by omega
  have msc : 2^h ≤ R := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hp)).trans mass
  have ln := Nat.le_log_of_pow_le (by decide : 1 < 2) prodLower
  have lx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_log_le_self 2 np.ne').trans upper)
  refine ⟨by omega,by omega,?_,lx⟩
  calc h*R ≤ h*(64*large.card) := Nat.mul_le_mul_left _ needed
       _ = 64*(h*large.card) := by ring
       _ ≤ 64*(h*E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left h lc)
       _ ≤ _ := Nat.mul_le_mul_left _ ln

/-- Quantitative orders of growth. Here R is one plus the binary logarithm of
m, rounded down, and h is half the binary logarithm of R, rounded down. -/
theorem quantitative_growth {B : ℕ} (cubes : CubePrimesFrom B) :
    ∃ N : ℕ, ∀ m ≥ N, let R := Nat.log 2 m+1; let h := Nat.log 2 R / 2
      R ≤ 64*(a m).primeFactors.card ∧ (a m).primeFactors.card ≤ 3001*R ∧
      h*R ≤ 64*Nat.log 2 (a m) ∧ Nat.log 2 (a m) ≤ 3000*h*R := by
  obtain ⟨M,size⟩ := small_representatives cubes
  obtain ⟨T,dom⟩ := exponential_dominates 13000 1
  let L := 2^(2*(T+8))
  refine ⟨max M (2^L),?_⟩
  intro m bound
  let R := Nat.log 2 m+1
  let h := Nat.log 2 R/2
  change R ≤ 64*(a m).primeFactors.card ∧ (a m).primeFactors.card ≤ 3001*R ∧
    h*R ≤ 64*Nat.log 2 (a m) ∧ Nat.log 2 (a m) ≤ 3000*h*R
  have mpos : 0 < m := (pow_pos (by decide : 0 < 2) L).trans_le (le_trans (le_max_right _ _) bound)
  have lp : L ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (le_trans (le_max_right _ _) bound)
  have rp : 0 < R := Nat.succ_pos _
  have lg := Nat.le_log_of_pow_le (b:=2) (x:=2*(T+8)) (y:=R) (by decide) (lp.trans (Nat.le_succ _))
  have hh : T+8 ≤ h := by dsimp only [h];omega
  have ll : 2^(2*h) ≤ R := Nat.pow_le_of_le_log rp.ne' (by dsimp only [h];omega)
  have rr : R ≤ 4*2^(2*h) := calc
    _ ≤ 2^(Nat.log 2 R+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
    _ ≤ 2^(2*h+2) := Nat.pow_le_pow_right (by decide) (by dsimp only [h];omega)
    _ = _ := by rw [pow_add];ring
  have big : 13000*h < 2^h := by simpa only [pow_one] using dom h (by omega)
  have pow2 : 2^h*2^h=2^(2*h) := by rw [←pow_add];congr 1;omega
  have mass : 16*h*2^h ≤ R :=
    (Nat.mul_le_mul_right (2^h) (show 16*h ≤ 2^h by omega)).trans (pow2 ▸ ll)
  have lim : 3000*h*R+1 ≤ 2^(4*h) := by
    have a := Nat.mul_le_mul_right (2^(2*h)) (show 12000*h+1 ≤ 2^h by omega)
    have b := Nat.mul_le_mul_left (3000*h) rr
    have d : 2^h*2^(2*h) ≤ 2^(4*h) := by
      rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
    have pos := pow_pos (by decide : 0 < 2) (2*h)
    nlinarith only [a,b,d,pos]
  have boundBase : 3*R ≤ 2^(2*h+4) := by rw [pow_add];omega
  have upper : a m ≤ 2^(3000*h*R) := calc
    _ ≤ (3*R)^(936*R) := size m (by omega)
    _ ≤ (2^(2*h+4))^(936*R) := Nat.pow_le_pow_left boundBase _
    _ = 2^((2*h+4)*(936*R)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have a := Nat.mul_le_mul_right R (show (2*h+4)*936 ≤ 3000*h by omega)
      simpa only [Nat.mul_assoc] using a)
  obtain ⟨odd,cm,_⟩ := least_spec mpos
  have np : 0 < a m := by obtain ⟨v,hv⟩ := odd;omega
  have sub : midCount (a m) ≤ (a m).divisors.card := Finset.card_le_card (Finset.filter_subset _ _)
  have md : m ≤ (a m).divisors.card := cm.ge.trans sub
  have R8 : 8 ≤ R := by
    have e := (Nat.pow_le_pow_right (n:=2) (by decide) (show 3 ≤ 2*h by omega)).trans ll
    exact e
  exact divisor_support np R8 (by omega) (by simpa only [R,Nat.add_sub_cancel] using Nat.pow_log_le_self 2 mpos.ne') md upper lim mass

end MiddleDivisorMinima

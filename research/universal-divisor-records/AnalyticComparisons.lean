import OMAStatements.S_oeis_a095849

-- Analytic comparisons for the 74 universal divisor records.

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849
open ArithmeticFunction
open scoped zeta

private noncomputable def realPower (k : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n=0 then 0 else (n:ℝ)^k,by simp⟩

private theorem power_mult (k : ℝ) : (realPower k).IsMultiplicative := by
  refine ⟨by simp [realPower],?_⟩
  intro a b _
  by_cases ha : a=0
  · simp [ha]
  by_cases hb : b=0
  · simp [hb]
  simp [realPower,ha,hb,Real.mul_rpow]

private noncomputable def sigmaAF (k : ℝ) : ArithmeticFunction ℝ := realPower k * (ζ:ArithmeticFunction ℝ)

private theorem sigma_eq (k : ℝ) (n : ℕ) : sigmaAF k n=sigmaR k n := by
  rw [sigmaAF,coe_mul_zeta_apply,sigmaR]
  exact Finset.sum_congr rfl (fun d hd => by simp [realPower,(Nat.pos_of_mem_divisors hd).ne'])

theorem euler_product (k : ℝ) {n : ℕ} (hn : n≠0) :
    sigmaR k n = ∏ p∈n.primeFactors, ∑ i∈Finset.range (n.factorization p+1), ((p:ℝ)^k)^i := by
  rw [← sigma_eq]
  have hf : (sigmaAF k).IsMultiplicative := (power_mult k).mul isMultiplicative_zeta.natCast
  rw [hf.multiplicative_factorization _ hn]
  apply Finset.prod_congr n.support_factorization
  intro p hp
  dsimp only
  rw [sigma_eq,sigmaR,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm (i:ℝ) k,Real.rpow_mul_natCast (by positivity)]

noncomputable def geom (x : ℝ) (e : ℕ) := ∑ i∈Finset.range (e+1),x^i

theorem sigma_mul (k : ℝ) {a b : ℕ} (h : a.Coprime b) :
    sigmaR k (a*b)=sigmaR k a*sigmaR k b := by
  simp only [← sigma_eq]
  exact ((power_mult k).mul isMultiplicative_zeta.natCast).map_mul_of_coprime h

theorem sigma_prime (k : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaR k (p^e)=geom ((p:ℝ)^k) e := by
  rw [sigmaR,Nat.sum_divisors_prime_pow hp,geom]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm (i:ℝ) k,Real.rpow_mul_natCast (by positivity)]

theorem geom_swap {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (a k : ℕ) :
    geom x a*geom y (a+k) ≤ geom x (a+k)*geom y a := by
  have hx := hy.trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have last (z : ℝ) : geom z (a+(k+1))=geom z (a+k)+z^(a+k+1) := by
      simp only [geom,Nat.add_succ,Finset.sum_range_succ]
    have hterm : geom x a*y^(a+k+1) ≤ x^(a+k+1)*geom y a := by
      unfold geom
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have le : i ≤ a+k+1 := by have := Finset.mem_range.mp hi; omega
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
      rw [hr,pow_add,pow_add]
      calc
        _ = (x^i*y^i)*y^r := by ring
        _ ≤ (x^i*y^i)*x^r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy r) (by positivity)
        _ = _ := by ring
    rw [last,last,mul_add,add_mul]
    exact add_le_add ih hterm

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def Canonical (n : ℕ) : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  n.factorization q ≤ n.factorization p

private theorem twoFactors {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hpq : p<q) :
    ∃ r : ℕ, 0 < r ∧ r.Coprime p ∧ r.Coprime q ∧
      n=r*p^(n.factorization p)*q^(n.factorization q) := by
  let b := n.factorization q
  let s := n / q^b
  have hs : s*q^b=n := Nat.div_mul_cancel ((hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
  have hspos : 0 < s := Nat.pos_of_mul_pos_right (by simpa only [hs] using hn : 0 < s*q^b)
  have hsq : s.Coprime q := (Nat.coprime_ordCompl hq hn.ne').symm
  have he : s.factorization p=n.factorization p := by
    conv_rhs => rw [← hs]
    rw [Nat.factorization_mul hspos.ne' (pow_pos hq.pos _).ne',Finsupp.add_apply,hq.factorization_pow]
    simp [hpq.ne]
  let a := s.factorization p
  let r := s / p^a
  have hr : r*p^a=s := Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization hspos.ne').mpr le_rfl)
  have hrp : r.Coprime p := (Nat.coprime_ordCompl hp hspos.ne').symm
  have hrq : r.Coprime q := hsq.coprime_dvd_left (hr ▸ dvd_mul_right r (p^a))
  have hrpos : 0 < r := Nat.pos_of_mul_pos_right (by simpa only [hr] using hspos : 0 < r*p^a)
  refine ⟨r,hrpos,hrp,hrq,?_⟩
  rw [← he]
  exact (by rw [← hs,← hr] : n=r*p^a*q^b)

theorem improve {n p q : ℕ} {t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hinv : n.factorization p < n.factorization q) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ sigmaR (-t) n ≤ sigmaR (-t) m := by
  obtain ⟨r,hr,hrp,hrq,he⟩ := twoFactors hn hp hq hpq
  let a := n.factorization p
  let b := n.factorization q
  have hrel : a < b := hinv
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hrel.le
  have hkpos : k≠0 := by omega
  have pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  refine ⟨r*p^b*q^a,Nat.mul_pos (Nat.mul_pos hr (pow_pos hp.pos _)) (pow_pos hq.pos _),?_,?_⟩
  · conv_rhs => rw [he]
    change r*p^b*q^a < r*p^a*q^b
    rw [hk,pow_add,pow_add]
    have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq hkpos)
      (Nat.mul_pos (Nat.mul_pos hr (pow_pos hp.pos a)) (pow_pos hq.pos a))
    convert h using 1 <;> ring
  · have f (i j : ℕ) : sigmaR (-t) (r*p^i*q^j)=
        sigmaR (-t) r*(geom ((p:ℝ)^(-t)) i*geom ((q:ℝ)^(-t)) j) := by
      rw [sigma_mul _ ((hrq.mul_left (pq.pow_left i)).pow_right j),sigma_mul _ (hrp.pow_right i),
        sigma_prime _ hp,sigma_prime _ hq,mul_assoc]
    conv_lhs => rw [he]
    change sigmaR (-t) (r*p^a*q^b) ≤ sigmaR (-t) (r*p^b*q^a)
    rw [f,f,hk]
    apply mul_le_mul_of_nonneg_left (geom_swap (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp.pos) (by exact_mod_cast hpq.le) (by linarith)) a k)
    exact Finset.sum_nonneg fun d _ => Real.rpow_nonneg (by positivity) _

theorem canonical_competitor (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ Canonical m ∧ sigmaR (-t) n ≤ sigmaR (-t) m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Canonical n
    · exact ⟨n,hn,le_rfl,h,le_rfl⟩
    simp only [Canonical,not_forall,not_le] at h
    obtain ⟨p,q,hp,hq,hpq,hinv⟩ := h
    obtain ⟨m,hm,hlt,hs⟩ := improve hn ht hp hq hpq hinv
    obtain ⟨w,hw,hwle,hwc,hws⟩ := ih m hlt hm
    exact ⟨w,hw,hwle.trans hlt.le,hwc,hs.trans hws⟩

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

noncomputable def g (t u : ℝ) := log (1-exp (-(t*exp u)))
noncomputable def weight (t u : ℝ) := (t*exp u)/(exp (t*exp u)-1)

theorem weight_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < weight t u := by
  exact div_pos (mul_pos ht (exp_pos _)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht (exp_pos _))))

theorem weight_anti {t : ℝ} (ht : 0 < t) : Antitone (weight t) := by
  intro x y h
  let a := t*exp x
  let b := t*exp y
  have ha : 0 < a := mul_pos ht (exp_pos _)
  have hb : 0 < b := mul_pos ht (exp_pos _)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) ht.le
  have hs := convexOn_exp.monotoneOn_slope_gt (Set.mem_univ (0:ℝ))
    (show a ∈ {y ∈ Set.univ | 0 < y} from ⟨Set.mem_univ _,ha⟩)
    (show b ∈ {y ∈ Set.univ | 0 < y} from ⟨Set.mem_univ _,hb⟩) hab
  rw [slope_def_field,slope_def_field,exp_zero,sub_zero,sub_zero] at hs
  change b/(exp b-1) ≤ a/(exp a-1)
  rw [div_le_div_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hb)) (sub_pos.mpr (one_lt_exp_iff.mpr ha))]
  simpa [mul_comm] using (div_le_div_iff₀ ha hb).mp hs

theorem g_deriv {t : ℝ} (ht : 0 < t) (u : ℝ) : HasDerivAt (g t) (weight t u) u := by
  have hw := mul_pos ht (exp_pos u)
  have hpos : 0 < 1-exp (-(t*exp u)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he₁ := ((Real.hasDerivAt_exp u).const_mul t).neg.exp
  have h := (he₁.const_sub 1).log hpos.ne'
  have hd : HasDerivAt (g t) (-(exp (-(t*exp u)) * -(t*exp u))/(1-exp (-(t*exp u)))) u := h
  apply hd.congr_deriv
  symm
  unfold weight
  rw [Real.exp_neg]
  have he := exp_pos (t*exp u)
  have hx := (Real.one_lt_exp_iff.mpr hw).ne'
  field_simp

theorem g_tangent {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    weight t x*(x-y) ≤ g t x-g t y := by
  have cont : Continuous (g t) := continuous_iff_continuousAt.mpr (fun u => (g_deriv ht u).continuousAt)
  have mv (a b : ℝ) (h : a < b) := exists_hasDerivAt_eq_slope (g t) (weight t) h cont.continuousOn (fun u _ => g_deriv ht u)
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨u,hu,he⟩ := mv x y h
    have hw := mul_le_mul_of_nonneg_right (weight_anti ht hu.1.le) (sub_nonneg.mpr h.le)
    rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')] at hw
    linarith
  · simp
  · obtain ⟨u,hu,he⟩ := mv y x h
    have hw := mul_le_mul_of_nonneg_right (weight_anti ht hu.2.le) (sub_nonneg.mpr h.le)
    simpa only [he,div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')] using hw

private theorem abel (w d : ℕ → ℝ) (k : ℕ) (hw : ∀ i < k,w (i+1) ≤ w i)
    (hp : ∀ i ≤ k,0 ≤ ∑ j∈Finset.range i,d j) :
    w k*(∑ j∈Finset.range k,d j) ≤ ∑ j∈Finset.range k,w j*d j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (fun i hi => hw i (by omega)) (fun i hi => hp i (by omega))
    have h₂ := mul_le_mul_of_nonneg_right (hw k (by omega)) (hp _ (by omega) : 0 ≤ ∑ j∈Finset.range (k+1),d j)
    rw [Finset.sum_range_succ,mul_add,mul_add] at h₂
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add]
    exact h₂.trans (add_le_add_left h₁ _)

theorem prefix_dominates {t : ℝ} (ht : 0 < t) (x y : ℕ → ℝ) (k : ℕ)
    (hx : ∀ i < k,x i ≤ x (i+1))
    (hp : ∀ i ≤ k,0 ≤ ∑ j∈Finset.range i,(x j-y j))
    (hs : 0 < ∑ j∈Finset.range k,(x j-y j)) :
    (∑ j∈Finset.range k,g t (y j)) < ∑ j∈Finset.range k,g t (x j) := by
  have h := abel (fun i => weight t (x i)) (fun i => x i-y i) k
    (fun i hi => weight_anti ht (hx i hi)) hp
  have h' := (mul_pos (weight_pos ht _) hs).trans_le h
  have hg := Finset.sum_le_sum (s:=Finset.range k) (fun i _ => g_tangent ht (x i) (y i))
  simpa only [Finset.sum_sub_distrib,sub_pos] using h'.trans_le hg

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849 Real

noncomputable def entry (p e : ℕ) := log (((e:ℝ)+1)*log p)

theorem entry_eq {p : ℕ} (hp : 1 < p) (e : ℕ) :
    entry p e=log (log ((p:ℝ)^(e+1))) := by
  rw [entry,Real.log_pow]
  push_cast
  rfl

theorem g_entry {p : ℕ} (hp : 1 < p) (t : ℝ) (e : ℕ) :
    g t (entry p e)=log (1-((p:ℝ)^(-t))^(e+1)) := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast zero_lt_one.trans hp
  have hlog := log_pos (by exact_mod_cast hp : 1 < (p:ℝ))
  unfold g entry
  rw [exp_log (mul_pos (by positivity) hlog),← Real.rpow_mul_natCast hpos.le,Real.rpow_def_of_pos hpos]
  push_cast
  congr 3 <;> ring

theorem geom_pos {z : ℝ} (hz : 0 ≤ z) (e : ℕ) : 0 < geom z e := by
  unfold geom
  exact Finset.sum_pos' (fun i _ => pow_nonneg hz i) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by simp⟩

theorem geom_log {p : ℕ} (hp : 1 < p) {t : ℝ} (ht : 0 < t) (e : ℕ) :
    log (geom ((p:ℝ)^(-t)) e)=g t (entry p e)-g t (entry p 0) := by
  let z := (p:ℝ)^(-t)
  have hz : 0 < z := Real.rpow_pos_of_pos (by exact_mod_cast zero_lt_one.trans hp) _
  have h1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_neg_of_pos ht)
  rw [g_entry hp,g_entry hp]
  change log (geom z e) = log (1-z^(e+1))-log (1-z^(0+1))
  simp only [Nat.zero_add,pow_one]
  apply eq_sub_iff_add_eq.mpr
  rw [← Real.log_mul (geom_pos hz.le e).ne' (sub_pos.mpr h1).ne',geom,geom_sum_mul_neg]

theorem log_product (P : Finset ℕ) (pPrime : ∀ p∈P,p.Prime) (e : ℕ → ℕ) {t : ℝ} (ht : 0 < t) :
    log (∏ p∈P,geom ((p:ℝ)^(-t)) (e p)) =
      (∑ p∈P,g t (entry p (e p)))-(∑ p∈P,g t (entry p 0)) := by
  rw [← Finset.sum_sub_distrib,Real.log_prod]
  · exact Finset.sum_congr rfl fun p hp => geom_log (pPrime p hp).one_lt ht _
  · intro p _
    exact (geom_pos (Real.rpow_nonneg (by positivity) _) _).ne'

theorem compare_geoms (P : Finset ℕ) (pPrime : ∀ p∈P,p.Prime) (a b : ℕ → ℕ)
    {t : ℝ} (ht : 0 < t) (h : (∑ p∈P,g t (entry p (b p))) < ∑ p∈P,g t (entry p (a p))) :
    (∏ p∈P,geom ((p:ℝ)^(-t)) (b p)) < ∏ p∈P,geom ((p:ℝ)^(-t)) (a p) := by
  have hpos (e : ℕ → ℕ) : 0 < ∏ p∈P,geom ((p:ℝ)^(-t)) (e p) :=
    Finset.prod_pos fun p _ => geom_pos (Real.rpow_nonneg (by positivity) _) _
  apply (Real.log_lt_log_iff (hpos _) (hpos _)).mp
  rw [log_product P pPrime b ht, log_product P pPrime a ht]
  linarith

theorem sufficient_canonical {n : ℕ} {t : ℝ} (ht : 0 < t)
    (h : ∀ m : ℕ,0 < m → m < n → Canonical m → sigmaR (-t) m < sigmaR (-t) n) :
    ∀ m : ℕ,0 < m → m < n → sigmaR (-t) m < sigmaR (-t) n := by
  intro m hm hmn
  obtain ⟨r,hr,hrm,hrc,hs⟩ := canonical_competitor m hm ht.le
  exact hs.trans_lt (h r hr (hrm.trans_lt hmn) hrc)

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

noncomputable def horner (z : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::xs => (a:ℝ)+z*horner z xs

def subtractCoeffs : List ℤ → List ℤ → List ℤ
  | [],ys => ys.map (-·)
  | xs,[] => xs
  | a::xs,b::ys => (a-b)::subtractCoeffs xs ys

private theorem neg_eval (z : ℝ) (xs : List ℤ) : horner z (xs.map (-·)) = -(horner z xs) := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih => simp [horner,ih]; ring

theorem subtract_eval (z : ℝ) (xs ys : List ℤ) :
    horner z (subtractCoeffs xs ys)=horner z xs-horner z ys := by
  induction xs generalizing ys with
  | nil => simp [subtractCoeffs,neg_eval,horner]
  | cons x xs ih =>
    cases ys with
    | nil => simp [subtractCoeffs,horner]
    | cons y ys => simp only [subtractCoeffs,horner,Int.cast_sub,ih]; ring

private theorem shift_eval (z : ℝ) (k : ℕ) (xs : List ℤ) :
    horner z (List.replicate k 0 ++ xs)=z^k*horner z xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,horner,ih,pow_succ]; ring

def powerFactors : List ℕ → List ℤ
  | [] => [1]
  | k::ks =>
    let p := powerFactors ks
    subtractCoeffs p (List.replicate k 0 ++ p)

theorem powerFactors_eval (z : ℝ) (ks : List ℕ) :
    horner z (powerFactors ks)=(ks.map (fun k => 1-z^k)).prod := by
  induction ks with
  | nil => simp [powerFactors,horner]
  | cons x xs ih => simp only [powerFactors,subtract_eval,shift_eval,ih,List.map_cons,List.prod_cons]; ring

def running : ℤ → List ℤ → List ℤ
  | _, [] => []
  | a,x::xs => (a+x)::running (a+x) xs

theorem running_identity (z : ℝ) (a : ℤ) (xs : List ℤ) :
    horner z xs+a = (1-z)*horner z (running a xs)+
      ((a+xs.sum:ℤ):ℝ)*z^xs.length := by
  induction xs generalizing a with
  | nil => simp [horner,running]
  | cons x xs ih =>
    have h := ih (a+x)
    simp only [Int.cast_add] at h
    simp only [horner,running,List.length_cons,List.sum_cons,Int.cast_add,pow_succ]
    linear_combination z*h

private theorem nonnegative_eval (z : ℝ) (hz : 0 ≤ z) (xs : List ℤ)
    (h : xs.all (fun a => decide (0 ≤ a))=true) : 0 ≤ horner z xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hz (ih h.2))

private theorem positive_eval (z : ℝ) (hz : 0 < z) (xs : List ℤ)
    (h : xs.all (fun a => decide (0 ≤ a))=true)
    (hp : xs.any (fun a => decide (0 < a))=true) : 0 < horner z xs := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hp
    rcases hp with h'|h'
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast h') (mul_nonneg hz.le (nonnegative_eval _ hz.le _ h.2))
    · exact add_pos_of_nonneg_of_pos (by exact_mod_cast h.1) (mul_pos hz (ih h.2 h'))

def polynomialCheck : ℕ → List ℤ → Bool
  | 0,xs => xs.all (fun a => decide (0 ≤ a)) && xs.any (fun a => decide (0 < a))
  | k+1,xs => decide (0 ≤ xs.sum) && polynomialCheck k (running 0 xs)

theorem polynomialCheck_sound {z : ℝ} (hz : 0 < z) (h1 : z < 1) (k : ℕ) (xs : List ℤ)
    (h : polynomialCheck k xs=true) : 0 < horner z xs := by
  induction k generalizing xs with
  | zero => exact positive_eval _ hz xs (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
  | succ k ih =>
    simp only [polynomialCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    have hr := running_identity z 0 xs
    simp only [Int.cast_zero,add_zero,zero_add] at hr
    rw [hr]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1) (ih _ h.2))
      (mul_nonneg (by exact_mod_cast h.1) (pow_nonneg hz.le _))

theorem compare_polynomial {z : ℝ} (hz : 0 < z) (h1 : z < 1) (a b : List ℕ) (rounds : ℕ)
    (h : polynomialCheck rounds (subtractCoeffs (powerFactors a) (powerFactors b))=true) :
    (b.map (fun e => 1-z^e)).prod < (a.map (fun e => 1-z^e)).prod := by
  have hh := polynomialCheck_sound hz h1 _ _ h
  simpa only [subtract_eval,powerFactors_eval,sub_pos] using hh

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open Real

theorem transpose_rpow {x : ℝ} (hx : 0 < x) (e : ℕ) (v : ℝ) :
    (x^v)^e=(x^e)^v := by
  rw [← rpow_mul_natCast hx.le,← rpow_natCast_mul hx.le,mul_comm v]

private theorem undo_scale {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (t : ℝ) :
    (x^K)^(-t/(K:ℝ))=x^(-t) := by
  rw [← rpow_natCast_mul hx.le]
  congr 1
  field_simp

noncomputable def grid (t : ℝ) (K : ℕ) := (2:ℝ)^(-t/(K:ℝ))

theorem grid_mem {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) :
    0 < grid t K ∧ grid t K < 1 :=
  ⟨rpow_pos_of_pos (by norm_num) _,rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_neg_of_pos ht) (by exact_mod_cast hK))⟩

theorem grid_lower {t : ℝ} (ht : 0 < t) {A K c : ℕ} (ha : 0 < A) (hK : 0 < K)
    (h : 2^c ≤ A^K) : 1-(grid t K)^c ≤ 1-(A:ℝ)^(-t) := by
  have hc : (2:ℝ)^c ≤ (A:ℝ)^K := by exact_mod_cast h
  have hh := rpow_le_rpow_of_nonpos (by positivity : 0 < (2:ℝ)^c) hc
    (show -t/(K:ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [undo_scale (by exact_mod_cast ha) hK,← transpose_rpow (by norm_num : 0 < (2:ℝ))] at hh
  exact sub_le_sub_left hh 1

theorem grid_upper {t : ℝ} (ht : 0 < t) {B K d : ℕ} (hb : 0 < B) (hK : 0 < K)
    (h : B^K ≤ 2^d) : 1-(B:ℝ)^(-t) ≤ 1-(grid t K)^d := by
  have hc : (B:ℝ)^K ≤ (2:ℝ)^d := by exact_mod_cast h
  have hh := rpow_le_rpow_of_nonpos (pow_pos (by exact_mod_cast hb : 0 < (B:ℝ)) K) hc
    (show -t/(K:ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [undo_scale (by exact_mod_cast hb) hK,← transpose_rpow (by norm_num : 0 < (2:ℝ))] at hh
  exact sub_le_sub_left hh 1

noncomputable def realFactors (t : ℝ) (as : List ℕ) : ℝ := (as.map (fun a : ℕ => 1-(a:ℝ)^(-t))).prod

private theorem realFactors_nonneg {t : ℝ} (ht : 0 < t) (bs : List ℕ)
    (h : ∀ b∈bs,0 < b) : 0 ≤ realFactors t bs := by
  induction bs with
  | nil => simp [realFactors]
  | cons b bs ih =>
    have hb : (1:ℝ) ≤ b := by exact_mod_cast h b (by simp)
    have hr : (b:ℝ)^(-t) ≤ 1 := by simpa using rpow_le_rpow_of_nonpos one_pos hb (neg_nonpos.mpr ht.le)
    exact mul_nonneg (sub_nonneg.mpr hr) (ih (fun k hk => h k (by simp [hk])))

private theorem prod_grid_lower {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) {cs as_ : List ℕ}
    (h : List.Forall₂ (fun c a : ℕ => 0 < a ∧ 2^c ≤ a^K) cs as_) :
    (cs.map (fun c => 1-grid t K^c)).prod ≤ realFactors t as_ := by
  induction h with
  | nil => simp [realFactors]
  | @cons c a cs as_ hp h ih =>
    have hz := grid_mem ht hK
    apply mul_le_mul (grid_lower ht hp.1 hK hp.2) ih
    · exact List.prod_nonneg fun _ hm => by
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
        exact sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)
    · have ha : (1:ℝ) ≤ a := by exact_mod_cast hp.1
      exact sub_nonneg.mpr (by simpa using rpow_le_rpow_of_nonpos one_pos ha (neg_nonpos.mpr ht.le))

private theorem left_positive {K : ℕ} {bs ds : List ℕ}
    (h : List.Forall₂ (fun b d : ℕ => 0 < b ∧ b^K ≤ 2^d) bs ds) :
    ∀ b∈bs,0 < b := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hp.1
    · exact ih b hb

private theorem prod_grid_upper {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) {bs ds : List ℕ}
    (h : List.Forall₂ (fun b d : ℕ => 0 < b ∧ b^K ≤ 2^d) bs ds) :
    realFactors t bs ≤ (ds.map (fun d => 1-grid t K^d)).prod := by
  induction h with
  | nil => simp [realFactors]
  | @cons b d bs ds hp h ih =>
    apply mul_le_mul (grid_upper ht hp.1 hK hp.2) ih
    · exact realFactors_nonneg ht bs (left_positive h)
    · have hz := grid_mem ht hK
      exact sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)

theorem exceptional_comparison {a b c d : List ℕ} {K : ℕ} (hK : 0 < K)
    (hl : List.Forall₂ (fun v p : ℕ => 0 < p ∧ 2^v ≤ p^K) c a)
    (hu : List.Forall₂ (fun p v : ℕ => 0 < p ∧ p^K ≤ 2^v) b d)
    {r : ℕ} (h : polynomialCheck r (subtractCoeffs (powerFactors c) (powerFactors d))=true)
    {t : ℝ} (ht : 0 < t) : realFactors t b < realFactors t a := by
  have hz := grid_mem ht hK
  exact (prod_grid_upper ht hK hu).trans_lt ((compare_polynomial hz.1 hz.2 c d r h).trans_le
    (prod_grid_lower ht hK hl))

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849 Real

abbrev Signature := List (ℕ × ℕ × ℕ)

def number (left : Bool) : Signature → ℕ
  | [] => 1
  | (p,a,b)::xs => p^(if left then a else b)*number left xs

def thresholds (left : Bool) : Signature → List ℕ
  | [] => []
  | (p,a,b)::xs =>
    if a=b then thresholds left xs else p^((if left then a else b)+1)::thresholds left xs

def factorChecks : Signature → Bool
  | [] => true
  | (p,_,_)::xs =>
    decide (p.Prime ∧ number true xs % p ≠ 0 ∧ number false xs % p ≠ 0) && factorChecks xs

private theorem primeFactor_ratio {p : ℕ} (hp : p.Prime) (a b : ℕ) {t : ℝ} :
    geom ((p:ℝ)^(-t)) a*(1-((p^(b+1):ℕ):ℝ)^(-t)) =
    geom ((p:ℝ)^(-t)) b*(1-((p^(a+1):ℕ):ℝ)^(-t)) := by
  let z := (p:ℝ)^(-t)
  have hz : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [Nat.cast_pow,← transpose_rpow hz]
  change geom z a*(1-z^(b+1))=geom z b*(1-z^(a+1))
  rw [← geom_sum_mul_neg z (a+1),← geom_sum_mul_neg z (b+1)]
  unfold geom
  ring

theorem signature_identity (xs : Signature) (h : factorChecks xs=true) {t : ℝ} (ht : 0 < t) :
    sigmaR (-t) (number true xs)*realFactors t (thresholds false xs) =
    sigmaR (-t) (number false xs)*realFactors t (thresholds true xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,hna,hnb⟩,hr⟩ := h
    have hc (v : ℕ) (hv : v%p≠0) : p.Coprime v :=
      hp.coprime_iff_not_dvd.mpr (fun hd => hv (Nat.mod_eq_zero_of_dvd hd))
    simp only [number,Bool.false_eq_true,if_true,if_false]
    rw [sigma_mul _ ((hc _ hna).pow_left a),sigma_mul _ ((hc _ hnb).pow_left b),sigma_prime _ hp,sigma_prime _ hp]
    by_cases he : a=b
    · subst a
      simp only [thresholds,if_true]
      simpa only [mul_assoc] using congrArg (fun v => geom ((p:ℝ)^(-t)) b*v) (ih hr)
    · simp only [thresholds,if_neg he,if_true,Bool.false_eq_true,if_false]
      have hxy := primeFactor_ratio (t:=t) hp a b
      change _ * ((1-((p^(b+1):ℕ):ℝ)^(-t))*realFactors t (thresholds false xs)) =
        _ * ((1-((p^(a+1):ℕ):ℝ)^(-t))*realFactors t (thresholds true xs))
      linear_combination
        (sigmaR (-t) (number true xs)*realFactors t (thresholds false xs))*hxy +
        (geom ((p:ℝ)^(-t)) b*(1-((p^(a+1):ℕ):ℝ)^(-t)))*(ih hr)

private theorem threshold_pos (xs : Signature) (h : factorChecks xs=true) (side : Bool) :
    ∀ k∈thresholds side xs,1 < k := by
  induction xs with
  | nil => simp [thresholds]
  | cons x xs ih =>
    obtain ⟨p,a,b⟩ := x
    simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : a=b
    · simpa [thresholds,he] using ih h.2
    · simp only [thresholds,if_neg he]
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact Nat.one_lt_pow (by omega) h.1.1.one_lt
      · exact ih h.2 k hk

theorem signature_compare {xs : Signature} (h : factorChecks xs=true) {t : ℝ} (ht : 0 < t)
    (hlt : realFactors t (thresholds false xs) < realFactors t (thresholds true xs)) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  have hb : 0 < realFactors t (thresholds false xs) := by
    unfold realFactors
    apply List.prod_pos
    exact (fun x hx => by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      exact sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast threshold_pos xs h false k hk) (neg_neg_of_pos ht)))
  have hn : 0 < number false xs := by
    clear hlt hb
    induction xs with
    | nil => decide
    | cons x xs ih =>
      obtain ⟨p,a,b⟩ := x
      simp only [factorChecks,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Nat.mul_pos (pow_pos h.1.1.pos _) (ih h.2)
  have hsig : 0 < sigmaR (-t) (number false xs) :=
    Finset.sum_pos' (fun d _ => rpow_nonneg (by positivity) _)
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,by simp⟩
  apply lt_of_mul_lt_mul_right (a:=realFactors t (thresholds false xs)) _ hb.le
  rw [signature_identity xs h ht]
  exact mul_lt_mul_of_pos_left hlt hsig

theorem sortedFactors (t : ℝ) (xs : List ℕ) :
    realFactors t (List.insertionSort (· ≤ ·) xs)=realFactors t xs := by
  unfold realFactors
  exact ((List.perm_insertionSort (· ≤ ·) xs).map (fun a : ℕ => 1-(a:ℝ)^(-t))).prod_eq

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def pairChecks (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [],[] => true
  | a::as_,b::bs => f a b && pairChecks f as_ bs
  | _,_ => false

theorem pairChecks_sound {f : ℕ → ℕ → Prop} [DecidableRel f] (as_ bs : List ℕ)
    (h : pairChecks (fun a b => decide (f a b)) as_ bs=true) : List.Forall₂ f as_ bs := by
  induction as_ generalizing bs with
  | nil => cases bs <;> simp_all [pairChecks]
  | cons a as_ ih =>
    cases bs with
    | nil => simp [pairChecks] at h
    | cons b bs =>
      simp only [pairChecks,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .cons h.1 (ih _ h.2)

theorem exceptionalSignature (xs : Signature) (c d : List ℕ) (K r : ℕ) (hK : 0 < K)
    (h : factorChecks xs=true)
    (hl : pairChecks (fun v p => decide (0 < p ∧ 2^v ≤ p^K)) c (List.insertionSort (· ≤ ·) (thresholds true xs))=true)
    (hu : pairChecks (fun p v => decide (0 < p ∧ p^K ≤ 2^v)) (List.insertionSort (· ≤ ·) (thresholds false xs)) d=true)
    (hp : polynomialCheck r (subtractCoeffs (powerFactors c) (powerFactors d))=true) {t : ℝ} (ht : 0 < t) :
    sigmaR (-t) (number false xs) < sigmaR (-t) (number true xs) := by
  apply signature_compare h ht
  rw [← sortedFactors t (thresholds false xs),← sortedFactors t (thresholds true xs)]
  exact exceptional_comparison hK (pairChecks_sound _ _ hl) (pairChecks_sound _ _ hu) hp ht

end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly0 : polynomialCheck 3 (subtractCoeffs (powerFactors [19,24,33]) (powerFactors [17,29,30]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly1 : polynomialCheck 7 (subtractCoeffs (powerFactors [23,25,40]) (powerFactors [21,30,35]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly2 : polynomialCheck 4 (subtractCoeffs (powerFactors [19,20,32]) (powerFactors [17,24,26]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly3 : polynomialCheck 4 (subtractCoeffs (powerFactors [38,40,65]) (powerFactors [33,51,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly4 : polynomialCheck 3 (subtractCoeffs (powerFactors [37,50,67]) (powerFactors [34,56,64]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly5 : polynomialCheck 9 (subtractCoeffs (powerFactors [37,40,67]) (powerFactors [34,48,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly6 : polynomialCheck 4 (subtractCoeffs (powerFactors [38,48,67]) (powerFactors [34,56,64]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly7 : polynomialCheck 4 (subtractCoeffs (powerFactors [39,44,63]) (powerFactors [32,56,59]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly8 : polynomialCheck 4 (subtractCoeffs (powerFactors [39,44,63]) (powerFactors [32,56,59]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly9 : polynomialCheck 4 (subtractCoeffs (powerFactors [39,44,63]) (powerFactors [32,56,59]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly10 : polynomialCheck 4 (subtractCoeffs (powerFactors [39,44,63]) (powerFactors [32,56,59]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly11 : polynomialCheck 4 (subtractCoeffs (powerFactors [78,82,109]) (powerFactors [73,91,104]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly12 : polynomialCheck 3 (subtractCoeffs (powerFactors [19,21,25]) (powerFactors [17,24,24]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly13 : polynomialCheck 4 (subtractCoeffs (powerFactors [50,57,87]) (powerFactors [44,72,76]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly14 : polynomialCheck 4 (subtractCoeffs (powerFactors [50,63,87]) (powerFactors [44,76,81]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly15 : polynomialCheck 4 (subtractCoeffs (powerFactors [50,57,87]) (powerFactors [44,72,76]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly16 : polynomialCheck 4 (subtractCoeffs (powerFactors [50,63,87]) (powerFactors [44,76,81]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly17 : polynomialCheck 4 (subtractCoeffs (powerFactors [78,82,109]) (powerFactors [73,91,104]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly18 : polynomialCheck 3 (subtractCoeffs (powerFactors [6,6,9]) (powerFactors [5,8,8]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly19 : polynomialCheck 3 (subtractCoeffs (powerFactors [18,19,29]) (powerFactors [15,24,27]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly20 : polynomialCheck 3 (subtractCoeffs (powerFactors [19,21,25]) (powerFactors [17,24,24]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly21 : polynomialCheck 6 (subtractCoeffs (powerFactors [39,44,69]) (powerFactors [35,56,59]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly22 : polynomialCheck 3 (subtractCoeffs (powerFactors [11,14,19]) (powerFactors [10,16,17]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly23 : polynomialCheck 5 (subtractCoeffs (powerFactors [57,62,63,89]) (powerFactors [45,72,72,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly24 : polynomialCheck 4 (subtractCoeffs (powerFactors [39,49,69]) (powerFactors [35,59,63]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly25 : polynomialCheck 6 (subtractCoeffs (powerFactors [50,57,62,72,89]) (powerFactors [45,54,72,76,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly26 : polynomialCheck 6 (subtractCoeffs (powerFactors [39,44,69]) (powerFactors [35,56,59]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly27 : polynomialCheck 5 (subtractCoeffs (powerFactors [38,41,48,59]) (powerFactors [30,48,54,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly28 : polynomialCheck 3 (subtractCoeffs (powerFactors [11,14,19]) (powerFactors [10,16,17]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly29 : polynomialCheck 4 (subtractCoeffs (powerFactors [39,49,69]) (powerFactors [35,59,63]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly30 : polynomialCheck 4 (subtractCoeffs (powerFactors [78,82,109]) (powerFactors [73,91,104]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly31 : polynomialCheck 5 (subtractCoeffs (powerFactors [90,95,104,148]) (powerFactors [75,105,119,140]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly32 : polynomialCheck 3 (subtractCoeffs (powerFactors [6,6,9]) (powerFactors [5,8,8]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly33 : polynomialCheck 3 (subtractCoeffs (powerFactors [18,19,29]) (powerFactors [15,24,27]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly34 : polynomialCheck 3 (subtractCoeffs (powerFactors [19,21,25]) (powerFactors [17,24,24]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly35 : polynomialCheck 5 (subtractCoeffs (powerFactors [57,62,63,89]) (powerFactors [45,72,72,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly36 : polynomialCheck 5 (subtractCoeffs (powerFactors [38,41,48,59]) (powerFactors [30,48,54,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly37 : polynomialCheck 3 (subtractCoeffs (powerFactors [19,21,25]) (powerFactors [17,24,24]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly38 : polynomialCheck 4 (subtractCoeffs (powerFactors [57,62,63,93]) (powerFactors [47,72,72,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly39 : polynomialCheck 4 (subtractCoeffs (powerFactors [57,63,93]) (powerFactors [47,81,86]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly40 : polynomialCheck 4 (subtractCoeffs (powerFactors [57,62,72,93]) (powerFactors [47,72,81,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly41 : polynomialCheck 3 (subtractCoeffs (powerFactors [19,21,25]) (powerFactors [17,24,24]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly42 : polynomialCheck 7 (subtractCoeffs (powerFactors [63,69,70,107]) (powerFactors [54,80,80,93]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly43 : polynomialCheck 4 (subtractCoeffs (powerFactors [44,49,75]) (powerFactors [38,63,67]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly44 : polynomialCheck 4 (subtractCoeffs (powerFactors [48,49,75]) (powerFactors [38,66,70]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly45 : polynomialCheck 4 (subtractCoeffs (powerFactors [57,62,72,96]) (powerFactors [49,72,81,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly46 : polynomialCheck 4 (subtractCoeffs (powerFactors [31,40,53]) (powerFactors [27,48,50]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly47 : polynomialCheck 5 (subtractCoeffs (powerFactors [34,35,39,53]) (powerFactors [27,40,47,48]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly48 : polynomialCheck 4 (subtractCoeffs (powerFactors [48,49,75]) (powerFactors [38,66,70]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly49 : polynomialCheck 3 (subtractCoeffs (powerFactors [19,21,25]) (powerFactors [17,24,24]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly50 : polynomialCheck 9 (subtractCoeffs (powerFactors [57,62,63,97]) (powerFactors [49,72,72,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly51 : polynomialCheck 7 (subtractCoeffs (powerFactors [31,34,34,35,53,54]) (powerFactors [27,28,40,47,48,52]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly52 : polynomialCheck 3 (subtractCoeffs (powerFactors [13,14,21]) (powerFactors [11,18,19]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly53 : polynomialCheck 4 (subtractCoeffs (powerFactors [44,49,75]) (powerFactors [38,63,67]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly54 : polynomialCheck 4 (subtractCoeffs (powerFactors [41,42,65]) (powerFactors [33,56,60]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly55 : polynomialCheck 7 (subtractCoeffs (powerFactors [38,41,41,42,64,65]) (powerFactors [33,33,48,56,60,63]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly56 : polynomialCheck 5 (subtractCoeffs (powerFactors [38,41,48,65]) (powerFactors [33,48,54,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly57 : polynomialCheck 4 (subtractCoeffs (powerFactors [25,32,43]) (powerFactors [22,39,40]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly58 : polynomialCheck 4 (subtractCoeffs (powerFactors [41,42,47,65]) (powerFactors [33,48,56,58]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly59 : polynomialCheck 3 (subtractCoeffs (powerFactors [13,14,21]) (powerFactors [11,18,19]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly60 : polynomialCheck 4 (subtractCoeffs (powerFactors [41,42,65]) (powerFactors [33,56,60]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly61 : polynomialCheck 4 (subtractCoeffs (powerFactors [34,35,39,55]) (powerFactors [28,40,47,48]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly62 : polynomialCheck 4 (subtractCoeffs (powerFactors [48,49,77]) (powerFactors [39,63,73]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly63 : polynomialCheck 3 (subtractCoeffs (powerFactors [20,21,33]) (powerFactors [17,27,28]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly64 : polynomialCheck 4 (subtractCoeffs (powerFactors [48,49,77]) (powerFactors [39,66,70]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly65 : polynomialCheck 4 (subtractCoeffs (powerFactors [34,39,40,55]) (powerFactors [28,45,47,48]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly66 : polynomialCheck 4 (subtractCoeffs (powerFactors [34,40,55]) (powerFactors [28,50,52]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly67 : polynomialCheck 4 (subtractCoeffs (powerFactors [48,49,77]) (powerFactors [39,63,73]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly68 : polynomialCheck 5 (subtractCoeffs (powerFactors [55,55,56,63,91]) (powerFactors [46,51,64,75,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly69 : polynomialCheck 4 (subtractCoeffs (powerFactors [55,56,63,91]) (powerFactors [46,64,75,77]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly70 : polynomialCheck 4 (subtractCoeffs (powerFactors [55,56,91]) (powerFactors [46,72,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly71 : polynomialCheck 4 (subtractCoeffs (powerFactors [27,28,45]) (powerFactors [23,36,38]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly72 : polynomialCheck 4 (subtractCoeffs (powerFactors [62,63,103]) (powerFactors [52,84,90]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly73 : polynomialCheck 6 (subtractCoeffs (powerFactors [34,34,35,39,55,57]) (powerFactors [28,29,47,48,50,52]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly74 : polynomialCheck 4 (subtractCoeffs (powerFactors [34,39,40,57]) (powerFactors [29,45,47,48]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly75 : polynomialCheck 3 (subtractCoeffs (powerFactors [34,40,57]) (powerFactors [29,50,52]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly76 : polynomialCheck 5 (subtractCoeffs (powerFactors [62,62,71,81,103]) (powerFactors [52,63,84,86,94]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly77 : polynomialCheck 4 (subtractCoeffs (powerFactors [34,39,45,57]) (powerFactors [29,47,48,50]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly78 : polynomialCheck 4 (subtractCoeffs (powerFactors [55,56,91]) (powerFactors [46,72,84]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly79 : polynomialCheck 6 (subtractCoeffs (powerFactors [83,84,95,111,137]) (powerFactors [69,84,115,120,125]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly80 : polynomialCheck 5 (subtractCoeffs (powerFactors [27,31,47]) (powerFactors [24,39,42]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly81 : polynomialCheck 6 (subtractCoeffs (powerFactors [76,77,81,102,129]) (powerFactors [65,77,88,115,123]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly82 : polynomialCheck 5 (subtractCoeffs (powerFactors [69,70,117]) (powerFactors [59,90,104]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly83 : polynomialCheck 6 (subtractCoeffs (powerFactors [34,35,37,39,57,58]) (powerFactors [29,30,45,48,52,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly84 : polynomialCheck 6 (subtractCoeffs (powerFactors [76,77,87,102,129]) (powerFactors [65,77,105,110,115]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly85 : polynomialCheck 4 (subtractCoeffs (powerFactors [14,15,23]) (powerFactors [12,20,20]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly86 : polynomialCheck 5 (subtractCoeffs (powerFactors [55,56,63,94]) (powerFactors [48,51,84,88]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly87 : polynomialCheck 3 (subtractCoeffs (powerFactors [49,55,82]) (powerFactors [42,67,77]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly88 : polynomialCheck 5 (subtractCoeffs (powerFactors [27,31,47]) (powerFactors [24,39,42]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly89 : polynomialCheck 6 (subtractCoeffs (powerFactors [62,66,72,83,105]) (powerFactors [53,63,81,94,100]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly90 : polynomialCheck 4 (subtractCoeffs (powerFactors [27,32,47]) (powerFactors [24,40,42]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly91 : polynomialCheck 5 (subtractCoeffs (powerFactors [27,31,47]) (powerFactors [24,39,42]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly92 : polynomialCheck 7 (subtractCoeffs (powerFactors [55,59,63,67,94,94]) (powerFactors [48,48,77,84,89,90]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly93 : polynomialCheck 6 (subtractCoeffs (powerFactors [103,105,111,139,177]) (powerFactors [89,105,120,156,167]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly94 : polynomialCheck 7 (subtractCoeffs (powerFactors [34,35,37,39,58,59]) (powerFactors [30,30,40,52,56,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly95 : polynomialCheck 7 (subtractCoeffs (powerFactors [103,105,177]) (powerFactors [89,135,156]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly96 : polynomialCheck 6 (subtractCoeffs (powerFactors [34,35,37,39,58,59]) (powerFactors [30,30,45,48,52,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly97 : polynomialCheck 7 (subtractCoeffs (powerFactors [41,42,47,50,70,71]) (powerFactors [36,36,54,63,67,68]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly98 : polynomialCheck 4 (subtractCoeffs (powerFactors [21,25,35]) (powerFactors [18,30,34]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly99 : polynomialCheck 6 (subtractCoeffs (powerFactors [76,77,87,102,130]) (powerFactors [66,77,105,110,115]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly100 : polynomialCheck 4 (subtractCoeffs (powerFactors [14,15,23]) (powerFactors [12,20,20]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly101 : polynomialCheck 7 (subtractCoeffs (powerFactors [124,126,133,142,211,213]) (powerFactors [106,107,172,180,187,200]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly102 : polynomialCheck 7 (subtractCoeffs (powerFactors [27,28,31,33,47,47]) (powerFactors [24,24,39,40,42,45]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly103 : polynomialCheck 5 (subtractCoeffs (powerFactors [48,49,55,83]) (powerFactors [42,45,73,77]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly104 : polynomialCheck 6 (subtractCoeffs (powerFactors [27,28,29,47,47]) (powerFactors [24,24,42,44,45]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly105 : polynomialCheck 3 (subtractCoeffs (powerFactors [35,39,59]) (powerFactors [30,48,55]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly106 : polynomialCheck 5 (subtractCoeffs (powerFactors [27,31,47]) (powerFactors [24,39,42]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly107 : polynomialCheck 7 (subtractCoeffs (powerFactors [55,59,63,67,94,94]) (powerFactors [48,48,77,84,89,90]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly108 : polynomialCheck 6 (subtractCoeffs (powerFactors [48,51,56,65,83]) (powerFactors [42,49,63,73,78]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly109 : polynomialCheck 7 (subtractCoeffs (powerFactors [34,37,39,40,58,59]) (powerFactors [30,30,45,52,56,56]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly110 : polynomialCheck 4 (subtractCoeffs (powerFactors [27,32,47]) (powerFactors [24,40,42]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly111 : polynomialCheck 7 (subtractCoeffs (powerFactors [27,29,31,32,47,47]) (powerFactors [24,24,39,40,42,45]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly112 : polynomialCheck 6 (subtractCoeffs (powerFactors [48,55,56,65,83]) (powerFactors [42,49,67,73,77]))=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem poly113 : polynomialCheck 7 (subtractCoeffs (powerFactors [62,66,71,72,105,106]) (powerFactors [53,54,86,94,99,100]))=true := by decide +kernel
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic

open OMA.S_oeis_a095849

theorem exceptionalPair0 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 720 < sigmaR (-t) 840 :=
  exceptionalSignature [(2,3,4),(3,1,2),(5,1,1),(7,1,0)] [19, 24, 33] [17, 29, 30] 6 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly0 ht

theorem exceptionalPair1 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 21621600 < sigmaR (-t) 36756720 :=
  exceptionalSignature [(2,4,5),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [23, 25, 40] [21, 30, 35] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly1 ht

theorem exceptionalPair2 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 21621600 < sigmaR (-t) 61261200 :=
  exceptionalSignature [(2,4,5),(3,2,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [19, 20, 32] [17, 24, 26] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly2 ht

theorem exceptionalPair3 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 43243200 < sigmaR (-t) 61261200 :=
  exceptionalSignature [(2,4,6),(3,2,3),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,0)] [38, 40, 65] [33, 51, 56] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly3 ht

theorem exceptionalPair4 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 551350800 < sigmaR (-t) 698377680 :=
  exceptionalSignature [(2,4,4),(3,3,4),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [37, 50, 67] [34, 56, 64] 8 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly4 ht

theorem exceptionalPair5 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 367567200 < sigmaR (-t) 698377680 :=
  exceptionalSignature [(2,4,5),(3,3,3),(5,1,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [37, 40, 67] [34, 48, 56] 8 9 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly5 ht

theorem exceptionalPair6 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2205403200 < sigmaR (-t) 2327925600 :=
  exceptionalSignature [(2,5,6),(3,2,4),(5,2,2),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,0)] [38, 48, 67] [34, 56, 64] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly6 ht

theorem exceptionalPair7 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 73329656400 < sigmaR (-t) 80313433200 :=
  exceptionalSignature [(2,4,4),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly7 ht

theorem exceptionalPair8 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 146659312800 < sigmaR (-t) 160626866400 :=
  exceptionalSignature [(2,5,5),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly8 ht

theorem exceptionalPair9 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 293318625600 < sigmaR (-t) 321253732800 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly9 ht

theorem exceptionalPair10 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 586637251200 < sigmaR (-t) 642507465600 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,0)] [39, 44, 63] [32, 56, 59] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly10 ht

theorem exceptionalPair11 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 963761198400 < sigmaR (-t) 1124388064800 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly11 ht

theorem exceptionalPair12 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1927522396800 < sigmaR (-t) 2248776129600 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly12 ht

theorem exceptionalPair13 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6746328388800 < sigmaR (-t) 9316358251200 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 57, 87] [44, 72, 76] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly13 ht

theorem exceptionalPair14 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8995104518400 < sigmaR (-t) 9316358251200 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 63, 87] [44, 76, 81] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly14 ht

theorem exceptionalPair15 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13492656777600 < sigmaR (-t) 18632716502400 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 57, 87] [44, 72, 76] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly15 ht

theorem exceptionalPair16 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 26985313555200 < sigmaR (-t) 27949074753600 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [50, 63, 87] [44, 76, 81] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly16 ht

theorem exceptionalPair17 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 27949074753600 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly17 ht

theorem exceptionalPair18 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13492656777600 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,7),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [6, 6, 9] [5, 8, 8] 1 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly18 ht

theorem exceptionalPair19 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 26985313555200 < sigmaR (-t) 32607253879200 :=
  exceptionalSignature [(2,5,8),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,0)] [18, 19, 29] [15, 24, 27] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly19 ht

theorem exceptionalPair20 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 55898149507200 < sigmaR (-t) 65214507758400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly20 ht

theorem exceptionalPair21 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 195643523275200 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,6),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 44, 69] [35, 56, 59] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly21 ht

theorem exceptionalPair22 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 130429015516800 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,7),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [11, 14, 19] [10, 16, 17] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly22 ht

theorem exceptionalPair23 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 279490747536000 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [57, 62, 63, 89] [45, 72, 72, 84] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly23 ht

theorem exceptionalPair24 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 260858031033600 < sigmaR (-t) 288807105787200 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 49, 69] [35, 59, 63] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly24 ht

theorem exceptionalPair25 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 489108808188000 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,5),(3,3,4),(5,2,3),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [50, 57, 62, 72, 89] [45, 54, 72, 76, 84] 9 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly25 ht

theorem exceptionalPair26 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,7),(3,3,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 44, 69] [35, 56, 59] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly26 ht

theorem exceptionalPair27 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 558981495072000 < sigmaR (-t) 577614211574400 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,1,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [38, 41, 48, 59] [30, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly27 ht

theorem exceptionalPair28 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 866421317361600 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [11, 14, 19] [10, 16, 17] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly28 ht

theorem exceptionalPair29 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 782574093100800 < sigmaR (-t) 866421317361600 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,1,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [39, 49, 69] [35, 59, 63] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly29 ht

theorem exceptionalPair30 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 866421317361600 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] [78, 82, 109] [73, 91, 104] 13 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly30 ht

theorem exceptionalPair31 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 978217616376000 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,6),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [90, 95, 104, 148] [75, 105, 119, 140] 15 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly31 ht

theorem exceptionalPair32 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 391287046550400 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,7),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [6, 6, 9] [5, 8, 8] 1 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly32 ht

theorem exceptionalPair33 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 782574093100800 < sigmaR (-t) 1010824870255200 :=
  exceptionalSignature [(2,5,8),(3,3,4),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [18, 19, 29] [15, 24, 27] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly33 ht

theorem exceptionalPair34 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1732842634723200 < sigmaR (-t) 2021649740510400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly34 ht

theorem exceptionalPair35 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1956435232752000 < sigmaR (-t) 2021649740510400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [57, 62, 63, 89] [45, 72, 72, 84] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly35 ht

theorem exceptionalPair36 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 3912870465504000 < sigmaR (-t) 4043299481020800 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,0)] [38, 41, 48, 59] [30, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly36 ht

theorem exceptionalPair37 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 64115177484758400 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly37 ht

theorem exceptionalPair38 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 60649492215312000 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 62, 63, 93] [47, 72, 72, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly38 ht

theorem exceptionalPair39 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 72779390658374400 < sigmaR (-t) 74801040398884800 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 63, 93] [47, 81, 86] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly39 ht

theorem exceptionalPair40 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 121298984430624000 < sigmaR (-t) 149602080797769600 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,0)] [57, 62, 72, 93] [47, 72, 81, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly40 ht

theorem exceptionalPair41 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2628722276875094400 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly41 ht

theorem exceptionalPair42 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2244031211966544000 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [63, 69, 70, 107] [54, 80, 80, 93] 10 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly42 ht

theorem exceptionalPair43 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2692837454359852800 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [44, 49, 75] [38, 63, 67] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly43 ht

theorem exceptionalPair44 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2992041615955392000 < sigmaR (-t) 3066842656354276800 :=
  exceptionalSignature [(2,6,9),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [48, 49, 75] [38, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly44 ht

theorem exceptionalPair45 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4488062423933088000 < sigmaR (-t) 6133685312708553600 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [57, 62, 72, 96] [49, 72, 81, 84] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly45 ht

theorem exceptionalPair46 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 5385674908719705600 < sigmaR (-t) 6133685312708553600 :=
  exceptionalSignature [(2,7,9),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [31, 40, 53] [27, 48, 50] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly46 ht

theorem exceptionalPair47 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6732093635899632000 < sigmaR (-t) 9200527969062830400 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [34, 35, 39, 53] [27, 40, 47, 48] 5 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly47 ht

theorem exceptionalPair48 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8976124847866176000 < sigmaR (-t) 9200527969062830400 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0)] [48, 49, 75] [38, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly48 ht

theorem exceptionalPair49 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 113035057905629059200 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,2),(7,2,1),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1)] [19, 21, 25] [17, 24, 24] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly49 ht

theorem exceptionalPair50 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 92005279690628304000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [57, 62, 63, 97] [49, 72, 72, 84] 9 9 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly50 ht

theorem exceptionalPair51 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 74053029994895952000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,7),(3,3,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0),(43,1,0)] [31, 34, 34, 35, 53, 54] [27, 28, 40, 47, 48, 52] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly51 ht

theorem exceptionalPair52 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 61336853127085536000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,8),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [13, 14, 21] [11, 18, 19] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly52 ht

theorem exceptionalPair53 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 110406335628753964800 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,8),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [44, 49, 75] [38, 63, 67] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly53 ht

theorem exceptionalPair54 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 122673706254171072000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,9),(3,3,3),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 65] [33, 56, 60] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly54 ht

theorem exceptionalPair55 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 98737373326527936000 < sigmaR (-t) 131874234223233902400 :=
  exceptionalSignature [(2,6,9),(3,3,4),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,0),(43,1,0)] [38, 41, 41, 42, 64, 65] [33, 33, 48, 56, 60, 63] 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly55 ht

theorem exceptionalPair56 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 184010559381256608000 < sigmaR (-t) 263748468446467804800 :=
  exceptionalSignature [(2,7,8),(3,3,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [38, 41, 48, 65] [33, 48, 54, 56] 6 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly56 ht

theorem exceptionalPair57 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 220812671257507929600 < sigmaR (-t) 263748468446467804800 :=
  exceptionalSignature [(2,7,9),(3,3,5),(5,2,2),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [25, 32, 43] [22, 39, 40] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly57 ht

theorem exceptionalPair58 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 276015839071884912000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 47, 65] [33, 48, 56, 58] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly58 ht

theorem exceptionalPair59 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 184010559381256608000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [13, 14, 21] [11, 18, 19] 2 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly59 ht

theorem exceptionalPair60 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 368021118762513216000 < sigmaR (-t) 395622702669701707200 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,0)] [41, 42, 65] [33, 56, 60] 6 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly60 ht

theorem exceptionalPair61 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 11868681080091051216000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 35, 39, 55] [28, 40, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly61 ht

theorem exceptionalPair62 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 17407398917466875116800 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 63, 73] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly62 ht

theorem exceptionalPair63 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 7912454053394034144000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [20, 21, 33] [17, 27, 28] 3 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly63 ht

theorem exceptionalPair64 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 15824908106788068288000 < sigmaR (-t) 18594267025475980238400 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 66, 70] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly64 ht

theorem exceptionalPair65 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 23737362160182102432000 < sigmaR (-t) 37188534050951960476800 :=
  exceptionalSignature [(2,7,8),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 39, 40, 55] [28, 45, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly65 ht

theorem exceptionalPair66 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 34814797834933750233600 < sigmaR (-t) 37188534050951960476800 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [34, 40, 55] [28, 50, 52] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly66 ht

theorem exceptionalPair67 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 87036994587334375584000 < sigmaR (-t) 92971335127379901192000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0)] [48, 49, 77] [39, 63, 73] 7 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly67 ht

theorem exceptionalPair68 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 681789790934119275408000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,7),(3,4,3),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 55, 56, 63, 91] [46, 51, 64, 75, 84] 8 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly68 ht

theorem exceptionalPair69 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 557828010764279407152000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,7),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 63, 91] [46, 64, 75, 77] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly69 ht

theorem exceptionalPair70 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 818147749120943130489600 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 91] [46, 72, 84] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly70 ht

theorem exceptionalPair71 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 371885340509519604768000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [27, 28, 45] [23, 36, 38] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly71 ht

theorem exceptionalPair72 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 743770681019039209536000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [62, 63, 103] [52, 84, 90] 9 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly72 ht

theorem exceptionalPair73 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 522221967524006253504000 < sigmaR (-t) 985496152350226952635200 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,0),(53,1,0)] [34, 34, 35, 39, 55, 57] [28, 29, 47, 48, 50, 52] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly73 ht

theorem exceptionalPair74 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1115656021528558814304000 < sigmaR (-t) 1970992304700453905270400 :=
  exceptionalSignature [(2,7,8),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 39, 40, 57] [29, 45, 47, 48] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly74 ht

theorem exceptionalPair75 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 1636295498241886260979200 < sigmaR (-t) 1970992304700453905270400 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,2,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 40, 57] [29, 50, 52] 5 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly75 ht

theorem exceptionalPair76 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 3068054059203536739336000 < sigmaR (-t) 3941984609400907810540800 :=
  exceptionalSignature [(2,8,6),(3,4,5),(5,2,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [62, 62, 71, 81, 103] [52, 63, 84, 86, 94] 9 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly76 ht

theorem exceptionalPair77 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 2231312043057117628608000 < sigmaR (-t) 3941984609400907810540800 :=
  exceptionalSignature [(2,8,9),(3,4,5),(5,2,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [34, 39, 45, 57] [29, 47, 48, 50] 5 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly77 ht

theorem exceptionalPair78 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4090738745604715652448000 < sigmaR (-t) 4927480761751134763176000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [55, 56, 91] [46, 72, 84] 8 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly78 ht

theorem exceptionalPair79 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 4908886494725658782937600 < sigmaR (-t) 4927480761751134763176000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0)] [83, 84, 95, 111, 137] [69, 84, 115, 120, 125] 12 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly79 ht

theorem exceptionalPair80 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 162606865137787447184808000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly80 ht

theorem exceptionalPair81 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 281851899572164908453667200 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [76, 77, 81, 102, 129] [65, 77, 88, 115, 123] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly81 ht

theorem exceptionalPair82 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 216809153517049929579744000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [69, 70, 117] [59, 90, 104] 10 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly82 ht

theorem exceptionalPair83 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 159538811078583910445472000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,8),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,0),(59,1,0)] [34, 35, 37, 39, 57, 58] [29, 30, 45, 48, 52, 56] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly83 ht

theorem exceptionalPair84 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 260170984220459915495692800 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [76, 77, 87, 102, 129] [65, 77, 105, 110, 115] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly84 ht

theorem exceptionalPair85 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 118259538282027234316224000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [14, 15, 23] [12, 20, 20] 2 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly85 ht

theorem exceptionalPair86 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 289078871356066572772992000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,10),(3,4,3),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [55, 56, 63, 94] [48, 51, 84, 88] 8 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly86 ht

theorem exceptionalPair87 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 236519076564054468632448000 < sigmaR (-t) 290721364943316951027384000 :=
  exceptionalSignature [(2,6,10),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [49, 55, 82] [42, 67, 77] 7 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly87 ht

theorem exceptionalPair88 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 325213730275574894369616000 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly88 ht

theorem exceptionalPair89 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 563703799144329816907334400 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,8),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [62, 66, 72, 83, 105] [53, 63, 81, 94, 100] 9 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly89 ht

theorem exceptionalPair90 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 433618307034099859159488000 < sigmaR (-t) 581442729886633902054768000 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0)] [27, 32, 47] [24, 40, 42] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly90 ht

theorem exceptionalPair91 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 9593805043129459383903672000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly91 ht

theorem exceptionalPair92 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 14797224727538657693817528000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,6),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [55, 59, 63, 67, 94, 94] [48, 48, 77, 84, 89, 90] 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly92 ht

theorem exceptionalPair93 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16629262074757729598766364800 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,7),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [103, 105, 111, 139, 177] [89, 105, 120, 156, 167] 15 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly93 ht

theorem exceptionalPair94 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 12683335480747420880415024000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,7),(3,4,6),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 35, 37, 39, 58, 59] [30, 30, 40, 52, 56, 56] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly94 ht

theorem exceptionalPair95 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 12791740057505945845204896000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [103, 105, 177] [89, 135, 156] 15 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly95 ht

theorem exceptionalPair96 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 8455556987164947253610016000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 35, 37, 39, 58, 59] [30, 30, 45, 48, 52, 56] 5 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly96 ht

theorem exceptionalPair97 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13658976671574145563523872000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,8),(3,4,6),(5,3,3),(7,2,3),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [41, 42, 47, 50, 70, 71] [36, 36, 54, 63, 67, 68] 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly97 ht

theorem exceptionalPair98 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16280396436825749257533504000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,4),(5,3,3),(7,2,3),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [21, 25, 35] [18, 30, 34] 3 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly98 ht

theorem exceptionalPair99 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 15350088069007135014245875200 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [76, 77, 87, 102, 130] [66, 77, 105, 110, 115] 11 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly99 ht

theorem exceptionalPair100 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 6977312758639606824657216000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [14, 15, 23] [12, 20, 20] 2 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly100 ht

theorem exceptionalPair101 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16911113974329894507220032000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [124, 126, 133, 142, 211, 213] [106, 107, 172, 180, 187, 200] 18 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly101 ht

theorem exceptionalPair102 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 9105984447716097042349248000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,9),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 28, 31, 33, 47, 47] [24, 24, 39, 40, 42, 45] 4 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly102 ht

theorem exceptionalPair103 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 17055653410007927793606528000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,3),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 49, 55, 83] [42, 45, 73, 77] 7 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly103 ht

theorem exceptionalPair104 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 11274075982886596338146688000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 28, 29, 47, 47] [24, 24, 42, 44, 45] 4 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly104 ht

theorem exceptionalPair105 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 13954625517279213649314432000 < sigmaR (-t) 17734003261542334012670424000 :=
  exceptionalSignature [(2,6,10),(3,4,5),(5,3,3),(7,2,2),(11,1,1),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [35, 39, 59] [30, 48, 55] 5 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly105 ht

theorem exceptionalPair106 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 19187610086258918767807344000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 31, 47] [24, 39, 42] 4 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly106 ht

theorem exceptionalPair107 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 29594449455077315387635056000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,7),(3,4,5),(5,3,3),(7,2,3),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [55, 59, 63, 67, 94, 94] [48, 48, 77, 84, 89, 90] 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly107 ht

theorem exceptionalPair108 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 33258524149515459197532729600 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,8),(3,4,4),(5,3,2),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 51, 56, 65, 83] [42, 49, 63, 73, 78] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly108 ht

theorem exceptionalPair109 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 25366670961494841760830048000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,8),(3,4,6),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [34, 37, 39, 40, 58, 59] [30, 30, 45, 52, 56, 56] 5 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly109 ht

theorem exceptionalPair110 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 25583480115011891690409792000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,9),(3,4,4),(5,3,3),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [27, 32, 47] [24, 40, 42] 4 4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly110 ht

theorem exceptionalPair111 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 16911113974329894507220032000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,9),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [27, 29, 31, 32, 47, 47] [24, 24, 39, 40, 42, 45] 4 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly111 ht

theorem exceptionalPair112 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 30700176138014270028491750400 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,10),(3,4,5),(5,3,2),(7,2,2),(11,1,2),(13,1,1),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,1),(61,1,0)] [48, 55, 56, 65, 83] [42, 49, 67, 73, 77] 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly112 ht

theorem exceptionalPair113 (t : ℝ) (ht : 0 < t) : sigmaR (-t) 33822227948659789014440064000 < sigmaR (-t) 35468006523084668025340848000 :=
  exceptionalSignature [(2,7,10),(3,4,5),(5,3,3),(7,2,2),(11,1,2),(13,1,2),(17,1,1),(19,1,1),(23,1,1),(29,1,1),(31,1,1),(37,1,1),(41,1,1),(43,1,1),(47,1,1),(53,1,1),(59,1,0),(61,1,0)] [62, 66, 71, 72, 105, 106] [53, 54, 86, 94, 99, 100] 9 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) poly113 ht
end OMA.LowellAnalytic

namespace OMA.LowellAnalytic
open OMA.S_oeis_a095849

def exceptionalPairs : List (ℕ × ℕ) := [(840,720),
(36756720,21621600),
(61261200,21621600),
(61261200,43243200),
(698377680,551350800),
(698377680,367567200),
(2327925600,2205403200),
(80313433200,73329656400),
(160626866400,146659312800),
(321253732800,293318625600),
(642507465600,586637251200),
(1124388064800,963761198400),
(2248776129600,1927522396800),
(9316358251200,6746328388800),
(9316358251200,8995104518400),
(18632716502400,13492656777600),
(27949074753600,26985313555200),
(32607253879200,27949074753600),
(32607253879200,13492656777600),
(32607253879200,26985313555200),
(65214507758400,55898149507200),
(288807105787200,195643523275200),
(288807105787200,130429015516800),
(288807105787200,279490747536000),
(288807105787200,260858031033600),
(577614211574400,489108808188000),
(577614211574400,391287046550400),
(577614211574400,558981495072000),
(866421317361600,391287046550400),
(866421317361600,782574093100800),
(1010824870255200,866421317361600),
(1010824870255200,978217616376000),
(1010824870255200,391287046550400),
(1010824870255200,782574093100800),
(2021649740510400,1732842634723200),
(2021649740510400,1956435232752000),
(4043299481020800,3912870465504000),
(74801040398884800,64115177484758400),
(74801040398884800,60649492215312000),
(74801040398884800,72779390658374400),
(149602080797769600,121298984430624000),
(3066842656354276800,2628722276875094400),
(3066842656354276800,2244031211966544000),
(3066842656354276800,2692837454359852800),
(3066842656354276800,2992041615955392000),
(6133685312708553600,4488062423933088000),
(6133685312708553600,5385674908719705600),
(9200527969062830400,6732093635899632000),
(9200527969062830400,8976124847866176000),
(131874234223233902400,113035057905629059200),
(131874234223233902400,92005279690628304000),
(131874234223233902400,74053029994895952000),
(131874234223233902400,61336853127085536000),
(131874234223233902400,110406335628753964800),
(131874234223233902400,122673706254171072000),
(131874234223233902400,98737373326527936000),
(263748468446467804800,184010559381256608000),
(263748468446467804800,220812671257507929600),
(395622702669701707200,276015839071884912000),
(395622702669701707200,184010559381256608000),
(395622702669701707200,368021118762513216000),
(18594267025475980238400,11868681080091051216000),
(18594267025475980238400,17407398917466875116800),
(18594267025475980238400,7912454053394034144000),
(18594267025475980238400,15824908106788068288000),
(37188534050951960476800,23737362160182102432000),
(37188534050951960476800,34814797834933750233600),
(92971335127379901192000,87036994587334375584000),
(985496152350226952635200,681789790934119275408000),
(985496152350226952635200,557828010764279407152000),
(985496152350226952635200,818147749120943130489600),
(985496152350226952635200,371885340509519604768000),
(985496152350226952635200,743770681019039209536000),
(985496152350226952635200,522221967524006253504000),
(1970992304700453905270400,1115656021528558814304000),
(1970992304700453905270400,1636295498241886260979200),
(3941984609400907810540800,3068054059203536739336000),
(3941984609400907810540800,2231312043057117628608000),
(4927480761751134763176000,4090738745604715652448000),
(4927480761751134763176000,4908886494725658782937600),
(290721364943316951027384000,162606865137787447184808000),
(290721364943316951027384000,281851899572164908453667200),
(290721364943316951027384000,216809153517049929579744000),
(290721364943316951027384000,159538811078583910445472000),
(290721364943316951027384000,260170984220459915495692800),
(290721364943316951027384000,118259538282027234316224000),
(290721364943316951027384000,289078871356066572772992000),
(290721364943316951027384000,236519076564054468632448000),
(581442729886633902054768000,325213730275574894369616000),
(581442729886633902054768000,563703799144329816907334400),
(581442729886633902054768000,433618307034099859159488000),
(17734003261542334012670424000,9593805043129459383903672000),
(17734003261542334012670424000,14797224727538657693817528000),
(17734003261542334012670424000,16629262074757729598766364800),
(17734003261542334012670424000,12683335480747420880415024000),
(17734003261542334012670424000,12791740057505945845204896000),
(17734003261542334012670424000,8455556987164947253610016000),
(17734003261542334012670424000,13658976671574145563523872000),
(17734003261542334012670424000,16280396436825749257533504000),
(17734003261542334012670424000,15350088069007135014245875200),
(17734003261542334012670424000,6977312758639606824657216000),
(17734003261542334012670424000,16911113974329894507220032000),
(17734003261542334012670424000,9105984447716097042349248000),
(17734003261542334012670424000,17055653410007927793606528000),
(17734003261542334012670424000,11274075982886596338146688000),
(17734003261542334012670424000,13954625517279213649314432000),
(35468006523084668025340848000,19187610086258918767807344000),
(35468006523084668025340848000,29594449455077315387635056000),
(35468006523084668025340848000,33258524149515459197532729600),
(35468006523084668025340848000,25366670961494841760830048000),
(35468006523084668025340848000,25583480115011891690409792000),
(35468006523084668025340848000,16911113974329894507220032000),
(35468006523084668025340848000,30700176138014270028491750400),
(35468006523084668025340848000,33822227948659789014440064000)]

private def comparisons : List (ℕ × ℕ) → Prop
  | [] => True
  | (n,m)::xs => (∀ t : ℝ, 0 < t → sigmaR (-t) m < sigmaR (-t) n) ∧ comparisons xs

private theorem checked : comparisons exceptionalPairs :=
  ⟨exceptionalPair0,⟨exceptionalPair1,⟨exceptionalPair2,⟨exceptionalPair3,⟨exceptionalPair4,⟨exceptionalPair5,⟨exceptionalPair6,⟨exceptionalPair7,⟨exceptionalPair8,⟨exceptionalPair9,⟨exceptionalPair10,⟨exceptionalPair11,⟨exceptionalPair12,⟨exceptionalPair13,⟨exceptionalPair14,⟨exceptionalPair15,⟨exceptionalPair16,⟨exceptionalPair17,⟨exceptionalPair18,⟨exceptionalPair19,⟨exceptionalPair20,⟨exceptionalPair21,⟨exceptionalPair22,⟨exceptionalPair23,⟨exceptionalPair24,⟨exceptionalPair25,⟨exceptionalPair26,⟨exceptionalPair27,⟨exceptionalPair28,⟨exceptionalPair29,⟨exceptionalPair30,⟨exceptionalPair31,⟨exceptionalPair32,⟨exceptionalPair33,⟨exceptionalPair34,⟨exceptionalPair35,⟨exceptionalPair36,⟨exceptionalPair37,⟨exceptionalPair38,⟨exceptionalPair39,⟨exceptionalPair40,⟨exceptionalPair41,⟨exceptionalPair42,⟨exceptionalPair43,⟨exceptionalPair44,⟨exceptionalPair45,⟨exceptionalPair46,⟨exceptionalPair47,⟨exceptionalPair48,⟨exceptionalPair49,⟨exceptionalPair50,⟨exceptionalPair51,⟨exceptionalPair52,⟨exceptionalPair53,⟨exceptionalPair54,⟨exceptionalPair55,⟨exceptionalPair56,⟨exceptionalPair57,⟨exceptionalPair58,⟨exceptionalPair59,⟨exceptionalPair60,⟨exceptionalPair61,⟨exceptionalPair62,⟨exceptionalPair63,⟨exceptionalPair64,⟨exceptionalPair65,⟨exceptionalPair66,⟨exceptionalPair67,⟨exceptionalPair68,⟨exceptionalPair69,⟨exceptionalPair70,⟨exceptionalPair71,⟨exceptionalPair72,⟨exceptionalPair73,⟨exceptionalPair74,⟨exceptionalPair75,⟨exceptionalPair76,⟨exceptionalPair77,⟨exceptionalPair78,⟨exceptionalPair79,⟨exceptionalPair80,⟨exceptionalPair81,⟨exceptionalPair82,⟨exceptionalPair83,⟨exceptionalPair84,⟨exceptionalPair85,⟨exceptionalPair86,⟨exceptionalPair87,⟨exceptionalPair88,⟨exceptionalPair89,⟨exceptionalPair90,⟨exceptionalPair91,⟨exceptionalPair92,⟨exceptionalPair93,⟨exceptionalPair94,⟨exceptionalPair95,⟨exceptionalPair96,⟨exceptionalPair97,⟨exceptionalPair98,⟨exceptionalPair99,⟨exceptionalPair100,⟨exceptionalPair101,⟨exceptionalPair102,⟨exceptionalPair103,⟨exceptionalPair104,⟨exceptionalPair105,⟨exceptionalPair106,⟨exceptionalPair107,⟨exceptionalPair108,⟨exceptionalPair109,⟨exceptionalPair110,⟨exceptionalPair111,⟨exceptionalPair112,⟨exceptionalPair113,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_exceptional_pairs {n m : ℕ} (h : (n,m)∈exceptionalPairs) (t : ℝ) (ht : 0 < t) :
    sigmaR (-t) m < sigmaR (-t) n := by
  have claim (xs : List (ℕ × ℕ)) (hc : comparisons xs) (hm : (n,m)∈xs) :
      sigmaR (-t) m < sigmaR (-t) n := by
    induction xs with
    | nil => simp at hm
    | cons row xs ih =>
      obtain ⟨a,b⟩ := row
      rcases List.mem_cons.mp hm with he|hrest
      · cases he
        exact hc.1 t ht
      · exact ih hc.2 hrest
  exact claim exceptionalPairs checked h

end OMA.LowellAnalytic
#print axioms OMA.LowellAnalytic.all_exceptional_pairs
#print axioms OMA.LowellAnalytic.prefix_dominates
#print axioms OMA.LowellAnalytic.sufficient_canonical

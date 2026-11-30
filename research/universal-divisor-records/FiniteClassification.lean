import OMAReductions.R_oeis_a095849_R1



-- Credit: @minimumnz



namespace OMA.LowellFinite

private def listed : List ℕ := [
  1,2,4,6,
  12,24,48,60,
  120,240,360,840,
  1680,2520,5040,10080,
  15120,25200,27720,55440,
  110880,166320,277200,720720,
  1441440,2162160,3603600,7207200,
  10810800,36756720,61261200,122522400,
  183783600,698377680,2327925600,3491888400,
  80313433200,160626866400,321253732800,642507465600,
  963761198400,1124388064800,2248776129600,9316358251200,
  18632716502400,27949074753600,32607253879200,65214507758400,
  288807105787200,577614211574400,866421317361600,1010824870255200,
  2021649740510400,4043299481020800,74801040398884800,149602080797769600,
  3066842656354276800,6133685312708553600,9200527969062830400,131874234223233902400,
  263748468446467804800,395622702669701707200,18594267025475980238400,37188534050951960476800,
  74377068101903920953600,92971335127379901192000,985496152350226952635200,1970992304700453905270400,
  3941984609400907810540800,4927480761751134763176000,290721364943316951027384000,581442729886633902054768000,
  17734003261542334012670424000,35468006523084668025340848000
]

end OMA.LowellFinite

namespace OMA.LowellFinite

private theorem primePowerCount {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by
  simp [Nat.divisors_prime_pow hp]

/-- Remove at most the indicated number of copies of p. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,n => (n,0)
  | fuel+1,n =>
    if n%p=0 then
      let (r,e) := strip p fuel (n/p)
      (r,e+1)
    else (n,0)

theorem strip_sound (p f n : ℕ) :
    n = (strip p f n).1 * p^(strip p f n).2 := by
  induction f generalizing n with
  | zero => simp [strip]
  | succ f ih =>
    simp only [strip]
    split_ifs with h
    · rcases he : strip p f (n/p) with ⟨r,e⟩
      simp only
      have hr := ih (n/p)
      rw [he] at hr
      change n/p = r*p^e at hr
      rw [pow_succ,← Nat.mul_assoc,← hr,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
    · simp

/-- Return the divisor count of n*p^k from a certified count of n.
Zero denotes failure of the supplied prime/valuation check. -/
def extend (n c p k : ℕ) : ℕ :=
  let (r,e) := strip p 20 n
  if p.Prime ∧ r%p≠0 then c/(e+1)*(e+k+1) else 0

theorem extend_sound {n c p k : ℕ} (hc : 0<c → n.divisors.card=c)
    (h : 0<extend n c p k) : (n*p^k).divisors.card=extend n c p k := by
  rcases he : strip p 20 n with ⟨r,e⟩
  simp only [extend,he] at h ⊢
  split_ifs at h ⊢ with hcheck
  · obtain ⟨hp,hr⟩ := hcheck
    have hco : r.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hd => hr (Nat.mod_eq_zero_of_dvd hd))).symm
    have hn := strip_sound p 20 n
    rw [he] at hn
    change n=r*p^e at hn
    have hc' := hc (by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h)
    rw [hn,(hco.pow_right e).card_divisors_mul,primePowerCount hp] at hc'
    rw [hn,Nat.mul_assoc,← pow_add,(hco.pow_right (e+k)).card_divisors_mul,primePowerCount hp,← hc',
      Nat.mul_div_cancel _ (by omega : 0<e+1)]
  · omega

def deepTest (m n d : ℕ) : Bool :=
  decide (0 < m ∧ m<n ∧ m%d=0 ∧ n%d≠0) &&
  (List.range (d+1)).all (fun c => n % c != 0 || m % c == 0)

theorem deepTest_sound {m n d : ℕ} (h : deepTest m n d=true) :
    0 < m ∧ m<n ∧ d∈m.divisors \ n.divisors ∧ ∀ c∈n.divisors \ m.divisors,d<c := by
  simp only [deepTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨hm,hmn,hd,hd'⟩,hall⟩ := h
  refine ⟨hm,hmn,Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd,hm.ne'⟩,
    fun hc => hd' (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hc))⟩,?_⟩
  intro c hc
  obtain ⟨hc,hm'⟩ := Finset.mem_sdiff.mp hc
  by_contra! hn
  exact hm' (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero ((hall c (by omega)).resolve_left
    (not_ne_iff.mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hc)))),hm.ne'⟩)

end OMA.LowellFinite

namespace OMA.LowellFinite

/-- Compute the divisor count of the small multiple b*s by stripping prime
factors from s. Failure or exhaustion of the recursion budget returns zero. -/
def multipleCount (b c : ℕ) : ℕ → ℕ → ℕ
  | 0,s => if s=1 then c else 0
  | fuel+1,s =>
    if s=1 then c else
      let p := s.minFac
      let u := s/p
      extend (b*u) (multipleCount b c fuel u) p 1

theorem multipleCount_sound {b c : ℕ} (hb : b.divisors.card=c) (f s : ℕ)
    (h : 0 < multipleCount b c f s) : (b*s).divisors.card=multipleCount b c f s := by
  induction f generalizing s with
  | zero =>
    simp only [multipleCount] at h ⊢
    split_ifs at h ⊢ with he
    · simpa [he] using hb
    · omega
  | succ f ih =>
    simp only [multipleCount] at h ⊢
    split_ifs at h ⊢ with he
    · simpa [he] using hb
    · have hd := Nat.div_mul_cancel (Nat.minFac_dvd s)
      have hr := extend_sound (ih (s/s.minFac)) h
      simpa only [pow_one,Nat.mul_assoc,hd] using hr

end OMA.LowellFinite

namespace OMA.LowellFinite

private theorem prime_ratio {n p l k : ℕ} (hn : n≠0) (hp : p.Prime) (hl : p^l ∣ n) :
    (n*p^k).divisors.card*(l+1) ≤ n.divisors.card*(l+k+1) := by
  let e := n.factorization p
  let r := n / p^e
  have he : l ≤ e := (hp.pow_dvd_iff_le_factorization hn).mp hl
  have hz : r*p^e=n := Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization hn).mpr le_rfl)
  have hco : r.Coprime p := (Nat.coprime_ordCompl hp hn).symm
  have ha : n.divisors.card=r.divisors.card*(e+1) := by
    conv_lhs => rw [← hz]
    rw [(hco.pow_right e).card_divisors_mul]
    simp [Nat.divisors_prime_pow hp]
  have hb : (n*p^k).divisors.card=r.divisors.card*(e+k+1) := by
    conv_lhs => rw [← hz,Nat.mul_assoc,← pow_add]
    rw [(hco.pow_right (e+k)).card_divisors_mul]
    simp [Nat.divisors_prime_pow hp]
  rw [ha,hb,Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith [Nat.mul_le_mul_right k he]

structure Calculation where
  multiple : ℕ
  threshold : ℕ
  num : ℕ
  den : ℕ

def factorBound : List (ℕ × ℕ × ℕ) → Calculation
  | [] => ⟨1,0,1,1⟩
  | (p,k,l)::xs =>
    let z := factorBound xs
    ⟨z.multiple*p^k,max z.threshold (p^l),z.num*(l+k+1),
      if p.Prime then z.den*(l+1) else 0⟩

theorem factorBound_sound (xs : List (ℕ × ℕ × ℕ)) (j : ℕ) (hh : (factorBound xs).threshold ≤ j)
    (hd : 0 < (factorBound xs).den) :
    0 < (factorBound xs).multiple ∧
    (Nat.lcmUpto j*(factorBound xs).multiple).divisors.card*(factorBound xs).den ≤
      (Nat.lcmUpto j).divisors.card*(factorBound xs).num := by
  induction xs with
  | nil => simp [factorBound]
  | cons x xs ih =>
    obtain ⟨p,k,l⟩ := x
    rcases he : factorBound xs with ⟨s,T,A,B⟩
    simp only [factorBound,he,max_le_iff] at hh hd ⊢
    split_ifs at hd ⊢ with hp
    · obtain ⟨hs,hb⟩ := ih (by simpa [he] using hh.1) (by simpa [he] using Nat.pos_of_mul_pos_right hd)
      simp only [he] at hs hb
      have hpow : p^l ∣ Nat.lcmUpto j := Finset.dvd_lcm (s:=Finset.Icc 1 j) (f:=id)
        (Finset.mem_Icc.mpr ⟨pow_pos hp.pos _,hh.2⟩)
      have hr := prime_ratio (k:=k) (Nat.mul_pos (Nat.lcmUpto_pos j) hs).ne' hp (dvd_mul_of_dvd_left hpow s)
      refine ⟨Nat.mul_pos hs (pow_pos hp.pos _),?_⟩
      calc
        _ = ((Nat.lcmUpto j*s*p^k).divisors.card*(l+1))*B := by rw [Nat.mul_assoc (Nat.lcmUpto j)]; ring
        _ ≤ ((Nat.lcmUpto j*s).divisors.card*(l+k+1))*B := Nat.mul_le_mul_right _ hr
        _ = ((Nat.lcmUpto j*s).divisors.card*B)*(l+k+1) := by ring
        _ ≤ ((Nat.lcmUpto j).divisors.card*A)*(l+k+1) := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
    · omega

end OMA.LowellFinite

namespace OMA.LowellFinite

theorem weakenFrac {v c A B M D : ℕ} (h : v*B ≤ c*A) (h' : A*D ≤ M*B) (hp : 0 < B) :
    v*D ≤ c*M := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    v*D*B = v*B*D := by ring
    _ ≤ c*A*D := Nat.mul_le_mul_right _ h
    _ ≤ c*M*B := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c h'

def Uniform (J K A B : ℕ) : Prop :=
  ∀ j s : ℕ, J ≤ j → 0 < s → s ≤ j → s ≤ K →
    (Nat.lcmUpto j*s).divisors.card*B ≤ (Nat.lcmUpto j).divisors.card*A

structure Envelope where
  J : ℕ
  K : ℕ
  num : ℕ
  den : ℕ
  den_pos : 0 < den
  sound : Uniform J K num den

def emptyEnvelope (J : ℕ) : Envelope := ⟨J,0,0,1,by decide,fun _ _ _ _ _ _ => by omega⟩

abbrev FactorRow := List (ℕ × ℕ × ℕ)

def checkRows (J A B : ℕ) : ℕ → List FactorRow → Bool
  | _,[] => true
  | s,fs::rest =>
    let z := factorBound fs
    decide (z.multiple=s ∧ z.threshold ≤ max s J ∧ 0 < z.den ∧ z.num*B ≤ A*z.den) &&
      checkRows J A B (s+1) rest

theorem rows_sound {J A B lo : ℕ} (xs : List FactorRow) (h : checkRows J A B lo xs=true) :
    ∀ j s : ℕ, J ≤ j → s ≤ j → lo ≤ s → s < lo+xs.length →
    (Nat.lcmUpto j*s).divisors.card*B ≤ (Nat.lcmUpto j).divisors.card*A := by
  induction xs generalizing lo with
  | nil => simp only [List.length_nil,Nat.add_zero]; omega
  | cons fs rest ih =>
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨he,ht,hp,hr⟩,hrest⟩ := h
    intro j s hj hs hl hu
    rcases eq_or_lt_of_le hl with rfl|hlt
    · have hz := (factorBound_sound fs j (ht.trans (max_le hs hj)) hp).2
      rw [he] at hz
      exact weakenFrac hz hr hp
    · exact ih hrest j s hj hs hlt (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hu)

def nextEnvelope (e : Envelope) (K A B : ℕ) (xs : List FactorRow)
    (hk : K=e.K+xs.length) (hb : 0 < B) (hr : e.num*B ≤ A*e.den)
    (hx : checkRows e.J A B (e.K+1) xs=true) : Envelope :=
  ⟨e.J,K,A,B,hb,by
    intro j s hj hs hsj hsk
    by_cases h : s ≤ e.K
    · exact weakenFrac (e.sound j s hj hs hsj h) hr e.den_pos
    · exact rows_sound xs hx j s hj hsj (by omega) (by omega)⟩

end OMA.LowellFinite

namespace OMA.LowellFinite

structure Value where
  n : ℕ
  count : ℕ
  sound : n.divisors.card=count

def unitValue : Value := ⟨1,1,by simp⟩

def primeValue (p e n c : ℕ) (hp : p.Prime) (hn : p^e=n) (hc : e+1=c) : Value :=
  ⟨n,c,by rw [← hn,← hc]; simp [Nat.divisors_prime_pow hp]⟩

def mulValue (x y : Value) (m c : ℕ) (hm : x.n*y.n=m) (hc : x.count*y.count=c)
    (hcop : Nat.gcd x.n y.n=1) : Value :=
  ⟨m,c,by rw [← hm,← hc,(show x.n.Coprime y.n from hcop).card_divisors_mul,x.sound,y.sound]⟩

def productValue (x y : Value) (hcop : Nat.gcd x.n y.n=1 := by decide +kernel) : Value :=
  ⟨x.n*y.n,x.count*y.count,by rw [(show x.n.Coprime y.n from hcop).card_divisors_mul,x.sound,y.sound]⟩

end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1

def span (test : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => test (lo+k) && span test lo k

theorem span_sound {test : ℕ → Bool} {lo len : ℕ} (h : span test lo len=true) :
    ∀ s : ℕ, lo ≤ s → s < lo+len → test s=true := by
  induction len with
  | zero => omega
  | succ k ih =>
    obtain ⟨hx,hr⟩ := Bool.and_eq_true_iff.mp h
    intro s hl hu
    rcases eq_or_lt_of_le (show s ≤ lo+k by omega) with rfl|hs
    · exact hx
    · exact ih hr s hl hs

inductive Group where
  | count (width : ℕ) (v : Value)
  | fast (width : ℕ) (v : Value) (env : Envelope)
  | deep (m d : ℕ)
  | known

def Group.width : Group → ℕ
  | .count w _ => w
  | .fast w _ _ => w
  | _ => 1

def width (xs : List Group) := (xs.map Group.width).sum

def good (n : ℕ) : Prop := n∈listed ∨
  ∃ m : ℕ, 0 < m ∧ m < n ∧ (n.divisors.card ≤ m.divisors.card ∨
    ∃ d∈m.divisors \ n.divisors, ∀ c∈n.divisors \ m.divisors,d < c)

def checkGroup (j b c start : ℕ) : Group → Bool
  | .known => listed.contains (b*start)
  | .deep m d => deepTest m (b*start) d
  | .fast w v env =>
    decide (0 < v.n ∧ v.n < b*start ∧ env.J ≤ j ∧
      start+w ≤ env.K+1 ∧ c*env.num ≤ v.count*env.den)
  | .count w v =>
    decide (0 < v.n ∧ v.n < b*start) &&
    span (fun s => let z := multipleCount b c 10 s; decide (0 < z ∧ z ≤ v.count)) start w

theorem group_sound {j b c start s : ℕ} (hb : Nat.lcmUpto j=b) (hsj : s ≤ j)
    (hpos : 0 < s) (hc : b.divisors.card=c) {g : Group}
    (h : checkGroup j b c start g=true) (hs : start ≤ s) (ht : s < start+g.width) : good (b*s) := by
  cases g with
  | known =>
    have he : s=start := by simp only [Group.width] at ht; omega
    exact Or.inl (by simpa [checkGroup,he] using h)
  | deep m d =>
    have he : s=start := by simp only [Group.width] at ht; omega
    subst s
    obtain ⟨hm,hmn,hd,hfirst⟩ := deepTest_sound h
    exact Or.inr ⟨m,hm,hmn,Or.inr ⟨d,hd,hfirst⟩⟩
  | fast w v env =>
    obtain ⟨hm,hlt,hJ,hK,hmul⟩ := of_decide_eq_true h
    change s < start+w at ht
    have he := env.sound j s hJ hpos hsj (by omega)
    rw [hb,hc] at he
    have hz := Nat.le_of_mul_le_mul_right (he.trans hmul) env.den_pos
    exact Or.inr ⟨v.n,hm,hlt.trans_le (Nat.mul_le_mul_left b hs),Or.inl (hz.trans v.sound.ge)⟩
  | count w v =>
    simp only [checkGroup,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hm,hlt⟩,hc'⟩ := h
    have hz := of_decide_eq_true (span_sound hc' s hs ht)
    exact Or.inr ⟨v.n,hm,hlt.trans_le (Nat.mul_le_mul_left b hs),Or.inl
      ((multipleCount_sound hc 10 s hz.1).le.trans (hz.2.trans v.sound.ge))⟩

def checkGroups (j b c : ℕ) : ℕ → List Group → Bool
  | _,[] => true
  | start,g::rest => checkGroup j b c start g && checkGroups j b c (start+g.width) rest

theorem groups_sound {j b c : ℕ} (hb : Nat.lcmUpto j=b) (hc : b.divisors.card=c) (xs : List Group) {start s : ℕ}
    (hsj : s ≤ j) (hpos : 0 < s) (h : checkGroups j b c start xs=true) (hs : start ≤ s) (ht : s < start+width xs) : good (b*s) := by
  induction xs generalizing start with
  | nil => simp [width] at ht; omega
  | cons g xs ih =>
    obtain ⟨hg,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : s < start+g.width
    · exact group_sound hb hsj hpos hc hg hs he
    · apply ih hr (by omega)
      simp only [width,List.map_cons,List.sum_cons] at ht ⊢
      omega

end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1

def RangeProof (a u b next : ℕ) : Prop := Nat.lcmUpto a=b →
  Nat.lcmUpto u=next ∧ ∀ j : ℕ, a ≤ j → j < u → ∀ s : ℕ, 0 < s → s ≤ j →
    Nat.lcmUpto j*s < Nat.lcmUpto (j+1) → good (Nat.lcmUpto j*s)

theorem combine {a b c x y z : ℕ} (hp : RangeProof a b x y) (hq : RangeProof b c y z) :
    RangeProof a c x z := by
  intro h
  obtain ⟨hy,h₁⟩ := hp h
  obtain ⟨hz,h₂⟩ := hq hy
  refine ⟨hz,fun j hl hu => ?_⟩
  by_cases hj : j < b
  · exact h₁ j hl hj
  · exact h₂ j (by omega) hu

private theorem lcmStep (j : ℕ) : Nat.lcmUpto (j+1)=Nat.lcm (j+1) (Nat.lcmUpto j) := by
  unfold Nat.lcmUpto
  have hi : insert (j+1) (Finset.Icc 1 j) = Finset.Icc 1 (j+1) := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [← hi,Finset.lcm_insert]
  rfl

theorem leaf {a u b next c : ℕ} (xs : List Group)
    (ha : a < u) (hp : span (fun j => b % j == 0) (a+1) (u-(a+1))=true)
    (hv : Nat.lcm u b=next) (hw : next=b*(1+width xs))
    (hc : b.divisors.card=c) (hx : checkGroups (u-1) b c 1 xs=true) :
    RangeProof a u b next := by
  intro hbase
  have flat (j : ℕ) (hl : a ≤ j) (hu : j < u) : Nat.lcmUpto j=b := by
    induction j,hl using Nat.le_induction with
    | base => exact hbase
    | succ j hj ih =>
      have hd : j+1 ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp
        (span_sound hp (j+1) (by omega) (by omega)))
      rw [lcmStep,ih (by omega),Nat.lcm_eq_right hd]
  have hnext : Nat.lcmUpto u=next := by
    have h := lcmStep (u-1)
    rw [show u-1+1=u by omega,flat (u-1) (by omega) (by omega),hv] at h
    exact h
  refine ⟨hnext,fun j hl hu s hs hsj hlt => ?_⟩
  rw [flat _ hl hu] at hlt ⊢
  by_cases h : j+1=u
  · rw [h,hnext,hw] at hlt
    have hj : u-1=j := by omega
    rw [hj] at hx
    exact groups_sound (flat _ hl hu) hc xs hsj hs hx hs (Nat.lt_of_mul_lt_mul_left hlt)
  · rw [flat (j+1) (by omega) (by omega)] at hlt
    exact False.elim ((Nat.le_mul_of_pos_right b hs).not_gt hlt)

theorem to_H1 {z : ℕ} (h : RangeProof 0 1021 1 z) : H1 := by
  have hh := (h (by simp [Nat.lcmUpto])).2
  intro j s hj hs hsj
  dsimp only
  intro hnext hnot
  exact (hh j (Nat.zero_le _) hj s hs hsj hnext).resolve_left hnot

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env0x1 : Envelope := nextEnvelope (emptyEnvelope 0) 1 1 1 [
[]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env0x3 : Envelope := nextEnvelope env0x1 3 3 2 [
[(2,1,1)],
[(3,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env0x5 : Envelope := nextEnvelope env0x3 5 5 3 [
[(2,2,2)],
[(5,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env0x19 : Envelope := nextEnvelope env0x5 19 2 1 [
[(2,1,2),(3,1,1)],
[(7,1,1)],
[(2,3,3)],
[(3,2,2)],
[(2,1,3),(5,1,1)],
[(11,1,1)],
[(2,2,3),(3,1,2)],
[(13,1,1)],
[(2,1,3),(7,1,1)],
[(3,1,2),(5,1,1)],
[(2,4,4)],
[(17,1,1)],
[(2,1,4),(3,2,2)],
[(19,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env0x23 : Envelope := nextEnvelope env0x19 23 21 10 [
[(2,2,4),(5,1,1)],
[(3,1,2),(7,1,1)],
[(2,1,4),(11,1,1)],
[(23,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env0x31 : Envelope := nextEnvelope env0x23 31 32 15 [
[(2,3,4),(3,1,2)],
[(5,2,2)],
[(2,1,4),(13,1,1)],
[(3,3,3)],
[(2,2,4),(7,1,1)],
[(29,1,1)],
[(2,1,4),(3,1,3),(5,1,2)],
[(31,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x1 : Envelope := nextEnvelope (emptyEnvelope 32) 1 1 1 [
[]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x2 : Envelope := nextEnvelope env32x1 2 7 6 [
[(2,1,5)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x3 : Envelope := nextEnvelope env32x2 3 5 4 [
[(3,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x5 : Envelope := nextEnvelope env32x3 5 4 3 [
[(2,2,5)],
[(5,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x6 : Envelope := nextEnvelope env32x5 6 35 24 [
[(2,1,5),(3,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x9 : Envelope := nextEnvelope env32x6 9 3 2 [
[(7,1,1)],
[(2,3,5)],
[(3,2,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x11 : Envelope := nextEnvelope env32x9 11 14 9 [
[(2,1,5),(5,1,2)],
[(11,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x13 : Envelope := nextEnvelope env32x11 13 5 3 [
[(2,2,5),(3,1,3)],
[(13,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x19 : Envelope := nextEnvelope env32x13 19 7 4 [
[(2,1,5),(7,1,1)],
[(3,1,3),(5,1,2)],
[(2,4,5)],
[(17,1,1)],
[(2,1,5),(3,2,3)],
[(19,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x20 : Envelope := nextEnvelope env32x19 20 16 9 [
[(2,2,5),(5,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x27 : Envelope := nextEnvelope env32x20 27 15 8 [
[(3,1,3),(7,1,1)],
[(2,1,5),(11,1,1)],
[(23,1,1)],
[(2,3,5),(3,1,3)],
[(5,2,2)],
[(2,1,5),(13,1,1)],
[(3,3,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x41 : Envelope := nextEnvelope env32x27 41 2 1 [
[(2,2,5),(7,1,1)],
[(29,1,1)],
[(2,1,5),(3,1,3),(5,1,2)],
[(31,1,1)],
[(2,5,5)],
[(3,1,3),(11,1,1)],
[(2,1,5),(17,1,1)],
[(5,1,2),(7,1,1)],
[(2,2,5),(3,2,3)],
[(37,1,1)],
[(2,1,5),(19,1,1)],
[(3,1,3),(13,1,1)],
[(2,3,5),(5,1,2)],
[(41,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x59 : Envelope := nextEnvelope env32x41 59 35 16 [
[(2,1,5),(3,1,3),(7,1,1)],
[(43,1,1)],
[(2,2,5),(11,1,1)],
[(3,2,3),(5,1,2)],
[(2,1,5),(23,1,1)],
[(47,1,1)],
[(2,4,5),(3,1,3)],
[(7,2,2)],
[(2,1,5),(5,2,2)],
[(3,1,3),(17,1,1)],
[(2,2,5),(13,1,1)],
[(53,1,1)],
[(2,1,5),(3,3,3)],
[(5,1,2),(11,1,1)],
[(2,3,5),(7,1,2)],
[(3,1,3),(19,1,1)],
[(2,1,5),(29,1,1)],
[(59,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env32x63 : Envelope := nextEnvelope env32x59 63 20 9 [
[(2,2,5),(3,1,3),(5,1,2)],
[(61,1,1)],
[(2,1,5),(31,1,1)],
[(3,2,3),(7,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x1 : Envelope := nextEnvelope (emptyEnvelope 64) 1 1 1 [
[]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x2 : Envelope := nextEnvelope env64x1 2 8 7 [
[(2,1,6)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x3 : Envelope := nextEnvelope env64x2 3 5 4 [
[(3,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x4 : Envelope := nextEnvelope env64x3 4 9 7 [
[(2,2,6)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x5 : Envelope := nextEnvelope env64x4 5 4 3 [
[(5,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x8 : Envelope := nextEnvelope env64x5 8 10 7 [
[(2,1,6),(3,1,3)],
[(7,1,2)],
[(2,3,6)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x9 : Envelope := nextEnvelope env64x8 9 3 2 [
[(3,2,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x11 : Envelope := nextEnvelope env64x9 11 32 21 [
[(2,1,6),(5,1,2)],
[(11,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x14 : Envelope := nextEnvelope env64x11 14 45 28 [
[(2,2,6),(3,1,3)],
[(13,1,1)],
[(2,1,6),(7,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x17 : Envelope := nextEnvelope env64x14 17 5 3 [
[(3,1,3),(5,1,2)],
[(2,4,6)],
[(17,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x23 : Envelope := nextEnvelope env64x17 23 12 7 [
[(2,1,6),(3,2,3)],
[(19,1,1)],
[(2,2,6),(5,1,2)],
[(3,1,3),(7,1,2)],
[(2,1,6),(11,1,1)],
[(23,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x29 : Envelope := nextEnvelope env64x23 29 25 14 [
[(2,3,6),(3,1,3)],
[(5,2,2)],
[(2,1,6),(13,1,1)],
[(3,3,3)],
[(2,2,6),(7,1,2)],
[(29,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x35 : Envelope := nextEnvelope env64x29 35 40 21 [
[(2,1,6),(3,1,3),(5,1,2)],
[(31,1,1)],
[(2,5,6)],
[(3,1,3),(11,1,1)],
[(2,1,6),(17,1,1)],
[(5,1,2),(7,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x44 : Envelope := nextEnvelope env64x35 44 27 14 [
[(2,2,6),(3,2,3)],
[(37,1,1)],
[(2,1,6),(19,1,1)],
[(3,1,3),(13,1,1)],
[(2,3,6),(5,1,2)],
[(41,1,1)],
[(2,1,6),(3,1,3),(7,1,2)],
[(43,1,1)],
[(2,2,6),(11,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x59 : Envelope := nextEnvelope env64x44 59 2 1 [
[(3,2,3),(5,1,2)],
[(2,1,6),(23,1,1)],
[(47,1,1)],
[(2,4,6),(3,1,3)],
[(7,2,2)],
[(2,1,6),(5,2,2)],
[(3,1,3),(17,1,1)],
[(2,2,6),(13,1,1)],
[(53,1,1)],
[(2,1,6),(3,3,3)],
[(5,1,2),(11,1,1)],
[(2,3,6),(7,1,2)],
[(3,1,3),(19,1,1)],
[(2,1,6),(29,1,1)],
[(59,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x91 : Envelope := nextEnvelope env64x59 91 15 7 [
[(2,2,6),(3,1,3),(5,1,2)],
[(61,1,1)],
[(2,1,6),(31,1,1)],
[(3,2,3),(7,1,2)],
[(2,6,6)],
[(5,1,2),(13,1,1)],
[(2,1,6),(3,1,3),(11,1,1)],
[(67,1,1)],
[(2,2,6),(17,1,1)],
[(3,1,3),(23,1,1)],
[(2,1,6),(5,1,2),(7,1,2)],
[(71,1,1)],
[(2,3,6),(3,2,3)],
[(73,1,1)],
[(2,1,6),(37,1,1)],
[(3,1,3),(5,2,2)],
[(2,2,6),(19,1,1)],
[(7,1,2),(11,1,1)],
[(2,1,6),(3,1,3),(13,1,1)],
[(79,1,1)],
[(2,4,6),(5,1,2)],
[(3,4,4)],
[(2,1,6),(41,1,1)],
[(83,1,1)],
[(2,2,6),(3,1,4),(7,1,2)],
[(5,1,2),(17,1,1)],
[(2,1,6),(43,1,1)],
[(3,1,4),(29,1,1)],
[(2,3,6),(11,1,1)],
[(89,1,1)],
[(2,1,6),(3,2,4),(5,1,2)],
[(7,1,2),(13,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x109 : Envelope := nextEnvelope env64x91 109 15 7 [
[(2,2,6),(23,1,1)],
[(3,1,4),(31,1,1)],
[(2,1,6),(47,1,1)],
[(5,1,2),(19,1,1)],
[(2,5,6),(3,1,4)],
[(97,1,1)],
[(2,1,6),(7,2,2)],
[(3,2,4),(11,1,1)],
[(2,2,6),(5,2,2)],
[(101,1,1)],
[(2,1,6),(3,1,4),(17,1,1)],
[(103,1,1)],
[(2,3,6),(13,1,1)],
[(3,1,4),(5,1,2),(7,1,2)],
[(2,1,6),(53,1,1)],
[(107,1,1)],
[(2,2,6),(3,3,4)],
[(109,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env64x127 : Envelope := nextEnvelope env64x109 127 16 7 [
[(2,1,6),(5,1,2),(11,1,1)],
[(3,1,4),(37,1,1)],
[(2,4,6),(7,1,2)],
[(113,1,1)],
[(2,1,6),(3,1,4),(19,1,1)],
[(5,1,2),(23,1,1)],
[(2,2,6),(29,1,1)],
[(3,2,4),(13,1,1)],
[(2,1,6),(59,1,1)],
[(7,1,2),(17,1,1)],
[(2,3,6),(3,1,4),(5,1,2)],
[(11,2,2)],
[(2,1,6),(61,1,1)],
[(3,1,4),(41,1,1)],
[(2,2,6),(31,1,1)],
[(5,3,3)],
[(2,1,6),(3,2,4),(7,1,2)],
[(127,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x1 : Envelope := nextEnvelope (emptyEnvelope 128) 1 1 1 [
[]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x2 : Envelope := nextEnvelope env128x1 2 9 8 [
[(2,1,7)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x3 : Envelope := nextEnvelope env128x2 3 6 5 [
[(3,1,4)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x5 : Envelope := nextEnvelope env128x3 5 5 4 [
[(2,2,7)],
[(5,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x7 : Envelope := nextEnvelope env128x5 7 27 20 [
[(2,1,7),(3,1,4)],
[(7,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x8 : Envelope := nextEnvelope env128x7 8 11 8 [
[(2,3,7)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x9 : Envelope := nextEnvelope env128x8 9 7 5 [
[(3,2,4)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x11 : Envelope := nextEnvelope env128x9 11 45 32 [
[(2,1,7),(5,1,3)],
[(11,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x17 : Envelope := nextEnvelope env128x11 17 3 2 [
[(2,2,7),(3,1,4)],
[(13,1,1)],
[(2,1,7),(7,1,2)],
[(3,1,4),(5,1,3)],
[(2,4,7)],
[(17,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x20 : Envelope := nextEnvelope env128x17 20 63 40 [
[(2,1,7),(3,2,4)],
[(19,1,1)],
[(2,2,7),(5,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x23 : Envelope := nextEnvelope env128x20 23 8 5 [
[(3,1,4),(7,1,2)],
[(2,1,7),(11,1,2)],
[(23,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x25 : Envelope := nextEnvelope env128x23 25 33 20 [
[(2,3,7),(3,1,4)],
[(5,2,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x35 : Envelope := nextEnvelope env128x25 35 27 16 [
[(2,1,7),(13,1,1)],
[(3,3,4)],
[(2,2,7),(7,1,2)],
[(29,1,1)],
[(2,1,7),(3,1,4),(5,1,3)],
[(31,1,1)],
[(2,5,7)],
[(3,1,4),(11,1,2)],
[(2,1,7),(17,1,1)],
[(5,1,3),(7,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x38 : Envelope := nextEnvelope env128x35 38 7 4 [
[(2,2,7),(3,2,4)],
[(37,1,1)],
[(2,1,7),(19,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x51 : Envelope := nextEnvelope env128x38 51 9 5 [
[(3,1,4),(13,1,1)],
[(2,3,7),(5,1,3)],
[(41,1,1)],
[(2,1,7),(3,1,4),(7,1,2)],
[(43,1,1)],
[(2,2,7),(11,1,2)],
[(3,2,4),(5,1,3)],
[(2,1,7),(23,1,1)],
[(47,1,1)],
[(2,4,7),(3,1,4)],
[(7,2,2)],
[(2,1,7),(5,2,3)],
[(3,1,4),(17,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x71 : Envelope := nextEnvelope env128x51 71 15 8 [
[(2,2,7),(13,1,1)],
[(53,1,1)],
[(2,1,7),(3,3,4)],
[(5,1,3),(11,1,2)],
[(2,3,7),(7,1,2)],
[(3,1,4),(19,1,1)],
[(2,1,7),(29,1,1)],
[(59,1,1)],
[(2,2,7),(3,1,4),(5,1,3)],
[(61,1,1)],
[(2,1,7),(31,1,1)],
[(3,2,4),(7,1,2)],
[(2,6,7)],
[(5,1,3),(13,1,1)],
[(2,1,7),(3,1,4),(11,1,2)],
[(67,1,1)],
[(2,2,7),(17,1,1)],
[(3,1,4),(23,1,1)],
[(2,1,7),(5,1,3),(7,1,2)],
[(71,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x77 : Envelope := nextEnvelope env128x71 77 77 40 [
[(2,3,7),(3,2,4)],
[(73,1,1)],
[(2,1,7),(37,1,1)],
[(3,1,4),(5,2,3)],
[(2,2,7),(19,1,1)],
[(7,1,2),(11,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x103 : Envelope := nextEnvelope env128x77 103 81 40 [
[(2,1,7),(3,1,4),(13,1,1)],
[(79,1,1)],
[(2,4,7),(5,1,3)],
[(3,4,4)],
[(2,1,7),(41,1,1)],
[(83,1,1)],
[(2,2,7),(3,1,4),(7,1,2)],
[(5,1,3),(17,1,1)],
[(2,1,7),(43,1,1)],
[(3,1,4),(29,1,1)],
[(2,3,7),(11,1,2)],
[(89,1,1)],
[(2,1,7),(3,2,4),(5,1,3)],
[(7,1,2),(13,1,1)],
[(2,2,7),(23,1,1)],
[(3,1,4),(31,1,1)],
[(2,1,7),(47,1,1)],
[(5,1,3),(19,1,1)],
[(2,5,7),(3,1,4)],
[(97,1,1)],
[(2,1,7),(7,2,2)],
[(3,2,4),(11,1,2)],
[(2,2,7),(5,2,3)],
[(101,1,1)],
[(2,1,7),(3,1,4),(17,1,1)],
[(103,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x116 : Envelope := nextEnvelope env128x103 116 33 16 [
[(2,3,7),(13,1,1)],
[(3,1,4),(5,1,3),(7,1,2)],
[(2,1,7),(53,1,1)],
[(107,1,1)],
[(2,2,7),(3,3,4)],
[(109,1,1)],
[(2,1,7),(5,1,3),(11,1,2)],
[(3,1,4),(37,1,1)],
[(2,4,7),(7,1,2)],
[(113,1,1)],
[(2,1,7),(3,1,4),(19,1,1)],
[(5,1,3),(23,1,1)],
[(2,2,7),(29,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x129 : Envelope := nextEnvelope env128x116 129 21 10 [
[(3,2,4),(13,1,1)],
[(2,1,7),(59,1,1)],
[(7,1,2),(17,1,1)],
[(2,3,7),(3,1,4),(5,1,3)],
[(11,2,2)],
[(2,1,7),(61,1,1)],
[(3,1,4),(41,1,1)],
[(2,2,7),(31,1,1)],
[(5,3,3)],
[(2,1,7),(3,2,4),(7,1,2)],
[(127,1,1)],
[(2,7,7)],
[(3,1,4),(43,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x155 : Envelope := nextEnvelope env128x129 155 135 64 [
[(2,1,7),(5,1,3),(13,1,1)],
[(131,1,1)],
[(2,2,7),(3,1,4),(11,1,2)],
[(7,1,2),(19,1,1)],
[(2,1,7),(67,1,1)],
[(3,3,4),(5,1,3)],
[(2,3,7),(17,1,1)],
[(137,1,1)],
[(2,1,7),(3,1,4),(23,1,1)],
[(139,1,1)],
[(2,2,7),(5,1,3),(7,1,2)],
[(3,1,4),(47,1,1)],
[(2,1,7),(71,1,1)],
[(11,1,2),(13,1,1)],
[(2,4,7),(3,2,4)],
[(5,1,3),(29,1,1)],
[(2,1,7),(73,1,1)],
[(3,1,4),(7,2,2)],
[(2,2,7),(37,1,1)],
[(149,1,1)],
[(2,1,7),(3,1,4),(5,2,3)],
[(151,1,1)],
[(2,3,7),(19,1,1)],
[(3,2,4),(17,1,1)],
[(2,1,7),(7,1,2),(11,1,2)],
[(5,1,3),(31,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x187 : Envelope := nextEnvelope env128x155 187 9 4 [
[(2,2,7),(3,1,4),(13,1,1)],
[(157,1,1)],
[(2,1,7),(79,1,1)],
[(3,1,4),(53,1,1)],
[(2,5,7),(5,1,3)],
[(7,1,2),(23,1,1)],
[(2,1,7),(3,4,4)],
[(163,1,1)],
[(2,2,7),(41,1,1)],
[(3,1,4),(5,1,3),(11,1,2)],
[(2,1,7),(83,1,1)],
[(167,1,1)],
[(2,3,7),(3,1,4),(7,1,2)],
[(13,2,2)],
[(2,1,7),(5,1,3),(17,1,1)],
[(3,2,4),(19,1,1)],
[(2,2,7),(43,1,1)],
[(173,1,1)],
[(2,1,7),(3,1,4),(29,1,1)],
[(5,2,3),(7,1,2)],
[(2,4,7),(11,1,2)],
[(3,1,4),(59,1,1)],
[(2,1,7),(89,1,1)],
[(179,1,1)],
[(2,2,7),(3,2,4),(5,1,3)],
[(181,1,1)],
[(2,1,7),(7,1,2),(13,1,2)],
[(3,1,4),(61,1,1)],
[(2,3,7),(23,1,1)],
[(5,1,3),(37,1,1)],
[(2,1,7),(3,1,4),(31,1,1)],
[(11,1,2),(17,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x219 : Envelope := nextEnvelope env128x187 219 9 4 [
[(2,2,7),(47,1,1)],
[(3,3,4),(7,1,2)],
[(2,1,7),(5,1,3),(19,1,1)],
[(191,1,1)],
[(2,6,7),(3,1,4)],
[(193,1,1)],
[(2,1,7),(97,1,1)],
[(3,1,4),(5,1,3),(13,1,2)],
[(2,2,7),(7,2,2)],
[(197,1,1)],
[(2,1,7),(3,2,4),(11,1,2)],
[(199,1,1)],
[(2,3,7),(5,2,3)],
[(3,1,4),(67,1,1)],
[(2,1,7),(101,1,1)],
[(7,1,2),(29,1,1)],
[(2,2,7),(3,1,4),(17,1,1)],
[(5,1,3),(41,1,1)],
[(2,1,7),(103,1,1)],
[(3,2,4),(23,1,1)],
[(2,4,7),(13,1,2)],
[(11,1,2),(19,1,1)],
[(2,1,7),(3,1,4),(5,1,3),(7,1,2)],
[(211,1,1)],
[(2,2,7),(53,1,1)],
[(3,1,4),(71,1,1)],
[(2,1,7),(107,1,1)],
[(5,1,3),(43,1,1)],
[(2,3,7),(3,3,4)],
[(7,1,2),(31,1,1)],
[(2,1,7),(109,1,1)],
[(3,1,4),(73,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x251 : Envelope := nextEnvelope env128x219 251 9 4 [
[(2,2,7),(5,1,3),(11,1,2)],
[(13,1,2),(17,1,1)],
[(2,1,7),(3,1,4),(37,1,1)],
[(223,1,1)],
[(2,5,7),(7,1,2)],
[(3,2,4),(5,2,3)],
[(2,1,7),(113,1,1)],
[(227,1,1)],
[(2,2,7),(3,1,4),(19,1,1)],
[(229,1,1)],
[(2,1,7),(5,1,3),(23,1,1)],
[(3,1,4),(7,1,2),(11,1,2)],
[(2,3,7),(29,1,1)],
[(233,1,1)],
[(2,1,7),(3,2,4),(13,1,2)],
[(5,1,3),(47,1,1)],
[(2,2,7),(59,1,1)],
[(3,1,4),(79,1,1)],
[(2,1,7),(7,1,2),(17,1,1)],
[(239,1,1)],
[(2,4,7),(3,1,4),(5,1,3)],
[(241,1,1)],
[(2,1,7),(11,2,2)],
[(3,5,5)],
[(2,2,7),(61,1,1)],
[(5,1,3),(7,2,2)],
[(2,1,7),(3,1,5),(41,1,1)],
[(13,1,2),(19,1,1)],
[(2,3,7),(31,1,1)],
[(3,1,5),(83,1,1)],
[(2,1,7),(5,3,3)],
[(251,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env128x255 : Envelope := nextEnvelope env128x251 255 9 4 [
[(2,2,7),(3,2,5),(7,1,2)],
[(11,1,2),(23,1,1)],
[(2,1,7),(127,1,1)],
[(3,1,5),(5,1,3),(17,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x1 : Envelope := nextEnvelope (emptyEnvelope 256) 1 1 1 [
[]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x2 : Envelope := nextEnvelope env256x1 2 10 9 [
[(2,1,8)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x3 : Envelope := nextEnvelope env256x2 3 7 6 [
[(3,1,5)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x4 : Envelope := nextEnvelope env256x3 4 11 9 [
[(2,2,8)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x5 : Envelope := nextEnvelope env256x4 5 5 4 [
[(5,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x6 : Envelope := nextEnvelope env256x5 6 35 27 [
[(2,1,8),(3,1,5)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x9 : Envelope := nextEnvelope env256x6 9 4 3 [
[(7,1,2)],
[(2,3,8)],
[(3,2,5)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x11 : Envelope := nextEnvelope env256x9 11 25 18 [
[(2,1,8),(5,1,3)],
[(11,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x13 : Envelope := nextEnvelope env256x11 13 77 54 [
[(2,2,8),(3,1,5)],
[(13,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x16 : Envelope := nextEnvelope env256x13 16 40 27 [
[(2,1,8),(7,1,2)],
[(3,1,5),(5,1,3)],
[(2,4,8)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x19 : Envelope := nextEnvelope env256x16 19 3 2 [
[(17,1,1)],
[(2,1,8),(3,2,5)],
[(19,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x20 : Envelope := nextEnvelope env256x19 20 55 36 [
[(2,2,8),(5,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x27 : Envelope := nextEnvelope env256x20 27 14 9 [
[(3,1,5),(7,1,2)],
[(2,1,8),(11,1,2)],
[(23,1,1)],
[(2,3,8),(3,1,5)],
[(5,2,3)],
[(2,1,8),(13,1,2)],
[(3,3,5)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x33 : Envelope := nextEnvelope env256x27 33 44 27 [
[(2,2,8),(7,1,2)],
[(29,1,1)],
[(2,1,8),(3,1,5),(5,1,3)],
[(31,1,1)],
[(2,5,8)],
[(3,1,5),(11,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x41 : Envelope := nextEnvelope env256x33 41 5 3 [
[(2,1,8),(17,1,1)],
[(5,1,3),(7,1,2)],
[(2,2,8),(3,2,5)],
[(37,1,1)],
[(2,1,8),(19,1,1)],
[(3,1,5),(13,1,2)],
[(2,3,8),(5,1,3)],
[(41,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x50 : Envelope := nextEnvelope env256x41 50 140 81 [
[(2,1,8),(3,1,5),(7,1,2)],
[(43,1,1)],
[(2,2,8),(11,1,2)],
[(3,2,5),(5,1,3)],
[(2,1,8),(23,1,1)],
[(47,1,1)],
[(2,4,8),(3,1,5)],
[(7,2,2)],
[(2,1,8),(5,2,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x55 : Envelope := nextEnvelope env256x50 55 7 4 [
[(3,1,5),(17,1,1)],
[(2,2,8),(13,1,2)],
[(53,1,1)],
[(2,1,8),(3,3,5)],
[(5,1,3),(11,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x59 : Envelope := nextEnvelope env256x55 59 16 9 [
[(2,3,8),(7,1,2)],
[(3,1,5),(19,1,1)],
[(2,1,8),(29,1,1)],
[(59,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x67 : Envelope := nextEnvelope env256x59 67 385 216 [
[(2,2,8),(3,1,5),(5,1,3)],
[(61,1,1)],
[(2,1,8),(31,1,1)],
[(3,2,5),(7,1,2)],
[(2,6,8)],
[(5,1,3),(13,1,2)],
[(2,1,8),(3,1,5),(11,1,2)],
[(67,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x69 : Envelope := nextEnvelope env256x67 69 11 6 [
[(2,2,8),(17,1,1)],
[(3,1,5),(23,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x83 : Envelope := nextEnvelope env256x69 83 50 27 [
[(2,1,8),(5,1,3),(7,1,2)],
[(71,1,1)],
[(2,3,8),(3,2,5)],
[(73,1,1)],
[(2,1,8),(37,1,1)],
[(3,1,5),(5,2,3)],
[(2,2,8),(19,1,1)],
[(7,1,2),(11,1,2)],
[(2,1,8),(3,1,5),(13,1,2)],
[(79,1,1)],
[(2,4,8),(5,1,3)],
[(3,4,5)],
[(2,1,8),(41,1,1)],
[(83,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x101 : Envelope := nextEnvelope env256x83 101 154 81 [
[(2,2,8),(3,1,5),(7,1,2)],
[(5,1,3),(17,1,1)],
[(2,1,8),(43,1,1)],
[(3,1,5),(29,1,1)],
[(2,3,8),(11,1,2)],
[(89,1,1)],
[(2,1,8),(3,2,5),(5,1,3)],
[(7,1,2),(13,1,2)],
[(2,2,8),(23,1,1)],
[(3,1,5),(31,1,1)],
[(2,1,8),(47,1,1)],
[(5,1,3),(19,1,1)],
[(2,5,8),(3,1,5)],
[(97,1,1)],
[(2,1,8),(7,2,2)],
[(3,2,5),(11,1,2)],
[(2,2,8),(5,2,3)],
[(101,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x118 : Envelope := nextEnvelope env256x101 118 35 18 [
[(2,1,8),(3,1,5),(17,1,1)],
[(103,1,1)],
[(2,3,8),(13,1,2)],
[(3,1,5),(5,1,3),(7,1,2)],
[(2,1,8),(53,1,1)],
[(107,1,1)],
[(2,2,8),(3,3,5)],
[(109,1,1)],
[(2,1,8),(5,1,3),(11,1,2)],
[(3,1,5),(37,1,1)],
[(2,4,8),(7,1,2)],
[(113,1,1)],
[(2,1,8),(3,1,5),(19,1,1)],
[(5,1,3),(23,1,1)],
[(2,2,8),(29,1,1)],
[(3,2,5),(13,1,2)],
[(2,1,8),(59,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x139 : Envelope := nextEnvelope env256x118 139 2 1 [
[(7,1,2),(17,1,1)],
[(2,3,8),(3,1,5),(5,1,3)],
[(11,2,2)],
[(2,1,8),(61,1,1)],
[(3,1,5),(41,1,1)],
[(2,2,8),(31,1,1)],
[(5,3,3)],
[(2,1,8),(3,2,5),(7,1,2)],
[(127,1,1)],
[(2,7,8)],
[(3,1,5),(43,1,1)],
[(2,1,8),(5,1,3),(13,1,2)],
[(131,1,1)],
[(2,2,8),(3,1,5),(11,1,2)],
[(7,1,2),(19,1,1)],
[(2,1,8),(67,1,1)],
[(3,3,5),(5,1,3)],
[(2,3,8),(17,1,1)],
[(137,1,1)],
[(2,1,8),(3,1,5),(23,1,1)],
[(139,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x167 : Envelope := nextEnvelope env256x139 167 55 27 [
[(2,2,8),(5,1,3),(7,1,2)],
[(3,1,5),(47,1,1)],
[(2,1,8),(71,1,1)],
[(11,1,2),(13,1,2)],
[(2,4,8),(3,2,5)],
[(5,1,3),(29,1,1)],
[(2,1,8),(73,1,1)],
[(3,1,5),(7,2,2)],
[(2,2,8),(37,1,1)],
[(149,1,1)],
[(2,1,8),(3,1,5),(5,2,3)],
[(151,1,1)],
[(2,3,8),(19,1,1)],
[(3,2,5),(17,1,1)],
[(2,1,8),(7,1,2),(11,1,2)],
[(5,1,3),(31,1,1)],
[(2,2,8),(3,1,5),(13,1,2)],
[(157,1,1)],
[(2,1,8),(79,1,1)],
[(3,1,5),(53,1,1)],
[(2,5,8),(5,1,3)],
[(7,1,2),(23,1,1)],
[(2,1,8),(3,4,5)],
[(163,1,1)],
[(2,2,8),(41,1,1)],
[(3,1,5),(5,1,3),(11,1,2)],
[(2,1,8),(83,1,1)],
[(167,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x169 : Envelope := nextEnvelope env256x167 169 56 27 [
[(2,3,8),(3,1,5),(7,1,2)],
[(13,2,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x201 : Envelope := nextEnvelope env256x169 201 25 12 [
[(2,1,8),(5,1,3),(17,1,1)],
[(3,2,5),(19,1,1)],
[(2,2,8),(43,1,1)],
[(173,1,1)],
[(2,1,8),(3,1,5),(29,1,1)],
[(5,2,3),(7,1,2)],
[(2,4,8),(11,1,2)],
[(3,1,5),(59,1,1)],
[(2,1,8),(89,1,1)],
[(179,1,1)],
[(2,2,8),(3,2,5),(5,1,3)],
[(181,1,1)],
[(2,1,8),(7,1,2),(13,1,2)],
[(3,1,5),(61,1,1)],
[(2,3,8),(23,1,1)],
[(5,1,3),(37,1,1)],
[(2,1,8),(3,1,5),(31,1,1)],
[(11,1,2),(17,1,1)],
[(2,2,8),(47,1,1)],
[(3,3,5),(7,1,2)],
[(2,1,8),(5,1,3),(19,1,1)],
[(191,1,1)],
[(2,6,8),(3,1,5)],
[(193,1,1)],
[(2,1,8),(97,1,1)],
[(3,1,5),(5,1,3),(13,1,2)],
[(2,2,8),(7,2,2)],
[(197,1,1)],
[(2,1,8),(3,2,5),(11,1,2)],
[(199,1,1)],
[(2,3,8),(5,2,3)],
[(3,1,5),(67,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x203 : Envelope := nextEnvelope env256x201 203 25 12 [
[(2,1,8),(101,1,1)],
[(7,1,2),(29,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x209 : Envelope := nextEnvelope env256x203 209 77 36 [
[(2,2,8),(3,1,5),(17,1,1)],
[(5,1,3),(41,1,1)],
[(2,1,8),(103,1,1)],
[(3,2,5),(23,1,1)],
[(2,4,8),(13,1,2)],
[(11,1,2),(19,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x237 : Envelope := nextEnvelope env256x209 237 175 81 [
[(2,1,8),(3,1,5),(5,1,3),(7,1,2)],
[(211,1,1)],
[(2,2,8),(53,1,1)],
[(3,1,5),(71,1,1)],
[(2,1,8),(107,1,1)],
[(5,1,3),(43,1,1)],
[(2,3,8),(3,3,5)],
[(7,1,2),(31,1,1)],
[(2,1,8),(109,1,1)],
[(3,1,5),(73,1,1)],
[(2,2,8),(5,1,3),(11,1,2)],
[(13,1,2),(17,1,1)],
[(2,1,8),(3,1,5),(37,1,1)],
[(223,1,1)],
[(2,5,8),(7,1,2)],
[(3,2,5),(5,2,3)],
[(2,1,8),(113,1,1)],
[(227,1,1)],
[(2,2,8),(3,1,5),(19,1,1)],
[(229,1,1)],
[(2,1,8),(5,1,3),(23,1,1)],
[(3,1,5),(7,1,2),(11,1,2)],
[(2,3,8),(29,1,1)],
[(233,1,1)],
[(2,1,8),(3,2,5),(13,1,2)],
[(5,1,3),(47,1,1)],
[(2,2,8),(59,1,1)],
[(3,1,5),(79,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x269 : Envelope := nextEnvelope env256x237 269 20 9 [
[(2,1,8),(7,1,2),(17,1,1)],
[(239,1,1)],
[(2,4,8),(3,1,5),(5,1,3)],
[(241,1,1)],
[(2,1,8),(11,2,2)],
[(3,5,5)],
[(2,2,8),(61,1,1)],
[(5,1,3),(7,2,2)],
[(2,1,8),(3,1,5),(41,1,1)],
[(13,1,2),(19,1,1)],
[(2,3,8),(31,1,1)],
[(3,1,5),(83,1,1)],
[(2,1,8),(5,3,3)],
[(251,1,1)],
[(2,2,8),(3,2,5),(7,1,2)],
[(11,1,2),(23,1,1)],
[(2,1,8),(127,1,1)],
[(3,1,5),(5,1,3),(17,1,1)],
[(2,8,8)],
[(257,1,1)],
[(2,1,8),(3,1,5),(43,1,1)],
[(7,1,2),(37,1,1)],
[(2,2,8),(5,1,3),(13,1,2)],
[(3,2,5),(29,1,1)],
[(2,1,8),(131,1,1)],
[(263,1,1)],
[(2,3,8),(3,1,5),(11,1,2)],
[(5,1,3),(53,1,1)],
[(2,1,8),(7,1,2),(19,1,1)],
[(3,1,5),(89,1,1)],
[(2,2,8),(67,1,1)],
[(269,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x301 : Envelope := nextEnvelope env256x269 301 20 9 [
[(2,1,8),(3,3,5),(5,1,3)],
[(271,1,1)],
[(2,4,8),(17,1,1)],
[(3,1,5),(7,1,2),(13,1,2)],
[(2,1,8),(137,1,1)],
[(5,2,3),(11,1,2)],
[(2,2,8),(3,1,5),(23,1,1)],
[(277,1,1)],
[(2,1,8),(139,1,1)],
[(3,2,5),(31,1,1)],
[(2,3,8),(5,1,3),(7,1,2)],
[(281,1,1)],
[(2,1,8),(3,1,5),(47,1,1)],
[(283,1,1)],
[(2,2,8),(71,1,1)],
[(3,1,5),(5,1,3),(19,1,1)],
[(2,1,8),(11,1,2),(13,1,2)],
[(7,1,2),(41,1,1)],
[(2,5,8),(3,2,5)],
[(17,2,2)],
[(2,1,8),(5,1,3),(29,1,1)],
[(3,1,5),(97,1,1)],
[(2,2,8),(73,1,1)],
[(293,1,1)],
[(2,1,8),(3,1,5),(7,2,2)],
[(5,1,3),(59,1,1)],
[(2,3,8),(37,1,1)],
[(3,3,5),(11,1,2)],
[(2,1,8),(149,1,1)],
[(13,1,2),(23,1,1)],
[(2,2,8),(3,1,5),(5,2,3)],
[(7,1,2),(43,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x333 : Envelope := nextEnvelope env256x301 333 20 9 [
[(2,1,8),(151,1,1)],
[(3,1,5),(101,1,1)],
[(2,4,8),(19,1,1)],
[(5,1,3),(61,1,1)],
[(2,1,8),(3,2,5),(17,1,2)],
[(307,1,1)],
[(2,2,8),(7,1,2),(11,1,2)],
[(3,1,5),(103,1,1)],
[(2,1,8),(5,1,3),(31,1,1)],
[(311,1,1)],
[(2,3,8),(3,1,5),(13,1,2)],
[(313,1,1)],
[(2,1,8),(157,1,1)],
[(3,2,5),(5,1,3),(7,1,2)],
[(2,2,8),(79,1,1)],
[(317,1,1)],
[(2,1,8),(3,1,5),(53,1,1)],
[(11,1,2),(29,1,1)],
[(2,6,8),(5,1,3)],
[(3,1,5),(107,1,1)],
[(2,1,8),(7,1,2),(23,1,1)],
[(17,1,2),(19,1,1)],
[(2,2,8),(3,4,5)],
[(5,2,3),(13,1,2)],
[(2,1,8),(163,1,1)],
[(3,1,5),(109,1,1)],
[(2,3,8),(41,1,1)],
[(7,1,2),(47,1,1)],
[(2,1,8),(3,1,5),(5,1,3),(11,1,2)],
[(331,1,1)],
[(2,2,8),(83,1,1)],
[(3,2,5),(37,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x335 : Envelope := nextEnvelope env256x333 335 20 9 [
[(2,1,8),(167,1,1)],
[(5,1,3),(67,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x367 : Envelope := nextEnvelope env256x335 367 182 81 [
[(2,4,8),(3,1,5),(7,1,2)],
[(337,1,1)],
[(2,1,8),(13,2,2)],
[(3,1,5),(113,1,1)],
[(2,2,8),(5,1,3),(17,1,2)],
[(11,1,2),(31,1,1)],
[(2,1,8),(3,2,5),(19,1,1)],
[(7,3,3)],
[(2,3,8),(43,1,1)],
[(3,1,5),(5,1,3),(23,1,1)],
[(2,1,8),(173,1,1)],
[(347,1,1)],
[(2,2,8),(3,1,5),(29,1,1)],
[(349,1,1)],
[(2,1,8),(5,2,3),(7,1,3)],
[(3,3,5),(13,1,2)],
[(2,5,8),(11,1,2)],
[(353,1,1)],
[(2,1,8),(3,1,5),(59,1,1)],
[(5,1,3),(71,1,1)],
[(2,2,8),(89,1,1)],
[(3,1,5),(7,1,3),(17,1,2)],
[(2,1,8),(179,1,1)],
[(359,1,1)],
[(2,3,8),(3,2,5),(5,1,3)],
[(19,2,2)],
[(2,1,8),(181,1,1)],
[(3,1,5),(11,2,2)],
[(2,2,8),(7,1,3),(13,1,2)],
[(5,1,3),(73,1,1)],
[(2,1,8),(3,1,5),(61,1,1)],
[(367,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x399 : Envelope := nextEnvelope env256x367 399 182 81 [
[(2,4,8),(23,1,1)],
[(3,2,5),(41,1,1)],
[(2,1,8),(5,1,3),(37,1,1)],
[(7,1,3),(53,1,1)],
[(2,2,8),(3,1,5),(31,1,1)],
[(373,1,1)],
[(2,1,8),(11,1,2),(17,1,2)],
[(3,1,5),(5,3,3)],
[(2,3,8),(47,1,1)],
[(13,1,2),(29,1,1)],
[(2,1,8),(3,3,5),(7,1,3)],
[(379,1,1)],
[(2,2,8),(5,1,3),(19,1,2)],
[(3,1,5),(127,1,1)],
[(2,1,8),(191,1,1)],
[(383,1,1)],
[(2,7,8),(3,1,5)],
[(5,1,3),(7,1,3),(11,1,2)],
[(2,1,8),(193,1,1)],
[(3,2,5),(43,1,1)],
[(2,2,8),(97,1,1)],
[(389,1,1)],
[(2,1,8),(3,1,5),(5,1,3),(13,1,2)],
[(17,1,2),(23,1,1)],
[(2,3,8),(7,2,3)],
[(3,1,5),(131,1,1)],
[(2,1,8),(197,1,1)],
[(5,1,3),(79,1,1)],
[(2,2,8),(3,2,5),(11,1,2)],
[(397,1,1)],
[(2,1,8),(199,1,1)],
[(3,1,5),(7,1,3),(19,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x431 : Envelope := nextEnvelope env256x399 431 182 81 [
[(2,4,8),(5,2,3)],
[(401,1,1)],
[(2,1,8),(3,1,5),(67,1,1)],
[(13,1,2),(31,1,1)],
[(2,2,8),(101,1,1)],
[(3,4,5),(5,1,3)],
[(2,1,8),(7,1,3),(29,1,1)],
[(11,1,2),(37,1,1)],
[(2,3,8),(3,1,5),(17,1,2)],
[(409,1,1)],
[(2,1,8),(5,1,3),(41,1,1)],
[(3,1,5),(137,1,1)],
[(2,2,8),(103,1,1)],
[(7,1,3),(59,1,1)],
[(2,1,8),(3,2,5),(23,1,1)],
[(5,1,3),(83,1,1)],
[(2,5,8),(13,1,2)],
[(3,1,5),(139,1,1)],
[(2,1,8),(11,1,2),(19,1,2)],
[(419,1,1)],
[(2,2,8),(3,1,5),(5,1,3),(7,1,3)],
[(421,1,1)],
[(2,1,8),(211,1,1)],
[(3,2,5),(47,1,1)],
[(2,3,8),(53,1,1)],
[(5,2,3),(17,1,2)],
[(2,1,8),(3,1,5),(71,1,1)],
[(7,1,3),(61,1,1)],
[(2,2,8),(107,1,1)],
[(3,1,5),(11,1,2),(13,1,2)],
[(2,1,8),(5,1,3),(43,1,1)],
[(431,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x459 : Envelope := nextEnvelope env256x431 459 182 81 [
[(2,4,8),(3,3,5)],
[(433,1,1)],
[(2,1,8),(7,1,3),(31,1,1)],
[(3,1,5),(5,1,3),(29,1,1)],
[(2,2,8),(109,1,1)],
[(19,1,2),(23,1,1)],
[(2,1,8),(3,1,5),(73,1,1)],
[(439,1,1)],
[(2,3,8),(5,1,3),(11,1,2)],
[(3,2,5),(7,2,3)],
[(2,1,8),(13,1,2),(17,1,2)],
[(443,1,1)],
[(2,2,8),(3,1,5),(37,1,1)],
[(5,1,3),(89,1,1)],
[(2,1,8),(223,1,1)],
[(3,1,5),(149,1,1)],
[(2,6,8),(7,1,3)],
[(449,1,1)],
[(2,1,8),(3,2,5),(5,2,3)],
[(11,1,2),(41,1,1)],
[(2,2,8),(113,1,1)],
[(3,1,5),(151,1,1)],
[(2,1,8),(227,1,1)],
[(5,1,3),(7,1,3),(13,1,2)],
[(2,3,8),(3,1,5),(19,1,2)],
[(457,1,1)],
[(2,1,8),(229,1,1)],
[(3,3,5),(17,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x491 : Envelope := nextEnvelope env256x459 491 55 24 [
[(2,2,8),(5,1,3),(23,1,1)],
[(461,1,1)],
[(2,1,8),(3,1,5),(7,1,3),(11,1,2)],
[(463,1,1)],
[(2,4,8),(29,1,1)],
[(3,1,5),(5,1,3),(31,1,1)],
[(2,1,8),(233,1,1)],
[(467,1,1)],
[(2,2,8),(3,2,5),(13,1,2)],
[(7,1,3),(67,1,1)],
[(2,1,8),(5,1,3),(47,1,1)],
[(3,1,5),(157,1,1)],
[(2,3,8),(59,1,1)],
[(11,1,2),(43,1,1)],
[(2,1,8),(3,1,5),(79,1,1)],
[(5,2,3),(19,1,2)],
[(2,2,8),(7,1,3),(17,1,2)],
[(3,2,5),(53,1,1)],
[(2,1,8),(239,1,1)],
[(479,1,1)],
[(2,5,8),(3,1,5),(5,1,3)],
[(13,1,2),(37,1,1)],
[(2,1,8),(241,1,1)],
[(3,1,5),(7,1,3),(23,1,1)],
[(2,2,8),(11,2,2)],
[(5,1,3),(97,1,1)],
[(2,1,8),(3,5,5)],
[(487,1,1)],
[(2,3,8),(61,1,1)],
[(3,1,5),(163,1,1)],
[(2,1,8),(5,1,3),(7,2,3)],
[(491,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env256x511 : Envelope := nextEnvelope env256x491 511 55 24 [
[(2,2,8),(3,1,5),(41,1,1)],
[(17,1,2),(29,1,1)],
[(2,1,8),(13,1,2),(19,1,2)],
[(3,2,5),(5,1,3),(11,1,2)],
[(2,4,8),(31,1,1)],
[(7,1,3),(71,1,1)],
[(2,1,8),(3,1,5),(83,1,1)],
[(499,1,1)],
[(2,2,8),(5,3,3)],
[(3,1,5),(167,1,1)],
[(2,1,8),(251,1,1)],
[(503,1,1)],
[(2,3,8),(3,2,5),(7,1,3)],
[(5,1,3),(101,1,1)],
[(2,1,8),(11,1,2),(23,1,1)],
[(3,1,5),(13,2,2)],
[(2,2,8),(127,1,1)],
[(509,1,1)],
[(2,1,8),(3,1,5),(5,1,3),(17,1,2)],
[(7,1,3),(73,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x1 : Envelope := nextEnvelope (emptyEnvelope 512) 1 1 1 [
[]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x2 : Envelope := nextEnvelope env512x1 2 11 10 [
[(2,1,9)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x3 : Envelope := nextEnvelope env512x2 3 7 6 [
[(3,1,5)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x4 : Envelope := nextEnvelope env512x3 4 6 5 [
[(2,2,9)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x5 : Envelope := nextEnvelope env512x4 5 5 4 [
[(5,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x7 : Envelope := nextEnvelope env512x5 7 77 60 [
[(2,1,9),(3,1,5)],
[(7,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x8 : Envelope := nextEnvelope env512x7 8 13 10 [
[(2,3,9)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x9 : Envelope := nextEnvelope env512x8 9 4 3 [
[(3,2,5)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x11 : Envelope := nextEnvelope env512x9 11 11 8 [
[(2,1,9),(5,1,3)],
[(11,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x14 : Envelope := nextEnvelope env512x11 14 7 5 [
[(2,2,9),(3,1,5)],
[(13,1,2)],
[(2,1,9),(7,1,3)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x17 : Envelope := nextEnvelope env512x14 17 35 24 [
[(3,1,5),(5,1,3)],
[(2,4,9)],
[(17,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x19 : Envelope := nextEnvelope env512x17 19 22 15 [
[(2,1,9),(3,2,5)],
[(19,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x23 : Envelope := nextEnvelope env512x19 23 3 2 [
[(2,2,9),(5,1,3)],
[(3,1,5),(7,1,3)],
[(2,1,9),(11,1,2)],
[(23,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x29 : Envelope := nextEnvelope env512x23 29 91 60 [
[(2,3,9),(3,1,5)],
[(5,2,3)],
[(2,1,9),(13,1,2)],
[(3,3,5)],
[(2,2,9),(7,1,3)],
[(29,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x39 : Envelope := nextEnvelope env512x29 39 77 48 [
[(2,1,9),(3,1,5),(5,1,3)],
[(31,1,1)],
[(2,5,9)],
[(3,1,5),(11,1,2)],
[(2,1,9),(17,1,2)],
[(5,1,3),(7,1,3)],
[(2,2,9),(3,2,5)],
[(37,1,1)],
[(2,1,9),(19,1,2)],
[(3,1,5),(13,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x44 : Envelope := nextEnvelope env512x39 44 13 8 [
[(2,3,9),(5,1,3)],
[(41,1,1)],
[(2,1,9),(3,1,5),(7,1,3)],
[(43,1,1)],
[(2,2,9),(11,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x59 : Envelope := nextEnvelope env512x44 59 5 3 [
[(3,2,5),(5,1,3)],
[(2,1,9),(23,1,1)],
[(47,1,1)],
[(2,4,9),(3,1,5)],
[(7,2,3)],
[(2,1,9),(5,2,3)],
[(3,1,5),(17,1,2)],
[(2,2,9),(13,1,2)],
[(53,1,1)],
[(2,1,9),(3,3,5)],
[(5,1,3),(11,1,2)],
[(2,3,9),(7,1,3)],
[(3,1,5),(19,1,2)],
[(2,1,9),(29,1,1)],
[(59,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x89 : Envelope := nextEnvelope env512x59 89 7 4 [
[(2,2,9),(3,1,5),(5,1,3)],
[(61,1,1)],
[(2,1,9),(31,1,1)],
[(3,2,5),(7,1,3)],
[(2,6,9)],
[(5,1,3),(13,1,2)],
[(2,1,9),(3,1,5),(11,1,2)],
[(67,1,1)],
[(2,2,9),(17,1,2)],
[(3,1,5),(23,1,1)],
[(2,1,9),(5,1,3),(7,1,3)],
[(71,1,1)],
[(2,3,9),(3,2,5)],
[(73,1,1)],
[(2,1,9),(37,1,1)],
[(3,1,5),(5,2,3)],
[(2,2,9),(19,1,2)],
[(7,1,3),(11,1,2)],
[(2,1,9),(3,1,5),(13,1,2)],
[(79,1,1)],
[(2,4,9),(5,1,3)],
[(3,4,5)],
[(2,1,9),(41,1,1)],
[(83,1,1)],
[(2,2,9),(3,1,5),(7,1,3)],
[(5,1,3),(17,1,2)],
[(2,1,9),(43,1,1)],
[(3,1,5),(29,1,1)],
[(2,3,9),(11,1,2)],
[(89,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x114 : Envelope := nextEnvelope env512x89 114 11 6 [
[(2,1,9),(3,2,5),(5,1,3)],
[(7,1,3),(13,1,2)],
[(2,2,9),(23,1,1)],
[(3,1,5),(31,1,1)],
[(2,1,9),(47,1,1)],
[(5,1,3),(19,1,2)],
[(2,5,9),(3,1,5)],
[(97,1,1)],
[(2,1,9),(7,2,3)],
[(3,2,5),(11,1,2)],
[(2,2,9),(5,2,3)],
[(101,1,1)],
[(2,1,9),(3,1,5),(17,1,2)],
[(103,1,1)],
[(2,3,9),(13,1,2)],
[(3,1,5),(5,1,3),(7,1,3)],
[(2,1,9),(53,1,1)],
[(107,1,1)],
[(2,2,9),(3,3,5)],
[(109,1,1)],
[(2,1,9),(5,1,3),(11,1,2)],
[(3,1,5),(37,1,1)],
[(2,4,9),(7,1,3)],
[(113,1,1)],
[(2,1,9),(3,1,5),(19,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x119 : Envelope := nextEnvelope env512x114 119 15 8 [
[(5,1,3),(23,1,1)],
[(2,2,9),(29,1,1)],
[(3,2,5),(13,1,2)],
[(2,1,9),(59,1,1)],
[(7,1,3),(17,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x137 : Envelope := nextEnvelope env512x119 137 91 48 [
[(2,3,9),(3,1,5),(5,1,3)],
[(11,2,2)],
[(2,1,9),(61,1,1)],
[(3,1,5),(41,1,1)],
[(2,2,9),(31,1,1)],
[(5,3,3)],
[(2,1,9),(3,2,5),(7,1,3)],
[(127,1,1)],
[(2,7,9)],
[(3,1,5),(43,1,1)],
[(2,1,9),(5,1,3),(13,1,2)],
[(131,1,1)],
[(2,2,9),(3,1,5),(11,1,2)],
[(7,1,3),(19,1,2)],
[(2,1,9),(67,1,1)],
[(3,3,5),(5,1,3)],
[(2,3,9),(17,1,2)],
[(137,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x164 : Envelope := nextEnvelope env512x137 164 77 40 [
[(2,1,9),(3,1,5),(23,1,1)],
[(139,1,1)],
[(2,2,9),(5,1,3),(7,1,3)],
[(3,1,5),(47,1,1)],
[(2,1,9),(71,1,1)],
[(11,1,2),(13,1,2)],
[(2,4,9),(3,2,5)],
[(5,1,3),(29,1,1)],
[(2,1,9),(73,1,1)],
[(3,1,5),(7,2,3)],
[(2,2,9),(37,1,1)],
[(149,1,1)],
[(2,1,9),(3,1,5),(5,2,3)],
[(151,1,1)],
[(2,3,9),(19,1,2)],
[(3,2,5),(17,1,2)],
[(2,1,9),(7,1,3),(11,1,2)],
[(5,1,3),(31,1,1)],
[(2,2,9),(3,1,5),(13,1,2)],
[(157,1,1)],
[(2,1,9),(79,1,1)],
[(3,1,5),(53,1,1)],
[(2,5,9),(5,1,3)],
[(7,1,3),(23,1,1)],
[(2,1,9),(3,4,5)],
[(163,1,1)],
[(2,2,9),(41,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x179 : Envelope := nextEnvelope env512x164 179 35 18 [
[(3,1,5),(5,1,3),(11,1,2)],
[(2,1,9),(83,1,1)],
[(167,1,1)],
[(2,3,9),(3,1,5),(7,1,3)],
[(13,2,2)],
[(2,1,9),(5,1,3),(17,1,2)],
[(3,2,5),(19,1,2)],
[(2,2,9),(43,1,1)],
[(173,1,1)],
[(2,1,9),(3,1,5),(29,1,1)],
[(5,2,3),(7,1,3)],
[(2,4,9),(11,1,2)],
[(3,1,5),(59,1,1)],
[(2,1,9),(89,1,1)],
[(179,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x209 : Envelope := nextEnvelope env512x179 209 2 1 [
[(2,2,9),(3,2,5),(5,1,3)],
[(181,1,1)],
[(2,1,9),(7,1,3),(13,1,2)],
[(3,1,5),(61,1,1)],
[(2,3,9),(23,1,1)],
[(5,1,3),(37,1,1)],
[(2,1,9),(3,1,5),(31,1,1)],
[(11,1,2),(17,1,2)],
[(2,2,9),(47,1,1)],
[(3,3,5),(7,1,3)],
[(2,1,9),(5,1,3),(19,1,2)],
[(191,1,1)],
[(2,6,9),(3,1,5)],
[(193,1,1)],
[(2,1,9),(97,1,1)],
[(3,1,5),(5,1,3),(13,1,2)],
[(2,2,9),(7,2,3)],
[(197,1,1)],
[(2,1,9),(3,2,5),(11,1,2)],
[(199,1,1)],
[(2,3,9),(5,2,3)],
[(3,1,5),(67,1,1)],
[(2,1,9),(101,1,1)],
[(7,1,3),(29,1,1)],
[(2,2,9),(3,1,5),(17,1,2)],
[(5,1,3),(41,1,1)],
[(2,1,9),(103,1,1)],
[(3,2,5),(23,1,1)],
[(2,4,9),(13,1,2)],
[(11,1,2),(19,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x229 : Envelope := nextEnvelope env512x209 229 385 192 [
[(2,1,9),(3,1,5),(5,1,3),(7,1,3)],
[(211,1,1)],
[(2,2,9),(53,1,1)],
[(3,1,5),(71,1,1)],
[(2,1,9),(107,1,1)],
[(5,1,3),(43,1,1)],
[(2,3,9),(3,3,5)],
[(7,1,3),(31,1,1)],
[(2,1,9),(109,1,1)],
[(3,1,5),(73,1,1)],
[(2,2,9),(5,1,3),(11,1,2)],
[(13,1,2),(17,1,2)],
[(2,1,9),(3,1,5),(37,1,1)],
[(223,1,1)],
[(2,5,9),(7,1,3)],
[(3,2,5),(5,2,3)],
[(2,1,9),(113,1,1)],
[(227,1,1)],
[(2,2,9),(3,1,5),(19,1,2)],
[(229,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x261 : Envelope := nextEnvelope env512x229 261 33 16 [
[(2,1,9),(5,1,3),(23,1,1)],
[(3,1,5),(7,1,3),(11,1,2)],
[(2,3,9),(29,1,1)],
[(233,1,1)],
[(2,1,9),(3,2,5),(13,1,2)],
[(5,1,3),(47,1,1)],
[(2,2,9),(59,1,1)],
[(3,1,5),(79,1,1)],
[(2,1,9),(7,1,3),(17,1,2)],
[(239,1,1)],
[(2,4,9),(3,1,5),(5,1,3)],
[(241,1,1)],
[(2,1,9),(11,2,2)],
[(3,5,5)],
[(2,2,9),(61,1,1)],
[(5,1,3),(7,2,3)],
[(2,1,9),(3,1,5),(41,1,1)],
[(13,1,2),(19,1,2)],
[(2,3,9),(31,1,1)],
[(3,1,5),(83,1,1)],
[(2,1,9),(5,3,3)],
[(251,1,1)],
[(2,2,9),(3,2,5),(7,1,3)],
[(11,1,2),(23,1,1)],
[(2,1,9),(127,1,1)],
[(3,1,5),(5,1,3),(17,1,2)],
[(2,8,9)],
[(257,1,1)],
[(2,1,9),(3,1,5),(43,1,1)],
[(7,1,3),(37,1,1)],
[(2,2,9),(5,1,3),(13,1,2)],
[(3,2,5),(29,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x275 : Envelope := nextEnvelope env512x261 275 33 16 [
[(2,1,9),(131,1,1)],
[(263,1,1)],
[(2,3,9),(3,1,5),(11,1,2)],
[(5,1,3),(53,1,1)],
[(2,1,9),(7,1,3),(19,1,2)],
[(3,1,5),(89,1,1)],
[(2,2,9),(67,1,1)],
[(269,1,1)],
[(2,1,9),(3,3,5),(5,1,3)],
[(271,1,1)],
[(2,4,9),(17,1,2)],
[(3,1,5),(7,1,3),(13,1,2)],
[(2,1,9),(137,1,1)],
[(5,2,3),(11,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x307 : Envelope := nextEnvelope env512x275 307 21 10 [
[(2,2,9),(3,1,5),(23,1,1)],
[(277,1,1)],
[(2,1,9),(139,1,1)],
[(3,2,5),(31,1,1)],
[(2,3,9),(5,1,3),(7,1,3)],
[(281,1,1)],
[(2,1,9),(3,1,5),(47,1,1)],
[(283,1,1)],
[(2,2,9),(71,1,1)],
[(3,1,5),(5,1,3),(19,1,2)],
[(2,1,9),(11,1,2),(13,1,2)],
[(7,1,3),(41,1,1)],
[(2,5,9),(3,2,5)],
[(17,2,2)],
[(2,1,9),(5,1,3),(29,1,1)],
[(3,1,5),(97,1,1)],
[(2,2,9),(73,1,1)],
[(293,1,1)],
[(2,1,9),(3,1,5),(7,2,3)],
[(5,1,3),(59,1,1)],
[(2,3,9),(37,1,1)],
[(3,3,5),(11,1,2)],
[(2,1,9),(149,1,1)],
[(13,1,2),(23,1,1)],
[(2,2,9),(3,1,5),(5,2,3)],
[(7,1,3),(43,1,1)],
[(2,1,9),(151,1,1)],
[(3,1,5),(101,1,1)],
[(2,4,9),(19,1,2)],
[(5,1,3),(61,1,1)],
[(2,1,9),(3,2,5),(17,1,2)],
[(307,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x329 : Envelope := nextEnvelope env512x307 329 21 10 [
[(2,2,9),(7,1,3),(11,1,2)],
[(3,1,5),(103,1,1)],
[(2,1,9),(5,1,3),(31,1,1)],
[(311,1,1)],
[(2,3,9),(3,1,5),(13,1,2)],
[(313,1,1)],
[(2,1,9),(157,1,1)],
[(3,2,5),(5,1,3),(7,1,3)],
[(2,2,9),(79,1,1)],
[(317,1,1)],
[(2,1,9),(3,1,5),(53,1,1)],
[(11,1,2),(29,1,1)],
[(2,6,9),(5,1,3)],
[(3,1,5),(107,1,1)],
[(2,1,9),(7,1,3),(23,1,1)],
[(17,1,2),(19,1,2)],
[(2,2,9),(3,4,5)],
[(5,2,3),(13,1,2)],
[(2,1,9),(163,1,1)],
[(3,1,5),(109,1,1)],
[(2,3,9),(41,1,1)],
[(7,1,3),(47,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x344 : Envelope := nextEnvelope env512x329 344 77 36 [
[(2,1,9),(3,1,5),(5,1,3),(11,1,2)],
[(331,1,1)],
[(2,2,9),(83,1,1)],
[(3,2,5),(37,1,1)],
[(2,1,9),(167,1,1)],
[(5,1,3),(67,1,1)],
[(2,4,9),(3,1,5),(7,1,3)],
[(337,1,1)],
[(2,1,9),(13,2,2)],
[(3,1,5),(113,1,1)],
[(2,2,9),(5,1,3),(17,1,2)],
[(11,1,2),(31,1,1)],
[(2,1,9),(3,2,5),(19,1,2)],
[(7,3,3)],
[(2,3,9),(43,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x376 : Envelope := nextEnvelope env512x344 376 35 16 [
[(3,1,5),(5,1,3),(23,1,1)],
[(2,1,9),(173,1,1)],
[(347,1,1)],
[(2,2,9),(3,1,5),(29,1,1)],
[(349,1,1)],
[(2,1,9),(5,2,3),(7,1,3)],
[(3,3,5),(13,1,2)],
[(2,5,9),(11,1,2)],
[(353,1,1)],
[(2,1,9),(3,1,5),(59,1,1)],
[(5,1,3),(71,1,1)],
[(2,2,9),(89,1,1)],
[(3,1,5),(7,1,3),(17,1,2)],
[(2,1,9),(179,1,1)],
[(359,1,1)],
[(2,3,9),(3,2,5),(5,1,3)],
[(19,2,2)],
[(2,1,9),(181,1,1)],
[(3,1,5),(11,2,2)],
[(2,2,9),(7,1,3),(13,1,2)],
[(5,1,3),(73,1,1)],
[(2,1,9),(3,1,5),(61,1,1)],
[(367,1,1)],
[(2,4,9),(23,1,1)],
[(3,2,5),(41,1,1)],
[(2,1,9),(5,1,3),(37,1,1)],
[(7,1,3),(53,1,1)],
[(2,2,9),(3,1,5),(31,1,1)],
[(373,1,1)],
[(2,1,9),(11,1,2),(17,1,2)],
[(3,1,5),(5,3,3)],
[(2,3,9),(47,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x408 : Envelope := nextEnvelope env512x376 408 35 16 [
[(13,1,2),(29,1,1)],
[(2,1,9),(3,3,5),(7,1,3)],
[(379,1,1)],
[(2,2,9),(5,1,3),(19,1,2)],
[(3,1,5),(127,1,1)],
[(2,1,9),(191,1,1)],
[(383,1,1)],
[(2,7,9),(3,1,5)],
[(5,1,3),(7,1,3),(11,1,2)],
[(2,1,9),(193,1,1)],
[(3,2,5),(43,1,1)],
[(2,2,9),(97,1,1)],
[(389,1,1)],
[(2,1,9),(3,1,5),(5,1,3),(13,1,2)],
[(17,1,2),(23,1,1)],
[(2,3,9),(7,2,3)],
[(3,1,5),(131,1,1)],
[(2,1,9),(197,1,1)],
[(5,1,3),(79,1,1)],
[(2,2,9),(3,2,5),(11,1,2)],
[(397,1,1)],
[(2,1,9),(199,1,1)],
[(3,1,5),(7,1,3),(19,1,2)],
[(2,4,9),(5,2,3)],
[(401,1,1)],
[(2,1,9),(3,1,5),(67,1,1)],
[(13,1,2),(31,1,1)],
[(2,2,9),(101,1,1)],
[(3,4,5),(5,1,3)],
[(2,1,9),(7,1,3),(29,1,1)],
[(11,1,2),(37,1,1)],
[(2,3,9),(3,1,5),(17,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x413 : Envelope := nextEnvelope env512x408 413 35 16 [
[(409,1,1)],
[(2,1,9),(5,1,3),(41,1,1)],
[(3,1,5),(137,1,1)],
[(2,2,9),(103,1,1)],
[(7,1,3),(59,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x445 : Envelope := nextEnvelope env512x413 445 11 5 [
[(2,1,9),(3,2,5),(23,1,1)],
[(5,1,3),(83,1,1)],
[(2,5,9),(13,1,2)],
[(3,1,5),(139,1,1)],
[(2,1,9),(11,1,2),(19,1,2)],
[(419,1,1)],
[(2,2,9),(3,1,5),(5,1,3),(7,1,3)],
[(421,1,1)],
[(2,1,9),(211,1,1)],
[(3,2,5),(47,1,1)],
[(2,3,9),(53,1,1)],
[(5,2,3),(17,1,2)],
[(2,1,9),(3,1,5),(71,1,1)],
[(7,1,3),(61,1,1)],
[(2,2,9),(107,1,1)],
[(3,1,5),(11,1,2),(13,1,2)],
[(2,1,9),(5,1,3),(43,1,1)],
[(431,1,1)],
[(2,4,9),(3,3,5)],
[(433,1,1)],
[(2,1,9),(7,1,3),(31,1,1)],
[(3,1,5),(5,1,3),(29,1,1)],
[(2,2,9),(109,1,1)],
[(19,1,2),(23,1,1)],
[(2,1,9),(3,1,5),(73,1,1)],
[(439,1,1)],
[(2,3,9),(5,1,3),(11,1,2)],
[(3,2,5),(7,2,3)],
[(2,1,9),(13,1,2),(17,1,2)],
[(443,1,1)],
[(2,2,9),(3,1,5),(37,1,1)],
[(5,1,3),(89,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x459 : Envelope := nextEnvelope env512x445 459 11 5 [
[(2,1,9),(223,1,1)],
[(3,1,5),(149,1,1)],
[(2,6,9),(7,1,3)],
[(449,1,1)],
[(2,1,9),(3,2,5),(5,2,3)],
[(11,1,2),(41,1,1)],
[(2,2,9),(113,1,1)],
[(3,1,5),(151,1,1)],
[(2,1,9),(227,1,1)],
[(5,1,3),(7,1,3),(13,1,2)],
[(2,3,9),(3,1,5),(19,1,2)],
[(457,1,1)],
[(2,1,9),(229,1,1)],
[(3,3,5),(17,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x491 : Envelope := nextEnvelope env512x459 491 9 4 [
[(2,2,9),(5,1,3),(23,1,1)],
[(461,1,1)],
[(2,1,9),(3,1,5),(7,1,3),(11,1,2)],
[(463,1,1)],
[(2,4,9),(29,1,1)],
[(3,1,5),(5,1,3),(31,1,1)],
[(2,1,9),(233,1,1)],
[(467,1,1)],
[(2,2,9),(3,2,5),(13,1,2)],
[(7,1,3),(67,1,1)],
[(2,1,9),(5,1,3),(47,1,1)],
[(3,1,5),(157,1,1)],
[(2,3,9),(59,1,1)],
[(11,1,2),(43,1,1)],
[(2,1,9),(3,1,5),(79,1,1)],
[(5,2,3),(19,1,2)],
[(2,2,9),(7,1,3),(17,1,2)],
[(3,2,5),(53,1,1)],
[(2,1,9),(239,1,1)],
[(479,1,1)],
[(2,5,9),(3,1,5),(5,1,3)],
[(13,1,2),(37,1,1)],
[(2,1,9),(241,1,1)],
[(3,1,5),(7,1,3),(23,1,1)],
[(2,2,9),(11,2,2)],
[(5,1,3),(97,1,1)],
[(2,1,9),(3,5,5)],
[(487,1,1)],
[(2,3,9),(61,1,1)],
[(3,1,5),(163,1,1)],
[(2,1,9),(5,1,3),(7,2,3)],
[(491,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x523 : Envelope := nextEnvelope env512x491 523 9 4 [
[(2,2,9),(3,1,5),(41,1,1)],
[(17,1,2),(29,1,1)],
[(2,1,9),(13,1,2),(19,1,2)],
[(3,2,5),(5,1,3),(11,1,2)],
[(2,4,9),(31,1,1)],
[(7,1,3),(71,1,1)],
[(2,1,9),(3,1,5),(83,1,1)],
[(499,1,1)],
[(2,2,9),(5,3,3)],
[(3,1,5),(167,1,1)],
[(2,1,9),(251,1,1)],
[(503,1,1)],
[(2,3,9),(3,2,5),(7,1,3)],
[(5,1,3),(101,1,1)],
[(2,1,9),(11,1,2),(23,1,1)],
[(3,1,5),(13,2,2)],
[(2,2,9),(127,1,1)],
[(509,1,1)],
[(2,1,9),(3,1,5),(5,1,3),(17,1,2)],
[(7,1,3),(73,1,1)],
[(2,9,9)],
[(3,3,5),(19,1,2)],
[(2,1,9),(257,1,1)],
[(5,1,3),(103,1,1)],
[(2,2,9),(3,1,5),(43,1,1)],
[(11,1,2),(47,1,1)],
[(2,1,9),(7,1,3),(37,1,1)],
[(3,1,5),(173,1,1)],
[(2,3,9),(5,1,3),(13,1,2)],
[(521,1,1)],
[(2,1,9),(3,2,5),(29,1,1)],
[(523,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x555 : Envelope := nextEnvelope env512x523 555 9 4 [
[(2,2,9),(131,1,1)],
[(3,1,5),(5,2,3),(7,1,3)],
[(2,1,9),(263,1,1)],
[(17,1,2),(31,1,1)],
[(2,4,9),(3,1,5),(11,1,2)],
[(23,2,2)],
[(2,1,9),(5,1,3),(53,1,1)],
[(3,2,5),(59,1,1)],
[(2,2,9),(7,1,3),(19,1,2)],
[(13,1,2),(41,1,1)],
[(2,1,9),(3,1,5),(89,1,1)],
[(5,1,3),(107,1,1)],
[(2,3,9),(67,1,1)],
[(3,1,5),(179,1,1)],
[(2,1,9),(269,1,1)],
[(7,2,3),(11,1,2)],
[(2,2,9),(3,3,5),(5,1,3)],
[(541,1,1)],
[(2,1,9),(271,1,1)],
[(3,1,5),(181,1,1)],
[(2,5,9),(17,1,2)],
[(5,1,3),(109,1,1)],
[(2,1,9),(3,1,5),(7,1,3),(13,1,2)],
[(547,1,1)],
[(2,2,9),(137,1,1)],
[(3,2,5),(61,1,1)],
[(2,1,9),(5,2,3),(11,1,2)],
[(19,1,2),(29,1,1)],
[(2,3,9),(3,1,5),(23,1,2)],
[(7,1,3),(79,1,1)],
[(2,1,9),(277,1,1)],
[(3,1,5),(5,1,3),(37,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x587 : Envelope := nextEnvelope env512x555 587 9 4 [
[(2,2,9),(139,1,1)],
[(557,1,1)],
[(2,1,9),(3,2,5),(31,1,1)],
[(13,1,2),(43,1,1)],
[(2,4,9),(5,1,3),(7,1,3)],
[(3,1,5),(11,1,2),(17,1,2)],
[(2,1,9),(281,1,1)],
[(563,1,1)],
[(2,2,9),(3,1,5),(47,1,1)],
[(5,1,3),(113,1,1)],
[(2,1,9),(283,1,1)],
[(3,4,5),(7,1,3)],
[(2,3,9),(71,1,1)],
[(569,1,1)],
[(2,1,9),(3,1,5),(5,1,3),(19,1,2)],
[(571,1,1)],
[(2,2,9),(11,1,2),(13,1,2)],
[(3,1,5),(191,1,1)],
[(2,1,9),(7,1,3),(41,1,1)],
[(5,2,3),(23,1,2)],
[(2,6,9),(3,2,5)],
[(577,1,1)],
[(2,1,9),(17,2,2)],
[(3,1,5),(193,1,1)],
[(2,2,9),(5,1,3),(29,1,1)],
[(7,1,3),(83,1,1)],
[(2,1,9),(3,1,5),(97,1,1)],
[(11,1,2),(53,1,1)],
[(2,3,9),(73,1,1)],
[(3,2,5),(5,1,3),(13,1,2)],
[(2,1,9),(293,1,1)],
[(587,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x599 : Envelope := nextEnvelope env512x587 599 9 4 [
[(2,2,9),(3,1,5),(7,2,3)],
[(19,1,2),(31,1,1)],
[(2,1,9),(5,1,3),(59,1,1)],
[(3,1,5),(197,1,1)],
[(2,4,9),(37,1,1)],
[(593,1,1)],
[(2,1,9),(3,3,5),(11,1,2)],
[(5,1,3),(7,1,3),(17,1,2)],
[(2,2,9),(149,1,1)],
[(3,1,5),(199,1,1)],
[(2,1,9),(13,1,2),(23,1,2)],
[(599,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x631 : Envelope := nextEnvelope env512x599 631 91 40 [
[(2,3,9),(3,1,5),(5,2,3)],
[(601,1,1)],
[(2,1,9),(7,1,3),(43,1,1)],
[(3,2,5),(67,1,1)],
[(2,2,9),(151,1,1)],
[(5,1,3),(11,2,2)],
[(2,1,9),(3,1,5),(101,1,1)],
[(607,1,1)],
[(2,5,9),(19,1,2)],
[(3,1,5),(7,1,3),(29,1,1)],
[(2,1,9),(5,1,3),(61,1,1)],
[(13,1,2),(47,1,1)],
[(2,2,9),(3,2,5),(17,1,2)],
[(613,1,1)],
[(2,1,9),(307,1,1)],
[(3,1,5),(5,1,3),(41,1,1)],
[(2,3,9),(7,1,3),(11,1,2)],
[(617,1,1)],
[(2,1,9),(3,1,5),(103,1,1)],
[(619,1,1)],
[(2,2,9),(5,1,3),(31,1,1)],
[(3,3,5),(23,1,2)],
[(2,1,9),(311,1,1)],
[(7,1,3),(89,1,1)],
[(2,4,9),(3,1,5),(13,1,2)],
[(5,4,4)],
[(2,1,9),(313,1,1)],
[(3,1,5),(11,1,2),(19,1,2)],
[(2,2,9),(157,1,1)],
[(17,1,2),(37,1,1)],
[(2,1,9),(3,2,5),(5,1,4),(7,1,3)],
[(631,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x663 : Envelope := nextEnvelope env512x631 663 91 40 [
[(2,3,9),(79,1,1)],
[(3,1,5),(211,1,1)],
[(2,1,9),(317,1,1)],
[(5,1,4),(127,1,1)],
[(2,2,9),(3,1,5),(53,1,1)],
[(7,2,3),(13,1,2)],
[(2,1,9),(11,1,2),(29,1,1)],
[(3,2,5),(71,1,1)],
[(2,7,9),(5,1,4)],
[(641,1,1)],
[(2,1,9),(3,1,5),(107,1,1)],
[(643,1,1)],
[(2,2,9),(7,1,3),(23,1,2)],
[(3,1,5),(5,1,4),(43,1,1)],
[(2,1,9),(17,1,2),(19,1,2)],
[(647,1,1)],
[(2,3,9),(3,4,5)],
[(11,1,2),(59,1,1)],
[(2,1,9),(5,2,4),(13,1,2)],
[(3,1,5),(7,1,3),(31,1,1)],
[(2,2,9),(163,1,1)],
[(653,1,1)],
[(2,1,9),(3,1,5),(109,1,1)],
[(5,1,4),(131,1,1)],
[(2,4,9),(41,1,1)],
[(3,2,5),(73,1,1)],
[(2,1,9),(7,1,3),(47,1,1)],
[(659,1,1)],
[(2,2,9),(3,1,5),(5,1,4),(11,1,2)],
[(661,1,1)],
[(2,1,9),(331,1,1)],
[(3,1,5),(13,1,2),(17,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x695 : Envelope := nextEnvelope env512x663 695 91 40 [
[(2,3,9),(83,1,1)],
[(5,1,4),(7,1,3),(19,1,2)],
[(2,1,9),(3,2,5),(37,1,1)],
[(23,1,2),(29,1,1)],
[(2,2,9),(167,1,1)],
[(3,1,5),(223,1,1)],
[(2,1,9),(5,1,4),(67,1,1)],
[(11,1,2),(61,1,1)],
[(2,5,9),(3,1,5),(7,1,3)],
[(673,1,1)],
[(2,1,9),(337,1,1)],
[(3,3,5),(5,2,4)],
[(2,2,9),(13,2,2)],
[(677,1,1)],
[(2,1,9),(3,1,5),(113,1,1)],
[(7,1,3),(97,1,1)],
[(2,3,9),(5,1,4),(17,1,2)],
[(3,1,5),(227,1,1)],
[(2,1,9),(11,1,2),(31,1,1)],
[(683,1,1)],
[(2,2,9),(3,2,5),(19,1,2)],
[(5,1,4),(137,1,1)],
[(2,1,9),(7,3,3)],
[(3,1,5),(229,1,1)],
[(2,4,9),(43,1,1)],
[(13,1,2),(53,1,1)],
[(2,1,9),(3,1,5),(5,1,4),(23,1,2)],
[(691,1,1)],
[(2,2,9),(173,1,1)],
[(3,2,5),(7,1,3),(11,1,2)],
[(2,1,9),(347,1,1)],
[(5,1,4),(139,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x727 : Envelope := nextEnvelope env512x695 727 91 40 [
[(2,3,9),(3,1,5),(29,1,1)],
[(17,1,2),(41,1,1)],
[(2,1,9),(349,1,1)],
[(3,1,5),(233,1,1)],
[(2,2,9),(5,2,4),(7,1,3)],
[(701,1,1)],
[(2,1,9),(3,3,5),(13,1,2)],
[(19,1,2),(37,1,1)],
[(2,6,9),(11,1,2)],
[(3,1,5),(5,1,4),(47,1,1)],
[(2,1,9),(353,1,1)],
[(7,1,3),(101,1,1)],
[(2,2,9),(3,1,5),(59,1,1)],
[(709,1,1)],
[(2,1,9),(5,1,4),(71,1,1)],
[(3,2,5),(79,1,1)],
[(2,3,9),(89,1,1)],
[(23,1,2),(31,1,1)],
[(2,1,9),(3,1,5),(7,1,3),(17,1,2)],
[(5,1,4),(11,1,2),(13,1,2)],
[(2,2,9),(179,1,1)],
[(3,1,5),(239,1,1)],
[(2,1,9),(359,1,1)],
[(719,1,1)],
[(2,4,9),(3,2,5),(5,1,4)],
[(7,1,3),(103,1,1)],
[(2,1,9),(19,2,2)],
[(3,1,5),(241,1,1)],
[(2,2,9),(181,1,1)],
[(5,2,4),(29,1,1)],
[(2,1,9),(3,1,5),(11,2,2)],
[(727,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x759 : Envelope := nextEnvelope env512x727 759 91 40 [
[(2,3,9),(7,1,3),(13,1,2)],
[(3,6,6)],
[(2,1,9),(5,1,4),(73,1,1)],
[(17,1,2),(43,1,1)],
[(2,2,9),(3,1,6),(61,1,1)],
[(733,1,1)],
[(2,1,9),(367,1,1)],
[(3,1,6),(5,1,4),(7,2,3)],
[(2,5,9),(23,1,2)],
[(11,1,2),(67,1,1)],
[(2,1,9),(3,2,6),(41,1,1)],
[(739,1,1)],
[(2,2,9),(5,1,4),(37,1,1)],
[(3,1,6),(13,1,2),(19,1,2)],
[(2,1,9),(7,1,3),(53,1,1)],
[(743,1,1)],
[(2,3,9),(3,1,6),(31,1,1)],
[(5,1,4),(149,1,1)],
[(2,1,9),(373,1,1)],
[(3,2,6),(83,1,1)],
[(2,2,9),(11,1,2),(17,1,2)],
[(7,1,3),(107,1,1)],
[(2,1,9),(3,1,6),(5,3,4)],
[(751,1,1)],
[(2,4,9),(47,1,1)],
[(3,1,6),(251,1,1)],
[(2,1,9),(13,1,2),(29,1,1)],
[(5,1,4),(151,1,1)],
[(2,2,9),(3,3,6),(7,1,3)],
[(757,1,1)],
[(2,1,9),(379,1,1)],
[(3,1,6),(11,1,2),(23,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x791 : Envelope := nextEnvelope env512x759 791 91 40 [
[(2,3,9),(5,1,4),(19,1,2)],
[(761,1,1)],
[(2,1,9),(3,1,6),(127,1,1)],
[(7,1,3),(109,1,1)],
[(2,2,9),(191,1,1)],
[(3,2,6),(5,1,4),(17,1,2)],
[(2,1,9),(383,1,1)],
[(13,1,2),(59,1,1)],
[(2,8,9),(3,1,6)],
[(769,1,1)],
[(2,1,9),(5,1,4),(7,1,3),(11,1,2)],
[(3,1,6),(257,1,1)],
[(2,2,9),(193,1,1)],
[(773,1,1)],
[(2,1,9),(3,2,6),(43,1,1)],
[(5,2,4),(31,1,1)],
[(2,3,9),(97,1,1)],
[(3,1,6),(7,1,3),(37,1,1)],
[(2,1,9),(389,1,1)],
[(19,1,2),(41,1,1)],
[(2,2,9),(3,1,6),(5,1,4),(13,1,2)],
[(11,1,2),(71,1,1)],
[(2,1,9),(17,1,2),(23,1,2)],
[(3,3,6),(29,1,1)],
[(2,4,9),(7,2,3)],
[(5,1,4),(157,1,1)],
[(2,1,9),(3,1,6),(131,1,1)],
[(787,1,1)],
[(2,2,9),(197,1,1)],
[(3,1,6),(263,1,1)],
[(2,1,9),(5,1,4),(79,1,1)],
[(7,1,3),(113,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x823 : Envelope := nextEnvelope env512x791 823 91 40 [
[(2,3,9),(3,2,6),(11,1,2)],
[(13,1,2),(61,1,1)],
[(2,1,9),(397,1,1)],
[(3,1,6),(5,1,4),(53,1,1)],
[(2,2,9),(199,1,1)],
[(797,1,1)],
[(2,1,9),(3,1,6),(7,1,3),(19,1,2)],
[(17,1,2),(47,1,1)],
[(2,5,9),(5,2,4)],
[(3,2,6),(89,1,1)],
[(2,1,9),(401,1,1)],
[(11,1,2),(73,1,1)],
[(2,2,9),(3,1,6),(67,1,1)],
[(5,1,4),(7,1,3),(23,1,2)],
[(2,1,9),(13,1,2),(31,1,1)],
[(3,1,6),(269,1,1)],
[(2,3,9),(101,1,1)],
[(809,1,1)],
[(2,1,9),(3,4,6),(5,1,4)],
[(811,1,1)],
[(2,2,9),(7,1,3),(29,1,1)],
[(3,1,6),(271,1,1)],
[(2,1,9),(11,1,2),(37,1,1)],
[(5,1,4),(163,1,1)],
[(2,4,9),(3,1,6),(17,1,2)],
[(19,1,2),(43,1,1)],
[(2,1,9),(409,1,1)],
[(3,2,6),(7,1,3),(13,1,2)],
[(2,2,9),(5,1,4),(41,1,1)],
[(821,1,1)],
[(2,1,9),(3,1,6),(137,1,1)],
[(823,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x855 : Envelope := nextEnvelope env512x823 855 91 40 [
[(2,3,9),(103,1,1)],
[(3,1,6),(5,2,4),(11,1,2)],
[(2,1,9),(7,1,3),(59,1,1)],
[(827,1,1)],
[(2,2,9),(3,2,6),(23,1,2)],
[(829,1,1)],
[(2,1,9),(5,1,4),(83,1,1)],
[(3,1,6),(277,1,1)],
[(2,6,9),(13,1,2)],
[(7,2,3),(17,1,2)],
[(2,1,9),(3,1,6),(139,1,1)],
[(5,1,4),(167,1,1)],
[(2,2,9),(11,1,2),(19,1,2)],
[(3,3,6),(31,1,1)],
[(2,1,9),(419,1,1)],
[(839,1,1)],
[(2,3,9),(3,1,6),(5,1,4),(7,1,3)],
[(29,2,2)],
[(2,1,9),(421,1,1)],
[(3,1,6),(281,1,1)],
[(2,2,9),(211,1,1)],
[(5,1,4),(13,2,2)],
[(2,1,9),(3,2,6),(47,1,1)],
[(7,1,3),(11,2,2)],
[(2,4,9),(53,1,1)],
[(3,1,6),(283,1,1)],
[(2,1,9),(5,2,4),(17,1,2)],
[(23,1,2),(37,1,1)],
[(2,2,9),(3,1,6),(71,1,1)],
[(853,1,1)],
[(2,1,9),(7,1,3),(61,1,1)],
[(3,2,6),(5,1,4),(19,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x887 : Envelope := nextEnvelope env512x855 887 91 40 [
[(2,3,9),(107,1,1)],
[(857,1,1)],
[(2,1,9),(3,1,6),(11,1,2),(13,1,2)],
[(859,1,1)],
[(2,2,9),(5,1,4),(43,1,1)],
[(3,1,6),(7,1,3),(41,1,1)],
[(2,1,9),(431,1,1)],
[(863,1,1)],
[(2,5,9),(3,3,6)],
[(5,1,4),(173,1,1)],
[(2,1,9),(433,1,1)],
[(3,1,6),(17,2,2)],
[(2,2,9),(7,1,3),(31,1,1)],
[(11,1,2),(79,1,1)],
[(2,1,9),(3,1,6),(5,1,4),(29,1,2)],
[(13,1,2),(67,1,1)],
[(2,3,9),(109,1,1)],
[(3,2,6),(97,1,1)],
[(2,1,9),(19,1,2),(23,1,2)],
[(5,3,4),(7,1,3)],
[(2,2,9),(3,1,6),(73,1,1)],
[(877,1,1)],
[(2,1,9),(439,1,1)],
[(3,1,6),(293,1,1)],
[(2,4,9),(5,1,4),(11,1,2)],
[(881,1,1)],
[(2,1,9),(3,2,6),(7,2,3)],
[(883,1,1)],
[(2,2,9),(13,1,2),(17,1,2)],
[(3,1,6),(5,1,4),(59,1,1)],
[(2,1,9),(443,1,1)],
[(887,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x919 : Envelope := nextEnvelope env512x887 919 91 40 [
[(2,3,9),(3,1,6),(37,1,1)],
[(7,1,3),(127,1,1)],
[(2,1,9),(5,1,4),(89,1,1)],
[(3,4,6),(11,1,2)],
[(2,2,9),(223,1,1)],
[(19,1,2),(47,1,1)],
[(2,1,9),(3,1,6),(149,1,1)],
[(5,1,4),(179,1,1)],
[(2,7,9),(7,1,3)],
[(3,1,6),(13,1,2),(23,1,2)],
[(2,1,9),(449,1,1)],
[(29,1,2),(31,1,1)],
[(2,2,9),(3,2,6),(5,2,4)],
[(17,1,2),(53,1,1)],
[(2,1,9),(11,1,2),(41,1,1)],
[(3,1,6),(7,1,3),(43,1,1)],
[(2,3,9),(113,1,1)],
[(5,1,4),(181,1,1)],
[(2,1,9),(3,1,6),(151,1,1)],
[(907,1,1)],
[(2,2,9),(227,1,1)],
[(3,2,6),(101,1,1)],
[(2,1,9),(5,1,4),(7,1,3),(13,1,2)],
[(911,1,1)],
[(2,4,9),(3,1,6),(19,1,2)],
[(11,1,2),(83,1,1)],
[(2,1,9),(457,1,1)],
[(3,1,6),(5,1,4),(61,1,1)],
[(2,2,9),(229,1,1)],
[(7,1,3),(131,1,1)],
[(2,1,9),(3,3,6),(17,1,2)],
[(919,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x923 : Envelope := nextEnvelope env512x919 923 91 40 [
[(2,3,9),(5,1,4),(23,1,2)],
[(3,1,6),(307,1,1)],
[(2,1,9),(461,1,1)],
[(13,1,2),(71,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x955 : Envelope := nextEnvelope env512x923 955 16 7 [
[(2,2,9),(3,1,6),(7,1,3),(11,1,2)],
[(5,2,4),(37,1,1)],
[(2,1,9),(463,1,1)],
[(3,2,6),(103,1,1)],
[(2,5,9),(29,1,2)],
[(929,1,1)],
[(2,1,9),(3,1,6),(5,1,4),(31,1,1)],
[(7,2,3),(19,1,2)],
[(2,2,9),(233,1,1)],
[(3,1,6),(311,1,1)],
[(2,1,9),(467,1,1)],
[(5,1,4),(11,1,2),(17,1,2)],
[(2,3,9),(3,2,6),(13,1,2)],
[(937,1,1)],
[(2,1,9),(7,1,3),(67,1,1)],
[(3,1,6),(313,1,1)],
[(2,2,9),(5,1,4),(47,1,1)],
[(941,1,1)],
[(2,1,9),(3,1,6),(157,1,1)],
[(23,1,2),(41,1,1)],
[(2,4,9),(59,1,1)],
[(3,3,6),(5,1,4),(7,1,3)],
[(2,1,9),(11,1,2),(43,1,1)],
[(947,1,1)],
[(2,2,9),(3,1,6),(79,1,1)],
[(13,1,2),(73,1,1)],
[(2,1,9),(5,2,4),(19,1,2)],
[(3,1,6),(317,1,1)],
[(2,3,9),(7,1,3),(17,1,2)],
[(953,1,1)],
[(2,1,9),(3,2,6),(53,1,1)],
[(5,1,4),(191,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x987 : Envelope := nextEnvelope env512x955 987 16 7 [
[(2,2,9),(239,1,1)],
[(3,1,6),(11,1,2),(29,1,2)],
[(2,1,9),(479,1,1)],
[(7,1,3),(137,1,1)],
[(2,6,9),(3,1,6),(5,1,4)],
[(31,2,2)],
[(2,1,9),(13,1,2),(37,1,1)],
[(3,2,6),(107,1,1)],
[(2,2,9),(241,1,1)],
[(5,1,4),(193,1,1)],
[(2,1,9),(3,1,6),(7,1,3),(23,1,2)],
[(967,1,1)],
[(2,3,9),(11,2,2)],
[(3,1,6),(17,1,2),(19,1,2)],
[(2,1,9),(5,1,4),(97,1,1)],
[(971,1,1)],
[(2,2,9),(3,5,6)],
[(7,1,3),(139,1,1)],
[(2,1,9),(487,1,1)],
[(3,1,6),(5,2,4),(13,1,2)],
[(2,4,9),(61,1,1)],
[(977,1,1)],
[(2,1,9),(3,1,6),(163,1,1)],
[(11,1,2),(89,1,1)],
[(2,2,9),(5,1,4),(7,2,3)],
[(3,2,6),(109,1,1)],
[(2,1,9),(491,1,1)],
[(983,1,1)],
[(2,3,9),(3,1,6),(41,1,1)],
[(5,1,4),(197,1,1)],
[(2,1,9),(17,1,2),(29,1,2)],
[(3,1,6),(7,1,3),(47,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x1019 : Envelope := nextEnvelope env512x987 1019 16 7 [
[(2,2,9),(13,1,2),(19,1,2)],
[(23,1,2),(43,1,1)],
[(2,1,9),(3,2,6),(5,1,4),(11,1,2)],
[(991,1,1)],
[(2,5,9),(31,1,2)],
[(3,1,6),(331,1,1)],
[(2,1,9),(7,1,3),(71,1,1)],
[(5,1,4),(199,1,1)],
[(2,2,9),(3,1,6),(83,1,1)],
[(997,1,1)],
[(2,1,9),(499,1,1)],
[(3,3,6),(37,1,1)],
[(2,3,9),(5,3,4)],
[(7,1,3),(11,1,2),(13,1,2)],
[(2,1,9),(3,1,6),(167,1,1)],
[(17,1,2),(59,1,1)],
[(2,2,9),(251,1,1)],
[(3,1,6),(5,1,4),(67,1,1)],
[(2,1,9),(503,1,1)],
[(19,1,2),(53,1,1)],
[(2,4,9),(3,2,6),(7,1,3)],
[(1009,1,1)],
[(2,1,9),(5,1,4),(101,1,1)],
[(3,1,6),(337,1,1)],
[(2,2,9),(11,1,2),(23,1,2)],
[(1013,1,1)],
[(2,1,9),(3,1,6),(13,2,2)],
[(5,1,4),(7,1,3),(29,1,2)],
[(2,3,9),(127,1,1)],
[(3,2,6),(113,1,1)],
[(2,1,9),(509,1,1)],
[(1019,1,1)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def env512x1020 : Envelope := nextEnvelope env512x1019 1020 16 7 [
[(2,2,9),(3,1,6),(5,1,4),(17,1,2)]
] (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
def v1 : Value := primeValue 2 1 2 2 (by decide +kernel) (by rfl) (by rfl)

def v2 : Value := primeValue 3 1 3 2 (by decide +kernel) (by rfl) (by rfl)

def v3 := productValue v1 v2

def v4 : Value := primeValue 2 2 4 3 (by decide +kernel) (by rfl) (by rfl)

def v5 := productValue v4 v2

def v6 : Value := primeValue 5 1 5 2 (by decide +kernel) (by rfl) (by rfl)

def v7 := productValue v5 v6

def v8 : Value := primeValue 2 4 16 5 (by decide +kernel) (by rfl) (by rfl)

def v9 := productValue v8 v2

def v10 := productValue v9 v6

def v11 : Value := primeValue 7 1 7 2 (by decide +kernel) (by rfl) (by rfl)

def v12 := productValue v6 v11

def v13 := productValue v5 v12

def v14 : Value := primeValue 2 3 8 4 (by decide +kernel) (by rfl) (by rfl)

def v15 : Value := primeValue 3 2 9 3 (by decide +kernel) (by rfl) (by rfl)

def v16 := productValue v14 v15

def v17 := productValue v16 v6

def v18 := productValue v14 v2

def v19 := productValue v18 v12

def v20 := productValue v16 v12

def v21 : Value := primeValue 2 5 32 6 (by decide +kernel) (by rfl) (by rfl)

def v22 := productValue v21 v15

def v23 := productValue v22 v12

def v24 : Value := primeValue 3 3 27 4 (by decide +kernel) (by rfl) (by rfl)

def v25 := productValue v8 v24

def v26 := productValue v25 v12

def v27 : Value := primeValue 2 6 64 7 (by decide +kernel) (by rfl) (by rfl)

def v28 := productValue v27 v15

def v29 := productValue v28 v12

def v30 : Value := primeValue 11 1 11 2 (by decide +kernel) (by rfl) (by rfl)

def v31 := productValue v20 v30

def v32 := productValue v23 v30

def v33 := productValue v26 v30

def v34 := productValue v29 v30

def v35 : Value := primeValue 5 2 25 3 (by decide +kernel) (by rfl) (by rfl)

def v36 := productValue v8 v15

def v37 := productValue v35 v11

def v38 := productValue v36 v37

def v39 := productValue v38 v30

def v40 : Value := primeValue 13 1 13 2 (by decide +kernel) (by rfl) (by rfl)

def v41 := productValue v30 v40

def v42 := productValue v20 v41

def v43 := productValue v21 v24

def v44 := productValue v43 v12

def v45 := productValue v44 v30

def v46 := productValue v36 v12

def v47 := productValue v46 v41

def v48 := productValue v44 v41

def v49 := productValue v22 v37

def v50 := productValue v49 v41

def v51 := productValue v27 v24

def v52 := productValue v51 v12

def v53 := productValue v52 v41

def v54 := productValue v25 v37

def v55 := productValue v54 v41

def v56 : Value := primeValue 17 1 17 2 (by decide +kernel) (by rfl) (by rfl)

def v57 := productValue v41 v56

def v58 := productValue v46 v57

def v59 := productValue v43 v37

def v60 := productValue v59 v41

def v61 := productValue v51 v37

def v62 := productValue v61 v41

def v63 := productValue v44 v57

def v64 := productValue v49 v57

def v65 := productValue v52 v57

def v66 := productValue v54 v57

def v67 : Value := primeValue 19 1 19 2 (by decide +kernel) (by rfl) (by rfl)

def v68 := productValue v56 v67

def v69 := productValue v41 v68

def v70 := productValue v46 v69

def v71 := productValue v59 v57

def v72 := productValue v61 v57

def v73 : Value := primeValue 3 4 81 5 (by decide +kernel) (by rfl) (by rfl)

def v74 := productValue v21 v73

def v75 := productValue v74 v37

def v76 := productValue v75 v57

def v77 := productValue v44 v69

def v78 := productValue v49 v69

def v79 := productValue v52 v69

def v80 := productValue v54 v69

def v81 := productValue v28 v37

def v82 := productValue v81 v69

def v83 : Value := primeValue 23 1 23 2 (by decide +kernel) (by rfl) (by rfl)

def v84 := productValue v67 v83

def v85 := productValue v56 v84

def v86 := productValue v41 v85

def v87 := productValue v46 v86

def v88 := productValue v8 v73

def v89 := productValue v88 v37

def v90 := productValue v89 v69

def v91 := productValue v61 v69

def v92 := productValue v75 v69

def v93 := productValue v38 v86

def v94 : Value := primeValue 7 2 49 3 (by decide +kernel) (by rfl) (by rfl)

def v95 := productValue v35 v94

def v96 := productValue v43 v95

def v97 := productValue v96 v69

def v98 := productValue v54 v86

def v99 := productValue v61 v86

def v100 := productValue v75 v86

def v101 : Value := primeValue 2 7 128 8 (by decide +kernel) (by rfl) (by rfl)

def v102 := productValue v101 v24

def v103 := productValue v102 v37

def v104 := productValue v103 v86

def v105 := productValue v27 v73

def v106 := productValue v105 v37

def v107 := productValue v106 v86

def v108 := productValue v96 v86

def v109 := productValue v88 v95

def v110 := productValue v109 v86

def v111 := productValue v101 v73

def v112 := productValue v111 v37

def v113 := productValue v112 v86

def v114 : Value := primeValue 29 1 29 2 (by decide +kernel) (by rfl) (by rfl)

def v115 := productValue v98 v114

def v116 := productValue v51 v95

def v117 := productValue v116 v86

def v118 := productValue v102 v95

def v119 := productValue v118 v86

def v120 := productValue v105 v95

def v121 := productValue v120 v86

def v122 := productValue v99 v114

def v123 := productValue v111 v95

def v124 := productValue v123 v86

def v125 := productValue v104 v114

def v126 := productValue v107 v114

def v127 := productValue v108 v114

def v128 := productValue v110 v114

def v129 := productValue v113 v114

def v130 := productValue v117 v114

def v131 : Value := primeValue 31 1 31 2 (by decide +kernel) (by rfl) (by rfl)

def v132 := productValue v114 v131

def v133 := productValue v98 v132

def v134 := productValue v59 v86

def v135 := productValue v134 v132

def v136 := productValue v119 v114

def v137 := productValue v124 v114

def v138 := productValue v104 v132

def v139 := productValue v108 v132

def v140 := productValue v110 v132

def v141 := productValue v113 v132

def v142 := productValue v117 v132

def v143 := productValue v74 v95

def v144 := productValue v143 v86

def v145 := productValue v144 v132

def v146 := productValue v119 v132

def v147 : Value := primeValue 37 1 37 2 (by decide +kernel) (by rfl) (by rfl)

def v148 := productValue v132 v147

def v149 := productValue v134 v148

def v150 : Value := primeValue 5 3 125 4 (by decide +kernel) (by rfl) (by rfl)

def v151 := productValue v150 v94

def v152 := productValue v51 v151

def v153 := productValue v152 v86

def v154 := productValue v153 v132

def v155 := productValue v124 v132

def v156 := productValue v102 v151

def v157 := productValue v156 v86

def v158 := productValue v157 v132

def v159 := productValue v105 v151

def v160 := productValue v159 v86

def v161 := productValue v160 v132

def v162 : Value := primeValue 3 5 243 6 (by decide +kernel) (by rfl) (by rfl)

def v163 := productValue v101 v162

def v164 := productValue v163 v95

def v165 := productValue v164 v86

def v166 := productValue v165 v132

def v167 : Value := primeValue 2 9 512 10 (by decide +kernel) (by rfl) (by rfl)

def v168 := productValue v167 v73

def v169 := productValue v168 v95

def v170 := productValue v169 v86

def v171 := productValue v170 v132

def v172 := productValue v111 v151

def v173 := productValue v172 v86

def v174 := productValue v173 v132

def v175 := productValue v117 v148

def v176 := productValue v144 v148

def v177 := productValue v119 v148

def v178 : Value := primeValue 41 1 41 2 (by decide +kernel) (by rfl) (by rfl)

def v179 := productValue v147 v178

def v180 := productValue v132 v179

def v181 := productValue v134 v180

def v182 := productValue v153 v148

def v183 := productValue v124 v148

def v184 := productValue v157 v148

def v185 := productValue v160 v148

def v186 := productValue v165 v148

def v187 := productValue v170 v148

def v188 := productValue v173 v148

def v189 := productValue v117 v180

def v190 : Value := primeValue 2 8 256 9 (by decide +kernel) (by rfl) (by rfl)

def v191 := productValue v190 v73

def v192 := productValue v191 v151

def v193 := productValue v192 v86

def v194 := productValue v193 v148

def v195 := productValue v119 v180

def v196 : Value := primeValue 43 1 43 2 (by decide +kernel) (by rfl) (by rfl)

def v197 := productValue v180 v196

def v198 := productValue v134 v197

def v199 := productValue v121 v180

def v200 := productValue v124 v180

def v201 := productValue v191 v95

def v202 := productValue v201 v86

def v203 := productValue v202 v180

def v204 := productValue v165 v180

def v205 := productValue v173 v180

def v206 := productValue v117 v197

def v207 := productValue v193 v180

def v208 := productValue v119 v197

def v209 := productValue v121 v197

def v210 : Value := primeValue 47 1 47 2 (by decide +kernel) (by rfl) (by rfl)

def v211 := productValue v196 v210

def v212 := productValue v180 v211

def v213 := productValue v134 v212

def v214 := productValue v124 v197

def v215 := productValue v202 v197

def v216 := productValue v165 v197

def v217 := productValue v108 v212

def v218 := productValue v27 v162

def v219 := productValue v218 v151

def v220 := productValue v219 v86

def v221 := productValue v220 v197

def v222 := productValue v193 v197

def v223 := productValue v163 v151

def v224 := productValue v223 v86

def v225 := productValue v224 v197

def v226 := productValue v121 v212

def v227 := productValue v190 v162

def v228 := productValue v227 v151

def v229 := productValue v228 v86

def v230 := productValue v229 v197

def v231 := productValue v153 v212

def v232 := productValue v124 v212

def v233 : Value := primeValue 11 2 121 3 (by decide +kernel) (by rfl) (by rfl)

def v234 := productValue v227 v95

def v235 := productValue v233 v40

def v236 := productValue v235 v85

def v237 := productValue v234 v236

def v238 := productValue v237 v197

def v239 := productValue v218 v95

def v240 := productValue v239 v86

def v241 := productValue v240 v212

def v242 := productValue v157 v212

def v243 := productValue v202 v212

def v244 := productValue v160 v212

def v245 := productValue v165 v212

def v246 := productValue v170 v212

def v247 : Value := primeValue 53 1 53 2 (by decide +kernel) (by rfl) (by rfl)

def v248 := productValue v211 v247

def v249 := productValue v180 v248

def v250 := productValue v108 v249

def v251 := productValue v220 v212

def v252 := productValue v193 v212

def v253 := productValue v224 v212

def v254 := productValue v229 v212

def v255 := productValue v169 v236

def v256 := productValue v255 v212

def v257 := productValue v124 v249

def v258 := productValue v237 v212

def v259 := productValue v240 v249

def v260 := productValue v157 v249

def v261 := productValue v202 v249

def v262 := productValue v160 v249

def v263 := productValue v165 v249

def v264 := productValue v170 v249

def v265 : Value := primeValue 59 1 59 2 (by decide +kernel) (by rfl) (by rfl)

def v266 := productValue v247 v265

def v267 := productValue v211 v266

def v268 := productValue v180 v267

def v269 := productValue v108 v268

def v270 := productValue v220 v249

def v271 := productValue v193 v249

def v272 := productValue v224 v249

def v273 := productValue v159 v236

def v274 := productValue v273 v249

def v275 := productValue v229 v249

def v276 := productValue v255 v249

def v277 := productValue v172 v236

def v278 := productValue v277 v249

def v279 := productValue v237 v249

def v280 := productValue v219 v236

def v281 := productValue v280 v249

def v282 := productValue v157 v268

def v283 := productValue v192 v236

def v284 := productValue v283 v249

def v285 := productValue v160 v268

def v286 := productValue v223 v236

def v287 := productValue v286 v249

def v288 := productValue v168 v151

def v289 := productValue v288 v236

def v290 := productValue v289 v249

def v291 : Value := primeValue 13 2 169 3 (by decide +kernel) (by rfl) (by rfl)

def v292 := productValue v233 v291

def v293 := productValue v292 v85

def v294 := productValue v201 v293

def v295 := productValue v294 v249

def v296 : Value := primeValue 61 1 61 2 (by decide +kernel) (by rfl) (by rfl)

def v297 := productValue v265 v296

def v298 := productValue v247 v297

def v299 := productValue v211 v298

def v300 := productValue v180 v299

def v301 := productValue v108 v300

def v302 := productValue v173 v268

def v303 := productValue v117 v300

def v304 := productValue v193 v268

def v305 := productValue v288 v86

def v306 := productValue v305 v268

def v307 := productValue v229 v268

def v308 := productValue v255 v268

def v309 := productValue v277 v268

def v310 := productValue v280 v268

def v311 := productValue v283 v268

def v312 := productValue v160 v300

def v313 := productValue v286 v268

def v314 := productValue v289 v268

def v315 := productValue v173 v300

def v316 := productValue v228 v236

def v317 := productValue v316 v268

def v318 := productValue v220 v300

def v319 := productValue v193 v300

def v320 : Value := primeValue 67 1 67 2 (by decide +kernel) (by rfl) (by rfl)

def v321 := productValue v303 v320

def v322 := productValue v201 v236

def v323 := productValue v322 v300

def v324 := productValue v229 v300

def v325 := productValue v277 v300

def v326 := productValue v280 v300

def v327 := productValue v283 v300

def v328 := productValue v286 v300

def v329 := productValue v289 v300

def v330 : Value := mulValue v316 v300 2340888430523588089672495968000 15925248 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v331 : Value := primeValue 3 6 729 7 (by decide +kernel) (by rfl) (by rfl)

def v332 := productValue v101 v331

def v333 := productValue v332 v151

def v334 := productValue v333 v236

def v335 := productValue v334 v300

def v336 := productValue v167 v162

def v337 := productValue v336 v151

def v338 := productValue v337 v236

def v339 := productValue v338 v300

def v340 : Value := primeValue 71 1 71 2 (by decide +kernel) (by rfl) (by rfl)

def v341 := productValue v320 v340

def v342 := productValue v303 v341

def v343 := productValue v192 v293

def v344 := productValue v343 v300

def v345 := productValue v324 v320

def v346 := productValue v325 v320

def v347 : Value := primeValue 7 3 343 4 (by decide +kernel) (by rfl) (by rfl)

def v348 := productValue v150 v347

def v349 := productValue v163 v348

def v350 := productValue v349 v86

def v351 := productValue v350 v300

def v352 := productValue v351 v320

def v353 := productValue v327 v320

def v354 := productValue v328 v320

def v355 := productValue v329 v320

def v356 := productValue v330 v320

def v357 := productValue v335 v320

def v358 := productValue v339 v320

def v359 : Value := primeValue 73 1 73 2 (by decide +kernel) (by rfl) (by rfl)

def v360 := productValue v341 v359

def v361 := productValue v303 v360

def v362 := productValue v234 v293

def v363 := productValue v362 v300

def v364 := productValue v363 v320

def v365 := productValue v344 v320

def v366 := productValue v324 v341

def v367 := productValue v228 v293

def v368 := productValue v367 v300

def v369 := productValue v368 v320

def v370 := productValue v351 v341

def v371 := productValue v327 v341

def v372 := productValue v328 v341

def v373 := productValue v294 v300

def v374 := productValue v373 v341

def v375 := productValue v330 v341

def v376 := productValue v335 v341

def v377 := productValue v339 v341

def v378 : Value := primeValue 79 1 79 2 (by decide +kernel) (by rfl) (by rfl)

def v379 := productValue v360 v378

def v380 := productValue v303 v379

def v381 := productValue v363 v341

def v382 := productValue v344 v341

def v383 := productValue v121 v300

def v384 := productValue v383 v379

def v385 := productValue v288 v293

def v386 := productValue v385 v300

def v387 := productValue v386 v341

def v388 : Value := primeValue 2 10 1024 11 (by decide +kernel) (by rfl) (by rfl)

def v389 := productValue v388 v73

def v390 := productValue v389 v151

def v391 := productValue v390 v293

def v392 := productValue v391 v300

def v393 := productValue v392 v341

def v394 := productValue v327 v360

def v395 := productValue v328 v360

def v396 := productValue v329 v360

def v397 := productValue v330 v360

def v398 := productValue v390 v236

def v399 := productValue v398 v300

def v400 := productValue v399 v360

def v401 := productValue v335 v360

def v402 : Value := primeValue 5 4 625 5 (by decide +kernel) (by rfl) (by rfl)

def v403 := productValue v402 v94

def v404 := productValue v191 v403

def v405 := productValue v404 v236

def v406 := productValue v405 v300

def v407 := productValue v406 v360

def v408 := productValue v339 v360

def v409 := productValue v363 v360

def v410 := productValue v190 v331

def v411 := productValue v410 v151

def v412 := productValue v411 v236

def v413 := productValue v412 v300

def v414 := productValue v413 v360

def v415 := productValue v349 v236

def v416 := productValue v415 v300

def v417 := productValue v416 v360

def v418 := productValue v388 v162

def v419 := productValue v418 v151

def v420 := productValue v419 v236

def v421 := productValue v420 v300

def v422 := productValue v421 v360

def v423 := productValue v344 v360

def v424 := productValue v167 v331

def v425 := productValue v424 v151

def v426 := productValue v425 v236

def v427 := productValue v426 v300

def v428 := productValue v427 v360

def v429 := productValue v223 v293

def v430 := productValue v429 v300

def v431 := productValue v430 v360

def v432 := productValue v386 v360

def v433 : Value := primeValue 83 1 83 2 (by decide +kernel) (by rfl) (by rfl)

def v434 := productValue v379 v433

def v435 := productValue v383 v434

def v436 := productValue v333 v293

def v437 := productValue v436 v300

def v438 := productValue v437 v360

def v439 := productValue v337 v293

def v440 := productValue v439 v300

def v441 := productValue v440 v360

def v442 := productValue v328 v379

def v443 := productValue v329 v379

def v444 := productValue v330 v379

def v445 := productValue v335 v379

def v446 := productValue v336 v403

def v447 := productValue v446 v293

def v448 := productValue v447 v300

def v449 := productValue v448 v360

def v450 : Value := mulValue v339 v379 128438082648984172330026178330296384000 283115520 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v451 := productValue v413 v379

def v452 := productValue v416 v379

def v453 := productValue v421 v379

def v454 := productValue v344 v379

def v455 := productValue v427 v379

def v456 := productValue v430 v379

def v457 := productValue v386 v379

def v458 : Value := primeValue 89 1 89 2 (by decide +kernel) (by rfl) (by rfl)

def v459 := productValue v434 v458

def v460 := productValue v383 v459

def v461 := productValue v404 v293

def v462 := productValue v461 v300

def v463 := productValue v462 v379

def v464 := productValue v440 v379

def v465 := productValue v329 v434

def v466 := productValue v330 v434

def v467 := productValue v448 v379

def v468 := productValue v339 v434

def v469 := productValue v413 v434

def v470 := productValue v421 v434

def v471 := productValue v344 v434

def v472 := productValue v427 v434

def v473 := productValue v430 v434

def v474 := productValue v386 v434

def v475 : Value := primeValue 97 1 97 2 (by decide +kernel) (by rfl) (by rfl)

def v476 := productValue v459 v475

def v477 := productValue v383 v476

def v478 := productValue v368 v434

def v479 := productValue v411 v293

def v480 : Value := mulValue v479 v300 91294648790419935497227342752000 27869184 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v481 := productValue v480 v434

def v482 := productValue v425 v293

def v483 := productValue v482 v300

def v484 := productValue v483 v434

def v485 := productValue v448 v434

def v486 := productValue v339 v459

def v487 := productValue v416 v459

def v488 := productValue v344 v459

def v489 := productValue v430 v459

def v490 := productValue v386 v459

def v491 : Value := primeValue 101 1 101 2 (by decide +kernel) (by rfl) (by rfl)

def v492 := productValue v476 v491

def v493 := productValue v383 v492

def v494 := productValue v368 v459

def v495 := productValue v480 v459

def v496 := productValue v483 v459

def v497 := productValue v448 v459

def v498 : Value := primeValue 17 2 289 3 (by decide +kernel) (by rfl) (by rfl)

def v499 := productValue v498 v84

def v500 := productValue v292 v499

def v501 := productValue v228 v500

def v502 := productValue v501 v300

def v503 := productValue v502 v459

def v504 := productValue v416 v476

def v505 := productValue v344 v476

def v506 := productValue v430 v476

def v507 := productValue v386 v476

def v508 : Value := primeValue 103 1 103 2 (by decide +kernel) (by rfl) (by rfl)

def v509 := productValue v492 v508

def v510 : Value := mulValue v383 v509 725301063514698899942645214354053893901390400 2642411520 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v511 := productValue v368 v476

def v512 := productValue v349 v293

def v513 := productValue v512 v300

def v514 := productValue v513 v476

def v515 := productValue v227 v348

def v516 := productValue v515 v293

def v517 := productValue v516 v300

def v518 := productValue v517 v476

def v519 := productValue v336 v348

def v520 := productValue v519 v293

def v521 := productValue v520 v300

def v522 := productValue v521 v476

def v523 := productValue v418 v348

def v524 := productValue v523 v293

def v525 := productValue v524 v300

def v526 := productValue v525 v476

def v527 := productValue v344 v492

def v528 := productValue v430 v492

def v529 := productValue v386 v492

def v530 : Value := primeValue 107 1 107 2 (by decide +kernel) (by rfl) (by rfl)

def v531 := productValue v509 v530

def v532 := productValue v383 v531

def v533 := productValue v368 v492

def v534 := productValue v513 v492

def v535 := productValue v517 v492

def v536 := productValue v521 v492

def v537 := productValue v525 v492

def v538 := productValue v337 v500

def v539 := productValue v538 v300

def v540 : Value := mulValue v539 v492 2054221614063184107682218077003539824552559296000 10192158720 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v541 := productValue v430 v509

def v542 := productValue v386 v509

def v543 : Value := primeValue 109 1 109 2 (by decide +kernel) (by rfl) (by rfl)

def v544 := productValue v531 v543

def v545 := productValue v383 v544

def v546 := productValue v392 v509

def v547 := productValue v419 v293

def v548 := productValue v547 v300

def v549 := productValue v548 v509

def v550 := productValue v517 v509

def v551 := productValue v521 v509

def v552 := productValue v525 v509

def v553 := productValue v539 v509

def v554 := productValue v388 v331

def v555 := productValue v554 v403

def v556 := productValue v555 v293

def v557 := productValue v556 v300

def v558 := productValue v557 v509

def v559 := productValue v402 v347

def v560 := productValue v336 v559

def v561 := productValue v560 v293

def v562 := productValue v561 v300

def v563 := productValue v562 v509

def v564 := productValue v418 v559

def v565 := productValue v564 v293

def v566 := productValue v565 v300

def v567 := productValue v566 v509

def v568 : Value := primeValue 113 1 113 2 (by decide +kernel) (by rfl) (by rfl)

def v569 := productValue v544 v568

def v570 : Value := mulValue v383 v569 955888052326228459513511038256280353796626534577600 21139292160 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v571 := productValue v548 v531

def v572 := productValue v517 v531

def v573 := productValue v120 v236

def v574 := productValue v573 v300

def v575 := productValue v574 v569

def v576 := productValue v521 v531

def v577 := productValue v424 v348

def v578 := productValue v577 v293

def v579 := productValue v578 v300

def v580 := productValue v579 v531

def v581 := productValue v273 v300

def v582 := productValue v581 v569

def v583 := productValue v562 v531

def v584 := productValue v566 v531

def v585 := productValue v440 v544

def v586 := productValue v513 v544

def v587 := productValue v548 v544

def v588 := productValue v227 v403

def v589 := productValue v588 v293

def v590 := productValue v589 v300

def v591 := productValue v590 v544

def v592 := productValue v483 v544

def v593 := productValue v517 v544

def v594 := productValue v389 v348

def v595 := productValue v594 v293

def v596 := productValue v595 v300

def v597 := productValue v596 v544

def v598 := productValue v448 v544

def v599 := productValue v554 v151

def v600 := productValue v599 v293

def v601 := productValue v600 v300

def v602 := productValue v601 v544

def v603 := productValue v521 v544

def v604 := productValue v502 v544

def v605 := productValue v418 v403

def v606 := productValue v605 v293

def v607 := productValue v606 v300

def v608 := productValue v607 v544

def v609 := productValue v410 v348

def v610 := productValue v609 v293

def v611 := productValue v610 v300

def v612 := productValue v611 v544

def v613 := productValue v525 v544

def v614 := productValue v539 v544

def v615 := productValue v579 v544

def v616 := productValue v411 v500

def v617 := productValue v616 v300

def v618 := productValue v617 v544

def v619 : Value := primeValue 2 11 2048 12 (by decide +kernel) (by rfl) (by rfl)

def v620 := productValue v619 v162

def v621 := productValue v620 v348

def v622 := productValue v621 v293

def v623 := productValue v622 v300

def v624 := productValue v623 v544

def v625 := productValue v557 v544

def v626 := productValue v419 v500

def v627 := productValue v626 v300

def v628 := productValue v627 v544

def v629 := productValue v562 v544

def v630 := productValue v554 v348

def v631 := productValue v630 v293

def v632 := productValue v631 v300

def v633 := productValue v632 v544

def v634 : Value := primeValue 127 1 127 2 (by decide +kernel) (by rfl) (by rfl)

def v635 := productValue v569 v634

def v636 := productValue v581 v635

def v637 := productValue v325 v635

def v638 := productValue v446 v500

def v639 := productValue v638 v300

def v640 := productValue v639 v544

def v641 := productValue v480 v569

def v642 := productValue v168 v348

def v643 := productValue v642 v293

def v644 := productValue v643 v300

def v645 := productValue v644 v569

def v646 := productValue v596 v569

def v647 := productValue v521 v569

def v648 := productValue v525 v569

def v649 := productValue v579 v569

def v650 := productValue v557 v569

def v651 := productValue v632 v569

def v652 := productValue v515 v500

def v653 := productValue v652 v300

def v654 := productValue v653 v569

def v655 := productValue v619 v331

def v656 := productValue v655 v348

def v657 := productValue v656 v293

def v658 := productValue v657 v300

def v659 := productValue v658 v569

def v660 := productValue v424 v559

def v661 := productValue v660 v293

def v662 := productValue v661 v300

def v663 := productValue v662 v569

def v664 : Value := primeValue 131 1 131 2 (by decide +kernel) (by rfl) (by rfl)

def v665 := productValue v635 v664

def v666 := productValue v325 v665

def v667 := productValue v554 v559

def v668 := productValue v667 v293

def v669 := productValue v668 v300

def v670 := productValue v669 v569

def v671 := productValue v577 v500

def v672 := productValue v671 v300

def v673 := productValue v672 v569

def v674 := productValue v560 v500

def v675 := productValue v674 v300

def v676 := productValue v675 v569

def v677 := productValue v564 v500

def v678 := productValue v677 v300

def v679 := productValue v678 v569

def v680 := productValue v525 v635

def v681 := productValue v579 v635

def v682 := productValue v667 v500

def v683 := productValue v682 v300

def v684 := productValue v683 v569

def v685 := productValue v632 v635

def v686 := productValue v653 v635

def v687 := productValue v639 v635

def v688 : Value := primeValue 137 1 137 2 (by decide +kernel) (by rfl) (by rfl)

def v689 := productValue v665 v688

def v690 : Value := mulValue v325 v689 239659860565130545615559086972088925228945148132416695184000 386547056640 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v691 := productValue v662 v635

def v692 := productValue v669 v635

def v693 := productValue v517 v665

def v694 := productValue v521 v665

def v695 := productValue v525 v665

def v696 := productValue v579 v665

def v697 := productValue v627 v665

def v698 := productValue v632 v665

def v699 := productValue v653 v665

def v700 := productValue v639 v665

def v701 : Value := primeValue 139 1 139 2 (by decide +kernel) (by rfl) (by rfl)

def v702 := productValue v689 v701

def v703 := productValue v325 v702

def v704 := productValue v519 v500

def v705 := productValue v704 v300

def v706 := productValue v705 v665

def v707 := productValue v672 v665

def v708 := productValue v630 v500

def v709 := productValue v708 v300

def v710 := productValue v709 v665

def v711 := productValue v656 v500

def v712 := productValue v711 v300

def v713 := productValue v712 v665

def v714 : Value := primeValue 19 2 361 3 (by decide +kernel) (by rfl) (by rfl)

def v715 := productValue v714 v83

def v716 := productValue v498 v715

def v717 := productValue v292 v716

def v718 := productValue v519 v717

def v719 := productValue v718 v300

def v720 : Value := mulValue v719 v665 617020929774383835965967437375527863876296473493967058821312000 1304596316160 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v721 := productValue v683 v665

def v722 := productValue v632 v689

def v723 := productValue v653 v689

def v724 := productValue v560 v717

def v725 := productValue v724 v300

def v726 := productValue v725 v665

def v727 : Value := primeValue 149 1 149 2 (by decide +kernel) (by rfl) (by rfl)

def v728 := productValue v702 v727

def v729 := productValue v325 v728

def v730 := productValue v705 v689

def v731 := productValue v672 v689

def v732 := productValue v709 v689

def v733 := productValue v712 v689

def v734 := productValue v719 v689

def v735 := productValue v523 v717

def v736 := productValue v735 v300

def v737 := productValue v736 v689

def v738 := productValue v577 v717

def v739 := productValue v738 v300

def v740 := productValue v739 v689

def v741 := productValue v566 v702

def v742 := productValue v662 v702

def v743 : Value := primeValue 151 1 151 2 (by decide +kernel) (by rfl) (by rfl)

def v744 := productValue v728 v743

def v745 := productValue v325 v744

def v746 := productValue v705 v702

def v747 := productValue v672 v702

def v748 := productValue v709 v702

def v749 := productValue v446 v717

def v750 : Value := mulValue v749 v300 98293905197685463885348105696320000 74649600 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v751 := productValue v750 v702

def v752 : Value := primeValue 2 12 4096 13 (by decide +kernel) (by rfl) (by rfl)

def v753 := productValue v752 v331

def v754 := productValue v753 v348

def v755 := productValue v754 v500

def v756 := productValue v755 v300

def v757 := productValue v756 v702

def v758 := productValue v736 v702

def v759 := productValue v739 v702

def v760 := productValue v566 v728

def v761 := productValue v662 v728

def v762 := productValue v705 v728

def v763 : Value := primeValue 157 1 157 2 (by decide +kernel) (by rfl) (by rfl)

def v764 := productValue v744 v763

def v765 := productValue v325 v764

def v766 := productValue v564 v717

def v767 := productValue v766 v300

def v768 := productValue v767 v702

def v769 := productValue v667 v717

def v770 := productValue v769 v300

def v771 := productValue v770 v702

def v772 := productValue v678 v728

def v773 := productValue v719 v728

def v774 := productValue v562 v744

def v775 := productValue v566 v744

def v776 := productValue v410 v559

def v777 := productValue v776 v717

def v778 := productValue v777 v300

def v779 := productValue v778 v728

def v780 : Value := mulValue v767 v728 17507395052883451168566877685813843896576507479670965904690024179840000 14350559477760 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v781 : Value := primeValue 163 1 163 2 (by decide +kernel) (by rfl) (by rfl)

def v782 := productValue v764 v781

def v783 := productValue v325 v782

def v784 := productValue v770 v728

def v785 := productValue v678 v744

def v786 := productValue v756 v744

def v787 := productValue v227 v559

def v788 := productValue v787 v717

def v789 := productValue v788 v300

def v790 := productValue v789 v744

def v791 := productValue v725 v744

def v792 := productValue v767 v744

def v793 : Value := primeValue 167 1 167 2 (by decide +kernel) (by rfl) (by rfl)

def v794 := productValue v782 v793

def v795 := productValue v325 v794

def v796 := productValue v656 v717

def v797 := productValue v796 v300

def v798 := productValue v797 v744

def v799 := productValue v770 v744

def v800 := productValue v678 v764

def v801 := productValue v172 v293

def v802 := productValue v801 v300

def v803 := productValue v802 v794

def v804 := productValue v719 v764

def v805 := productValue v739 v764

def v806 := productValue v630 v717

def v807 := productValue v806 v300

def v808 := productValue v807 v764

def v809 := productValue v797 v764

def v810 := productValue v620 v559

def v811 := productValue v810 v717

def v812 := productValue v811 v300

def v813 := productValue v812 v764

def v814 := productValue v770 v764

def v815 := productValue v709 v782

def v816 : Value := primeValue 3 7 2187 8 (by decide +kernel) (by rfl) (by rfl)

def v817 := productValue v167 v816

def v818 := productValue v817 v348

def v819 := productValue v818 v500

def v820 := productValue v819 v300

def v821 := productValue v820 v782

def v822 := productValue v515 v717

def v823 := productValue v822 v300

def v824 := productValue v823 v782

def v825 := productValue v712 v782

def v826 := productValue v660 v500

def v827 := productValue v826 v300

def v828 := productValue v827 v782

def v829 := productValue v388 v816

def v830 := productValue v829 v348

def v831 := productValue v830 v500

def v832 := productValue v831 v300

def v833 := productValue v832 v782

def v834 := productValue v719 v782

def v835 : Value := primeValue 173 1 173 2 (by decide +kernel) (by rfl) (by rfl)

def v836 := productValue v794 v835

def v837 := productValue v802 v836

def v838 := productValue v739 v782

def v839 := productValue v807 v782

def v840 : Value := mulValue v797 v782 81183352519859280272488847994608368743300839807701455550206340472074921728000 116891829927936 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v841 := productValue v812 v782

def v842 := productValue v770 v782

def v843 := productValue v709 v794

def v844 := productValue v820 v794

def v845 := productValue v823 v794

def v846 := productValue v712 v794

def v847 := productValue v827 v794

def v848 := productValue v832 v794

def v849 := productValue v719 v794

def v850 : Value := primeValue 179 1 179 2 (by decide +kernel) (by rfl) (by rfl)

def v851 := productValue v836 v850

def v852 := productValue v802 v851

def v853 := productValue v739 v794

def v854 := productValue v807 v794

def v855 := productValue v797 v794

def v856 := productValue v812 v794

def v857 := productValue v752 v162

def v858 := productValue v857 v559

def v859 := productValue v858 v717

def v860 := productValue v859 v300

def v861 := productValue v860 v794

def v862 := productValue v709 v836

def v863 := productValue v823 v836

def v864 : Value := primeValue 23 2 529 3 (by decide +kernel) (by rfl) (by rfl)

def v865 := productValue v714 v864

def v866 := productValue v498 v865

def v867 := productValue v292 v866

def v868 := productValue v560 v867

def v869 := productValue v868 v300

def v870 : Value := mulValue v869 v794 129927190428658123136095693811371143476257719042242204486809397397183239315520000 313103115878400 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v871 := productValue v719 v836

def v872 : Value := primeValue 181 1 181 2 (by decide +kernel) (by rfl) (by rfl)

def v873 := productValue v851 v872

def v874 := productValue v802 v873

def v875 := productValue v739 v836

def v876 := productValue v807 v836

def v877 := productValue v797 v836

def v878 := productValue v754 v717

def v879 := productValue v878 v300

def v880 := productValue v879 v836

def v881 := productValue v860 v836

def v882 := productValue v655 v559

def v883 := productValue v882 v717

def v884 := productValue v883 v300

def v885 := productValue v884 v836

def v886 := productValue v829 v559

def v887 := productValue v886 v717

def v888 := productValue v887 v300

def v889 := productValue v888 v836

def v890 := productValue v630 v867

def v891 := productValue v890 v300

def v892 := productValue v891 v836

def v893 := productValue v719 v851

def v894 : Value := primeValue 191 1 191 2 (by decide +kernel) (by rfl) (by rfl)

def v895 := productValue v873 v894

def v896 := productValue v802 v895

def v897 := productValue v756 v851

def v898 := productValue v739 v851

def v899 := productValue v778 v851

def v900 := productValue v660 v717

def v901 := productValue v900 v300

def v902 := productValue v901 v851

def v903 := productValue v770 v851

def v904 := productValue v884 v851

def v905 := productValue v888 v851

def v906 := productValue v827 v873

def v907 := productValue v619 v816

def v908 := productValue v907 v559

def v909 := productValue v908 v717

def v910 := productValue v909 v300

def v911 := productValue v910 v851

def v912 : Value := primeValue 193 1 193 2 (by decide +kernel) (by rfl) (by rfl)

def v913 := productValue v895 v912

def v914 := productValue v802 v913

def v915 := productValue v564 v867

def v916 := productValue v915 v300

def v917 := productValue v916 v851

def v918 := productValue v667 v867

def v919 := productValue v918 v300

def v920 := productValue v919 v851

def v921 := productValue v767 v873

def v922 := productValue v879 v873

def v923 := productValue v817 v559

def v924 := productValue v923 v717

def v925 := productValue v924 v300

def v926 := productValue v925 v873

def v927 := productValue v888 v873

def v928 := productValue v827 v895

def v929 : Value := primeValue 7 4 2401 5 (by decide +kernel) (by rfl) (by rfl)

def v930 := productValue v402 v929

def v931 := productValue v554 v930

def v932 := productValue v931 v717

def v933 := productValue v932 v300

def v934 := productValue v933 v873

def v935 : Value := primeValue 197 1 197 2 (by decide +kernel) (by rfl) (by rfl)

def v936 := productValue v913 v935

def v937 := productValue v802 v936

def v938 := productValue v916 v873

def v939 := productValue v919 v873

def v940 := productValue v767 v895

def v941 := productValue v879 v895

def v942 := productValue v925 v895

def v943 := productValue v888 v895

def v944 := productValue v827 v913

def v945 := productValue v933 v895

def v946 : Value := primeValue 199 1 199 2 (by decide +kernel) (by rfl) (by rfl)

def v947 := productValue v936 v946

def v948 := productValue v802 v947

def v949 := productValue v656 v867

def v950 := productValue v949 v300

def v951 := productValue v950 v895

def v952 := productValue v919 v895

def v953 := productValue v767 v913

def v954 := productValue v879 v913

def v955 := productValue v925 v913

def v956 := productValue v888 v913

def v957 := productValue v827 v936

def v958 := productValue v933 v913

def v959 : Value := primeValue 211 1 211 2 (by decide +kernel) (by rfl) (by rfl)

def v960 : Value := mulValue v947 v959 14031940177876897042226191132999753517947459302832772843824933 536870912 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v961 := productValue v802 v960

def v962 := productValue v950 v913

def v963 := productValue v919 v913

def v964 := productValue v797 v936

def v965 := productValue v770 v936

def v966 := productValue v884 v936

def v967 := productValue v753 v559

def v968 := productValue v967 v717

def v969 := productValue v968 v300

def v970 := productValue v969 v936

def v971 := productValue v916 v936

def v972 : Value := primeValue 223 1 223 2 (by decide +kernel) (by rfl) (by rfl)

def v973 := productValue v960 v972

def v974 := productValue v802 v973

def v975 := productValue v660 v867

def v976 := productValue v975 v300

def v977 := productValue v976 v936

def v978 := productValue v882 v867

def v979 := productValue v978 v300

def v980 := productValue v979 v936

def v981 := productValue v812 v947

def v982 := productValue v884 v947

def v983 := productValue v969 v947

def v984 := productValue v916 v947

def v985 : Value := primeValue 227 1 227 2 (by decide +kernel) (by rfl) (by rfl)

def v986 := productValue v973 v985

def v987 := productValue v802 v986

def v988 := productValue v976 v947

def v989 := productValue v979 v947

def v990 := productValue v908 v867

def v991 := productValue v990 v300

def v992 := productValue v991 v947

def v993 := productValue v884 v960

def v994 := productValue v891 v960

def v995 := productValue v950 v960

def v996 : Value := primeValue 229 1 229 2 (by decide +kernel) (by rfl) (by rfl)

def v997 := productValue v986 v996

def v998 := productValue v802 v997

def v999 := productValue v830 v867

def v1000 := productValue v999 v300

def v1001 := productValue v1000 v960

def v1002 := productValue v979 v960

def v1003 := productValue v931 v867

def v1004 := productValue v1003 v300

def v1005 := productValue v1004 v960

def v1006 := productValue v884 v973

def v1007 := productValue v891 v973

def v1008 := productValue v950 v973

def v1009 : Value := primeValue 233 1 233 2 (by decide +kernel) (by rfl) (by rfl)

def v1010 := productValue v997 v1009

def v1011 := productValue v802 v1010

def v1012 := productValue v1000 v973

def v1013 := productValue v979 v973

def v1014 := productValue v1004 v973

def v1015 := productValue v884 v986

def v1016 := productValue v891 v986

def v1017 := productValue v950 v986

def v1018 : Value := primeValue 239 1 239 2 (by decide +kernel) (by rfl) (by rfl)

def v1019 := productValue v1010 v1018

def v1020 : Value := mulValue v802 v1019 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 303992974847508480 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1021 := productValue v810 v867

def v1022 := productValue v1021 v300

def v1023 := productValue v1022 v986

def v1024 := productValue v967 v867

def v1025 := productValue v1024 v300

def v1026 := productValue v1025 v986

def v1027 := productValue v655 v930

def v1028 := productValue v1027 v867

def v1029 := productValue v1028 v300

def v1030 := productValue v1029 v986

def v1031 := productValue v888 v997

def v1032 := productValue v916 v997

def v1033 : Value := primeValue 241 1 241 2 (by decide +kernel) (by rfl) (by rfl)

def v1034 := productValue v1019 v1033

def v1035 := productValue v802 v1034

def v1036 := productValue v1022 v997

def v1037 := productValue v430 v1034

def v1038 := productValue v979 v997

def v1039 : Value := primeValue 2 13 8192 14 (by decide +kernel) (by rfl) (by rfl)

def v1040 := productValue v1039 v331

def v1041 := productValue v1040 v559

def v1042 := productValue v1041 v867

def v1043 := productValue v1042 v300

def v1044 := productValue v1043 v997

def v1045 := productValue v884 v1010

def v1046 := productValue v891 v1010

def v1047 : Value := primeValue 11 3 1331 4 (by decide +kernel) (by rfl) (by rfl)

def v1048 := productValue v1047 v291

def v1049 := productValue v1048 v716

def v1050 := productValue v667 v1049

def v1051 := productValue v1050 v300

def v1052 := productValue v1051 v1010

def v1053 := productValue v1022 v1010

def v1054 := productValue v886 v1049

def v1055 := productValue v1054 v300

def v1056 := productValue v1055 v1010

def v1057 : Value := primeValue 251 1 251 2 (by decide +kernel) (by rfl) (by rfl)

def v1058 := productValue v1034 v1057

def v1059 := productValue v430 v1058

def v1060 := productValue v979 v1010

def v1061 := productValue v368 v1058

def v1062 := productValue v1025 v1010

def v1063 : Value := primeValue 3 8 6561 9 (by decide +kernel) (by rfl) (by rfl)

def v1064 := productValue v619 v1063

def v1065 := productValue v1064 v559

def v1066 := productValue v1065 v867

def v1067 := productValue v1066 v300

def v1068 := productValue v1067 v1010

def v1069 := productValue v891 v1019

def v1070 := productValue v976 v1019

def v1071 := productValue v919 v1019

def v1072 := productValue v979 v1019

def v1073 := productValue v1025 v1019

def v1074 : Value := primeValue 257 1 257 2 (by decide +kernel) (by rfl) (by rfl)

def v1075 := productValue v1058 v1074

def v1076 := productValue v368 v1075

def v1077 := productValue v1067 v1019

def v1078 : Value := primeValue 29 2 841 3 (by decide +kernel) (by rfl) (by rfl)

def v1079 := productValue v1078 v131

def v1080 := productValue v1079 v179

def v1081 := productValue v1080 v299

def v1082 := productValue v978 v1081

def v1083 := productValue v1082 v1019

def v1084 := productValue v1022 v1034

def v1085 := productValue v923 v867

def v1086 := productValue v1085 v300

def v1087 := productValue v1086 v1034

def v1088 := productValue v1025 v1034

def v1089 : Value := primeValue 263 1 263 2 (by decide +kernel) (by rfl) (by rfl)

def v1090 := productValue v1075 v1089

def v1091 := productValue v368 v1090

def v1092 : Value := primeValue 5 5 3125 6 (by decide +kernel) (by rfl) (by rfl)

def v1093 := productValue v1092 v347

def v1094 := productValue v554 v1093

def v1095 := productValue v1094 v867

def v1096 := productValue v1095 v300

def v1097 := productValue v1096 v1034

def v1098 := productValue v829 v930

def v1099 := productValue v1098 v867

def v1100 := productValue v1099 v300

def v1101 := productValue v1100 v1034

def v1102 := productValue v910 v1058

def v1103 := productValue v754 v867

def v1104 := productValue v1103 v300

def v1105 := productValue v1104 v1058

def v1106 := productValue v1086 v1058

def v1107 := productValue v1025 v1058

def v1108 : Value := primeValue 269 1 269 2 (by decide +kernel) (by rfl) (by rfl)

def v1109 := productValue v1090 v1108

def v1110 : Value := mulValue v368 v1109 303175241686673266643407992285614451134522684544180602833201209955032564316482964300599638253995866748475105980064000 13132496513412366336 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1111 := productValue v1048 v866

def v1112 := productValue v660 v1111

def v1113 := productValue v1112 v300

def v1114 := productValue v1113 v1058

def v1115 := productValue v882 v1111

def v1116 := productValue v1115 v300

def v1117 := productValue v1116 v1058

def v1118 := productValue v931 v1111

def v1119 := productValue v1118 v300

def v1120 := productValue v1119 v1058

def v1121 := productValue v1042 v1081

def v1122 := productValue v1121 v1058

def v1123 := productValue v979 v1075

def v1124 := productValue v1096 v1075

def v1125 : Value := primeValue 271 1 271 2 (by decide +kernel) (by rfl) (by rfl)

def v1126 := productValue v1109 v1125

def v1127 := productValue v368 v1126

def v1128 := productValue v991 v1075

def v1129 := productValue v886 v1111

def v1130 := productValue v1129 v300

def v1131 := productValue v1130 v1075

def v1132 := productValue v1051 v1090

def v1133 := productValue v1086 v1090

def v1134 := productValue v1025 v1090

def v1135 : Value := primeValue 277 1 277 2 (by decide +kernel) (by rfl) (by rfl)

def v1136 := productValue v1126 v1135

def v1137 := productValue v368 v1136

def v1138 := productValue v991 v1090

def v1139 := productValue v1130 v1090

def v1140 : Value := mulValue v976 v1109 472980662802962096557714374684864249070457494930530716674048875638746753264501907775722489643676411755628528088438045760000 95757787076965171200 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1141 := productValue v1086 v1109

def v1142 := productValue v1025 v1109

def v1143 : Value := primeValue 281 1 281 2 (by decide +kernel) (by rfl) (by rfl)

def v1144 := productValue v1136 v1143

def v1145 := productValue v368 v1144

def v1146 := productValue v991 v1109

def v1147 := productValue v1040 v1093

def v1148 := productValue v1147 v867

def v1149 := productValue v1148 v300

def v1150 := productValue v1149 v1109

def v1151 := productValue v976 v1126

def v1152 := productValue v1086 v1126

def v1153 := productValue v1096 v1126

def v1154 : Value := primeValue 283 1 283 2 (by decide +kernel) (by rfl) (by rfl)

def v1155 := productValue v1144 v1154

def v1156 := productValue v368 v1155

def v1157 := productValue v1004 v1126

def v1158 := productValue v907 v930

def v1159 := productValue v1158 v867

def v1160 := productValue v1159 v300

def v1161 := productValue v1160 v1126

def v1162 := productValue v502 v1155

def v1163 := productValue v1024 v1081

def v1164 := productValue v1163 v1126

def v1165 := productValue v1086 v1136

def v1166 := productValue v1096 v1136

def v1167 := productValue v752 v816

def v1168 := productValue v1167 v559

def v1169 := productValue v1168 v867

def v1170 : Value := mulValue v1169 v300 1139422949051569897358955241231741440000 258785280 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1171 := productValue v1170 v1136

def v1172 := productValue v918 v1081

def v1173 := productValue v1172 v1136

def v1174 := productValue v1082 v1136

def v1175 := productValue v886 v867

def v1176 := productValue v1175 v1081

def v1177 := productValue v1176 v1136

def v1178 : Value := primeValue 293 1 293 2 (by decide +kernel) (by rfl) (by rfl)

def v1179 := productValue v1155 v1178

def v1180 := productValue v502 v1179

def v1181 := productValue v1163 v1136

def v1182 := productValue v1086 v1144

def v1183 := productValue v1096 v1144

def v1184 := productValue v1170 v1144

def v1185 := productValue v1172 v1144

def v1186 := productValue v1082 v1144

def v1187 := productValue v1176 v1144

def v1188 : Value := primeValue 307 1 307 2 (by decide +kernel) (by rfl) (by rfl)

def v1189 := productValue v1179 v1188

def v1190 := productValue v502 v1189

def v1191 := productValue v1168 v1111

def v1192 := productValue v1191 v300

def v1193 := productValue v1192 v1144

def v1194 := productValue v1066 v1081

def v1195 := productValue v1194 v1144

def v1196 := productValue v1113 v1155

def v1197 := productValue v1170 v1155

def v1198 := productValue v1130 v1155

def v1199 := productValue v1119 v1155

def v1200 : Value := primeValue 311 1 311 2 (by decide +kernel) (by rfl) (by rfl)

def v1201 := productValue v1189 v1200

def v1202 := productValue v502 v1201

def v1203 := productValue v976 v1179

def v1204 := productValue v979 v1179

def v1205 := productValue v1004 v1179

def v1206 := productValue v1100 v1179

def v1207 := productValue v967 v1111

def v1208 := productValue v1207 v300

def v1209 := productValue v1208 v1179

def v1210 := productValue v1176 v1179

def v1211 : Value := primeValue 313 1 313 2 (by decide +kernel) (by rfl) (by rfl)

def v1212 := productValue v1201 v1211

def v1213 := productValue v502 v1212

def v1214 := productValue v976 v1189

def v1215 := productValue v979 v1189

def v1216 := productValue v1004 v1189

def v1217 := productValue v1116 v1189

def v1218 := productValue v1082 v1189

def v1219 := productValue v1163 v1189

def v1220 : Value := primeValue 317 1 317 2 (by decide +kernel) (by rfl) (by rfl)

def v1221 := productValue v1212 v1220

def v1222 := productValue v502 v1221

def v1223 := productValue v829 v1093

def v1224 := productValue v1223 v1111

def v1225 := productValue v1224 v300

def v1226 := productValue v1225 v1189

def v1227 := productValue v753 v930

def v1228 := productValue v1227 v867

def v1229 := productValue v1228 v1081

def v1230 : Value := mulValue v1229 v1189 412455616288739075783223811927910117215936536296971435451527756809704684893677301385784773481370117761722016517835741955462764054839011840000 14938214784006566707200 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1231 := productValue v1004 v1201

def v1232 := productValue v1116 v1201

def v1233 := productValue v1082 v1201

def v1234 := productValue v1163 v1201

def v1235 : Value := primeValue 331 1 331 2 (by decide +kernel) (by rfl) (by rfl)

def v1236 := productValue v1221 v1235

def v1237 := productValue v502 v1236

def v1238 := productValue v990 v1081

def v1239 := productValue v1238 v1201

def v1240 := productValue v1175 v300

def v1241 := productValue v1240 v1212

def v1242 := productValue v1170 v1212

def v1243 := productValue v1130 v1212

def v1244 := productValue v1176 v1212

def v1245 : Value := primeValue 337 1 337 2 (by decide +kernel) (by rfl) (by rfl)

def v1246 := productValue v1236 v1245

def v1247 := productValue v502 v1246

def v1248 := productValue v1238 v1212

def v1249 := productValue v1240 v1221

def v1250 := productValue v653 v1246

def v1251 := productValue v1025 v1221

def v1252 : Value := primeValue 31 2 961 3 (by decide +kernel) (by rfl) (by rfl)

def v1253 := productValue v1078 v1252

def v1254 := productValue v1253 v179

def v1255 := productValue v1254 v299

def v1256 := productValue v990 v1255

def v1257 := productValue v1256 v1212

def v1258 := productValue v1066 v1255

def v1259 := productValue v1258 v1212

def v1260 : Value := mulValue v1163 v1221 1818206350982446961386762100180863112746834078589097238549586722666755050841265395281210537712007515047077154640704575349583421960098782237790720000 95604574617642026926080 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1261 := productValue v1121 v1221

def v1262 := productValue v1028 v1081

def v1263 := productValue v1262 v1221

def v1264 := productValue v1115 v1081

def v1265 := productValue v1264 v1221

def v1266 := productValue v1129 v1081

def v1267 := productValue v1266 v1221

def v1268 : Value := primeValue 347 1 347 2 (by decide +kernel) (by rfl) (by rfl)

def v1269 := productValue v1246 v1268

def v1270 := productValue v653 v1269

def v1271 := productValue v1207 v1081

def v1272 := productValue v1271 v1221

def v1273 := productValue v1256 v1221

def v1274 := productValue v1258 v1221

def v1275 := productValue v1163 v1236

def v1276 := productValue v1121 v1236

def v1277 := productValue v1223 v867

def v1278 := productValue v1277 v1081

def v1279 := productValue v1278 v1236

def v1280 := productValue v1264 v1236

def v1281 := productValue v1266 v1236

def v1282 : Value := primeValue 349 1 349 2 (by decide +kernel) (by rfl) (by rfl)

def v1283 := productValue v1269 v1282

def v1284 := productValue v653 v1283

def v1285 := productValue v1271 v1236

def v1286 := productValue v1256 v1236

def v1287 := productValue v1094 v1111

def v1288 := productValue v1287 v300

def v1289 := productValue v1288 v1246

def v1290 : Value := mulValue v1163 v1246 202815463833039011201809151988874737637571100964378029668490750153308525656190631047433191850161302280956315368706673266519981969383138862278841443840000 382418298470568107704320 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1291 := productValue v1121 v1246

def v1292 := productValue v1158 v1111

def v1293 := productValue v1292 v300

def v1294 := productValue v1293 v1246

def v1295 := productValue v1167 v930

def v1296 := productValue v1295 v1111

def v1297 := productValue v1296 v300

def v1298 := productValue v1297 v1246

def v1299 : Value := primeValue 353 1 353 2 (by decide +kernel) (by rfl) (by rfl)

def v1300 := productValue v1283 v1299

def v1301 := productValue v653 v1300

def v1302 := productValue v1287 v1081

def v1303 := productValue v1302 v1246

def v1304 := productValue v753 v1093

def v1305 := productValue v1304 v1111

def v1306 := productValue v1305 v1081

def v1307 := productValue v1306 v1246

def v1308 := productValue v1167 v1093

def v1309 := productValue v1308 v1111

def v1310 := productValue v1309 v1081

def v1311 := productValue v1310 v1246

def v1312 := productValue v1207 v1255

def v1313 := productValue v1312 v1246

def v1314 := productValue v388 v1063

def v1315 := productValue v1314 v559

def v1316 := productValue v1315 v1111

def v1317 := productValue v1316 v1255

def v1318 := productValue v1317 v1246

def v1319 := productValue v1293 v1269

def v1320 : Value := mulValue v1266 v1269 580609969088032429317979149856151155171956669285773204433471895001383981822259729031039369969049268104807691821765028893730078382851580777988753343352960000 986162938180512629391360 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1321 : Value := primeValue 359 1 359 2 (by decide +kernel) (by rfl) (by rfl)

def v1322 := productValue v1300 v1321

def v1323 := productValue v653 v1322

def v1324 := productValue v1302 v1269

def v1325 := productValue v1098 v1111

def v1326 := productValue v1325 v1081

def v1327 := productValue v1326 v1269

def v1328 := productValue v908 v1111

def v1329 := productValue v1328 v300

def v1330 := productValue v1329 v1283

def v1331 := productValue v823 v1322

def v1332 := productValue v1129 v1255

def v1333 := productValue v1332 v1269

def v1334 := productValue v1039 v816

def v1335 := productValue v1334 v559

def v1336 := productValue v1335 v1111

def v1337 := productValue v1336 v300

def v1338 := productValue v1337 v1283

def v1339 := productValue v1264 v1283

def v1340 := productValue v1271 v1283

def v1341 := productValue v1041 v1111

def v1342 := productValue v1341 v1081

def v1343 := productValue v1342 v1283

def v1344 := productValue v1191 v1081

def v1345 := productValue v1344 v1283

def v1346 := productValue v1256 v1283

def v1347 := productValue v1336 v1081

def v1348 := productValue v1347 v1283

def v1349 := productValue v1169 v1255

def v1350 : Value := mulValue v1349 v1283 2284225183841244673742260517197708853747417892728283745005720884370899381576373821231569070434597829682150697388973035491369352008753182704385571789722063360000 2622296903798181309972480 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1351 := productValue v1028 v1255

def v1352 := productValue v1351 v1283

def v1353 := productValue v1292 v1081

def v1354 := productValue v1353 v1283

def v1355 := productValue v1304 v867

def v1356 := productValue v1355 v1255

def v1357 := productValue v1356 v1283

def v1358 := productValue v1099 v1255

def v1359 := productValue v1358 v1283

def v1360 := productValue v1310 v1283

def v1361 := productValue v1115 v1255

def v1362 := productValue v1361 v1283

def v1363 := productValue v1329 v1300

def v1364 := productValue v1332 v1283

def v1365 : Value := primeValue 367 1 367 2 (by decide +kernel) (by rfl) (by rfl)

def v1366 := productValue v1322 v1365

def v1367 := productValue v823 v1366

def v1368 := productValue v655 v1093

def v1369 := productValue v1368 v1111

def v1370 := productValue v1369 v1255

def v1371 := productValue v1370 v1283

def v1372 := productValue v1264 v1300

def v1373 := productValue v1271 v1300

def v1374 := productValue v1342 v1300

def v1375 := productValue v1344 v1300

def v1376 := productValue v1306 v1300

def v1377 := productValue v1347 v1300

def v1378 := productValue v1349 v1300

def v1379 := productValue v1351 v1300

def v1380 : Value := mulValue v1208 v1322 1180646293510991305696214287798314626991968594812587821908320317260059556996410966879993915268304809337571014352293750298799556022301042057977520918856947407360000 5438838022692524198461440 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1381 := productValue v1310 v1300

def v1382 := productValue v1361 v1300

def v1383 := productValue v1329 v1322

def v1384 := productValue v1332 v1300

def v1385 : Value := primeValue 373 1 373 2 (by decide +kernel) (by rfl) (by rfl)

def v1386 := productValue v1366 v1385

def v1387 := productValue v823 v1386

def v1388 := productValue v1370 v1300

def v1389 := productValue v1264 v1322

def v1390 := productValue v1271 v1322

def v1391 := productValue v1175 v1255

def v1392 := productValue v1391 v1322

def v1393 := productValue v1344 v1322

def v1394 := productValue v1326 v1322

def v1395 := productValue v667 v1111

def v1396 := productValue v1395 v1255

def v1397 := productValue v1396 v1322

def v1398 := productValue v1353 v1322

def v1399 := productValue v1361 v1322

def v1400 := productValue v1329 v1366

def v1401 := productValue v1332 v1322

def v1402 : Value := primeValue 379 1 379 2 (by decide +kernel) (by rfl) (by rfl)

def v1403 := productValue v1386 v1402

def v1404 := productValue v823 v1403

def v1405 := productValue v1148 v1255

def v1406 := productValue v1405 v1322

def v1407 := productValue v1370 v1322

def v1408 := productValue v1264 v1366

def v1409 := productValue v1271 v1366

def v1410 : Value := mulValue v1391 v1366 26559148197065583713336527405647364079136898254020559398568944129629311123988422241064797666787564363125419373520136403454579585257217025635093005180992901974034560000 17750932887249227329044480 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1411 := productValue v1344 v1366

def v1412 := productValue v1326 v1366

def v1413 := productValue v1396 v1366

def v1414 := productValue v1353 v1366

def v1415 := productValue v1361 v1366

def v1416 := productValue v1329 v1386

def v1417 := productValue v1332 v1366

def v1418 : Value := primeValue 383 1 383 2 (by decide +kernel) (by rfl) (by rfl)

def v1419 := productValue v1403 v1418

def v1420 := productValue v823 v1419

def v1421 := productValue v1159 v1255

def v1422 := productValue v1421 v1366

def v1423 := productValue v1224 v1255

def v1424 := productValue v1423 v1366

def v1425 := productValue v1266 v1386

def v1426 := productValue v1328 v1081

def v1427 := productValue v1426 v1386

def v1428 := productValue v1344 v1386

def v1429 := productValue v1326 v1386

def v1430 := productValue v1396 v1386

def v1431 := productValue v1353 v1386

def v1432 := productValue v1361 v1386

def v1433 : Value := primeValue 13 3 2197 4 (by decide +kernel) (by rfl) (by rfl)

def v1434 := productValue v1047 v1433

def v1435 := productValue v1434 v866

def v1436 := productValue v908 v1435

def v1437 := productValue v1436 v1081

def v1438 := productValue v1437 v1386

def v1439 := productValue v1332 v1386

def v1440 : Value := primeValue 389 1 389 2 (by decide +kernel) (by rfl) (by rfl)

def v1441 := productValue v1419 v1440

def v1442 := productValue v823 v1441

def v1443 := productValue v1312 v1386

def v1444 := productValue v1423 v1386

def v1445 := productValue v1147 v1111

def v1446 := productValue v1445 v1255

def v1447 := productValue v1446 v1386

def v1448 := productValue v1296 v1255

def v1449 := productValue v1448 v1386

def v1450 := productValue v1334 v930

def v1451 := productValue v1450 v1111

def v1452 := productValue v1451 v1255

def v1453 := productValue v1452 v1386

def v1454 := productValue v1042 v1255

def v1455 := productValue v1454 v1403

def v1456 := productValue v1349 v1403

def v1457 := productValue v1353 v1403

def v1458 := productValue v1361 v1403

def v1459 := productValue v1437 v1403

def v1460 := productValue v1405 v1403

def v1461 : Value := primeValue 397 1 397 2 (by decide +kernel) (by rfl) (by rfl)

def v1462 := productValue v1441 v1461

def v1463 := productValue v823 v1462

def v1464 := productValue v1312 v1403

def v1465 := productValue v1423 v1403

def v1466 := productValue v1292 v1255

def v1467 := productValue v1466 v1403

def v1468 := productValue v1334 v1093

def v1469 := productValue v1468 v1111

def v1470 : Value := mulValue v1469 v1255 112677535431709747149827083805406911001600000 1003290624 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1471 := productValue v1470 v1403

def v1472 := productValue v1256 v1419

def v1473 := productValue v1227 v1111

def v1474 := productValue v1473 v1081

def v1475 := productValue v1474 v1419

def v1476 := productValue v1351 v1419

def v1477 := productValue v1356 v1419

def v1478 := productValue v1361 v1419

def v1479 := productValue v1437 v1419

def v1480 := productValue v1405 v1419

def v1481 : Value := primeValue 401 1 401 2 (by decide +kernel) (by rfl) (by rfl)

def v1482 := productValue v1462 v1481

def v1483 := productValue v823 v1482

def v1484 := productValue v1312 v1419

def v1485 := productValue v1065 v1111

def v1486 := productValue v1485 v1255

def v1487 := productValue v1486 v1419

def v1488 := productValue v1271 v1441

def v1489 := productValue v1064 v930

def v1490 := productValue v1489 v1111

def v1491 := productValue v1490 v1255

def v1492 := productValue v1491 v1419

def v1493 := productValue v752 v1063

def v1494 := productValue v1493 v930

def v1495 := productValue v1494 v1111

def v1496 := productValue v1495 v1255

def v1497 := productValue v1496 v1419

def v1498 := productValue v1092 v929

def v1499 := productValue v1167 v1498

def v1500 := productValue v1499 v1111

def v1501 := productValue v1500 v1255

def v1502 := productValue v1501 v1419

def v1503 := productValue v1064 v1498

def v1504 := productValue v1503 v1111

def v1505 := productValue v1504 v1255

def v1506 := productValue v1505 v1419

def v1507 := productValue v1361 v1441

def v1508 := productValue v1296 v1081

def v1509 := productValue v1508 v1441

def v1510 : Value := primeValue 409 1 409 2 (by decide +kernel) (by rfl) (by rfl)

def v1511 := productValue v1482 v1510

def v1512 := productValue v823 v1511

def v1513 := productValue v1312 v1441

def v1514 := productValue v1486 v1441

def v1515 := productValue v1040 v930

def v1516 := productValue v1515 v1111

def v1517 := productValue v1516 v1255

def v1518 := productValue v1517 v1441

def v1519 := productValue v1491 v1441

def v1520 := productValue v1496 v1441

def v1521 := productValue v1501 v1441

def v1522 := productValue v1505 v1441

def v1523 := productValue v1361 v1462

def v1524 := productValue v1508 v1462

def v1525 : Value := primeValue 419 1 419 2 (by decide +kernel) (by rfl) (by rfl)

def v1526 := productValue v1511 v1525

def v1527 := productValue v823 v1526

def v1528 := productValue v1168 v1435

def v1529 := productValue v1528 v1081

def v1530 : Value := mulValue v1529 v1462 4097655100526007800590618295668724102384233651467789275633580517060079470703205561497364239110325077791849580756662508388097941552189251036731428776002542857488808074966321615360000 795624305033877825603502080 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1531 := productValue v1305 v1255

def v1532 := productValue v1531 v1462

def v1533 := productValue v1309 v1255

def v1534 := productValue v1533 v1462

def v1535 := productValue v753 v1498

def v1536 := productValue v1535 v1111

def v1537 := productValue v1536 v1255

def v1538 := productValue v1537 v1462

def v1539 := productValue v1040 v1498

def v1540 := productValue v1539 v1111

def v1541 := productValue v1540 v1255

def v1542 := productValue v1541 v1462

def v1543 := productValue v1039 v1063

def v1544 := productValue v1543 v930

def v1545 := productValue v1544 v1111

def v1546 := productValue v1545 v1255

def v1547 := productValue v1546 v1462

def v1548 := productValue v1361 v1482

def v1549 := productValue v1508 v1482

def v1550 : Value := primeValue 421 1 421 2 (by decide +kernel) (by rfl) (by rfl)

def v1551 := productValue v1526 v1550

def v1552 := productValue v823 v1551

def v1553 := productValue v1529 v1482

def v1554 := productValue v1325 v1255

def v1555 := productValue v1554 v1482

def v1556 := productValue v655 v1498

def v1557 := productValue v1556 v1111

def v1558 := productValue v1557 v1255

def v1559 := productValue v1558 v1482

def v1560 : Value := mulValue v1452 v1482 54856254443457172428306743420646979264179824561503479907354965515848759277258590514587099076102024199109749995185000229601095166161054162686655190430986657204631324962976062769812480000 2409823616208379952549068800 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1561 : Value := primeValue 2 14 16384 15 (by decide +kernel) (by rfl) (by rfl)

def v1562 := productValue v1561 v816

def v1563 := productValue v1562 v930

def v1564 := productValue v1563 v1111

def v1565 := productValue v1564 v1255

def v1566 := productValue v1565 v1482

def v1567 := productValue v1158 v1435

def v1568 := productValue v1567 v1255

def v1569 := productValue v1568 v1482

def v1570 := productValue v1437 v1511

def v1571 := productValue v1312 v1511

def v1572 : Value := primeValue 431 1 431 2 (by decide +kernel) (by rfl) (by rfl)

def v1573 := productValue v1551 v1572

def v1574 := productValue v823 v1573

def v1575 : Value := primeValue 37 2 1369 3 (by decide +kernel) (by rfl) (by rfl)

def v1576 := productValue v1575 v178

def v1577 := productValue v1253 v1576

def v1578 := productValue v1577 v299

def v1579 := productValue v1309 v1578

def v1580 := productValue v1579 v1482

def v1581 := productValue v1554 v1511

def v1582 := productValue v1558 v1511

def v1583 := productValue v1493 v1093

def v1584 := productValue v1583 v1111

def v1585 := productValue v1584 v1255

def v1586 := productValue v1585 v1511

def v1587 := productValue v1227 v1435

def v1588 := productValue v1587 v1255

def v1589 := productValue v1588 v1511

def v1590 : Value := mulValue v1505 v1511 84135780252652438211915467721417304446435805921205962307905678359933034541495363201747963207971479615384579055114994102150679711099516822020657398323525785487603294661964536273199891200000 5577020368939393604470702080 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1591 := productValue v1295 v1435

def v1592 := productValue v1591 v1255

def v1593 := productValue v1592 v1511

def v1594 : Value := primeValue 433 1 433 2 (by decide +kernel) (by rfl) (by rfl)

def v1595 := productValue v1573 v1594

def v1596 := productValue v823 v1595

def v1597 := productValue v1579 v1511

def v1598 := productValue v1554 v1526

def v1599 := productValue v1436 v1255

def v1600 := productValue v1599 v1526

def v1601 := productValue v907 v1498

def v1602 := productValue v1601 v1111

def v1603 := productValue v1602 v1255

def v1604 := productValue v1603 v1526

def v1605 := productValue v1501 v1526

def v1606 := productValue v1308 v1435

def v1607 := productValue v1606 v1255

def v1608 := productValue v1607 v1526

def v1609 := productValue v1332 v1551

def v1610 : Value := primeValue 439 1 439 2 (by decide +kernel) (by rfl) (by rfl)

def v1611 := productValue v1595 v1610

def v1612 := productValue v823 v1611

def v1613 := productValue v1328 v1255

def v1614 := productValue v1613 v1551

def v1615 := productValue v1493 v559

def v1616 := productValue v1615 v1111

def v1617 := productValue v1616 v1255

def v1618 := productValue v1617 v1551

def v1619 := productValue v1470 v1551

def v1620 : Value := mulValue v1565 v1551 7915449333753406639009960848314821913091642521970565624081202003740707925378794972493407446358912550759586325729722583800148133524396622873398370350331533351588124573373803858163300057487360000 20655630996071828164706304000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1621 := productValue v1505 v1551

def v1622 := productValue v1592 v1551

def v1623 : Value := primeValue 443 1 443 2 (by decide +kernel) (by rfl) (by rfl)

def v1624 := productValue v1611 v1623

def v1625 := productValue v823 v1624

def v1626 := productValue v1613 v1573

def v1627 := productValue v1617 v1573

def v1628 := productValue v1470 v1573

def v1629 := productValue v1565 v1573

def v1630 := productValue v1515 v1435

def v1631 := productValue v1630 v1255

def v1632 := productValue v1631 v1573

def v1633 := productValue v1592 v1573

def v1634 : Value := primeValue 449 1 449 2 (by decide +kernel) (by rfl) (by rfl)

def v1635 := productValue v1624 v1634

def v1636 := productValue v823 v1635

def v1637 := productValue v1613 v1595

def v1638 := productValue v1500 v1578

def v1639 := productValue v1638 v1573

def v1640 := productValue v1491 v1595

def v1641 := productValue v1565 v1595

def v1642 := productValue v1305 v1578

def v1643 := productValue v1642 v1595

def v1644 := productValue v1493 v1498

def v1645 := productValue v1644 v1111

def v1646 := productValue v1645 v1255

def v1647 := productValue v1646 v1595

def v1648 : Value := primeValue 457 1 457 2 (by decide +kernel) (by rfl) (by rfl)

def v1649 := productValue v1635 v1648

def v1650 : Value := mulValue v823 v1649 12855849710382371987265182037640023099097846684724507826090139502000545453745079036506292582763198879396555057018370107587844464831697056781873906840016507798575990527144480157817285111371139462304000 84605464559910208162637021184 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1651 := productValue v1613 v1611

def v1652 := productValue v886 v1435

def v1653 := productValue v1652 v1255

def v1654 := productValue v1653 v1611

def v1655 := productValue v1491 v1611

def v1656 := productValue v1588 v1611

def v1657 := productValue v1607 v1611

def v1658 := productValue v1292 v1578

def v1659 := productValue v1658 v1611

def v1660 : Value := primeValue 461 1 461 2 (by decide +kernel) (by rfl) (by rfl)

def v1661 := productValue v1649 v1660

def v1662 := productValue v823 v1661

def v1663 := productValue v1613 v1624

def v1664 := productValue v1446 v1624

def v1665 := productValue v1537 v1624

def v1666 := productValue v1588 v1624

def v1667 := productValue v1607 v1624

def v1668 := productValue v1658 v1624

def v1669 : Value := primeValue 463 1 463 2 (by decide +kernel) (by rfl) (by rfl)

def v1670 := productValue v1661 v1669

def v1671 := productValue v823 v1670

def v1672 := productValue v1296 v1578

def v1673 := productValue v1672 v1624

def v1674 := productValue v1466 v1635

def v1675 := productValue v1223 v1435

def v1676 := productValue v1675 v1255

def v1677 := productValue v1676 v1635

def v1678 := productValue v1501 v1635

def v1679 := productValue v1334 v1498

def v1680 := productValue v1679 v1111

def v1681 := productValue v1680 v1255

def v1682 := productValue v1681 v1635

def v1683 := productValue v1658 v1635

def v1684 : Value := primeValue 467 1 467 2 (by decide +kernel) (by rfl) (by rfl)

def v1685 := productValue v1670 v1684

def v1686 := productValue v823 v1685

def v1687 := productValue v1672 v1635

def v1688 := productValue v1466 v1649

def v1689 := productValue v1543 v1498

def v1690 := productValue v1689 v1111

def v1691 := productValue v1690 v1578

def v1692 := productValue v1691 v1635

def v1693 := productValue v1546 v1649

def v1694 := productValue v1592 v1649

def v1695 := productValue v1672 v1649

def v1696 : Value := primeValue 479 1 479 2 (by decide +kernel) (by rfl) (by rfl)

def v1697 := productValue v1685 v1696

def v1698 := productValue v823 v1697

def v1699 := productValue v1466 v1661

def v1700 := productValue v1603 v1661

def v1701 := productValue v1505 v1661

def v1702 := productValue v1445 v1578

def v1703 := productValue v1702 v1661

def v1704 : Value := primeValue 487 1 487 2 (by decide +kernel) (by rfl) (by rfl)

def v1705 := productValue v1697 v1704

def v1706 := productValue v823 v1705

def v1707 := productValue v1539 v1435

def v1708 := productValue v1707 v1255

def v1709 := productValue v1708 v1661

def v1710 : Value := mulValue v1466 v1670 1572763627220724654187835125119213095353759701375416798594488267799267441164897689287097307495014386897115889367841833333561067242651868281881789574742359183051304922901390923692106424525307771276327515922727680000 4230273227995510408131851059200 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1711 := productValue v1603 v1670

def v1712 := productValue v1505 v1670

def v1713 := productValue v1658 v1670

def v1714 : Value := primeValue 491 1 491 2 (by decide +kernel) (by rfl) (by rfl)

def v1715 := productValue v1705 v1714

def v1716 := productValue v823 v1715

def v1717 := productValue v829 v1498

def v1718 := productValue v1717 v1111

def v1719 := productValue v1718 v1578

def v1720 := productValue v1719 v1670

def v1721 := productValue v1504 v1578

def v1722 := productValue v1721 v1670

def v1723 := productValue v1603 v1685

def v1724 := productValue v1505 v1685

def v1725 := productValue v1658 v1685

def v1726 : Value := primeValue 499 1 499 2 (by decide +kernel) (by rfl) (by rfl)

def v1727 := productValue v1715 v1726

def v1728 := productValue v823 v1727

def v1729 := productValue v1719 v1685

def v1730 := productValue v1721 v1685

def v1731 := productValue v1603 v1697

def v1732 := productValue v1631 v1697

def v1733 := productValue v1658 v1697

def v1734 : Value := primeValue 503 1 503 2 (by decide +kernel) (by rfl) (by rfl)

def v1735 := productValue v1727 v1734

def v1736 := productValue v823 v1735

def v1737 := productValue v1563 v1435

def v1738 := productValue v1737 v1255

def v1739 := productValue v1738 v1697

def v1740 : Value := mulValue v1606 v1578 27098947271326194189533413655200362095884800000 1863254016 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1741 := productValue v1740 v1697

def v1742 := productValue v1494 v1435

def v1743 := productValue v1742 v1578

def v1744 := productValue v1743 v1697

def v1745 := productValue v1679 v1435

def v1746 := productValue v1745 v1578

def v1747 := productValue v1746 v1697

def v1748 := productValue v1516 v1578

def v1749 := productValue v1748 v1705

def v1750 : Value := primeValue 509 1 509 2 (by decide +kernel) (by rfl) (by rfl)

def v1751 := productValue v1735 v1750

def v1752 := productValue v823 v1751

def v1753 := productValue v1469 v1578

def v1754 := productValue v1753 v1705

def v1755 := productValue v719 v1751

def v1756 := productValue v1602 v1578

def v1757 := productValue v1756 v1705

def v1758 := productValue v1717 v1435

def v1759 := productValue v1758 v1578

def v1760 := productValue v1759 v1705

def v1761 := productValue v1568 v1715

def v1762 := productValue v1579 v1715

def v1763 := productValue v1675 v1578

def v1764 := productValue v1763 v1715

def v1765 : Value := primeValue 521 1 521 2 (by decide +kernel) (by rfl) (by rfl)

def v1766 := productValue v1751 v1765

def v1767 := productValue v719 v1766

def v1768 := productValue v1495 v1578

def v1769 := productValue v1768 v1715

def v1770 : Value := mulValue v1528 v1255 146480796061222671294775208947028984302080000 1035141120 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1771 := productValue v1770 v1727

def v1772 := productValue v1746 v1715

def v1773 := productValue v1672 v1727

def v1774 : Value := primeValue 523 1 523 2 (by decide +kernel) (by rfl) (by rfl)

def v1775 := productValue v1766 v1774

def v1776 := productValue v719 v1775

def v1777 := productValue v1098 v1435

def v1778 := productValue v1777 v1578

def v1779 := productValue v1778 v1727

def v1780 := productValue v1450 v1435

def v1781 := productValue v1780 v1578

def v1782 := productValue v1781 v1727

def v1783 := productValue v519 v867

def v1784 := productValue v1783 v300

def v1785 := productValue v1784 v1775

def v1786 := productValue v1499 v1435

def v1787 := productValue v1786 v1578

def v1788 := productValue v1787 v1727

def v1789 := productValue v1579 v1735

def v1790 := productValue v1756 v1735

def v1791 := productValue v1630 v1578

def v1792 := productValue v1791 v1735

def v1793 := productValue v1489 v1435

def v1794 := productValue v1793 v1578

def v1795 := productValue v1794 v1735

def v1796 := productValue v1314 v1498

def v1797 := productValue v1796 v1435

def v1798 := productValue v1797 v1578

def v1799 := productValue v1798 v1735

def v1800 : Value := primeValue 541 1 541 2 (by decide +kernel) (by rfl) (by rfl)

def v1801 := productValue v1775 v1800

def v1802 := productValue v1784 v1801

def v1803 := productValue v1544 v1435

def v1804 := productValue v1803 v1578

def v1805 := productValue v1804 v1735

def v1806 := productValue v1689 v1435

def v1807 := productValue v1806 v1578

def v1808 := productValue v1807 v1735

def v1809 := productValue v1768 v1751

def v1810 := productValue v1740 v1751

def v1811 := productValue v1583 v1435

def v1812 := productValue v1811 v1578

def v1813 := productValue v1812 v1751

def v1814 := productValue v1787 v1751

def v1815 : Value := primeValue 547 1 547 2 (by decide +kernel) (by rfl) (by rfl)

def v1816 := productValue v1801 v1815

def v1817 := productValue v1784 v1816

def v1818 := productValue v1804 v1751

def v1819 := productValue v1807 v1751

def v1820 := productValue v1540 v1578

def v1821 := productValue v1820 v1766

def v1822 := productValue v1680 v1578

def v1823 := productValue v1822 v1766

def v1824 := productValue v1691 v1766

def v1825 := productValue v1787 v1766

def v1826 : Value := primeValue 557 1 557 2 (by decide +kernel) (by rfl) (by rfl)

def v1827 := productValue v1816 v1826

def v1828 := productValue v1784 v1827

def v1829 := productValue v1568 v1775

def v1830 : Value := mulValue v1672 v1775 216712393642761185995726598242977238617820828958142382020559614115239289426107980495642371059081663079839038070118115192413614568935226888788099200214788542225134058432349174850008336832499866373394273851969452577461692033574093752609280000 3519587325692264659565700081254400 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1831 := productValue v1638 v1775

def v1832 := productValue v1645 v1578

def v1833 := productValue v1832 v1775

def v1834 := productValue v1743 v1775

def v1835 : Value := primeValue 563 1 563 2 (by decide +kernel) (by rfl) (by rfl)

def v1836 := productValue v1827 v1835

def v1837 := productValue v1784 v1836

def v1838 := productValue v1503 v1435

def v1839 := productValue v1838 v1578

def v1840 := productValue v1839 v1775

def v1841 : Value := primeValue 41 2 1681 3 (by decide +kernel) (by rfl) (by rfl)

def v1842 := productValue v1575 v1841

def v1843 := productValue v1253 v1842

def v1844 := productValue v1843 v299

def v1845 := productValue v1591 v1844

def v1846 := productValue v1845 v1775

def v1847 := productValue v1786 v1844

def v1848 := productValue v1847 v1775

def v1849 := productValue v1759 v1801

def v1850 := productValue v1798 v1801

def v1851 : Value := primeValue 569 1 569 2 (by decide +kernel) (by rfl) (by rfl)

def v1852 := productValue v1836 v1851

def v1853 := productValue v1784 v1852

def v1854 := productValue v1839 v1801

def v1855 := productValue v1645 v1844

def v1856 := productValue v1855 v1801

def v1857 := productValue v1847 v1801

def v1858 := productValue v1759 v1816

def v1859 := productValue v1737 v1578

def v1860 : Value := mulValue v1859 v1816 3334814522703112253384184021988975315207704951457002435578303536166581694503992529894965916900844684131831404986743860676359953364147334150956583265142009904622976818504909301823597688879221773726531258465971738030306319197813003780277132933120000 21658998927337013289635077423104000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1861 : Value := primeValue 571 1 571 2 (by decide +kernel) (by rfl) (by rfl)

def v1862 := productValue v1852 v1861

def v1863 := productValue v1784 v1862

def v1864 := productValue v1839 v1816

def v1865 := productValue v1855 v1816

def v1866 := productValue v1803 v1844

def v1867 := productValue v1866 v1816

def v1868 := productValue v1535 v1435

def v1869 := productValue v1868 v1578

def v1870 := productValue v1869 v1827

def v1871 := productValue v1787 v1827

def v1872 : Value := primeValue 577 1 577 2 (by decide +kernel) (by rfl) (by rfl)

def v1873 := productValue v1862 v1872

def v1874 := productValue v1784 v1873

def v1875 := productValue v1839 v1827

def v1876 := productValue v1758 v1844

def v1877 := productValue v1876 v1827

def v1878 := productValue v1866 v1827

def v1879 := productValue v1869 v1836

def v1880 := productValue v1787 v1836

def v1881 : Value := primeValue 587 1 587 2 (by decide +kernel) (by rfl) (by rfl)

def v1882 := productValue v1873 v1881

def v1883 := productValue v1784 v1882

def v1884 : Value := primeValue 3 9 19683 10 (by decide +kernel) (by rfl) (by rfl)

def v1885 := productValue v752 v1884

def v1886 := productValue v1885 v930

def v1887 := productValue v1886 v1435

def v1888 := productValue v1887 v1578

def v1889 := productValue v1888 v1836

def v1890 : Value := mulValue v1876 v1836 13398900206421455831465933036631667212788523606477020900560270985190811039565394493479369540850301312189059633427849298296180049860021685379074269378332834108757994019738341727373348980308214201572419755880532586039729170839380151377155106918384809600000 114359514336339430169273208793989120 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1891 := productValue v1866 v1836

def v1892 : Value := primeValue 43 2 1849 3 (by decide +kernel) (by rfl) (by rfl)

def v1893 := productValue v1892 v210

def v1894 := productValue v1893 v298

def v1895 := productValue v1843 v1894

def v1896 := productValue v1504 v1895

def v1897 := productValue v1896 v1836

def v1898 := productValue v1787 v1852

def v1899 : Value := primeValue 593 1 593 2 (by decide +kernel) (by rfl) (by rfl)

def v1900 := productValue v1882 v1899

def v1901 := productValue v1784 v1900

def v1902 := productValue v1742 v1895

def v1903 := productValue v1902 v1836

def v1904 := productValue v1868 v1844

def v1905 := productValue v1904 v1852

def v1906 := productValue v1567 v1578

def v1907 := productValue v1906 v1862

def v1908 := productValue v1781 v1862

def v1909 := productValue v1811 v1895

def v1910 := productValue v1909 v1852

def v1911 : Value := primeValue 599 1 599 2 (by decide +kernel) (by rfl) (by rfl)

def v1912 := productValue v1900 v1911

def v1913 := productValue v1784 v1912

def v1914 := productValue v1746 v1862

def v1915 := productValue v1811 v1844

def v1916 := productValue v1915 v1862

def v1917 := productValue v1745 v1844

def v1918 := productValue v1917 v1862

def v1919 := productValue v1743 v1873

def v1920 : Value := primeValue 601 1 601 2 (by decide +kernel) (by rfl) (by rfl)

def v1921 := productValue v1912 v1920

def v1922 := productValue v1784 v1921

def v1923 := productValue v1746 v1873

def v1924 := productValue v1806 v1895

def v1925 := productValue v1924 v1862

def v1926 := productValue v1917 v1873

def v1927 := productValue v1743 v1882

def v1928 : Value := primeValue 607 1 607 2 (by decide +kernel) (by rfl) (by rfl)

def v1929 := productValue v1921 v1928

def v1930 := productValue v1784 v1929

def v1931 := productValue v1746 v1882

def v1932 := productValue v1924 v1873

def v1933 := productValue v1917 v1882

def v1934 := productValue v1591 v1895

def v1935 := productValue v1934 v1882

def v1936 : Value := primeValue 613 1 613 2 (by decide +kernel) (by rfl) (by rfl)

def v1937 := productValue v1929 v1936

def v1938 := productValue v1784 v1937

def v1939 := productValue v1746 v1900

def v1940 := productValue v1924 v1882

def v1941 := productValue v1561 v1063

def v1942 := productValue v1941 v930

def v1943 := productValue v1942 v1435

def v1944 := productValue v1943 v1844

def v1945 := productValue v1944 v1900

def v1946 := productValue v1707 v1578

def v1947 := productValue v1946 v1912

def v1948 : Value := primeValue 617 1 617 2 (by decide +kernel) (by rfl) (by rfl)

def v1949 := productValue v1937 v1948

def v1950 : Value := mulValue v1784 v1949 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 4731480512339861676498414780001812480 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1951 := productValue v1746 v1912

def v1952 := productValue v1601 v1435

def v1953 := productValue v1952 v1844

def v1954 := productValue v1953 v1912

def v1955 := productValue v1644 v1435

def v1956 := productValue v1955 v1844

def v1957 := productValue v1956 v1912

def v1958 := productValue v1941 v1498

def v1959 := productValue v1958 v1435

def v1960 := productValue v1959 v1844

def v1961 := productValue v1960 v1912

def v1962 : Value := primeValue 619 1 619 2 (by decide +kernel) (by rfl) (by rfl)

def v1963 := productValue v1949 v1962

def v1964 := productValue v1784 v1963

def v1965 := productValue v1737 v1895

def v1966 := productValue v1965 v1912

def v1967 := productValue v869 v1963

def v1968 := productValue v1562 v1498

def v1969 := productValue v1968 v1435

def v1970 := productValue v1969 v1895

def v1971 := productValue v1970 v1912

def v1972 := productValue v1838 v1844

def v1973 := productValue v1972 v1921

def v1974 := productValue v1934 v1921

def v1975 := productValue v1902 v1921

def v1976 := productValue v1838 v1895

def v1977 := productValue v1976 v1921

def v1978 : Value := primeValue 631 1 631 2 (by decide +kernel) (by rfl) (by rfl)

def v1979 := productValue v1963 v1978

def v1980 : Value := mulValue v869 v1979 229731161216890347880946873829648207797167360633731124334799294326244958098867517334706380745988724398711669391676090753617724786542891981693542825174627892497413419144963660403818198359669560034654865833040301189533363471370554309681375343100224809253772239688463971270080000 23657402561699308382492073900009062400 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v1981 := productValue v1970 v1921

def v1982 := productValue v1887 v1844

def v1983 := productValue v1982 v1929

def v1984 := productValue v1934 v1929

def v1985 := productValue v1902 v1929

def v1986 := productValue v1976 v1929

def v1987 : Value := primeValue 641 1 641 2 (by decide +kernel) (by rfl) (by rfl)

def v1988 := productValue v1979 v1987

def v1989 := productValue v869 v1988

def v1990 := productValue v1970 v1929

def v1991 := productValue v1982 v1937

def v1992 := productValue v1934 v1937

def v1993 := productValue v1902 v1937

def v1994 := productValue v1976 v1937

def v1995 : Value := primeValue 643 1 643 2 (by decide +kernel) (by rfl) (by rfl)

def v1996 := productValue v1988 v1995

def v1997 := productValue v869 v1996

def v1998 := productValue v1970 v1937

def v1999 : Value := primeValue 47 2 2209 3 (by decide +kernel) (by rfl) (by rfl)

def v2000 := productValue v1892 v1999

def v2001 := productValue v2000 v298

def v2002 := productValue v1843 v2001

def v2003 := productValue v1742 v2002

def v2004 := productValue v2003 v1937

def v2005 := productValue v1955 v2002

def v2006 := productValue v2005 v1937

def v2007 := productValue v1543 v1093

def v2008 := productValue v2007 v1435

def v2009 := productValue v2008 v1895

def v2010 : Value := mulValue v2009 v1949 10653772441289497851701536353196861284741835642118481027105708977328863510489897695959726905128354517399253649664123453578009916990363976451910316991155540676171917097407218904728935001305376236344957602654812735931473282358785819432153829763979128700888365534662566859438746598400000 201206208787252617793095088519577075712 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2011 := productValue v1943 v1895

def v2012 := productValue v2011 v1949

def v2013 : Value := primeValue 647 1 647 2 (by decide +kernel) (by rfl) (by rfl)

def v2014 := productValue v1996 v2013

def v2015 := productValue v869 v2014

def v2016 := productValue v1904 v1963

def v2017 := productValue v1917 v1963

def v2018 := productValue v2005 v1949

def v2019 := productValue v1959 v2002

def v2020 := productValue v2019 v1949

def v2021 := productValue v2011 v1963

def v2022 : Value := primeValue 653 1 653 2 (by decide +kernel) (by rfl) (by rfl)

def v2023 := productValue v2014 v2022

def v2024 := productValue v869 v2023

def v2025 := productValue v1904 v1979

def v2026 := productValue v1917 v1979

def v2027 := productValue v2005 v1963

def v2028 := productValue v2019 v1963

def v2029 := productValue v2011 v1979

def v2030 : Value := primeValue 659 1 659 2 (by decide +kernel) (by rfl) (by rfl)

def v2031 := productValue v2023 v2030

def v2032 := productValue v869 v2031

def v2033 := productValue v1504 v2002

def v2034 := productValue v2033 v1979

def v2035 := productValue v1917 v1988

def v2036 := productValue v1758 v1895

def v2037 := productValue v2036 v1988

def v2038 := productValue v2019 v1979

def v2039 := productValue v2011 v1988

def v2040 : Value := primeValue 661 1 661 2 (by decide +kernel) (by rfl) (by rfl)

def v2041 := productValue v2031 v2040

def v2042 := productValue v869 v2041

def v2043 := productValue v2033 v1988

def v2044 := productValue v1917 v1996

def v2045 := productValue v2036 v1996

def v2046 := productValue v1786 v1895

def v2047 := productValue v2046 v1996

def v2048 := productValue v1955 v1895

def v2049 := productValue v2048 v1996

def v2050 : Value := primeValue 673 1 673 2 (by decide +kernel) (by rfl) (by rfl)

def v2051 := productValue v2041 v2050

def v2052 := productValue v869 v2051

def v2053 := productValue v2033 v1996

def v2054 := productValue v1917 v2014

def v2055 := productValue v2036 v2014

def v2056 := productValue v2046 v2014

def v2057 := productValue v2048 v2014

def v2058 : Value := primeValue 677 1 677 2 (by decide +kernel) (by rfl) (by rfl)

def v2059 := productValue v2051 v2058

def v2060 := productValue v869 v2059

def v2061 := productValue v1924 v2014

def v2062 := productValue v1956 v2023

def v2063 := productValue v1780 v1895

def v2064 := productValue v2063 v2023

def v2065 := productValue v1976 v2023

def v2066 : Value := primeValue 683 1 683 2 (by decide +kernel) (by rfl) (by rfl)

def v2067 := productValue v2059 v2066

def v2068 := productValue v869 v2067

def v2069 := productValue v1924 v2023

def v2070 : Value := mulValue v1803 v2002 18861745306734622124606996786621880510467727467520000 7936185600 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2071 := productValue v2070 v2023

def v2072 := productValue v1806 v2002

def v2073 := productValue v2072 v2023

def v2074 := productValue v1976 v2031

def v2075 : Value := primeValue 691 1 691 2 (by decide +kernel) (by rfl) (by rfl)

def v2076 := productValue v2067 v2075

def v2077 := productValue v869 v2076

def v2078 := productValue v1924 v2031

def v2079 := productValue v2070 v2031

def v2080 := productValue v2072 v2031

def v2081 := productValue v1887 v1895

def v2082 := productValue v2081 v2041

def v2083 : Value := primeValue 701 1 701 2 (by decide +kernel) (by rfl) (by rfl)

def v2084 := productValue v2076 v2083

def v2085 := productValue v869 v2084

def v2086 := productValue v1924 v2041

def v2087 := productValue v1969 v1844

def v2088 := productValue v2087 v2051

def v2089 := productValue v1902 v2051

def v2090 := productValue v2011 v2051

def v2091 : Value := primeValue 709 1 709 2 (by decide +kernel) (by rfl) (by rfl)

def v2092 := productValue v2084 v2091

def v2093 := productValue v869 v2092

def v2094 := productValue v1924 v2051

def v2095 := productValue v2087 v2059

def v2096 := productValue v1902 v2059

def v2097 := productValue v2011 v2059

def v2098 : Value := primeValue 719 1 719 2 (by decide +kernel) (by rfl) (by rfl)

def v2099 := productValue v2092 v2098

def v2100 : Value := mulValue v869 v2099 1339025580487488400628371874750212003481946172485388265762202772716928373275878997237571909715322656366872336142398229974721617691127058633833416998833423625681334928166428093462246753064255331087309188329874428925109059210313845525455321886929348500728485687333901791479507738245398934429797898106561465305280000 193801441785440734269375069388874239180800 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2101 := productValue v1953 v2067

def v2102 := productValue v1838 v2002

def v2103 := productValue v2102 v2059

def v2104 := productValue v1707 v1895

def v2105 := productValue v2104 v2067

def v2106 := productValue v2048 v2067

def v2107 : Value := primeValue 727 1 727 2 (by decide +kernel) (by rfl) (by rfl)

def v2108 := productValue v2099 v2107

def v2109 := productValue v869 v2108

def v2110 : Value := primeValue 2 15 32768 16 (by decide +kernel) (by rfl) (by rfl)

def v2111 := productValue v2110 v816

def v2112 := productValue v2111 v1498

def v2113 := productValue v2112 v1435

def v2114 := productValue v2113 v1895

def v2115 := productValue v2114 v2067

def v2116 := productValue v976 v2108

def v2117 := productValue v1952 v2002

def v2118 := productValue v2117 v2067

def v2119 := productValue v1969 v2002

def v2120 := productValue v2119 v2067

def v2121 := productValue v1976 v2076

def v2122 := productValue v1924 v2076

def v2123 : Value := primeValue 733 1 733 2 (by decide +kernel) (by rfl) (by rfl)

def v2124 := productValue v2108 v2123

def v2125 := productValue v976 v2124

def v2126 := productValue v2117 v2076

def v2127 := productValue v1868 v1895

def v2128 := productValue v2127 v2084

def v2129 := productValue v1976 v2084

def v2130 : Value := mulValue v1924 v2084 333054499246118267555953807858217546496117379468844330697278048948767085378249712202992365614044655586888469636285217463876436303071813564613931275940861612130396891238674149742332116073832303569387018955165855063718857244062956546117091152995778154592282294712255107136318523254542407393203560480408336734313318067200000 2060351577981466806201293706440469255290880 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2131 : Value := primeValue 739 1 739 2 (by decide +kernel) (by rfl) (by rfl)

def v2132 := productValue v2124 v2131

def v2133 := productValue v976 v2132

def v2134 := productValue v2003 v2084

def v2135 : Value := primeValue 5 6 15625 7 (by decide +kernel) (by rfl) (by rfl)

def v2136 := productValue v2135 v929

def v2137 := productValue v1167 v2136

def v2138 := productValue v2137 v1435

def v2139 := productValue v2138 v2002

def v2140 := productValue v2139 v2084

def v2141 := productValue v2081 v2092

def v2142 := productValue v1924 v2092

def v2143 : Value := primeValue 743 1 743 2 (by decide +kernel) (by rfl) (by rfl)

def v2144 := productValue v2132 v2143

def v2145 := productValue v976 v2144

def v2146 := productValue v2003 v2092

def v2147 := productValue v2139 v2092

def v2148 := productValue v2081 v2099

def v2149 := productValue v1924 v2099

def v2150 : Value := primeValue 751 1 751 2 (by decide +kernel) (by rfl) (by rfl)

def v2151 := productValue v2144 v2150

def v2152 := productValue v976 v2151

def v2153 := productValue v1543 v2136

def v2154 := productValue v2153 v1435

def v2155 := productValue v2154 v1895

def v2156 := productValue v2155 v2099

def v2157 := productValue v2139 v2099

def v2158 := productValue v2081 v2108

def v2159 := productValue v1924 v2108

def v2160 : Value := primeValue 757 1 757 2 (by decide +kernel) (by rfl) (by rfl)

def v2161 := productValue v2151 v2160

def v2162 := productValue v976 v2161

def v2163 := productValue v2155 v2108

def v2164 := productValue v2072 v2108

def v2165 := productValue v1561 v1884

def v2166 := productValue v2165 v1498

def v2167 := productValue v2166 v1435

def v2168 := productValue v2167 v2002

def v2169 := productValue v2168 v2108

def v2170 := productValue v1334 v2136

def v2171 := productValue v2170 v1435

def v2172 := productValue v2171 v1895

def v2173 := productValue v2172 v2124

def v2174 : Value := primeValue 761 1 761 2 (by decide +kernel) (by rfl) (by rfl)

def v2175 := productValue v2161 v2174

def v2176 := productValue v976 v2175

def v2177 := productValue v2155 v2124

def v2178 := productValue v2072 v2124

def v2179 : Value := primeValue 7 5 16807 6 (by decide +kernel) (by rfl) (by rfl)

def v2180 := productValue v1092 v2179

def v2181 := productValue v1543 v2180

def v2182 := productValue v2181 v1435

def v2183 := productValue v2182 v2002

def v2184 := productValue v2183 v2124

def v2185 : Value := primeValue 53 2 2809 3 (by decide +kernel) (by rfl) (by rfl)

def v2186 := productValue v2185 v297

def v2187 := productValue v2000 v2186

def v2188 := productValue v1843 v2187

def v2189 := productValue v1955 v2188

def v2190 : Value := mulValue v2189 v2124 112686670678323954983959635216320396468874347819974990806102293303152692645151230421402414671464520472944474301253129509692326245580140178428276905929376559017611957780413964744766934030189271115303683974489401678734425979525608999753896829791523263039663453310981876505598669921303874880716951758199453645688559708105538886437593600000 68874609892523318950157532472438543676866560 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2191 : Value := primeValue 769 1 769 2 (by decide +kernel) (by rfl) (by rfl)

def v2192 := productValue v2175 v2191

def v2193 := productValue v976 v2192

def v2194 : Value := primeValue 17 3 4913 4 (by decide +kernel) (by rfl) (by rfl)

def v2195 := productValue v2194 v865

def v2196 := productValue v1434 v2195

def v2197 := productValue v1679 v2196

def v2198 := productValue v2197 v1895

def v2199 := productValue v2198 v2132

def v2200 := productValue v2072 v2132

def v2201 := productValue v2183 v2132

def v2202 := productValue v2189 v2132

def v2203 : Value := primeValue 773 1 773 2 (by decide +kernel) (by rfl) (by rfl)

def v2204 := productValue v2192 v2203

def v2205 := productValue v976 v2204

def v2206 := productValue v2167 v1895

def v2207 := productValue v2206 v2144

def v2208 := productValue v2072 v2144

def v2209 := productValue v1885 v2136

def v2210 := productValue v2209 v1435

def v2211 := productValue v2210 v2002

def v2212 := productValue v2211 v2144

def v2213 := productValue v2189 v2144

def v2214 : Value := primeValue 787 1 787 2 (by decide +kernel) (by rfl) (by rfl)

def v2215 := productValue v2204 v2214

def v2216 := productValue v976 v2215

def v2217 := productValue v2206 v2151

def v2218 := productValue v2113 v2002

def v2219 := productValue v2218 v2151

def v2220 : Value := mulValue v2048 v2161 14121079205276377375650043485719252644957158554337862546012041358996758262061511168995799703442778534207965289813798247525753754088848165110906009951367446568150659553948303971586496199439513338112356221077606325322421021013948273357101016843424746853672240683930390226302034546357321798596309275020979863276425351487706050030808995913894400000 489775003680165823645564675359562977257717760 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2221 := productValue v1493 v2136

def v2222 := productValue v2221 v1435

def v2223 := productValue v2222 v1895

def v2224 := productValue v2223 v2161

def v2225 : Value := primeValue 797 1 797 2 (by decide +kernel) (by rfl) (by rfl)

def v2226 := productValue v2215 v2225

def v2227 := productValue v976 v2226

def v2228 := productValue v1959 v2188

def v2229 := productValue v2228 v2151

def v2230 := productValue v2218 v2161

def v2231 := productValue v2048 v2175

def v2232 := productValue v1499 v2196

def v2233 := productValue v2232 v1895

def v2234 := productValue v2233 v2175

def v2235 : Value := primeValue 809 1 809 2 (by decide +kernel) (by rfl) (by rfl)

def v2236 := productValue v2226 v2235

def v2237 := productValue v976 v2236

def v2238 := productValue v2228 v2161

def v2239 := productValue v1885 v1498

def v2240 := productValue v2239 v1435

def v2241 := productValue v2240 v2002

def v2242 := productValue v2241 v2175

def v2243 := productValue v1838 v2188

def v2244 := productValue v2243 v2175

def v2245 := productValue v1806 v2188

def v2246 := productValue v2245 v2175

def v2247 : Value := primeValue 811 1 811 2 (by decide +kernel) (by rfl) (by rfl)

def v2248 := productValue v2236 v2247

def v2249 := productValue v976 v2248

def v2250 : Value := mulValue v2228 v2175 107074551666245480194113522334988747982662730282756493892841088856894255184940662836072226814524026284599454438403265846881770518769116452162616354681278605817445463736406625488167652427854851595624104731367942032815090923624448233350647598721019859191642546898933312651518712359347213699323569094011181995199275975892085845787812415652679333017600000 2543062519108553315082739660520807766530457600 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2251 := productValue v2241 v2192

def v2252 := productValue v2243 v2192

def v2253 := productValue v2117 v2204

def v2254 : Value := primeValue 821 1 821 2 (by decide +kernel) (by rfl) (by rfl)

def v2255 := productValue v2248 v2254

def v2256 := productValue v976 v2255

def v2257 := productValue v1786 v2002

def v2258 := productValue v2257 v2204

def v2259 := productValue v2222 v2002

def v2260 := productValue v2259 v2204

def v2261 := productValue v1924 v2215

def v2262 : Value := primeValue 823 1 823 2 (by decide +kernel) (by rfl) (by rfl)

def v2263 := productValue v2255 v2262

def v2264 := productValue v976 v2263

def v2265 := productValue v2257 v2215

def v2266 := productValue v2259 v2215

def v2267 := productValue v1924 v2226

def v2268 : Value := primeValue 827 1 827 2 (by decide +kernel) (by rfl) (by rfl)

def v2269 := productValue v2263 v2268

def v2270 := productValue v976 v2269

def v2271 := productValue v2257 v2226

def v2272 := productValue v2259 v2226

def v2273 := productValue v1943 v2188

def v2274 := productValue v2273 v2226

def v2275 : Value := primeValue 829 1 829 2 (by decide +kernel) (by rfl) (by rfl)

def v2276 := productValue v2269 v2275

def v2277 := productValue v976 v2276

def v2278 := productValue v2257 v2236

def v2279 := productValue v2232 v2002

def v2280 : Value := mulValue v2279 v2236 863307431575397654217580664827380354129761000431910582701070867888212528447796376782566733448987866748340347755934480214748371777246995516107754618073740660400529782170901829488217440091088978500146707152313059575482332593868231857364646199363313321931606263652584461626431725126092261452212993801971392387686515746568584281646849767130038628643850976652326400000 55725511529832200379228691952021387634655887360 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2281 := productValue v2112 v2196

def v2282 := productValue v2281 v2002

def v2283 := productValue v2282 v2236

def v2284 : Value := primeValue 839 1 839 2 (by decide +kernel) (by rfl) (by rfl)

def v2285 := productValue v2276 v2284

def v2286 := productValue v976 v2285

def v2287 := productValue v2257 v2248

def v2288 := productValue v2279 v2248

def v2289 := productValue v975 v1081

def v2290 := productValue v2289 v2285

def v2291 := productValue v2197 v2002

def v2292 := productValue v2291 v2248

def v2293 := productValue v2245 v2248

def v2294 := productValue v2167 v2188

def v2295 := productValue v2294 v2248

def v2296 := productValue v2241 v2255

def v2297 : Value := primeValue 853 1 853 2 (by decide +kernel) (by rfl) (by rfl)

def v2298 := productValue v2285 v2297

def v2299 := productValue v2289 v2298

def v2300 := productValue v2291 v2255

def v2301 := productValue v2245 v2255

def v2302 := productValue v2294 v2255

def v2303 := productValue v2241 v2263

def v2304 : Value := primeValue 857 1 857 2 (by decide +kernel) (by rfl) (by rfl)

def v2305 := productValue v2298 v2304

def v2306 := productValue v2289 v2305

def v2307 := productValue v2168 v2263

def v2308 := productValue v2245 v2263

def v2309 := productValue v2294 v2263

def v2310 : Value := mulValue v2171 v2002 157181210889455184371724973221849004253897728896000000 9876142080 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2311 := productValue v2310 v2269

def v2312 : Value := primeValue 859 1 859 2 (by decide +kernel) (by rfl) (by rfl)

def v2313 := productValue v2305 v2312

def v2314 := productValue v2289 v2313

def v2315 := productValue v2168 v2269

def v2316 := productValue v2245 v2269

def v2317 := productValue v2182 v2188

def v2318 := productValue v2317 v2269

def v2319 := productValue v2310 v2276

def v2320 : Value := primeValue 863 1 863 2 (by decide +kernel) (by rfl) (by rfl)

def v2321 := productValue v2313 v2320

def v2322 := productValue v2289 v2321

def v2323 := productValue v2168 v2276

def v2324 := productValue v2245 v2276

def v2325 := productValue v2210 v2188

def v2326 := productValue v2325 v2276

def v2327 := productValue v2310 v2285

def v2328 : Value := primeValue 877 1 877 2 (by decide +kernel) (by rfl) (by rfl)

def v2329 := productValue v2321 v2328

def v2330 := productValue v2289 v2329

def v2331 := productValue v2168 v2285

def v2332 := productValue v2110 v1063

def v2333 := productValue v2332 v1498

def v2334 := productValue v2333 v2196

def v2335 := productValue v2334 v2002

def v2336 := productValue v2335 v2285

def v2337 := productValue v2281 v1895

def v2338 := productValue v2337 v2298

def v2339 : Value := primeValue 59 2 3481 3 (by decide +kernel) (by rfl) (by rfl)

def v2340 := productValue v2339 v296

def v2341 := productValue v2185 v2340

def v2342 := productValue v2000 v2341

def v2343 := productValue v1843 v2342

def v2344 := productValue v1955 v2343

def v2345 := productValue v2344 v2285

def v2346 : Value := primeValue 881 1 881 2 (by decide +kernel) (by rfl) (by rfl)

def v2347 := productValue v2329 v2346

def v2348 := productValue v2289 v2347

def v2349 := productValue v2183 v2298

def v2350 := productValue v2335 v2298

def v2351 := productValue v2005 v2305

def v2352 := productValue v2259 v2305

def v2353 : Value := primeValue 883 1 883 2 (by decide +kernel) (by rfl) (by rfl)

def v2354 := productValue v2347 v2353

def v2355 := productValue v2289 v2354

def v2356 := productValue v1959 v2343

def v2357 := productValue v2356 v2298

def v2358 := productValue v2335 v2305

def v2359 := productValue v2005 v2313

def v2360 := productValue v2279 v2313

def v2361 : Value := primeValue 887 1 887 2 (by decide +kernel) (by rfl) (by rfl)

def v2362 := productValue v2354 v2361

def v2363 := productValue v2289 v2362

def v2364 := productValue v2356 v2305

def v2365 := productValue v2335 v2313

def v2366 := productValue v2005 v2321

def v2367 := productValue v2279 v2321

def v2368 : Value := primeValue 907 1 907 2 (by decide +kernel) (by rfl) (by rfl)

def v2369 := productValue v2362 v2368

def v2370 : Value := mulValue v2289 v2369 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 45520281099240707956502708138129835506007225139200 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2371 : Value := primeValue 2 16 65536 17 (by decide +kernel) (by rfl) (by rfl)

def v2372 := productValue v2371 v1063

def v2373 := productValue v2372 v1498

def v2374 := productValue v2373 v1435

def v2375 := productValue v2374 v2002

def v2376 := productValue v2375 v2321

def v2377 := productValue v2153 v2196

def v2378 := productValue v2377 v2002

def v2379 := productValue v2378 v2321

def v2380 := productValue v2119 v2329

def v2381 := productValue v1039 v1884

def v2382 := productValue v2381 v1498

def v2383 := productValue v2382 v1435

def v2384 := productValue v2383 v2002

def v2385 := productValue v2384 v2329

def v2386 : Value := primeValue 911 1 911 2 (by decide +kernel) (by rfl) (by rfl)

def v2387 := productValue v2369 v2386

def v2388 := productValue v2289 v2387

def v2389 := productValue v2375 v2329

def v2390 := productValue v2378 v2329

def v2391 := productValue v1941 v2180

def v2392 := productValue v2391 v1435

def v2393 := productValue v2392 v2188

def v2394 := productValue v2393 v2329

def v2395 := productValue v1806 v2343

def v2396 := productValue v2395 v2329

def v2397 : Value := primeValue 919 1 919 2 (by decide +kernel) (by rfl) (by rfl)

def v2398 := productValue v2387 v2397

def v2399 := productValue v2289 v2398

def v2400 := productValue v1644 v2196

def v2401 := productValue v2400 v2002

def v2402 := productValue v2401 v2347

def v2403 := productValue v2228 v2347

def v2404 := productValue v2393 v2347

def v2405 := productValue v2333 v1435

def v2406 := productValue v2405 v2002

def v2407 := productValue v2406 v2354

def v2408 : Value := primeValue 929 1 929 2 (by decide +kernel) (by rfl) (by rfl)

def v2409 := productValue v2398 v2408

def v2410 := productValue v2289 v2409

def v2411 := productValue v2401 v2354

def v2412 := productValue v2222 v2188

def v2413 := productValue v2412 v2354

def v2414 := productValue v2072 v2362

def v2415 := productValue v2401 v2362

def v2416 : Value := primeValue 937 1 937 2 (by decide +kernel) (by rfl) (by rfl)

def v2417 := productValue v2409 v2416

def v2418 := productValue v2289 v2417

def v2419 := productValue v2412 v2362

def v2420 := productValue v1689 v2196

def v2421 := productValue v2420 v2188

def v2422 := productValue v2421 v2362

def v2423 := productValue v2401 v2369

def v2424 : Value := primeValue 941 1 941 2 (by decide +kernel) (by rfl) (by rfl)

def v2425 := productValue v2417 v2424

def v2426 := productValue v2289 v2425

def v2427 := productValue v1941 v2136

def v2428 := productValue v2427 v2196

def v2429 := productValue v2428 v2188

def v2430 : Value := mulValue v2429 v2362 283773662057973585391162518836083183362700068952053591727596919552153429336772627580553715743537233017965868657614295046481978171125870209727263324505629811197881730893542049284286500879530300799261685547535501171480294549764372480246848261994169584822330399170838801148144961016236801145784045971936559267148419054426433788353259497809243536661300501957033911537688877059571875161679184492645074752768000000 2074017807584154756268154639543540630242454195404800 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2431 := productValue v2232 v2188

def v2432 := productValue v2431 v2369

def v2433 := productValue v2281 v2188

def v2434 := productValue v2433 v2369

def v2435 : Value := primeValue 947 1 947 2 (by decide +kernel) (by rfl) (by rfl)

def v2436 := productValue v2425 v2435

def v2437 := productValue v2289 v2436

def v2438 := productValue v2429 v2369

def v2439 := productValue v2431 v2387

def v2440 := productValue v2433 v2387

def v2441 : Value := primeValue 953 1 953 2 (by decide +kernel) (by rfl) (by rfl)

def v2442 := productValue v2436 v2441

def v2443 := productValue v2289 v2442

def v2444 := productValue v2429 v2387

def v2445 := productValue v2383 v2188

def v2446 := productValue v2445 v2398

def v2447 := productValue v975 v1255

def v2448 := productValue v2447 v2442

def v2449 := productValue v2294 v2398

def v2450 := productValue v2395 v2398

def v2451 := productValue v2167 v2343

def v2452 := productValue v2451 v2398

def v2453 := productValue v2240 v2188

def v2454 := productValue v2453 v2409

def v2455 : Value := primeValue 967 1 967 2 (by decide +kernel) (by rfl) (by rfl)

def v2456 := productValue v2442 v2455

def v2457 := productValue v2447 v2456

def v2458 := productValue v2294 v2409

def v2459 := productValue v2395 v2409

def v2460 : Value := mulValue v2451 v2409 416853368025905620845569524730189537065780488443147724759414716774605160898313585262125957816200134786055981950566853091258881705505761301891823774131227734689471645723508136152119626952418140096817461414396804126794740948793713216772548668881506371461470301509109113685724299016056360888275576155350934213754602096404923070785003212896685280055722198309130317565018619300990753016057086446323476136260262176650803200000 35554590987156938678882650963603553661299214778368000 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2461 := productValue v2378 v2417

def v2462 : Value := primeValue 971 1 971 2 (by decide +kernel) (by rfl) (by rfl)

def v2463 := productValue v2456 v2462

def v2464 := productValue v2447 v2463

def v2465 := productValue v2294 v2417

def v2466 := productValue v2334 v2188

def v2467 := productValue v2466 v2417

def v2468 := productValue v2282 v2425

def v2469 := productValue v2378 v2425

def v2470 : Value := primeValue 977 1 977 2 (by decide +kernel) (by rfl) (by rfl)

def v2471 := productValue v2463 v2470

def v2472 := productValue v2447 v2471

def v2473 := productValue v2317 v2425

def v2474 := productValue v2466 v2425

def v2475 := productValue v2282 v2436

def v2476 := productValue v2378 v2436

def v2477 : Value := primeValue 983 1 983 2 (by decide +kernel) (by rfl) (by rfl)

def v2478 := productValue v2471 v2477

def v2479 := productValue v2447 v2478

def v2480 := productValue v2317 v2436

def v2481 := productValue v2466 v2436

def v2482 := productValue v2282 v2442

def v2483 := productValue v2378 v2442

def v2484 : Value := primeValue 991 1 991 2 (by decide +kernel) (by rfl) (by rfl)

def v2485 := productValue v2478 v2484

def v2486 := productValue v2447 v2485

def v2487 : Value := primeValue 61 2 3721 3 (by decide +kernel) (by rfl) (by rfl)

def v2488 := productValue v2339 v2487

def v2489 := productValue v2185 v2488

def v2490 := productValue v2000 v2489

def v2491 := productValue v1843 v2490

def v2492 := productValue v1959 v2491

def v2493 := productValue v2492 v2436

def v2494 := productValue v2466 v2442

def v2495 := productValue v2282 v2456

def v2496 := productValue v2378 v2456

def v2497 : Value := primeValue 997 1 997 2 (by decide +kernel) (by rfl) (by rfl)

def v2498 := productValue v2485 v2497

def v2499 := productValue v2447 v2498

def v2500 := productValue v2492 v2442

def v2501 := productValue v2466 v2456

def v2502 := productValue v2239 v2196

def v2503 := productValue v2502 v2002

def v2504 := productValue v2503 v2463

def v2505 := productValue v2228 v2463

def v2506 : Value := primeValue 1009 1 1009 2 (by decide +kernel) (by rfl) (by rfl)

def v2507 := productValue v2498 v2506

def v2508 := productValue v2447 v2507

def v2509 := productValue v2374 v2188

def v2510 := productValue v2509 v2463

def v2511 := productValue v2377 v2188

def v2512 := productValue v2511 v2463

def v2513 := productValue v1958 v2196

def v2514 := productValue v2513 v2002

def v2515 := productValue v2514 v2471

def v2516 := productValue v2431 v2471

def v2517 : Value := primeValue 1013 1 1013 2 (by decide +kernel) (by rfl) (by rfl)

def v2518 := productValue v2507 v2517

def v2519 := productValue v2447 v2518

def v2520 : Value := mulValue v2509 v2471 6876736783158369278575014781962554310842170804737343236219720909801371075113991217963463297906784456852673421420468873026243726445917877319499621280750935131027208379928216613392997503616345711887005550478708072990040571095768816428923367372781351136593948892843877650958688074318417772414701636125461638852133397055547212033541452748841609201858795117079636641346420016477537521766002086120704078992895963305201532798881472865417011200000 3094671599522139942609945939872053310679483654309150720 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def v2521 := productValue v2511 v2471

def v2522 := productValue v2514 v2478

def v2523 := productValue v2431 v2478

def v2524 : Value := primeValue 1019 1 1019 2 (by decide +kernel) (by rfl) (by rfl)

def v2525 := productValue v2518 v2524

def v2526 := productValue v2447 v2525

def v2527 := productValue v2400 v2188

def v2528 := productValue v2527 v2478

def v2529 := productValue v2356 v2478

def v2530 := productValue v2514 v2485

def v2531 := productValue v2445 v2485
end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data2 : List Group := [
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover2 : RangeProof 0 2 1 2 := by
  exact leaf (c:=1) data2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) unitValue.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data3 : List Group := [
.known,
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover3 : RangeProof 2 3 2 6 := by
  exact leaf (c:=2) data3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data4 : List Group := [
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover4 : RangeProof 3 4 6 12 := by
  exact leaf (c:=4) data4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v3.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data5 : List Group := [
.known,
.known,
.deep 24 8,
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover5 : RangeProof 4 5 12 60 := by
  exact leaf (c:=6) data5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v5.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data7 : List Group := [
.known,
.known,
.deep 120 8,
.known,
.fast 1 v10 env0x5,
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover7 : RangeProof 5 7 60 420 := by
  exact leaf (c:=12) data7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v7.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data8 : List Group := [
.fast 1 v17 env0x1
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover8 : RangeProof 7 8 420 840 := by
  exact leaf (c:=24) data8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v13.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data9 : List Group := [
.known,
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover9 : RangeProof 8 9 840 2520 := by
  exact leaf (c:=32) data9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v19.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data11 : List Group := [
.known,
.known,
.deep 5040 16,
.known,
.count 1 v23,
.known,
.count 1 v26,
.deep 15120 27,
.count 1 v29,
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover11 : RangeProof 9 11 2520 27720 := by
  exact leaf (c:=48) data11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v20.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data13 : List Group := [
.known,
.known,
.deep 55440 16,
.known,
.count 1 v32,
.known,
.count 1 v33,
.deep 166320 27,
.count 1 v34,
.known,
.count 1 v39,
.deep 277200 25
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover13 : RangeProof 11 13 27720 360360 := by
  exact leaf (c:=96) data13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v31.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data16 : List Group := [
.fast 1 v45 env0x1
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover16 : RangeProof 13 16 360360 720720 := by
  exact leaf (c:=192) data16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v42.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data17 : List Group := [
.known,
.known,
.known,
.deep 2162160 27,
.known,
.deep 3603600 25,
.count 1 v48,
.count 1 v48,
.deep 3603600 25,
.known,
.count 1 v50,
.deep 3603600 25,
.count 1 v53,
.count 1 v53,
.known,
.fast 1 v55 env0x19
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover17 : RangeProof 16 17 720720 12252240 := by
  exact leaf (c:=240) data17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v47.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data19 : List Group := [
.fast 1 v55 env0x1,
.count 1 v60,
.known,
.count 1 v62,
.known,
.deep 61261200 25,
.count 1 v63,
.count 1 v63,
.deep 61261200 25,
.known,
.count 1 v64,
.deep 61261200 25,
.count 1 v65,
.count 1 v65,
.known,
.fast 3 v66 env0x19
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover19 : RangeProof 17 19 12252240 232792560 := by
  exact leaf (c:=480) data19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v58.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data23 : List Group := [
.fast 1 v66 env0x1,
.count 1 v71,
.known,
.count 1 v72,
.count 1 v76,
.deep 1163962800 25,
.count 1 v77,
.count 1 v77,
.deep 1163962800 25,
.known,
.count 1 v78,
.deep 1163962800 25,
.count 1 v79,
.count 1 v79,
.known,
.fast 4 v80 env0x19,
.deep 3491888400 27,
.fast 2 v82 env0x23
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover23 : RangeProof 19 23 232792560 5354228880 := by
  exact leaf (c:=960) data23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v70.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data25 : List Group := [
.fast 1 v82 env0x1,
.count 1 v90,
.count 1 v91,
.count 1 v92
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover25 : RangeProof 23 25 5354228880 26771144400 := by
  exact leaf (c:=1920) data25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v87.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data27 : List Group := [
.fast 1 v92 env0x1,
.count 1 v97
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover27 : RangeProof 25 27 26771144400 80313433200 := by
  exact leaf (c:=2880) data27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v93.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data29 : List Group := [
.known,
.known,
.deep 160626866400 32,
.known,
.count 1 v99,
.deep 321253732800 64,
.count 1 v100,
.known,
.count 1 v104,
.count 1 v104,
.count 1 v104,
.known,
.count 1 v107,
.known,
.count 1 v108,
.count 1 v108,
.count 1 v108,
.count 1 v108,
.count 1 v108,
.deep 963761198400 81,
.deep 160626866400 32,
.count 1 v110,
.count 1 v110,
.deep 1124388064800 49,
.count 1 v113,
.count 1 v113,
.count 1 v113,
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover29 : RangeProof 27 29 80313433200 2329089562800 := by
  exact leaf (c:=3840) data29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v98.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data31 : List Group := [
.fast 1 v117 env0x1,
.count 1 v119,
.count 1 v121,
.known,
.count 1 v122,
.count 1 v124,
.count 1 v124,
.known,
.count 1 v125,
.count 1 v125,
.count 1 v125,
.known,
.count 1 v126,
.known,
.count 1 v127,
.count 1 v127,
.count 1 v127,
.count 1 v127,
.count 1 v127,
.deep 27949074753600 81,
.deep 4658179125600 32,
.count 1 v128,
.count 1 v128,
.deep 32607253879200 49,
.count 1 v129,
.count 1 v129,
.count 1 v129,
.known,
.count 1 v130,
.count 1 v130
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover31 : RangeProof 29 31 2329089562800 72201776446800 := by
  exact leaf (c:=7680) data31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v115.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data32 : List Group := [
.fast 1 v130 env0x1
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover32 : RangeProof 31 32 72201776446800 144403552893600 := by
  exact leaf (c:=15360) data32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v133.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data37 : List Group := [
.fast 1 v136 env32x1,
.known,
.fast 1 v137 env32x3,
.known,
.fast 1 v138 env32x5,
.known,
.known,
.fast 2 v139 env32x9,
.deep 866421317361600 81,
.fast 1 v140 env32x11,
.deep 1010824870255200 49,
.fast 1 v141 env32x13,
.known,
.fast 5 v142 env32x19,
.deep 866421317361600 81,
.deep 2021649740510400 64,
.fast 6 v145 env32x27,
.known,
.fast 8 v146 env32x41
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover37 : RangeProof 32 37 144403552893600 5342931457063200 := by
  exact leaf (c:=18432) data37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v135.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data41 : List Group := [
.fast 1 v146 env32x1,
.fast 1 v154 env32x2,
.fast 1 v155 env32x3,
.fast 2 v158 env32x5,
.fast 1 v161 env32x6,
.fast 3 v166 env32x9,
.fast 2 v171 env32x11,
.fast 2 v174 env32x13,
.known,
.fast 5 v175 env32x19,
.deep 32057588742379200 81,
.deep 74801040398884800 64,
.fast 6 v176 env32x27,
.known,
.fast 12 v177 env32x41
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover41 : RangeProof 37 41 5342931457063200 219060189739591200 := by
  exact leaf (c:=36864) data41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v149.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data43 : List Group := [
.fast 1 v177 env32x1,
.fast 1 v182 env32x2,
.fast 1 v183 env32x3,
.fast 2 v184 env32x5,
.fast 1 v185 env32x6,
.fast 3 v186 env32x9,
.fast 2 v187 env32x11,
.fast 2 v188 env32x13,
.known,
.fast 5 v189 env32x19,
.deep 1314361138437547200 81,
.fast 7 v194 env32x27,
.known,
.fast 13 v195 env32x41,
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover43 : RangeProof 41 43 219060189739591200 9419588158802421600 := by
  exact leaf (c:=73728) data43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v181.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data47 : List Group := [
.fast 1 v199 env32x1,
.fast 2 v200 env32x3,
.fast 2 v203 env32x5,
.fast 4 v204 env32x9,
.fast 4 v205 env32x13,
.known,
.fast 5 v206 env32x19,
.fast 8 v207 env32x27,
.known,
.fast 13 v208 env32x41,
.known,
.fast 4 v209 env32x59
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover47 : RangeProof 43 47 9419588158802421600 442720643463713815200 := by
  exact leaf (c:=147456) data47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v198.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data49 : List Group := [
.fast 1 v209 env32x1,
.fast 2 v214 env32x3,
.fast 2 v215 env32x5,
.fast 1 v216 env32x6
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover49 : RangeProof 47 49 442720643463713815200 3099044504245996706400 := by
  exact leaf (c:=294912) data49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v213.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data53 : List Group := [
.fast 1 v216 env32x1,
.fast 1 v221 env32x2,
.fast 1 v222 env32x3,
.fast 2 v225 env32x5,
.known,
.count 1 v226,
.fast 2 v230 env32x9,
.deep 18594267025475980238400 81,
.fast 1 v231 env32x11,
.known,
.fast 1 v232 env32x13,
.count 1 v232,
.count 1 v232,
.count 1 v232,
.count 1 v238,
.deep 37188534050951960476800 128,
.fast 1 v241 env32x19,
.deep 18594267025475980238400 81,
.count 1 v242,
.count 1 v242,
.count 1 v242,
.known,
.fast 3 v243 env32x27,
.count 1 v243,
.count 1 v243,
.known,
.count 1 v244,
.count 1 v244,
.count 1 v244,
.count 1 v244,
.count 1 v244,
.deep 92971335127379901192000 125,
.fast 5 v245 env32x41,
.count 1 v245,
.count 1 v245,
.count 1 v245,
.count 1 v245,
.count 1 v245,
.count 1 v245,
.deep 92971335127379901192000 125,
.count 1 v246,
.count 1 v246,
.count 1 v246,
.count 1 v246
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover53 : RangeProof 49 53 3099044504245996706400 164249358725037825439200 := by
  exact leaf (c:=442368) data53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v217.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data59 : List Group := [
.fast 1 v246 env32x1,
.fast 1 v251 env32x2,
.fast 1 v252 env32x3,
.fast 2 v253 env32x5,
.known,
.fast 3 v254 env32x9,
.fast 2 v256 env32x11,
.known,
.fast 1 v257 env32x13,
.count 1 v257,
.count 1 v258,
.count 1 v258,
.count 1 v258,
.deep 1970992304700453905270400 128,
.fast 1 v259 env32x19,
.deep 985496152350226952635200 81,
.count 1 v260,
.count 1 v260,
.count 1 v260,
.known,
.fast 3 v261 env32x27,
.count 1 v261,
.count 1 v261,
.known,
.count 1 v262,
.count 1 v262,
.count 1 v262,
.count 1 v262,
.count 1 v262,
.deep 4927480761751134763176000 125,
.fast 5 v263 env32x41,
.count 1 v263,
.count 1 v263,
.count 1 v263,
.count 1 v263,
.count 1 v263,
.count 1 v263,
.deep 4927480761751134763176000 125,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264,
.count 1 v264
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover59 : RangeProof 53 59 164249358725037825439200 9690712164777231700912800 := by
  exact leaf (c:=884736) data59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v250.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data61 : List Group := [
.fast 1 v264 env32x1,
.fast 1 v270 env32x2,
.fast 1 v271 env32x3,
.fast 2 v272 env32x5,
.fast 1 v274 env32x6,
.fast 3 v275 env32x9,
.fast 2 v276 env32x11,
.fast 2 v278 env32x13,
.count 1 v279,
.count 1 v279,
.count 1 v279,
.fast 3 v281 env32x19,
.deep 58144272988663390205476800 81,
.count 1 v282,
.count 1 v282,
.fast 5 v284 env32x27,
.count 1 v284,
.count 1 v284,
.known,
.count 1 v285,
.count 1 v285,
.count 1 v285,
.fast 8 v287 env32x41,
.count 1 v287,
.count 1 v287,
.count 1 v287,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v290,
.count 1 v295,
.known
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover61 : RangeProof 59 61 9690712164777231700912800 591133442051411133755680800 := by
  exact leaf (c:=1769472) data61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v269.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data64 : List Group := [
.fast 1 v302 env32x1
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover64 : RangeProof 61 64 591133442051411133755680800 1182266884102822267511361600 := by
  exact leaf (c:=3538944) data64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v301.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data67 : List Group := [
.fast 1 v304 env64x1,
.fast 1 v306 env64x2,
.fast 2 v307 env64x4,
.fast 1 v308 env64x5,
.fast 3 v309 env64x8,
.fast 1 v310 env64x9,
.deep 3546800652308466802534084800 81,
.fast 4 v311 env64x14,
.known,
.fast 2 v312 env64x17,
.fast 6 v313 env64x23,
.fast 6 v314 env64x29,
.known,
.fast 5 v315 env64x35,
.fast 9 v317 env64x44,
.deep 35468006523084668025340848000 128,
.fast 14 v318 env64x59,
.deep 39014807175393134827874932800 121,
.fast 6 v319 env64x91
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover67 : RangeProof 64 67 1182266884102822267511361600 79211881234889091923261227200 := by
  exact leaf (c:=4128768) data67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v303.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data71 : List Group := [
.fast 1 v319 env64x1,
.fast 1 v323 env64x2,
.fast 2 v324 env64x4,
.fast 4 v325 env64x8,
.fast 1 v326 env64x9,
.fast 5 v327 env64x14,
.fast 9 v328 env64x23,
.fast 6 v329 env64x29,
.fast 15 v330 env64x44,
.fast 15 v335 env64x59,
.fast 11 v339 env64x91
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover71 : RangeProof 67 71 79211881234889091923261227200 5624043567677125526551547131200 := by
  exact leaf (c:=8257536) data71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v321.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data73 : List Group := [
.fast 1 v339 env64x1,
.fast 1 v344 env64x2,
.fast 2 v345 env64x4,
.fast 4 v346 env64x8,
.fast 3 v352 env64x11,
.fast 3 v353 env64x14,
.fast 9 v354 env64x23,
.fast 6 v355 env64x29,
.fast 15 v356 env64x44,
.fast 15 v357 env64x59,
.fast 13 v358 env64x91
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover73 : RangeProof 71 73 5624043567677125526551547131200 410555180440430163438262940577600 := by
  exact leaf (c:=16515072) data73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v342.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data79 : List Group := [
.fast 1 v364 env64x1,
.fast 1 v365 env64x2,
.fast 2 v366 env64x4,
.fast 4 v369 env64x8,
.fast 3 v370 env64x11,
.fast 3 v371 env64x14,
.fast 9 v372 env64x23,
.fast 6 v374 env64x29,
.fast 15 v375 env64x44,
.fast 15 v376 env64x59,
.fast 19 v377 env64x91
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover79 : RangeProof 73 79 410555180440430163438262940577600 32433859254793982911622772305630400 := by
  exact leaf (c:=33030144) data79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v361.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data81 : List Group := [
.fast 1 v381 env64x1,
.fast 1 v382 env64x2
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover81 : RangeProof 79 81 32433859254793982911622772305630400 97301577764381948734868316916891200 := by
  exact leaf (c:=66060288) data81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v380.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data83 : List Group := [
.fast 1 v387 env64x1,
.fast 1 v393 env64x2,
.fast 2 v394 env64x4,
.fast 1 v395 env64x5,
.fast 3 v396 env64x8,
.fast 3 v397 env64x11,
.count 1 v400,
.count 1 v401,
.fast 1 v407 env64x14,
.count 1 v407,
.count 1 v407,
.fast 7 v408 env64x23,
.count 1 v409,
.count 1 v409,
.fast 4 v414 env64x29,
.count 1 v417,
.count 1 v417,
.count 1 v417,
.count 1 v417,
.count 1 v422,
.count 1 v422,
.count 1 v422,
.fast 8 v423 env64x44,
.count 1 v423,
.count 1 v423,
.count 1 v423,
.count 1 v423,
.count 1 v423,
.count 1 v423,
.fast 9 v428 env64x59,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.count 1 v431,
.fast 10 v432 env64x91
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover83 : RangeProof 81 83 97301577764381948734868316916891200 8076030954443701744994070304101969600 := by
  exact leaf (c:=82575360) data83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v384.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data89 : List Group := [
.fast 1 v432 env64x1,
.fast 1 v438 env64x2,
.fast 2 v441 env64x4,
.fast 1 v442 env64x5,
.fast 3 v443 env64x8,
.fast 3 v444 env64x11,
.count 1 v445,
.count 1 v445,
.fast 1 v449 env64x14,
.count 1 v449,
.fast 8 v450 env64x23,
.fast 6 v451 env64x29,
.count 1 v452,
.count 1 v452,
.count 1 v453,
.count 1 v453,
.count 1 v453,
.fast 10 v454 env64x44,
.count 1 v454,
.count 1 v454,
.count 1 v454,
.fast 12 v455 env64x59,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.count 1 v456,
.fast 20 v457 env64x91
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover89 : RangeProof 83 89 8076030954443701744994070304101969600 718766754945489455304472257065075294400 := by
  exact leaf (c:=165150720) data89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v435.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data97 : List Group := [
.fast 1 v457 env64x1,
.fast 1 v463 env64x2,
.fast 2 v464 env64x4,
.fast 4 v465 env64x8,
.fast 3 v466 env64x11,
.fast 3 v467 env64x14,
.fast 9 v468 env64x23,
.fast 6 v469 env64x29,
.count 1 v470,
.count 1 v470,
.count 1 v470,
.fast 12 v471 env64x44,
.fast 15 v472 env64x59,
.count 1 v473,
.count 1 v473,
.count 1 v473,
.count 1 v473,
.count 1 v473,
.fast 32 v474 env64x109
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover97 : RangeProof 89 97 718766754945489455304472257065075294400 69720375229712477164533808935312303556800 := by
  exact leaf (c:=330301440) data97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v460.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data101 : List Group := [
.fast 2 v478 env64x2,
.fast 3 v481 env64x5,
.fast 4 v484 env64x9,
.fast 5 v485 env64x14,
.fast 9 v486 env64x23,
.fast 6 v487 env64x29,
.fast 15 v488 env64x44,
.fast 15 v489 env64x59,
.fast 41 v490 env64x109
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover101 : RangeProof 97 101 69720375229712477164533808935312303556800 7041757898200960193617914702466542659236800 := by
  exact leaf (c:=660602880) data101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v477.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data103 : List Group := [
.fast 2 v494 env64x2,
.fast 3 v495 env64x5,
.fast 4 v496 env64x9,
.fast 5 v497 env64x14,
.fast 9 v503 env64x23,
.fast 6 v504 env64x29,
.fast 15 v505 env64x44,
.fast 15 v506 env64x59,
.fast 43 v507 env64x109
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover103 : RangeProof 101 103 7041757898200960193617914702466542659236800 725301063514698899942645214354053893901390400 := by
  exact leaf (c:=1321205760) data103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v493.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data107 : List Group := [
.fast 2 v511 env64x2,
.fast 3 v514 env64x5,
.fast 6 v518 env64x11,
.fast 12 v522 env64x23,
.fast 6 v526 env64x29,
.fast 15 v527 env64x44,
.fast 15 v528 env64x59,
.fast 47 v529 env64x109
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover107 : RangeProof 103 107 725301063514698899942645214354053893901390400 77607213796072782293863037935883766647448772800 := by
  exact leaf (c:=2642411520) data107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v510.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data109 : List Group := [
.fast 2 v533 env64x2,
.fast 3 v534 env64x5,
.fast 6 v535 env64x11,
.fast 12 v536 env64x23,
.fast 6 v537 env64x29,
.fast 15 v540 env64x44,
.fast 15 v541 env64x59,
.fast 49 v542 env64x109
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover109 : RangeProof 107 109 77607213796072782293863037935883766647448772800 8459186303771933270031071135011330564571916235200 := by
  exact leaf (c:=5284823040) data109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v532.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data113 : List Group := [
.fast 2 v546 env64x2,
.fast 3 v549 env64x5,
.fast 6 v550 env64x11,
.fast 12 v551 env64x23,
.fast 6 v552 env64x29,
.fast 15 v553 env64x44,
.fast 15 v558 env64x59,
.fast 50 v563 env64x109,
.fast 3 v567 env64x127
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover113 : RangeProof 109 113 8459186303771933270031071135011330564571916235200 955888052326228459513511038256280353796626534577600 := by
  exact leaf (c:=10569646080) data113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v545.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data121 : List Group := [
.fast 2 v567 env64x2,
.fast 3 v571 env64x5,
.fast 5 v572 env64x11
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover121 : RangeProof 113 121 955888052326228459513511038256280353796626534577600 10514768575588513054648621420819083891762891880353600 := by
  exact leaf (c:=21139292160) data121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v570.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data125 : List Group := [
.fast 2 v576 env64x2,
.fast 2 v580 env64x4
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover125 : RangeProof 121 125 10514768575588513054648621420819083891762891880353600 52573842877942565273243107104095419458814459401768000 := by
  exact leaf (c:=31708938240) data125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v575.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data127 : List Group := [
.fast 1 v583 env64x1,
.fast 1 v584 env64x2,
.fast 2 v585 env64x4,
.fast 1 v586 env64x5,
.count 1 v587,
.fast 2 v591 env64x8,
.fast 1 v592 env64x9,
.fast 2 v593 env64x11,
.count 1 v593,
.count 1 v597,
.fast 1 v598 env64x14,
.count 1 v598,
.count 1 v598,
.count 1 v602,
.count 1 v602,
.count 1 v602,
.fast 4 v603 env64x23,
.count 1 v604,
.count 1 v604,
.count 1 v604,
.count 1 v604,
.count 1 v608,
.fast 1 v612 env64x29,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v612,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v613,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.count 1 v614,
.fast 2 v615 env64x59,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v615,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v618,
.count 1 v624,
.count 1 v624,
.count 1 v624,
.count 1 v624,
.count 1 v624,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v625,
.count 1 v628,
.count 1 v628,
.count 1 v628,
.fast 13 v629 env64x109,
.count 1 v629,
.count 1 v629,
.count 1 v629,
.count 1 v629,
.count 1 v629,
.count 1 v629,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633,
.count 1 v633
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover127 : RangeProof 125 127 52573842877942565273243107104095419458814459401768000 6676878045498705789701874602220118271269436344024536000 := by
  exact leaf (c:=42278584320) data127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v582.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data128 : List Group := [
.fast 1 v633 env64x1
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover128 : RangeProof 127 128 6676878045498705789701874602220118271269436344024536000 13353756090997411579403749204440236542538872688049072000 := by
  exact leaf (c:=84557168640) data128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v636.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data131 : List Group := [
.fast 1 v640 env128x1,
.fast 1 v641 env128x2,
.fast 3 v645 env128x5,
.fast 3 v646 env128x8,
.fast 9 v647 env128x17,
.fast 8 v648 env128x25,
.fast 13 v649 env128x38,
.fast 13 v650 env128x51,
.fast 26 v651 env128x77,
.fast 26 v654 env128x103,
.fast 26 v659 env128x129,
.fast 1 v663 env128x155
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover131 : RangeProof 128 131 13353756090997411579403749204440236542538872688049072000 1749342047920660916901891145781670987072592322134428432000 := by
  exact leaf (c:=96636764160) data131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v637.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data137 : List Group := [
.fast 1 v663 env128x1,
.fast 2 v670 env128x3,
.fast 2 v673 env128x5,
.fast 6 v676 env128x11,
.fast 6 v679 env128x17,
.fast 8 v680 env128x25,
.fast 13 v681 env128x38,
.fast 13 v684 env128x51,
.fast 26 v685 env128x77,
.fast 26 v686 env128x103,
.fast 33 v687 env128x155
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover137 : RangeProof 131 137 1749342047920660916901891145781670987072592322134428432000 239659860565130545615559086972088925228945148132416695184000 := by
  exact leaf (c:=193273528320) data137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v666.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data139 : List Group := [
.fast 1 v691 env128x1,
.fast 2 v692 env128x3,
.fast 4 v693 env128x7,
.fast 10 v694 env128x17,
.fast 8 v695 env128x25,
.fast 13 v696 env128x38,
.fast 13 v697 env128x51,
.fast 26 v698 env128x77,
.fast 26 v699 env128x103,
.fast 35 v700 env128x155
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover139 : RangeProof 137 139 239659860565130545615559086972088925228945148132416695184000 33312720618553145840562713089120360606823375590405920630576000 := by
  exact leaf (c:=386547056640) data139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v690.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data149 : List Group := [
.fast 2 v706 env128x2,
.fast 3 v707 env128x5,
.fast 6 v710 env128x11,
.fast 9 v713 env128x20,
.fast 15 v720 env128x35,
.fast 16 v721 env128x51,
.fast 26 v722 env128x77,
.fast 26 v723 env128x103,
.fast 45 v726 env128x155
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover149 : RangeProof 139 149 33312720618553145840562713089120360606823375590405920630576000 4963595372164418730243844250278933730416682962970482173955824000 := by
  exact leaf (c:=773094113280) data149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v703.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data151 : List Group := [
.fast 2 v730 env128x2,
.fast 3 v731 env128x5,
.fast 6 v732 env128x11,
.fast 9 v733 env128x20,
.fast 15 v734 env128x35,
.fast 16 v737 env128x51,
.fast 26 v740 env128x77,
.fast 39 v741 env128x116,
.fast 34 v742 env128x155
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover151 : RangeProof 149 151 4963595372164418730243844250278933730416682962970482173955824000 749502901196827228266820481792118993292919127408542808267329424000 := by
  exact leaf (c:=1546188226560) data151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v729.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data157 : List Group := [
.fast 2 v746 env128x2,
.fast 3 v747 env128x5,
.fast 6 v748 env128x11,
.fast 9 v751 env128x20,
.fast 15 v757 env128x35,
.fast 16 v758 env128x51,
.fast 26 v759 env128x77,
.fast 39 v760 env128x116,
.fast 39 v761 env128x155,
.fast 1 v762 env128x187
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover157 : RangeProof 151 157 749502901196827228266820481792118993292919127408542808267329424000 117671955487901874837890815641362681946988303003141220897970719568000 := by
  exact leaf (c:=3092376453120) data157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v745.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data163 : List Group := [
.fast 2 v768 env128x2,
.fast 5 v771 env128x7,
.fast 10 v772 env128x17,
.fast 18 v773 env128x35,
.fast 36 v774 env128x71,
.fast 45 v775 env128x116,
.fast 39 v779 env128x155,
.fast 7 v780 env128x187
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover163 : RangeProof 157 163 117671955487901874837890815641362681946988303003141220897970719568000 19180528744528005598576202949542117157359093389512019006369227289584000 := by
  exact leaf (c:=6184752906240) data163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v765.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data167 : List Group := [
.fast 2 v780 env128x2,
.fast 5 v784 env128x7,
.fast 10 v785 env128x17,
.fast 18 v786 env128x35,
.fast 36 v790 env128x71,
.fast 84 v791 env128x155,
.fast 11 v792 env128x187
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover167 : RangeProof 163 167 19180528744528005598576202949542117157359093389512019006369227289584000 3203148300336176934962225892573533565278968596048507174063660957360528000 := by
  exact leaf (c:=12369505812480) data167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v783.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data169 : List Group := [
.fast 2 v798 env128x2,
.fast 5 v799 env128x7,
.fast 5 v800 env128x17
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover169 : RangeProof 167 169 3203148300336176934962225892573533565278968596048507174063660957360528000 41640927904370300154508936603455936348626591748630593262827592445686864000 := by
  exact leaf (c:=24739011624960) data169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v795.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data173 : List Group := [
.fast 2 v804 env128x2,
.fast 3 v805 env128x5,
.fast 6 v808 env128x11,
.fast 9 v809 env128x20,
.fast 15 v813 env128x35,
.fast 16 v814 env128x51,
.fast 26 v815 env128x77,
.count 1 v821,
.count 1 v821,
.count 1 v821,
.count 1 v821,
.fast 22 v824 env128x103,
.fast 26 v825 env128x129,
.fast 26 v828 env128x155,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.count 1 v833,
.fast 10 v834 env128x187
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover173 : RangeProof 169 173 41640927904370300154508936603455936348626591748630593262827592445686864000 7203880527456061926730046032397876988312400372513092634469173493103827472000 := by
  exact leaf (c:=37108517437440) data173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v803.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data179 : List Group := [
.fast 2 v834 env128x2,
.fast 3 v838 env128x5,
.fast 6 v839 env128x11,
.fast 9 v840 env128x20,
.fast 15 v841 env128x35,
.fast 16 v842 env128x51,
.fast 26 v843 env128x77,
.count 1 v844,
.fast 25 v845 env128x103,
.fast 26 v846 env128x129,
.fast 26 v847 env128x155,
.count 1 v848,
.fast 22 v849 env128x187
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover179 : RangeProof 173 179 7203880527456061926730046032397876988312400372513092634469173493103827472000 1289494614414635084884678239799219980907919666679843581569982055265585117488000 := by
  exact leaf (c:=74217034874880) data179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v837.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data181 : List Group := [
.fast 2 v849 env128x2,
.fast 3 v853 env128x5,
.fast 6 v854 env128x11,
.fast 9 v855 env128x20,
.fast 15 v856 env128x35,
.fast 16 v861 env128x51,
.fast 26 v862 env128x77,
.fast 26 v863 env128x103,
.fast 52 v870 env128x155,
.fast 25 v871 env128x187
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover181 : RangeProof 179 181 1289494614414635084884678239799219980907919666679843581569982055265585117488000 233398525209048950364126761403658816544333459669051688264166752003070906265328000 := by
  exact leaf (c:=148434069749760) data181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v852.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data191 : List Group := [
.fast 2 v871 env128x2,
.fast 3 v875 env128x5,
.fast 6 v876 env128x11,
.fast 9 v877 env128x20,
.fast 15 v880 env128x35,
.fast 16 v881 env128x51,
.fast 26 v885 env128x77,
.fast 39 v889 env128x116,
.fast 39 v892 env128x155,
.fast 35 v893 env128x219
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover191 : RangeProof 181 191 233398525209048950364126761403658816544333459669051688264166752003070906265328000 44579118314928349519548211428098833959967690796788872458455849632586543096677648000 := by
  exact leaf (c:=296868139499520) data191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v874.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data193 : List Group := [
.fast 2 v897 env128x2,
.fast 3 v898 env128x5,
.fast 6 v899 env128x11,
.fast 12 v902 env128x23,
.fast 28 v903 env128x51,
.fast 26 v904 env128x77,
.fast 39 v905 env128x116,
.fast 39 v906 env128x155,
.fast 37 v911 env128x219
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover193 : RangeProof 191 193 44579118314928349519548211428098833959967690796788872458455849632586543096677648000 8603769834781171457272804805623074954273764323780252384481978979089202817658786064000 := by
  exact leaf (c:=593736278999040) data193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v896.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data197 : List Group := [
.fast 2 v917 env128x2,
.fast 5 v920 env128x7,
.fast 10 v921 env128x17,
.fast 18 v922 env128x35,
.fast 36 v926 env128x71,
.fast 45 v927 env128x116,
.fast 39 v928 env128x155,
.fast 41 v934 env128x219
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover197 : RangeProof 193 197 8603769834781171457272804805623074954273764323780252384481978979089202817658786064000 1694942657451890777082742546707745765991931571784709719742949858880572955078780854608000 := by
  exact leaf (c:=1187472557998080) data197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v914.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data199 : List Group := [
.fast 2 v938 env128x2,
.fast 5 v939 env128x7,
.fast 10 v940 env128x17,
.fast 18 v941 env128x35,
.fast 36 v942 env128x71,
.fast 45 v943 env128x116,
.fast 39 v944 env128x155,
.fast 43 v945 env128x219
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover199 : RangeProof 197 199 1694942657451890777082742546707745765991931571784709719742949858880572955078780854608000 337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000 := by
  exact leaf (c:=2374945115996160) data199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v937.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data211 : List Group := [
.fast 2 v951 env128x2,
.fast 5 v952 env128x7,
.fast 10 v953 env128x17,
.fast 18 v954 env128x35,
.fast 36 v955 env128x71,
.fast 45 v956 env128x116,
.fast 39 v957 env128x155,
.fast 55 v958 env128x219
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover211 : RangeProof 199 211 337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 := by
  exact leaf (c:=4749890231992320) data211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v948.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data223 : List Group := [
.fast 2 v962 env128x2,
.fast 5 v963 env128x7,
.fast 13 v964 env128x20,
.fast 31 v965 env128x51,
.fast 26 v966 env128x77,
.fast 78 v970 env128x155,
.fast 67 v971 env128x251
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover223 : RangeProof 211 223 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000 := by
  exact leaf (c:=9499780463984640) data223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v961.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data227 : List Group := [
.fast 3 v977 env128x3,
.fast 8 v980 env128x11,
.fast 24 v981 env128x35,
.fast 42 v982 env128x77,
.fast 78 v983 env128x155,
.fast 71 v984 env128x251
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover227 : RangeProof 223 227 15870675235355679530080782724997672743916452893190003342169938922271612251809053234822174576000 3602643278425739253328337678574471712869034806754130758672576135355655981160655084304633628752000 := by
  exact leaf (c:=18999560927969280) data227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v974.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data229 : List Group := [
.fast 3 v988 env128x3,
.fast 8 v989 env128x11,
.fast 24 v992 env128x35,
.fast 42 v993 env128x77,
.fast 78 v994 env128x155,
.fast 73 v995 env128x251
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover229 : RangeProof 227 229 3602643278425739253328337678574471712869034806754130758672576135355655981160655084304633628752000 825005310759494289012189328393554022247008970746695943736019934996445219685790014305761100984208000 := by
  exact leaf (c:=37999121855938560) data229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v987.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data233 : List Group := [
.fast 3 v1001 env128x3,
.fast 8 v1002 env128x11,
.fast 24 v1005 env128x35,
.fast 42 v1006 env128x77,
.fast 78 v1007 env128x155,
.fast 77 v1008 env128x251
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover233 : RangeProof 229 233 825005310759494289012189328393554022247008970746695943736019934996445219685790014305761100984208000 192226237406962169339840113515698087183553090183980154890492644854171736186789073333242336529320464000 := by
  exact leaf (c:=75998243711877120) data233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v998.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data239 : List Group := [
.fast 3 v1012 env128x3,
.fast 8 v1013 env128x11,
.fast 24 v1014 env128x35,
.fast 42 v1015 env128x77,
.fast 78 v1016 env128x155,
.fast 83 v1017 env128x251
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover239 : RangeProof 233 239 192226237406962169339840113515698087183553090183980154890492644854171736186789073333242336529320464000 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 := by
  exact leaf (c:=151996487423754240) data239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1011.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data241 : List Group := [
.fast 5 v1023 env128x5,
.fast 15 v1026 env128x20,
.fast 31 v1030 env128x51,
.fast 65 v1031 env128x116,
.fast 124 v1032 env128x251
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover241 : RangeProof 239 241 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 11072039048403613991805450698390694123685474441507072941537485850955437832622863834921425341752329405936000 := by
  exact leaf (c:=303992974847508480) data241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1020.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data243 : List Group := [
.fast 2 v1036 env128x2
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover243 : RangeProof 241 243 11072039048403613991805450698390694123685474441507072941537485850955437832622863834921425341752329405936000 33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000 := by
  exact leaf (c:=607985949695016960) data243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1035.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data251 : List Group := [
.fast 3 v1038 env128x3,
.fast 8 v1044 env128x11,
.fast 12 v1045 env128x23,
.fast 28 v1046 env128x51,
.fast 26 v1052 env128x77,
.fast 78 v1053 env128x155,
.fast 95 v1056 env128x251
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover251 : RangeProof 243 251 33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000 8337245403447921335829504375888192675135162254454825924977726845769444687965016467695833282339504042669808000 := by
  exact leaf (c:=729583139634020352) data251 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1037.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data256 : List Group := [
.fast 1 v1060 env128x1
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover256 : RangeProof 251 256 8337245403447921335829504375888192675135162254454825924977726845769444687965016467695833282339504042669808000 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000 := by
  exact leaf (c:=1459166279268040704) data256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1059.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data257 : List Group := [
.fast 3 v1062 env256x3,
.fast 8 v1068 env256x11,
.fast 16 v1069 env256x27,
.fast 40 v1070 env256x67,
.fast 72 v1071 env256x139,
.fast 98 v1072 env256x237,
.fast 19 v1073 env256x269
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover257 : RangeProof 256 257 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000 4285344137372231566616365249206531035019473398789780525438551598725494569614018464395658307122505077932281312000 := by
  exact leaf (c:=1641562064176545792) data257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1061.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data263 : List Group := [
.fast 3 v1073 env256x3,
.fast 8 v1077 env256x11,
.fast 22 v1083 env256x33,
.fast 50 v1084 env256x83,
.fast 120 v1087 env256x203,
.fast 59 v1088 env256x269
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover263 : RangeProof 257 263 4285344137372231566616365249206531035019473398789780525438551598725494569614018464395658307122505077932281312000 1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000 := by
  exact leaf (c:=3283124128353091584) data263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1076.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data269 : List Group := [
.fast 3 v1097 env256x3,
.fast 10 v1101 env256x13,
.fast 28 v1102 env256x41,
.fast 42 v1105 env256x83,
.fast 120 v1106 env256x203,
.fast 65 v1107 env256x269
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover269 : RangeProof 263 269 1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000 303175241686673266643407992285614451134522684544180602833201209955032564316482964300599638253995866748475105980064000 := by
  exact leaf (c:=6566248256706183168) data269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1091.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data271 : List Group := [
.fast 3 v1114 env256x3,
.fast 10 v1117 env256x13,
.fast 28 v1120 env256x41,
.fast 60 v1122 env256x101,
.fast 136 v1123 env256x237,
.fast 33 v1124 env256x301
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover271 : RangeProof 269 271 303175241686673266643407992285614451134522684544180602833201209955032564316482964300599638253995866748475105980064000 82160490497088455260363565909401516257455647511472943367797527897813824929766883325462501966832879888836753720597344000 := by
  exact leaf (c:=13132496513412366336) data271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1110.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data277 : List Group := [
.fast 5 v1128 env256x5,
.fast 15 v1131 env256x20,
.fast 47 v1132 env256x67,
.fast 136 v1133 env256x203,
.fast 73 v1134 env256x301
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover277 : RangeProof 271 277 82160490497088455260363565909401516257455647511472943367797527897813824929766883325462501966832879888836753720597344000 22758455867693502107120707756904220003315214360678005312879915227694429505545426681153113044812707729207780780605464288000 := by
  exact leaf (c:=26264993026824732672) data277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1127.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data281 : List Group := [
.fast 5 v1138 env256x5,
.fast 15 v1139 env256x20,
.fast 47 v1140 env256x67,
.fast 136 v1141 env256x203,
.fast 77 v1142 env256x301
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover281 : RangeProof 277 281 22758455867693502107120707756904220003315214360678005312879915227694429505545426681153113044812707729207780780605464288000 6395126098821874092100918879690085820931575235350519492919256178982134691058264897404024765592370871907386399350135464928000 := by
  exact leaf (c:=52529986053649465344) data281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1137.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data283 : List Group := [
.fast 5 v1146 env256x5,
.fast 15 v1150 env256x20,
.fast 47 v1151 env256x67,
.fast 136 v1152 env256x203,
.fast 79 v1153 env256x301
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover283 : RangeProof 281 283 6395126098821874092100918879690085820931575235350519492919256178982134691058264897404024765592370871907386399350135464928000 1809820685966590368064560042952294287323635791604197016496149498651944117569488965965339008662640956749790351016088336574624000 := by
  exact leaf (c:=105059972107298930688) data283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1145.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data289 : List Group := [
.fast 5 v1157 env256x5,
.fast 11 v1161 env256x16
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover289 : RangeProof 283 289 1809820685966590368064560042952294287323635791604197016496149498651944117569488965965339008662640956749790351016088336574624000 30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000 := by
  exact leaf (c:=210119944214597861376) data289 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1156.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data293 : List Group := [
.fast 3 v1164 env256x3,
.fast 8 v1165 env256x11,
.fast 16 v1166 env256x27,
.fast 40 v1171 env256x67,
.fast 72 v1173 env256x139,
.fast 98 v1174 env256x237,
.fast 55 v1177 env256x301
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover293 : RangeProof 289 293 30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000 := by
  exact leaf (c:=315179916321896792064) data293 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1162.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data307 : List Group := [
.fast 3 v1181 env256x3,
.fast 8 v1182 env256x11,
.fast 16 v1183 env256x27,
.fast 40 v1184 env256x67,
.fast 72 v1185 env256x139,
.fast 98 v1186 env256x237,
.fast 69 v1187 env256x333
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover307 : RangeProof 293 307 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000 2767518068897473093362179087201230998463822172540015139124367440405097430431382733618319555859624683910206661692218753374808058208000 := by
  exact leaf (c:=630359832643793584128) data307 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1180.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data311 : List Group := [
.fast 3 v1193 env256x3,
.fast 8 v1195 env256x11,
.fast 16 v1196 env256x27,
.fast 40 v1197 env256x67,
.fast 100 v1198 env256x167,
.fast 143 v1199 env256x333
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover311 : RangeProof 307 311 2767518068897473093362179087201230998463822172540015139124367440405097430431382733618319555859624683910206661692218753374808058208000 860698119427114132035637696119582840522248695659944708267678273965985300864160030155297381872343276696074271786280032299565306102688000 := by
  exact leaf (c:=1260719665287587168256) data311 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1190.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data313 : List Group := [
.fast 3 v1203 env256x3,
.fast 10 v1204 env256x13,
.fast 28 v1205 env256x41,
.fast 60 v1206 env256x101,
.fast 102 v1209 env256x203,
.fast 109 v1210 env256x333
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover313 : RangeProof 311 313 860698119427114132035637696119582840522248695659944708267678273965985300864160030155297381872343276696074271786280032299565306102688000 269398511380686723327154598885429429083463841741562693687783299751353399170482089438608080526043445605871247069105650109763940810141344000 := by
  exact leaf (c:=2521439330575174336512) data313 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1202.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data317 : List Group := [
.fast 3 v1214 env256x3,
.fast 10 v1215 env256x13,
.fast 28 v1216 env256x41,
.fast 77 v1217 env256x118,
.fast 119 v1218 env256x237,
.fast 79 v1219 env256x333
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover317 : RangeProof 313 317 269398511380686723327154598885429429083463841741562693687783299751353399170482089438608080526043445605871247069105650109763940810141344000 85399328107677691294708007846681129019458037832075373899027306021179027537042822352038761526755772257061185320906491084795169236814806048000 := by
  exact leaf (c:=5042878661150348673024) data317 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1213.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data331 : List Group := [
.fast 4 v1226 env256x4,
.fast 9 v1230 env256x13,
.fast 28 v1231 env256x41,
.fast 77 v1232 env256x118,
.fast 119 v1233 env256x237,
.fast 93 v1234 env256x333
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover331 : RangeProof 317 331 85399328107677691294708007846681129019458037832075373899027306021179027537042822352038761526755772257061185320906491084795169236814806048000 28267177603641315818548350597251453705440610522416948760578038293010258114761174198524830065356160617087252341220048549067201017385700801888000 := by
  exact leaf (c:=10085757322300697346048) data331 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1222.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data337 : List Group := [
.fast 5 v1239 env256x5,
.fast 15 v1241 env256x20,
.fast 47 v1242 env256x67,
.fast 100 v1243 env256x167,
.fast 169 v1244 env256x367
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover337 : RangeProof 331 337 28267177603641315818548350597251453705440610522416948760578038293010258114761174198524830065356160617087252341220048549067201017385700801888000 9526038852427123430850794151273739898733485746054511732314798904744456984674515704902867732025026127958404038991156361035646742858981170236256000 := by
  exact leaf (c:=20171514644601394692096) data337 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1237.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data343 : List Group := [
.fast 5 v1248 env256x5,
.fast 1 v1249 env256x6
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover343 : RangeProof 337 343 9526038852427123430850794151273739898733485746054511732314798904744456984674515704902867732025026127958404038991156361035646742858981170236256000 66682271966989864015955559058916179291134400222381582126203592333211198892721609934320074124175182895708828272938094527249527200012868191653792000 := by
  exact leaf (c:=40343029289202789384192) data343 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1247.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data347 : List Group := [
.fast 3 v1251 env256x3,
.fast 8 v1257 env256x11,
.fast 16 v1259 env256x27,
.fast 28 v1260 env256x55,
.fast 46 v1261 env256x101,
.fast 66 v1263 env256x167,
.fast 70 v1265 env256x237,
.fast 109 v1267 env256x367
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover347 : RangeProof 343 347 66682271966989864015955559058916179291134400222381582126203592333211198892721609934320074124175182895708828272938094527249527200012868191653792000 23138748372545482813536578993443914214023636877166408997792646539624286015774398647209065721088788464810963410709518800955585938404465262503865824000 := by
  exact leaf (c:=53790705718937052512256) data347 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1250.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data349 : List Group := [
.fast 3 v1272 env256x3,
.fast 8 v1273 env256x11,
.fast 16 v1274 env256x27,
.fast 28 v1275 env256x55,
.fast 46 v1276 env256x101,
.fast 66 v1279 env256x167,
.fast 70 v1280 env256x237,
.fast 111 v1281 env256x367
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover349 : RangeProof 347 349 23138748372545482813536578993443914214023636877166408997792646539624286015774398647209065721088788464810963410709518800955585938404465262503865824000 8075423182018373501924266068711926060694249270131076740229633642328875819505265127875963936659987174219026230337622061533499492503158376613849172576000 := by
  exact leaf (c:=107581411437874105024512) data349 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1270.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data353 : List Group := [
.fast 3 v1285 env256x3,
.fast 8 v1286 env256x11,
.fast 16 v1289 env256x27,
.fast 28 v1290 env256x55,
.fast 46 v1291 env256x101,
.fast 102 v1294 env256x203,
.fast 149 v1298 env256x367
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover353 : RangeProof 349 353 8075423182018373501924266068711926060694249270131076740229633642328875819505265127875963936659987174219026230337622061533499492503158376613849172576000 2850624383252485846179265922255309899425069992356270089301060675742093164285358590140215269640975472499316259309180587721325320853614906944688757919328000 := by
  exact leaf (c:=215162822875748210049024) data353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1284.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data359 : List Group := [
.fast 3 v1303 env256x3,
.fast 8 v1307 env256x11,
.fast 16 v1311 env256x27,
.fast 28 v1313 env256x55,
.fast 46 v1318 env256x101,
.fast 102 v1319 env256x203,
.fast 155 v1320 env256x367
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover359 : RangeProof 353 359 2850624383252485846179265922255309899425069992356270089301060675742093164285358590140215269640975472499316259309180587721325320853614906944688757919328000 1023374153587642418778356466089656253893600127255900962059080782591411445978443733860337281801110194627254537091995830991955790186447751593143264093038752000 := by
  exact leaf (c:=430325645751496420098048) data359 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1301.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data361 : List Group := [
.fast 3 v1324 env256x3,
.fast 10 v1327 env256x13,
.fast 5 v1330 env256x19
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover361 : RangeProof 359 361 1023374153587642418778356466089656253893600127255900962059080782591411445978443733860337281801110194627254537091995830991955790186447751593143264093038752000 19444108918165205956788772855703468823978402417862118279122534869236817473590430943346408354221093697917836204747920788847160013542507280269722017767736288000 := by
  exact leaf (c:=860651291502992840196096) data361 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1323.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data367 : List Group := [
.fast 2 v1333 env256x2,
.fast 4 v1338 env256x6,
.fast 7 v1339 env256x13,
.fast 14 v1340 env256x27,
.fast 14 v1343 env256x41,
.fast 26 v1345 env256x67,
.fast 16 v1346 env256x83,
.fast 35 v1348 env256x118,
.fast 21 v1350 env256x139,
.fast 28 v1352 env256x167,
.fast 36 v1354 env256x203,
.count 1 v1357,
.count 1 v1357,
.fast 4 v1359 env256x209,
.fast 28 v1360 env256x237,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.count 1 v1362,
.fast 82 v1363 env256x335,
.fast 31 v1364 env256x367
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover367 : RangeProof 361 367 19444108918165205956788772855703468823978402417862118279122534869236817473590430943346408354221093697917836204747920788847160013542507280269722017767736288000 7135987972966630586141479638043173058400073687355397408437970297009912012807688156208131865999141387135845887142486929506907724970100171858987980520759217696000 := by
  exact leaf (c:=1290976937254489260294144) data367 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1331.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data373 : List Group := [
.fast 2 v1364 env256x2,
.fast 4 v1371 env256x6,
.fast 7 v1372 env256x13,
.fast 14 v1373 env256x27,
.fast 14 v1374 env256x41,
.fast 26 v1375 env256x67,
.fast 16 v1376 env256x83,
.fast 35 v1377 env256x118,
.fast 21 v1378 env256x139,
.fast 28 v1379 env256x167,
.fast 36 v1380 env256x203,
.fast 34 v1381 env256x237,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.count 1 v1382,
.fast 87 v1383 env256x335,
.fast 37 v1384 env256x399
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover373 : RangeProof 367 373 7135987972966630586141479638043173058400073687355397408437970297009912012807688156208131865999141387135845887142486929506907724970100171858987980520759217696000 2661723513916553208630771904990103550783227485383563233347362920784697180777267682265633186017679737401670515904147624706076581413847364103402516734243188200608000 := by
  exact leaf (c:=2581953874508978520588288) data373 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1367.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data379 : List Group := [
.fast 2 v1384 env256x2,
.fast 4 v1388 env256x6,
.fast 7 v1389 env256x13,
.fast 14 v1390 env256x27,
.fast 14 v1392 env256x41,
.fast 26 v1393 env256x67,
.fast 34 v1394 env256x101,
.fast 38 v1397 env256x139,
.fast 64 v1398 env256x203,
.fast 34 v1399 env256x237,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.count 1 v1399,
.fast 91 v1400 env256x335,
.fast 43 v1401 env256x399
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover379 : RangeProof 373 379 2661723513916553208630771904990103550783227485383563233347362920784697180777267682265633186017679737401670515904147624706076581413847364103402516734243188200608000 1008793211774373666071062551991249245746843216960370465438650546977400231514584451578674977500700620475233125527671949763603024355848150995189553842278168328030432000 := by
  exact leaf (c:=5163907749017957041176576) data379 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1387.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data383 : List Group := [
.fast 2 v1406 env256x2,
.fast 4 v1407 env256x6,
.fast 7 v1408 env256x13,
.fast 14 v1409 env256x27,
.fast 14 v1410 env256x41,
.fast 26 v1411 env256x67,
.fast 34 v1412 env256x101,
.fast 38 v1413 env256x139,
.fast 64 v1414 env256x203,
.fast 34 v1415 env256x237,
.count 1 v1415,
.count 1 v1415,
.count 1 v1415,
.fast 95 v1416 env256x335,
.fast 47 v1417 env256x399
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover383 : RangeProof 379 383 1008793211774373666071062551991249245746843216960370465438650546977400231514584451578674977500700620475233125527671949763603024355848150995189553842278168328030432000 386367800109585114105216957412648461121040952095821888263003159492344288670085844954632516382768337642014287077098356759459958328289841831157599121592538469635655456000 := by
  exact leaf (c:=10327815498035914082353152) data383 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1404.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data389 : List Group := [
.fast 3 v1422 env256x3,
.fast 6 v1424 env256x9,
.fast 11 v1425 env256x20,
.fast 21 v1427 env256x41,
.fast 26 v1428 env256x67,
.fast 34 v1429 env256x101,
.fast 38 v1430 env256x139,
.fast 64 v1431 env256x203,
.fast 34 v1432 env256x237,
.fast 98 v1438 env256x335,
.fast 53 v1439 env256x399
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover389 : RangeProof 383 389 386367800109585114105216957412648461121040952095821888263003159492344288670085844954632516382768337642014287077098356759459958328289841831157599121592538469635655456000 150297074242628609386929396433520251376084930365274714534308229042521928292663393687352048872896883342743557672991260779429923789704748472320306058299497464688269972384000 := by
  exact leaf (c:=20655630996071828164706304) data389 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1420.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data397 : List Group := [
.fast 3 v1443 env256x3,
.fast 6 v1444 env256x9,
.fast 11 v1447 env256x20,
.fast 21 v1449 env256x41,
.fast 26 v1453 env256x67,
.fast 34 v1455 env256x101,
.fast 38 v1456 env256x139,
.fast 64 v1457 env256x203,
.fast 34 v1458 env256x237,
.fast 98 v1459 env256x335,
.fast 61 v1460 env256x399
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover397 : RangeProof 389 397 150297074242628609386929396433520251376084930365274714534308229042521928292663393687352048872896883342743557672991260779429923789704748472320306058299497464688269972384000 59667938474323557926610970384107539796305717355014061670120366929881205532187367293878763402540062687069192396177530529433679744512785143511161505144900493481243179036448000 := by
  exact leaf (c:=41311261992143656329412608) data397 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1442.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data401 : List Group := [
.fast 3 v1464 env256x3,
.fast 6 v1465 env256x9,
.fast 18 v1467 env256x27,
.fast 28 v1471 env256x55,
.fast 28 v1472 env256x83,
.fast 35 v1475 env256x118,
.fast 49 v1476 env256x167,
.fast 36 v1477 env256x203,
.fast 34 v1478 env256x237,
.fast 98 v1479 env256x335,
.fast 65 v1480 env256x431
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover401 : RangeProof 397 401 59667938474323557926610970384107539796305717355014061670120366929881205532187367293878763402540062687069192396177530529433679744512785143511161505144900493481243179036448000 23926843328203746728570999124027123458318592659360638729718267138882363418407134284845384124418565137514746150867189742302905577549626842547975763563105097885978514793615648000 := by
  exact leaf (c:=82622523984287312658825216) data401 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1463.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data409 : List Group := [
.fast 3 v1484 env256x3,
.fast 8 v1487 env256x11,
.fast 16 v1488 env256x27,
.fast 28 v1492 env256x55,
.fast 46 v1497 env256x101,
.fast 38 v1502 env256x139,
.fast 64 v1506 env256x203,
.fast 34 v1507 env256x237,
.fast 171 v1509 env256x431
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover409 : RangeProof 401 409 23926843328203746728570999124027123458318592659360638729718267138882363418407134284845384124418565137514746150867189742302905577549626842547975763563105097885978514793615648000 9786078921235332411985538641727093494452304397678501240454771259802886638128517922501762106887193141243531175704680604601888381217797378602122087297309985035365212550588800032000 := by
  exact leaf (c:=165245047968574625317650432) data409 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1483.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data419 : List Group := [
.fast 3 v1513 env256x3,
.fast 8 v1514 env256x11,
.fast 16 v1518 env256x27,
.fast 28 v1519 env256x55,
.fast 46 v1520 env256x101,
.fast 38 v1521 env256x139,
.fast 64 v1522 env256x203,
.fast 34 v1523 env256x237,
.fast 181 v1524 env256x431
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover419 : RangeProof 409 419 9786078921235332411985538641727093494452304397678501240454771259802886638128517922501762106887193141243531175704680604601888381217797378602122087297309985035365212550588800032000 4100367067997604280621940690883652174175515542627292019750549157857409501375849009528238322785733926181039562620261173328191231730257101634289154577572883729818024058696707213408000 := by
  exact leaf (c:=330490095937149250635300864) data419 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1512.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data421 : List Group := [
.fast 3 v1530 env256x3,
.fast 8 v1532 env256x11,
.fast 16 v1534 env256x27,
.fast 28 v1538 env256x55,
.fast 46 v1542 env256x101,
.fast 66 v1547 env256x167,
.fast 70 v1548 env256x237,
.fast 183 v1549 env256x431
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover421 : RangeProof 419 421 4100367067997604280621940690883652174175515542627292019750549157857409501375849009528238322785733926181039562620261173328191231730257101634289154577572883729818024058696707213408000 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000 := by
  exact leaf (c:=660980191874298501270601728) data421 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1527.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data431 : List Group := [
.fast 3 v1553 env256x3,
.fast 10 v1555 env256x13,
.fast 20 v1559 env256x33,
.fast 34 v1560 env256x67,
.fast 51 v1566 env256x118,
.fast 85 v1569 env256x203,
.fast 132 v1570 env256x335,
.fast 95 v1571 env256x431
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover431 : RangeProof 421 431 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000 744015704855233294323131760301529570656321470725264764275756895242384811434149178627908371907794206639475809677009010161573627188686881348643401387255177325659210283474576220580095008000 := by
  exact leaf (c:=1321960383748597002541203456) data431 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1552.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data433 : List Group := [
.fast 3 v1580 env256x3,
.fast 10 v1581 env256x13,
.fast 20 v1582 env256x33,
.fast 34 v1586 env256x67,
.fast 51 v1589 env256x118,
.fast 85 v1590 env256x203,
.fast 229 v1593 env256x459
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover433 : RangeProof 431 433 744015704855233294323131760301529570656321470725264764275756895242384811434149178627908371907794206639475809677009010161573627188686881348643401387255177325659210283474576220580095008000 322158800202316016441916052210562304094187196824039642931402735639952623350986594345884325036074891474893025590144901399961380572701419623962592800681491782010438052744491503511181138464000 := by
  exact leaf (c:=2643920767497194005082406912) data433 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1574.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data439 : List Group := [
.fast 3 v1597 env256x3,
.fast 10 v1598 env256x13,
.fast 28 v1600 env256x41,
.fast 42 v1604 env256x83,
.fast 56 v1605 env256x139,
.fast 98 v1608 env256x237,
.fast 201 v1609 env256x459
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover439 : RangeProof 433 439 322158800202316016441916052210562304094187196824039642931402735639952623350986594345884325036074891474893025590144901399961380572701419623962592800681491782010438052744491503511181138464000 141427713288816731218001146920436851497348179405753403246885800945939201651083114917843218690836877357478038234073611714583046071415923214919578239499174892302582305154831770041408519785696000 := by
  exact leaf (c:=5287841534994388010164813824) data439 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1596.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data443 : List Group := [
.fast 5 v1614 env256x5,
.fast 14 v1618 env256x19,
.fast 36 v1619 env256x55,
.fast 63 v1620 env256x118,
.fast 85 v1621 env256x203,
.fast 239 v1622 env256x459
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover443 : RangeProof 439 443 141427713288816731218001146920436851497348179405753403246885800945939201651083114917843218690836877357478038234073611714583046071415923214919578239499174892302582305154831770041408519785696000 62652476986945811929574508085753525213325243476748757638370409819051066331429819908604545880040736669362770937694609989560289409637253984209373160098134477290043961183590474128343974265063328000 := by
  exact leaf (c:=10575683069988776020329627648) data443 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1612.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data449 : List Group := [
.fast 5 v1626 env256x5,
.fast 14 v1627 env256x19,
.fast 36 v1628 env256x55,
.fast 63 v1629 env256x118,
.fast 85 v1632 env256x203,
.fast 245 v1633 env256x459
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover449 : RangeProof 443 449 62652476986945811929574508085753525213325243476748757638370409819051066331429819908604545880040736669362770937694609989560289409637253984209373160098134477290043961183590474128343974265063328000 28130962167138669556378954130503332820783034321060192179628314008753928782811989138963441100138290764543884151024879885312569944927127038910008548884062380303229738571432122883626444445013434272000 := by
  exact leaf (c:=21151366139977552040659255296) data449 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1625.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data457 : List Group := [
.fast 5 v1637 env256x5,
.fast 14 v1639 env256x19,
.fast 36 v1640 env256x55,
.fast 63 v1641 env256x118,
.fast 85 v1643 env256x203,
.fast 253 v1647 env256x459
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover457 : RangeProof 449 457 28130962167138669556378954130503332820783034321060192179628314008753928782811989138963441100138290764543884151024879885312569944927127038910008548884062380303229738571432122883626444445013434272000 12855849710382371987265182037640023099097846684724507826090139502000545453745079036506292582763198879396555057018370107587844464831697056781873906840016507798575990527144480157817285111371139462304000 := by
  exact leaf (c:=42302732279955104081318510592) data457 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1636.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data461 : List Group := [
.fast 5 v1651 env256x5,
.fast 15 v1654 env256x20,
.fast 35 v1655 env256x55,
.fast 63 v1656 env256x118,
.fast 119 v1657 env256x237,
.fast 223 v1659 env256x491
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover461 : RangeProof 457 461 12855849710382371987265182037640023099097846684724507826090139502000545453745079036506292582763198879396555057018370107587844464831697056781873906840016507798575990527144480157817285111371139462304000 5926546716486273486129248919352050648684107321657998107827554310422251454176481435829400880653834683401811881285468619597996298287412343176443871053247610095143531633013605352753768436342095292122144000 := by
  exact leaf (c:=84605464559910208162637021184) data461 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1650.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data463 : List Group := [
.fast 5 v1663 env256x5,
.fast 15 v1664 env256x20,
.fast 35 v1665 env256x55,
.fast 63 v1666 env256x118,
.fast 119 v1667 env256x237,
.fast 225 v1668 env256x491
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover463 : RangeProof 461 463 5926546716486273486129248919352050648684107321657998107827554310422251454176481435829400880653834683401811881285468619597996298287412343176443871053247610095143531633013605352753768436342095292122144000 2743991129733144624077842249659999450340741689927653123924157645725502423283710904789012607742725458415038901035171970873872286107071914890693512297653643474051455146085299278324994786026390120252552672000 := by
  exact leaf (c:=169210929119820416325274042368) data463 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1662.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data467 : List Group := [
.fast 5 v1673 env256x5,
.fast 22 v1674 env256x27,
.fast 42 v1677 env256x69,
.fast 70 v1678 env256x139,
.fast 98 v1682 env256x237,
.fast 229 v1683 env256x491
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover467 : RangeProof 463 467 2743991129733144624077842249659999450340741689927653123924157645725502423283710904789012607742725458415038901035171970873872286107071914890693512297653643474051455146085299278324994786026390120252552672000 1281443857585378539444352330591219743309126369196214008872581620553809631673492992536468887815852789079823166783425310398098357612002584253953870243004251502382029553221834762977772565074324186157942097824000 := by
  exact leaf (c:=338421858239640832650548084736) data467 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1671.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data479 : List Group := [
.fast 5 v1687 env256x5,
.fast 22 v1688 env256x27,
.fast 42 v1692 env256x69,
.fast 98 v1693 env256x167,
.fast 292 v1694 env256x459,
.fast 19 v1695 env256x491
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover479 : RangeProof 467 479 1281443857585378539444352330591219743309126369196214008872581620553809631673492992536468887815852789079823166783425310398098357612002584253953870243004251502382029553221834762977772565074324186157942097824000 613811607783396320393844766353194257045071530844986510249966596245274813571603143424968597263793485969235296889260723680689113296149237857643903846399036469640992155993258851466353058670601285169654264857696000 := by
  exact leaf (c:=676843716479281665301096169472) data479 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1686.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data487 : List Group := [
.fast 5 v1695 env256x5,
.fast 22 v1699 env256x27,
.fast 56 v1700 env256x83,
.fast 120 v1701 env256x203,
.fast 283 v1703 env256x491
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover487 : RangeProof 479 487 613811607783396320393844766353194257045071530844986510249966596245274813571603143424968597263793485969235296889260723680689113296149237857643903846399036469640992155993258851466353058670601285169654264857696000 298926252990514008031802401214005603180949835521508430491733732371448834209370730847959706867467427667017589585069972432495598175224678836672581173196330760715163179968717060664113939572582825877621626985697952000 := by
  exact leaf (c:=1353687432958563330602192338944) data487 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1698.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data491 : List Group := [
.fast 5 v1709 env256x5,
.fast 22 v1710 env256x27,
.fast 56 v1711 env256x83,
.fast 120 v1712 env256x203,
.fast 287 v1713 env256x491
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover491 : RangeProof 487 491 298926252990514008031802401214005603180949835521508430491733732371448834209370730847959706867467427667017589585069972432495598175224678836672581173196330760715163179968717060664113939572582825877621626985697952000 146772790218342377943614978996076751161846369241060639371441262594381377596801028846348216071926506984505636486269356464355338704035317308806237356039398403511145121364640076786079944330138167505912218849977694432000 := by
  exact leaf (c:=2707374865917126661204384677888) data491 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1706.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data499 : List Group := [
.fast 5 v1720 env256x5,
.fast 22 v1722 env256x27,
.fast 56 v1723 env256x83,
.fast 120 v1724 env256x203,
.fast 295 v1725 env256x511
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover499 : RangeProof 491 499 146772790218342377943614978996076751161846369241060639371441262594381377596801028846348216071926506984505636486269356464355338704035317308806237356039398403511145121364640076786079944330138167505912218849977694432000 73239622318952846593863874519042298829761338251289259046349190034596307420803713394327759819891326985268312606648408875713314013313623337094312440663659803352061415560955398316253892220738945585450197206138869521568000 := by
  exact leaf (c:=5414749731834253322408769355776) data499 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1716.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data503 : List Group := [
.fast 5 v1729 env256x5,
.fast 22 v1730 env256x27,
.fast 56 v1731 env256x83,
.fast 120 v1732 env256x203,
.fast 299 v1733 env256x511
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover503 : RangeProof 499 503 73239622318952846593863874519042298829761338251289259046349190034596307420803713394327759819891326985268312606648408875713314013313623337094312440663659803352061415560955398316253892220738945585450197206138869521568000 36839530026433281836713528883078276311369953140398497300313642587401942632664267837346863189405337473589961241144149664483796948696752538558439157653820881086086892027160565353075707787031689629481449194687851369348704000 := by
  exact leaf (c:=10829499463668506644817538711552) data503 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1728.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data509 : List Group := [
.fast 6 v1739 env256x6,
.fast 21 v1741 env256x27,
.fast 74 v1744 env256x101,
.fast 136 v1747 env256x237,
.fast 271 v1749 env256x511
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover509 : RangeProof 503 509 36839530026433281836713528883078276311369953140398497300313642587401942632664267837346863189405337473589961241144149664483796948696752538558439157653820881086086892027160565353075707787031689629481449194687851369348704000 18751320783454540454887186201486842642487306148462835125859644076987588800026112329209553363407316774057290271742372179222252646886647042126245531245794828472818228041824727764715535263599130021406057640096116346998490336000 := by
  exact leaf (c:=21658998927337013289635077423104) data509 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1736.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data512 : List Group := [
.fast 1 v1754 env256x1
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover512 : RangeProof 509 512 18751320783454540454887186201486842642487306148462835125859644076987588800026112329209553363407316774057290271742372179222252646886647042126245531245794828472818228041824727764715535263599130021406057640096116346998490336000 37502641566909080909774372402973685284974612296925670251719288153975177600052224658419106726814633548114580543484744358444505293773294084252491062491589656945636456083649455529431070527198260042812115280192232693996980672000 := by
  exact leaf (c:=43317997854674026579270154846208) data512 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1752.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data521 : List Group := [
.fast 5 v1757 env512x5,
.fast 24 v1760 env512x29,
.fast 90 v1761 env512x119,
.fast 294 v1762 env512x413,
.fast 107 v1764 env512x523
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover521 : RangeProof 512 521 37502641566909080909774372402973685284974612296925670251719288153975177600052224658419106726814633548114580543484744358444505293773294084252491062491589656945636456083649455529431070527198260042812115280192232693996980672000 19538876256359631153992448021949290033471773006698274201145749128221067529627209047036354604670424078567696463155551810749587258055886217895547843558118211268676593619581366330833587744670293482305112060980153233572426930112000 := by
  exact leaf (c:=48131108727415585088077949829120) data521 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1755.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data523 : List Group := [
.fast 7 v1769 env512x7,
.fast 37 v1771 env512x44,
.fast 135 v1772 env512x179,
.fast 343 v1773 env512x523
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover523 : RangeProof 521 523 19538876256359631153992448021949290033471773006698274201145749128221067529627209047036354604670424078567696463155551810749587258055886217895547843558118211268676593619581366330833587744670293482305112060980153233572426930112000 10218832282076087093538050315479478687505737282503197407199226794059618317995030331600013458242631793090905250230353597022034135963228491959371522180895824493517858463041054591025966390462563491245573607892620141158379284448576000 := by
  exact leaf (c:=96262217454831170176155899658240) data523 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1767.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data529 : List Group := [
.fast 7 v1779 env512x7,
.fast 15 v1782 env512x23
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover529 : RangeProof 523 529 10218832282076087093538050315479478687505737282503197407199226794059618317995030331600013458242631793090905250230353597022034135963228491959371522180895824493517858463041054591025966390462563491245573607892620141158379284448576000 235033142487750003151375157256028009812631957497573540365582216263371221313885697626800309539580531241090820755298132731506785127154255315065545010160603963350910744649944255593597226980638960298648192981530263246642723542317248000 := by
  exact leaf (c:=192524434909662340352311799316480) data529 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1776.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data541 : List Group := [
.fast 4 v1788 env512x4,
.fast 13 v1789 env512x17,
.fast 42 v1790 env512x59,
.fast 78 v1792 env512x137,
.fast 192 v1795 env512x329,
.fast 211 v1799 env512x555
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover541 : RangeProof 529 541 235033142487750003151375157256028009812631957497573540365582216263371221313885697626800309539580531241090820755298132731506785127154255315065545010160603963350910744649944255593597226980638960298648192981530263246642723542317248000 127152930085872751704893960075511153308633889006187285337779978998483830730812162416098967460913067401430134028616289807745170753790452125450459850496886744172842712855619842276136099796525677521568672403007872416433713436393631168000 := by
  exact leaf (c:=288786652364493510528467698974720) data541 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1785.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data547 : List Group := [
.fast 4 v1805 env512x4,
.fast 15 v1808 env512x19,
.fast 40 v1809 env512x59,
.fast 120 v1810 env512x179,
.fast 234 v1813 env512x413,
.fast 133 v1814 env512x555
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover547 : RangeProof 541 547 127152930085872751704893960075511153308633889006187285337779978998483830730812162416098967460913067401430134028616289807745170753790452125450459850496886744172842712855619842276136099796525677521568672403007872416433713436393631168000 69552652756972395182576996161304600859822737286384445079765648512170655409754252841606135201119447868582283313653110524836608402323377312621401538221797049062544963932024053725046446588699545604298063804445306211789241249707316248896000 := by
  exact leaf (c:=577573304728987021056935397949440) data547 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1802.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data557 : List Group := [
.fast 4 v1818 env512x4,
.fast 15 v1819 env512x19,
.fast 40 v1821 env512x59,
.fast 120 v1823 env512x179,
.fast 280 v1824 env512x459,
.fast 97 v1825 env512x587
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover557 : RangeProof 547 557 69552652756972395182576996161304600859822737286384445079765648512170655409754252841606135201119447868582283313653110524836608402323377312621401538221797049062544963932024053725046446588699545604298063804445306211789241249707316248896000 38740827585633624116695386861846662678921264668516135909429466221279055063233118832774617307023532462800331805704782562333990880094121163130120656789540956327837544910137397924850870749905646901594021539076035559966607376086975150635072000 := by
  exact leaf (c:=1155146609457974042113870795898880) data557 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1817.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data563 : List Group := [
.fast 5 v1829 env512x5,
.fast 24 v1830 env512x29,
.fast 60 v1831 env512x89,
.fast 140 v1833 env512x229,
.fast 333 v1834 env512x587
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover563 : RangeProof 557 563 38740827585633624116695386861846662678921264668516135909429466221279055063233118832774617307023532462800331805704782562333990880094121163130120656789540956327837544910137397924850870749905646901594021539076035559966607376086975150635072000 21811085930711730377699502803219671088232672008374584517008789482580108000600245902852109543854248776556586806611792582594036865492990214842257929772511558412572537784407355031691040232196879205597434126499808020261199952736967009807545536000 := by
  exact leaf (c:=2310293218915948084227741591797760) data563 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1828.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data569 : List Group := [
.fast 5 v1840 env512x5,
.fast 24 v1846 env512x29,
.fast 60 v1848 env512x89,
.fast 186 v1849 env512x275,
.fast 293 v1850 env512x587
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover569 : RangeProof 563 569 21811085930711730377699502803219671088232672008374584517008789482580108000600245902852109543854248776556586806611792582594036865492990214842257929772511558412572537784407355031691040232196879205597434126499808020261199952736967009807545536000 12410507894574974584911017095031992849204390372765138590178001215588081452341539918722850330453067553860697892962109979496006976465511432245244762040559076736753773999327785013032201892120024267984940017978390763528622773107334228580493409984000 := by
  exact leaf (c:=4620586437831896168455483183595520) data569 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1837.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data571 : List Group := [
.fast 5 v1854 env512x5,
.fast 24 v1856 env512x29,
.fast 60 v1857 env512x89,
.fast 186 v1858 env512x275,
.fast 295 v1860 env512x587
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover571 : RangeProof 569 571 12410507894574974584911017095031992849204390372765138590178001215588081452341539918722850330453067553860697892962109979496006976465511432245244762040559076736753773999327785013032201892120024267984940017978390763528622773107334228580493409984000 7086400007802310487984190761263267916895706902848894134991638694100794509287019293590747538688701573254458496881364798292219983561807027812034759125159232816686404953616165242441387280400533857019400750265661125974843603444287844519461737100864000 := by
  exact leaf (c:=9241172875663792336910966367191040) data571 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1853.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data577 : List Group := [
.fast 5 v1864 env512x5,
.fast 24 v1865 env512x29,
.fast 85 v1867 env512x114,
.fast 215 v1870 env512x329,
.fast 247 v1871 env512x587
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover577 : RangeProof 571 577 7086400007802310487984190761263267916895706902848894134991638694100794509287019293590747538688701573254458496881364798292219983561807027812034759125159232816686404953616165242441387280400533857019400750265661125974843603444287844519461737100864000 4088852804501933151566878069248905588048822882943811915890175526496158431858610132401861329823380807767822552700547488614610930515162655047544056015216877335228055658236527344888680460791108035500194232903286469687484759187354086287729422307198528000 := by
  exact leaf (c:=18482345751327584673821932734382080) data577 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1863.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data587 : List Group := [
.fast 5 v1875 env512x5,
.fast 24 v1877 env512x29,
.fast 85 v1878 env512x114,
.fast 215 v1879 env512x329,
.fast 257 v1880 env512x587
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover587 : RangeProof 577 587 4088852804501933151566878069248905588048822882943811915890175526496158431858610132401861329823380807767822552700547488614610930515162655047544056015216877335228055658236527344888680460791108035500194232903286469687484759187354086287729422307198528000 2400156596242634759969757426649107580184659032288017594627533034053244999501004147719892600606324534159711838435221375816776616212400478512908360880932306995778868671384841551449655430484380416838614014714229157706553553642976848650897170894325535936000 := by
  exact leaf (c:=36964691502655169347643865468764160) data587 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1874.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data593 : List Group := [
.fast 5 v1889 env512x5,
.fast 24 v1890 env512x29,
.fast 85 v1891 env512x114,
.fast 215 v1897 env512x329,
.fast 263 v1898 env512x599
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover593 : RangeProof 587 593 2400156596242634759969757426649107580184659032288017594627533034053244999501004147719892600606324534159711838435221375816776616212400478512908360880932306995778868671384841551449655430484380416838614014714229157706553553642976848650897170894325535936000 1423292861571882412662066154002920795049502806146794433614127089193574284704095459597896312159550448756709120192086275859348533413953483758154658002392858048496869122131211040009645670277237587185298110725537890519986257310285271249982022340335042810048000 := by
  exact leaf (c:=73929383005310338695287730937528320) data593 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1883.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data599 : List Group := [
.fast 7 v1903 env512x7,
.fast 22 v1905 env512x29,
.fast 90 v1907 env512x119,
.fast 294 v1908 env512x413,
.fast 185 v1910 env512x599
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover599 : RangeProof 593 599 1423292861571882412662066154002920795049502806146794433614127089193574284704095459597896312159550448756709120192086275859348533413953483758154658002392858048496869122131211040009645670277237587185298110725537890519986257310285271249982022340335042810048000 852552424081557565184577626247749556234652180881929865734862126426950996537753180299139890983570718805268762995059679239749771514958136771134640143433321971049624604156595412965777756496065314723993568324597196421471768128860877478739231381860690643218752000 := by
  exact leaf (c:=147858766010620677390575461875056640) data599 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1901.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data601 : List Group := [
.fast 8 v1914 env512x8,
.fast 36 v1916 env512x44,
.fast 135 v1918 env512x179,
.fast 421 v1919 env512x631
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover601 : RangeProof 599 601 852552424081557565184577626247749556234652180881929865734862126426950996537753180299139890983570718805268762995059679239749771514958136771134640143433321971049624604156595412965777756496065314723993568324597196421471768128860877478739231381860690643218752000 512384006873016096675931153374897483297025960710039849306652137982597548919189661359783074481126002001966526560030867223089612680489840199451918726203426504600824387098113843192432431654135254149120134563082915049304532645445387364722278060498275076574469952000 := by
  exact leaf (c:=295717532021241354781150923750113280) data601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1913.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data607 : List Group := [
.fast 8 v1923 env512x8,
.fast 36 v1925 env512x44,
.fast 135 v1926 env512x179,
.fast 427 v1927 env512x631
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover607 : RangeProof 601 607 512384006873016096675931153374897483297025960710039849306652137982597548919189661359783074481126002001966526560030867223089612680489840199451918726203426504600824387098113843192432431654135254149120134563082915049304532645445387364722278060498275076574469952000 311017092171920770682290210098562772361294758150994188529137847755436712193948124445388326210043483215193681621938736404415394897057333001067314666805479888292700402968555102817806486014060099268515921679791329434927851315785350130386422782722452971480703260864000 := by
  exact leaf (c:=591435064042482709562301847500226560) data607 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1922.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data613 : List Group := [
.fast 8 v1931 env512x8,
.fast 36 v1932 env512x44,
.fast 135 v1933 env512x179,
.fast 433 v1935 env512x631
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover613 : RangeProof 607 613 311017092171920770682290210098562772361294758150994188529137847755436712193948124445388326210043483215193681621938736404415394897057333001067314666805479888292700402968555102817806486014060099268515921679791329434927851315785350130386422782722452971480703260864000 190653477501387432428243898790418979457473686746559437568361500674082704574890200285023043966756655210913726834248445415906637071896145129654263890751759171523425347019724278027315375926618840851600259989712084943610772856576419629926877165808863671517671098909632000 := by
  exact leaf (c:=1182870128084965419124603695000453120) data613 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1930.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data617 : List Group := [
.fast 8 v1939 env512x8,
.fast 36 v1940 env512x44,
.fast 135 v1945 env512x179,
.fast 437 v1947 env512x631
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover617 : RangeProof 613 617 190653477501387432428243898790418979457473686746559437568361500674082704574890200285023043966756655210913726834248445415906637071896145129654263890751759171523425347019724278027315375926618840851600259989712084943610772856576419629926877165808863671517671098909632000 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 := by
  exact leaf (c:=2365740256169930838249207390000906240) data617 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1938.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data619 : List Group := [
.fast 8 v1951 env512x8,
.fast 51 v1954 env512x59,
.fast 170 v1957 env512x229,
.fast 389 v1961 env512x631
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover619 : RangeProof 617 619 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 72814948087762392355292194557733187891336722863306220074421329421947688779355789963456856020915602028117803293716669018579310550409791436352945427947584118065741178809814155437026370320022047554565726096050808617918657201702235914320562707797218640017043499108863382336000 := by
  exact leaf (c:=4731480512339861676498414780001812480) data619 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1950.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data625 : List Group := [
.fast 4 v1966 env512x4
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover625 : RangeProof 619 625 72814948087762392355292194557733187891336722863306220074421329421947688779355789963456856020915602028117803293716669018579310550409791436352945427947584118065741178809814155437026370320022047554565726096050808617918657201702235914320562707797218640017043499108863382336000 364074740438811961776460972788665939456683614316531100372106647109738443896778949817284280104578010140589016468583345092896552752048957181764727139737920590328705894049070777185131851600110237772828630480254043089593286008511179571602813538986093200085217495544316911680000 := by
  exact leaf (c:=9462961024679723352996829560003624960) data625 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1964.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data631 : List Group := [
.fast 5 v1971 env512x5,
.fast 24 v1973 env512x29,
.fast 60 v1974 env512x89,
.fast 140 v1975 env512x229,
.fast 401 v1977 env512x631
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover631 : RangeProof 625 631 364074740438811961776460972788665939456683614316531100372106647109738443896778949817284280104578010140589016468583345092896552752048957181764727139737920590328705894049070777185131851600110237772828630480254043089593286008511179571602813538986093200085217495544316911680000 229731161216890347880946873829648207797167360633731124334799294326244958098867517334706380745988724398711669391676090753617724786542891981693542825174627892497413419144963660403818198359669560034654865833040301189533363471370554309681375343100224809253772239688463971270080000 := by
  exact leaf (c:=11828701280849654191246036950004531200) data631 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1967.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data641 : List Group := [
.fast 5 v1981 env512x5,
.fast 24 v1983 env512x29,
.fast 60 v1984 env512x89,
.fast 140 v1985 env512x229,
.fast 411 v1986 env512x663
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover641 : RangeProof 631 641 229731161216890347880946873829648207797167360633731124334799294326244958098867517334706380745988724398711669391676090753617724786542891981693542825174627892497413419144963660403818198359669560034654865833040301189533363471370554309681375343100224809253772239688463971270080000 147257674340026712991686946124804501197984278166221650698606347663123018141374078611546790058178772339574180080064374173068961588173993760265560950936936479090842001671921706318847465148548187982213768998978833062490885985148525312505761594927244102731668005640305405584121280000 := by
  exact leaf (c:=23657402561699308382492073900009062400) data641 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1980.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data643 : List Group := [
.fast 5 v1990 env512x5,
.fast 24 v1991 env512x29,
.fast 60 v1992 env512x89,
.fast 140 v1993 env512x229,
.fast 413 v1994 env512x663
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover643 : RangeProof 641 643 147257674340026712991686946124804501197984278166221650698606347663123018141374078611546790058178772339574180080064374173068961588173993760265560950936936479090842001671921706318847465148548187982213768998978833062490885985148525312505761594927244102731668005640305405584121280000 94686684600637176453654706358249294270303890860880521399203881547388100664903532547224586007408950614346197791481392593283342301195877987850755691452450156055411407075045657163018920090516484872563453466343389659181639688450501775941204705538217958056462527626716375790589983040000 := by
  exact leaf (c:=47314805123398616764984147800018124800) data643 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1989.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data647 : List Group := [
.fast 5 v1998 env512x5,
.fast 24 v2004 env512x29,
.fast 85 v2006 env512x114,
.fast 215 v2010 env512x329,
.fast 317 v2012 env512x663
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover647 : RangeProof 643 647 94686684600637176453654706358249294270303890860880521399203881547388100664903532547224586007408950614346197791481392593283342301195877987850755691452450156055411407075045657163018920090516484872563453466343389659181639688450501775941204705538217958056462527626716375790589983040000 61262284936612253165514595013787293392886617386989697345284911361160101130192585558054307146793591047481989971088461007854322468873733058139438932369735250967851180377554540184473241298564165712548554392724173109490520878427474649033959444483227018862531255374485495136511719026880000 := by
  exact leaf (c:=94629610246797233529968295600036249600) data647 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v1997.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data653 : List Group := [
.fast 5 v2016 env512x5,
.fast 24 v2017 env512x29,
.fast 85 v2018 env512x114,
.fast 215 v2020 env512x329,
.fast 323 v2021 env512x663
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover653 : RangeProof 647 653 61262284936612253165514595013787293392886617386989697345284911361160101130192585558054307146793591047481989971088461007854322468873733058139438932369735250967851180377554540184473241298564165712548554392724173109490520878427474649033959444483227018862531255374485495136511719026880000 40004272063607801317081030544003102585554961153704272366471047118837546038015758369409462566856214954005739451120765038128872572174547686965053622837437118882006820786543114740461026567962400210294206018448885040497310133613140945819175517247547243317232909759539028324142152524552640000 := by
  exact leaf (c:=189259220493594467059936591200072499200) data653 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2015.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data659 : List Group := [
.fast 5 v2025 env512x5,
.fast 24 v2026 env512x29,
.fast 85 v2027 env512x114,
.fast 215 v2028 env512x329,
.fast 329 v2029 env512x663
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover659 : RangeProof 653 659 40004272063607801317081030544003102585554961153704272366471047118837546038015758369409462566856214954005739451120765038128872572174547686965053622837437118882006820786543114740461026567962400210294206018448885040497310133613140945819175517247547243317232909759539028324142152524552640000 26362815289917541067956399128498044603880719400291115489504420051313942839052384765440835831558245654689782298288584160126927025063026925709970337449871061343242494898331912613963816508287221738583881766157815241687727378051059883294836665866133633346056487531536219665609678513680189760000 := by
  exact leaf (c:=378518440987188934119873182400144998400) data659 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2024.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data661 : List Group := [
.fast 5 v2034 env512x5,
.fast 24 v2035 env512x29,
.fast 85 v2037 env512x114,
.fast 215 v2038 env512x329,
.fast 331 v2039 env512x663
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover661 : RangeProof 659 661 26362815289917541067956399128498044603880719400291115489504420051313942839052384765440835831558245654689782298288584160126927025063026925709970337449871061343242494898331912613963816508287221738583881766157815241687727378051059883294836665866133633346056487531536219665609678513680189760000 17425820906635494645919179823937207483165155523592427338562421653918516216613626329956392484660000377749946099168754129843898763566660797894290393054364771547883289127797394237830082711977853569203945847430315874755587796891750582857887036137514331641743338258345441198967997497542605431360000 := by
  exact leaf (c:=757036881974377868239746364800289996800) data661 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2032.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data673 : List Group := [
.fast 5 v2043 env512x5,
.fast 24 v2044 env512x29,
.fast 85 v2045 env512x114,
.fast 299 v2047 env512x413,
.fast 259 v2049 env512x695
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover673 : RangeProof 661 673 17425820906635494645919179823937207483165155523592427338562421653918516216613626329956392484660000377749946099168754129843898763566660797894290393054364771547883289127797394237830082711977853569203945847430315874755587796891750582857887036137514331641743338258345441198967997497542605431360000 11727577470165687896703608021509740636170149667377703598852509773087161413780970520060652142176180254225713724740571529384943867880362716982857434525587491251725453583007646322059645665161095452074255555320602583710510587308148142263357975320547145194893266647866481926905462315846173455305280000 := by
  exact leaf (c:=1514073763948755736479492729600579993600) data673 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2042.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data677 : List Group := [
.fast 5 v2053 env512x5,
.fast 24 v2054 env512x29,
.fast 85 v2055 env512x114,
.fast 299 v2056 env512x413,
.fast 263 v2057 env512x695
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover677 : RangeProof 673 677 11727577470165687896703608021509740636170149667377703598852509773087161413780970520060652142176180254225713724740571529384943867880362716982857434525587491251725453583007646322059645665161095452074255555320602583710510587308148142263357975320547145194893266647866481926905462315846173455305280000 7939569947302170706068342630562094410687191324814705336423149116380008277129717042081061500253274032110808191649366925393606998555005559397394483173822731577418132075696176560034380115314061621054271010952047949172015667607616292312293349292010417296942741520605608264514997987827859429241674560000 := by
  exact leaf (c:=3028147527897511472958985459201159987200) data677 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2052.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data683 : List Group := [
.fast 8 v2061 env512x8,
.fast 36 v2062 env512x44,
.fast 135 v2064 env512x179,
.fast 503 v2065 env512x695
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover683 : RangeProof 677 683 7939569947302170706068342630562094410687191324814705336423149116380008277129717042081061500253274032110808191649366925393606998555005559397394483173822731577418132075696176560034380115314061621054271010952047949172015667607616292312293349292010417296942741520605608264514997987827859429241674560000 5422726274007382592244678016673910482499351674848443744777010846487545653279596739741365004672986163931681994896517610043833580013068797068420432007720925667376584207700488590503481618759504087180067100480248749284486700976001927649296357566443115013811892458573630444663743625686427990172063724480000 := by
  exact leaf (c:=6056295055795022945917970918402319974400) data683 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2060.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data691 : List Group := [
.fast 8 v2069 env512x8,
.fast 36 v2071 env512x44,
.fast 135 v2073 env512x179,
.fast 511 v2074 env512x695
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover691 : RangeProof 683 691 5422726274007382592244678016673910482499351674848443744777010846487545653279596739741365004672986163931681994896517610043833580013068797068420432007720925667376584207700488590503481618759504087180067100480248749284486700976001927649296357566443115013811892458573630444663743625686427990172063724480000 3747103855339101371241072509521672143407052007320274627640914494922894046416201347161283218229033439276792258473493668540289003789030538774278518517335159636157219687521037616037905798562817324241426366431851885755580310374417332005663783078412192474544017688874378637262646845349321741208896033615680000 := by
  exact leaf (c:=12112590111590045891835941836804639948800) data691 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2068.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data701 : List Group := [
.fast 8 v2078 env512x8,
.fast 36 v2079 env512x44,
.fast 135 v2080 env512x179,
.fast 521 v2082 env512x727
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover701 : RangeProof 691 701 3747103855339101371241072509521672143407052007320274627640914494922894046416201347161283218229033439276792258473493668540289003789030538774278518517335159636157219687521037616037905798562817324241426366431851885755580310374417332005663783078412192474544017688874378637262646845349321741208896033615680000 2626719802592710061239991829174692172528343457131512513976281060940948726537757144360059535978552440933031373189919061646742591656110407680769241480651946904946211000952247368842571964792534944293239882868728171914661797572466549735970311937966946924655356399900939424721115438589874540587436119564591680000 := by
  exact leaf (c:=24225180223180091783671883673609279897600) data701 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2077.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data709 : List Group := [
.fast 8 v2086 env512x8,
.fast 51 v2088 env512x59,
.fast 170 v2089 env512x229,
.fast 479 v2090 env512x727
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover709 : RangeProof 701 709 2626719802592710061239991829174692172528343457131512513976281060940948726537757144360059535978552440933031373189919061646742591656110407680769241480651946904946211000952247368842571964792534944293239882868728171914661797572466549735970311937966946924655356399900939424721115438589874540587436119564591680000 1862344340038231433419154206884856750322595511106242372409183272207132647115269815351282211008793680621519243591652614707540497484182279045665392209782230355606863599675143384509383523037907275503907076953928273887495214478878783762802951164018565369580647687529766052127270845960221049276492208771295501120000 := by
  exact leaf (c:=48450360446360183567343767347218559795200) data709 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2085.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data719 : List Group := [
.fast 8 v2094 env512x8,
.fast 51 v2095 env512x59,
.fast 170 v2096 env512x229,
.fast 489 v2097 env512x727
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover719 : RangeProof 709 719 1862344340038231433419154206884856750322595511106242372409183272207132647115269815351282211008793680621519243591652614707540497484182279045665392209782230355606863599675143384509383523037907275503907076953928273887495214478878783762802951164018565369580647687529766052127270845960221049276492208771295501120000 1339025580487488400628371874750212003481946172485388265762202772716928373275878997237571909715322656366872336142398229974721617691127058633833416998833423625681334928166428093462246753064255331087309188329874428925109059210313845525455321886929348500728485687333901791479507738245398934429797898106561465305280000 := by
  exact leaf (c:=96900720892720367134687534694437119590400) data719 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2093.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data727 : List Group := [
.fast 9 v2101 env512x9,
.fast 50 v2103 env512x59,
.fast 216 v2105 env512x275,
.fast 451 v2106 env512x727
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover727 : RangeProof 719 727 1339025580487488400628371874750212003481946172485388265762202772716928373275878997237571909715322656366872336142398229974721617691127058633833416998833423625681334928166428093462246753064255331087309188329874428925109059210313845525455321886929348500728485687333901791479507738245398934429797898106561465305280000 973471597014404067256826352943404126531374867396877269209121415765206927371564030991714778363039571178716188375523513191622616061449371626796894158151898975870330492776993223947053389477713625700473779915818709828554286045898165697006019011797636360029609094691746602405602125704405025330463071923470185276938560000 := by
  exact leaf (c:=193801441785440734269375069388874239180800) data727 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2100.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data729 : List Group := [
.fast 2 v2115 env512x2
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover729 : RangeProof 727 729 973471597014404067256826352943404126531374867396877269209121415765206927371564030991714778363039571178716188375523513191622616061449371626796894158151898975870330492776993223947053389477713625700473779915818709828554286045898165697006019011797636360029609094691746602405602125704405025330463071923470185276938560000 2920414791043212201770479058830212379594124602190631807627364247295620782114692092975144335089118713536148565126570539574867848184348114880390682474455696927610991478330979671841160168433140877101421339747456129485662858137694497091018057035392909080088827284075239807216806377113215075991389215770410555830815680000 := by
  exact leaf (c:=387602883570881468538750138777748478361600) data729 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2109.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data733 : List Group := [
.fast 8 v2118 env512x8,
.fast 36 v2120 env512x44,
.fast 135 v2121 env512x179,
.fast 553 v2122 env512x759
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover733 : RangeProof 729 733 2920414791043212201770479058830212379594124602190631807627364247295620782114692092975144335089118713536148565126570539574867848184348114880390682474455696927610991478330979671841160168433140877101421339747456129485662858137694497091018057035392909080088827284075239807216806377113215075991389215770410555830815680000 2140664041834674543897761150122545674242493333405733114990857993267690033290069304150780797620324017021996898237776205508378132719127168207326370253776025847938856753616608099459570403461492262915341842034885342912990875014930066367716235806943002355705110399227150778689919074423986650701688295159710937423987893440000 := by
  exact leaf (c:=452203364166028379961875161907373224755200) data733 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2116.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data739 : List Group := [
.fast 8 v2126 env512x8,
.fast 36 v2128 env512x44,
.fast 135 v2129 env512x179,
.fast 559 v2130 env512x759
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover739 : RangeProof 733 739 2140664041834674543897761150122545674242493333405733114990857993267690033290069304150780797620324017021996898237776205508378132719127168207326370253776025847938856753616608099459570403461492262915341842034885342912990875014930066367716235806943002355705110399227150778689919074423986650701688295159710937423987893440000 1581950726915824487940445489940561253265202573386836771978244057024822934601361215767427009441419448579255707797716615870691440079434977305214187617540483101626815140922673385500622528158042782294437621263780268412700256636033319045742298261330878740866076585028864425451850195999326134868547650123026382756327053252160000 := by
  exact leaf (c:=904406728332056759923750323814746449510400) data739 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2125.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data743 : List Group := [
.fast 8 v2134 env512x8,
.fast 36 v2140 env512x44,
.fast 135 v2141 env512x179,
.fast 563 v2142 env512x759
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover743 : RangeProof 739 743 1581950726915824487940445489940561253265202573386836771978244057024822934601361215767427009441419448579255707797716615870691440079434977305214187617540483101626815140922673385500622528158042782294437621263780268412700256636033319045742298261330878740866076585028864425451850195999326134868547650123026382756327053252160000 1175389390098457594539750999025837011176045512026419721579835334369443440408811383315198268014974650294386990893703445591923739979020188137774141399832578944508723649705546325426962538421425787244767152598988739430636290680572756050986527608168842904463494902676446268110724695627499318207330904041408602387951000566354880000 := by
  exact leaf (c:=1808813456664113519847500647629492899020800) data743 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2133.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data751 : List Group := [
.fast 8 v2146 env512x8,
.fast 36 v2147 env512x44,
.fast 135 v2148 env512x179,
.fast 571 v2149 env512x759
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover751 : RangeProof 743 751 1175389390098457594539750999025837011176045512026419721579835334369443440408811383315198268014974650294386990893703445591923739979020188137774141399832578944508723649705546325426962538421425787244767152598988739430636290680572756050986527608168842904463494902676446268110724695627499318207330904041408602387951000566354880000 882717431963941653499353000268403595393210179531841210906456336111452023747017348869713899279245962371084630161171287639534728724244161291468380191274266787326051460928865290395648866354490766220820131601840543312407854301110139794290882233734801021252084671910011147351154246416251987973705508935097860393351201425332514880000 := by
  exact leaf (c:=3617626913328227039695001295258985798041600) data751 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2145.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data757 : List Group := [
.fast 8 v2156 env512x8,
.fast 36 v2157 env512x44,
.fast 135 v2158 env512x179,
.fast 577 v2159 env512x759
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover757 : RangeProof 751 757 882717431963941653499353000268403595393210179531841210906456336111452023747017348869713899279245962371084630161171287639534728724244161291468380191274266787326051460928865290395648866354490766220820131601840543312407854301110139794290882233734801021252084671910011147351154246416251987973705508935097860393351201425332514880000 668217095996703831699010221203181521712660105905603796656187446436369181976492133094373421754389193514911065032006664743127789644252830097641563804794619958005820955923151024829506191830349510029160839622593291287492745705940375824278197850937244373087828096635878438544823764537102754896095070263869080317766859478976713764160000 := by
  exact leaf (c:=7235253826656454079390002590517971596083200) data757 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2152.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data761 : List Group := [
.fast 8 v2163 env512x8,
.fast 51 v2164 env512x59,
.fast 170 v2169 env512x229,
.fast 531 v2173 env512x791
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover761 : RangeProof 757 761 668217095996703831699010221203181521712660105905603796656187446436369181976492133094373421754389193514911065032006664743127789644252830097641563804794619958005820955923151024829506191830349510029160839622593291287492745705940375824278197850937244373087828096635878438544823764537102754896095070263869080317766859478976713764160000 508513210053491615922946778335621138023334340594164489255358646738076947484110513284818173955090176264847320489357071869520247919276403704305230055448705788042429747457517929895254211982895977132191398952793494669781979482220626002275708564563242967919837181539903491732610884812735196475928348470804370121820580063501279174525760000 := by
  exact leaf (c:=14470507653312908158780005181035943192166400) data761 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2162.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data769 : List Group := [
.fast 8 v2177 env512x8,
.fast 51 v2178 env512x59,
.fast 170 v2184 env512x229,
.fast 539 v2190 env512x791
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover769 : RangeProof 761 769 508513210053491615922946778335621138023334340594164489255358646738076947484110513284818173955090176264847320489357071869520247919276403704305230055448705788042429747457517929895254211982895977132191398952793494669781979482220626002275708564563242967919837181539903491732610884812735196475928348470804370121820580063501279174525760000 391046658531135052644746072540092655139944107916912492237370799341581172615280984716025175771464345547667589456315588267661070649923554448610721912640054751004628475794831288089450489014847006414655185794698197401062342221827661395750019886149133842330354792604185785142377770420993366089988899974048560623680026068832483685210309440000 := by
  exact leaf (c:=28941015306625816317560010362071886384332800) data769 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2176.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data773 : List Group := [
.fast 9 v2199 env512x9,
.fast 50 v2200 env512x59,
.fast 170 v2201 env512x229,
.fast 543 v2202 env512x791
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover773 : RangeProof 769 773 391046658531135052644746072540092655139944107916912492237370799341581172615280984716025175771464345547667589456315588267661070649923554448610721912640054751004628475794831288089450489014847006414655185794698197401062342221827661395750019886149133842330354792604185785142377770420993366089988899974048560623680026068832483685210309440000 302279067044567395694388714073491622423176795419773356499487627891042246431612201185487460871341939108347046649731949730902007612390907588776088038470762322526577811789404585693145228008476735958528458619301706591021190537472782258914765371993280460121364254683035611915058016535427871987561419679939537362104660151207509888667569197120000 := by
  exact leaf (c:=57882030613251632635120020724143772768665600) data773 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2193.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data787 : List Group := [
.fast 9 v2207 env512x9,
.fast 50 v2208 env512x59,
.fast 170 v2212 env512x229,
.fast 557 v2213 env512x791
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover787 : RangeProof 773 787 302279067044567395694388714073491622423176795419773356499487627891042246431612201185487460871341939108347046649731949730902007612390907588776088038470762322526577811789404585693145228008476735958528458619301706591021190537472782258914765371993280460121364254683035611915058016535427871987561419679939537362104660151207509888667569197120000 237893625764074540411483917975837906847040137995361631565096763150250247941678802332978631705746106078269125713339044438219879990951644272366781286276489947828416737878261408940505294442671191199361896933390443087133676952991079637765920347758711722115513668435549026577150659013381735254210837288112415903976367539000310282381376958133440000 := by
  exact leaf (c:=115764061226503265270240041448287545537331200) data787 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2205.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data797 : List Group := [
.fast 9 v2217 env512x9,
.fast 50 v2219 env512x59,
.fast 270 v2220 env512x329,
.fast 467 v2224 env512x823
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover797 : RangeProof 787 797 237893625764074540411483917975837906847040137995361631565096763150250247941678802332978631705746106078269125713339044438219879990951644272366781286276489947828416737878261408940505294442671191199361896933390443087133676952991079637765920347758711722115513668435549026577150659013381735254210837288112415903976367539000310282381376958133440000 189601219733967408707952682626742811757090989982303220357382120230749447609518005459383969469479646544380493193531218417261244352788460485076324685162362488419248140088974342925582719670808939385891431855912183140445540531533890471299438517163693242526064393743132574181989075233665242997606037318625595475469164928583247295057957435632351680000 := by
  exact leaf (c:=231528122453006530540480082896575091074662400) data797 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2216.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data809 : List Group := [
.fast 9 v2229 env512x9,
.fast 50 v2230 env512x59,
.fast 270 v2231 env512x329,
.fast 479 v2234 env512x823
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover809 : RangeProof 797 809 189601219733967408707952682626742811757090989982303220357382120230749447609518005459383969469479646544380493193531218417261244352788460485076324685162362488419248140088974342925582719670808939385891431855912183140445540531533890471299438517163693242526064393743132574181989075233665242997606037318625595475469164928583247295057957435632351680000 153387386764779633644733720245034934711486610895683305269122135266676303116100066416641631300809034054403818993566755699564346681405864532426746670296351253131171745331980243426796420213684431963186168371432956160620442290010917391281245760385427833203586094538194252513229161864035181585063284190768106739654554427223847061701887565426572509120000 := by
  exact leaf (c:=463056244906013061080960165793150182149324800) data809 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2227.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data811 : List Group := [
.fast 9 v2238 env512x9,
.fast 80 v2242 env512x89,
.fast 324 v2244 env512x413,
.fast 397 v2246 env512x823
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover811 : RangeProof 809 811 153387386764779633644733720245034934711486610895683305269122135266676303116100066416641631300809034054403818993566755699564346681405864532426746670296351253131171745331980243426796420213684431963186168371432956160620442290010917391281245760385427833203586094538194252513229161864035181585063284190768106739654554427223847061701887565426572509120000 124397170666236282885879047118723332051015641436399160573258051701274481827157153863896362984956126618121497203782638872346685158620156135798091549610340866289380285464235977419131896793298074322143982549232127446263178697198854004329090311672581972728108322670475538788228850271732532265486323478712934565859843640478539967040230815560950304896320000 := by
  exact leaf (c:=926112489812026122161920331586300364298649600) data811 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2237.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data821 : List Group := [
.fast 9 v2250 env512x9,
.fast 80 v2251 env512x89,
.fast 324 v2252 env512x413,
.fast 407 v2253 env512x823
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover821 : RangeProof 811 821 124397170666236282885879047118723332051015641436399160573258051701274481827157153863896362984956126618121497203782638872346685158620156135798091549610340866289380285464235977419131896793298074322143982549232127446263178697198854004329090311672581972728108322670475538788228850271732532265486323478712934565859843640478539967040230815560950304896320000 102130077116979988249306697684471855613883841619283710830644860446746349580096023322258914010648979953477749204305546514196628515227148187490233162230089851223581214366137737461107287267297719018480209672919576633382069710400259137554183145883189799609776932912460417345135886073092408989964271576023319278570931628832881312940029499575540200319878720000 := by
  exact leaf (c:=1852224979624052244323840663172600728597299200) data821 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2249.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data823 : List Group := [
.fast 14 v2258 env512x14,
.fast 100 v2260 env512x114,
.fast 708 v2261 env512x823
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover823 : RangeProof 821 823 102130077116979988249306697684471855613883841619283710830644860446746349580096023322258914010648979953477749204305546514196628515227148187490233162230089851223581214366137737461107287267297719018480209672919576633382069710400259137554183145883189799609776932912460417345135886073092408989964271576023319278570931628832881312940029499575540200319878720000 84053053467274530329179412194320337170226401652670494013620720147672245704419027194219086230764110501712187595143464781183825268031942958304461892515363947557007339423331357930491297420986022752209212560812811569273443371659413270207092729061865205078846415786954923475046834238155052598740595507067191766263876730529461320549644278150669584863260186560000 := by
  exact leaf (c:=3704449959248104488647681326345201457194598400) data823 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2256.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data827 : List Group := [
.fast 14 v2265 env512x14,
.fast 100 v2266 env512x114,
.fast 712 v2267 env512x855
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover827 : RangeProof 823 827 84053053467274530329179412194320337170226401652670494013620720147672245704419027194219086230764110501712187595143464781183825268031942958304461892515363947557007339423331357930491297420986022752209212560812811569273443371659413270207092729061865205078846415786954923475046834238155052598740595507067191766263876730529461320549644278150669584863260186560000 69511875217436036582231373884702918839777234166758498549264335562124947197554535489619184312841919384915979141183645374039023496662416826517789985110205984629645069703095033008516302967155440816077018787792195167789137668362334774461265686934162524600205985855811721713863731914954228499158472484344567590700226056147864512094555818030603746681916174285120000 := by
  exact leaf (c:=7408899918496208977295362652690402914389196800) data827 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2264.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data829 : List Group := [
.fast 14 v2271 env512x14,
.fast 100 v2272 env512x114,
.fast 714 v2274 env512x855
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover829 : RangeProof 827 829 69511875217436036582231373884702918839777234166758498549264335562124947197554535489619184312841919384915979141183645374039023496662416826517789985110205984629645069703095033008516302967155440816077018787792195167789137668362334774461265686934162524600205985855811721713863731914954228499158472484344567590700226056147864512094555818030603746681916174285120000 57625344555254474326669808950418719718175327124242795297340134181001581226772709920894303795345951170095346708041242015078350478733143549183247897656360761257975762783865782364060015159771860436527848575079729794097195127072375528028389254468420732893570762274467917300793033757497055425802373689521646532690487400546579680526386773147370505999308508482364480000 := by
  exact leaf (c:=14817799836992417954590725305380805828778393600) data829 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2270.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data839 : List Group := [
.fast 14 v2278 env512x14,
.fast 105 v2280 env512x119,
.fast 719 v2283 env512x855
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover839 : RangeProof 829 839 57625344555254474326669808950418719718175327124242795297340134181001581226772709920894303795345951170095346708041242015078350478733143549183247897656360761257975762783865782364060015159771860436527848575079729794097195127072375528028389254468420732893570762274467917300793033757497055425802373689521646532690487400546579680526386773147370505999308508482364480000 48347664081858503960075969709401305843549099457239705254468372577860326649262303623630320884295253031709995888046602050650736051657107437764744986133686678695441664975663391403446352719048590906246864954491893297247546711613723068015818584499004994897705869548278582615365355322540029502248191525508661440927318929058580351961638502670643854533419838616703798720000 := by
  exact leaf (c:=29635599673984835909181450610761611657556787200) data839 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2277.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data841 : List Group := [
.fast 14 v2287 env512x14,
.fast 14 v2288 env512x29
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover841 : RangeProof 839 841 48347664081858503960075969709401305843549099457239705254468372577860326649262303623630320884295253031709995888046602050650736051657107437764744986133686678695441664975663391403446352719048590906246864954491893297247546711613723068015818584499004994897705869548278582615365355322540029502248191525508661440927318929058580351961638502670643854533419838616703798720000 1402082258373896614842203121572637869462923884259951452379582804757949472828606805085279305644562337919589880753351459468871345498056115695177604597876913682167808284294238350699944228852409136281159083680264905620178854636797968972458738950471144852033470216900078895845595304353660855565197554239751181786892248942698830206887516577448671781469175319884410162880000 := by
  exact leaf (c:=59271199347969671818362901221523223315113574400) data841 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2286.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data853 : List Group := [
.fast 9 v2292 env512x9,
.fast 50 v2293 env512x59,
.fast 170 v2295 env512x229,
.fast 623 v2296 env512x855
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover853 : RangeProof 841 853 1402082258373896614842203121572637869462923884259951452379582804757949472828606805085279305644562337919589880753351459468871345498056115695177604597876913682167808284294238350699944228852409136281159083680264905620178854636797968972458738950471144852033470216900078895845595304353660855565197554239751181786892248942698830206887516577448671781469175319884410162880000 1195976166392933812460399262701460102651874073273738588879784132458530900322801604737743247714811674245410168282608794926947257709841866687986496721989007370889140466502985313147052427211104993247828698379265964494012563005188667533507304324751886558784550095015767298156292794613672709797113513766507758064219088348122102166475051640563717029593206547861401868936640000 := by
  exact leaf (c:=88906799021954507727544351832284834972670361600) data853 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2290.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data857 : List Group := [
.fast 9 v2300 env512x9,
.fast 50 v2301 env512x59,
.fast 170 v2302 env512x229,
.fast 627 v2303 env512x887
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover857 : RangeProof 853 857 1195976166392933812460399262701460102651874073273738588879784132458530900322801604737743247714811674245410168282608794926947257709841866687986496721989007370889140466502985313147052427211104993247828698379265964494012563005188667533507304324751886558784550095015767298156292794613672709797113513766507758064219088348122102166475051640563717029593206547861401868936640000 1024951574598744277278562168135151307972656080795593970669975001516960981576640975260245963291593604828316514218195737252393799857334479751604427690744579316851993379793058413367023930119916979213389194511030931571368766495446688076215759806312366780878359431428512574519942924983917512296126281297897148661035758714340641556669119255963105494361378011517221401678700480000 := by
  exact leaf (c:=177813598043909015455088703664569669945340723200) data857 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2299.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data859 : List Group := [
.fast 9 v2307 env512x9,
.fast 50 v2308 env512x59,
.fast 170 v2309 env512x229,
.fast 629 v2311 env512x887
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover859 : RangeProof 857 859 1024951574598744277278562168135151307972656080795593970669975001516960981576640975260245963291593604828316514218195737252393799857334479751604427690744579316851993379793058413367023930119916979213389194511030931571368766495446688076215759806312366780878359431428512574519942924983917512296126281297897148661035758714340641556669119255963105494361378011517221401678700480000 880433402580321334182284902428094973548511573403415220805508526303069483174334597748551282467478906547523885713430138299806274077450318106628203386349593633175862313242237177082273555973008685144301318084975570219805770419588705057469337673622323064774510751597092301512630972561185143062372475634893650699829716735618611097178773440872307619656423711893293184042003712320000 := by
  exact leaf (c:=355627196087818030910177407329139339890681446400) data859 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2306.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data863 : List Group := [
.fast 9 v2315 env512x9,
.fast 50 v2316 env512x59,
.fast 170 v2318 env512x229,
.fast 633 v2319 env512x887
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover863 : RangeProof 859 863 880433402580321334182284902428094973548511573403415220805508526303069483174334597748551282467478906547523885713430138299806274077450318106628203386349593633175862313242237177082273555973008685144301318084975570219805770419588705057469337673622323064774510751597092301512630972561185143062372475634893650699829716735618611097178773440872307619656423711893293184042003712320000 759814026426817311399311870795445962172365487847147335555153858199548963979450757856999756769434296350513113370690209352732814528839624526020139522419699305430769176328050683822002078804706495279532037507333917099692379872105052464596038412336064804900402778628290656205400529320302778462827446472913220553953045542838861376865281479472801475763493663363912017828249203732160000 := by
  exact leaf (c:=711254392175636061820354814658278679781362892800) data863 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2314.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data877 : List Group := [
.fast 9 v2323 env512x9,
.fast 50 v2324 env512x59,
.fast 170 v2326 env512x229,
.fast 647 v2327 env512x887
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover877 : RangeProof 863 877 759814026426817311399311870795445962172365487847147335555153858199548963979450757856999756769434296350513113370690209352732814528839624526020139522419699305430769176328050683822002078804706495279532037507333917099692379872105052464596038412336064804900402778628290656205400529320302778462827446472913220553953045542838861376865281479472801475763493663363912017828249203732160000 666356901176318782097196510687606108825164532841948213281869933641004441409978314640588786686793877899400000426095313602346678341792350709319662361162076290862784567639700449711895823111727596360149596893931845296430217147836131011450725687618728833897653236857010905492136264213905536711899670556744894425816820941069681427510851857497646894244583942770150839635374551673104320000 := by
  exact leaf (c:=1422508784351272123640709629316557359562725785600) data877 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2322.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data881 : List Group := [
.fast 9 v2331 env512x9,
.fast 50 v2336 env512x59,
.fast 170 v2338 env512x229,
.fast 651 v2345 env512x887
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover881 : RangeProof 877 881 666356901176318782097196510687606108825164532841948213281869933641004441409978314640588786686793877899400000426095313602346678341792350709319662361162076290862784567639700449711895823111727596360149596893931845296430217147836131011450725687618728833897653236857010905492136264213905536711899670556744894425816820941069681427510851857497646894244583942770150839635374551673104320000 587060429936336847027630125915780981874969953433756375901327411537724912882190895198358721071065406429371400375389971283667423619119060974910622540183789212250113204090576096196180220161432012393291794863553955706155021307243631421088089330792100102663832501671026607738572048772450777843183609760492251989144619249082389337637060486455426913829478453580502889718764980024004905920000 := by
  exact leaf (c:=2845017568702544247281419258633114719125451571200) data881 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2330.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data883 : List Group := [
.fast 9 v2349 env512x9,
.fast 50 v2350 env512x59,
.fast 270 v2351 env512x329,
.fast 553 v2352 env512x887
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover883 : RangeProof 881 883 587060429936336847027630125915780981874969953433756375901327411537724912882190895198358721071065406429371400375389971283667423619119060974910622540183789212250113204090576096196180220161432012393291794863553955706155021307243631421088089330792100102663832501671026607738572048772450777843183609760492251989144619249082389337637060486455426913829478453580502889718764980024004905920000 518374359633785435925397401183634606995598468882006879920872104387811098074974560460150750705750753877134946531469344643478335055682130840846079702982285874416849959211978692941227134402544466943276654864518142888534883814296126544820782879089424390652164098975516494633159119066074036835531127418514658506414698796939749785133524409540141964911429474511584051621669477361196331927360000 := by
  exact leaf (c:=5690035137405088494562838517266229438250903142400) data883 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2348.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data887 : List Group := [
.fast 9 v2357 env512x9,
.fast 50 v2358 env512x59,
.fast 270 v2359 env512x329,
.fast 557 v2360 env512x887
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover887 : RangeProof 883 887 518374359633785435925397401183634606995598468882006879920872104387811098074974560460150750705750753877134946531469344643478335055682130840846079702982285874416849959211978692941227134402544466943276654864518142888534883814296126544820782879089424390652164098975516494633159119066074036835531127418514658506414698796939749785133524409540141964911429474511584051621669477361196331927360000 459798056995167681665827494849883896405095841898340102489813556591988443992502435128153715876000918689018697573413308698765283194390050055830472696545287570607745913821025100638868468215056942178686392864827592742130441943280664245256034413752319434508469555791283130739612138611607670673116110020222502095189837832885558059413436151262105922876437943891775053788420826419381146419568320000 := by
  exact leaf (c:=11380070274810176989125677034532458876501806284800) data887 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2355.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data907 : List Group := [
.fast 9 v2364 env512x9,
.fast 50 v2365 env512x59,
.fast 270 v2366 env512x329,
.fast 577 v2367 env512x919
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover907 : RangeProof 887 907 459798056995167681665827494849883896405095841898340102489813556591988443992502435128153715876000918689018697573413308698765283194390050055830472696545287570607745913821025100638868468215056942178686392864827592742130441943280664245256034413752319434508469555791283130739612138611607670673116110020222502095189837832885558059413436151262105922876437943891775053788420826419381146419568320000 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 := by
  exact leaf (c:=22760140549620353978251354069064917753003612569600) data907 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2363.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data911 : List Group := [
.fast 11 v2376 env512x11,
.fast 78 v2379 env512x89,
.fast 255 v2380 env512x344,
.fast 566 v2385 env512x919
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover911 : RangeProof 907 911 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 379920559139796166503794944962077516269913376956234764864975676100158435536792934590385467892874411091606302374867228471689681902011027389981435488283350577979056470434295157080582321311332605012578456637171148848189315177568117410577420347292025245387354699150554051418134499055583351300770360039179388363707173635043180256657955782756399095636574514965064216119134995191326995520121652744640000 := by
  exact leaf (c:=45520281099240707956502708138129835506007225139200) data911 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2370.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data919 : List Group := [
.fast 11 v2389 env512x11,
.fast 78 v2390 env512x89,
.fast 324 v2394 env512x413,
.fast 505 v2396 env512x919
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover919 : RangeProof 911 919 379920559139796166503794944962077516269913376956234764864975676100158435536792934590385467892874411091606302374867228471689681902011027389981435488283350577979056470434295157080582321311332605012578456637171148848189315177568117410577420347292025245387354699150554051418134499055583351300770360039179388363707173635043180256657955782756399095636574514965064216119134995191326995520121652744640000 349146993849472677016987554420149237452050393422779748910912646336045602258312706888564244993551583793186191882502982965482817667948134171392939213732399181162752896329117249357055153285114664006559601649560285791485980648185099900320649299161371200510978968519359173253265604632081099845407960876005857906246892570604682655868661364353130768890011979252894014613485060580829508882991798872324160000 := by
  exact leaf (c:=91040562198481415913005416276259671012014450278400) data919 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2388.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data929 : List Group := [
.fast 14 v2402 env512x14,
.fast 75 v2403 env512x89,
.fast 324 v2404 env512x413,
.fast 515 v2407 env512x955
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover929 : RangeProof 919 929 349146993849472677016987554420149237452050393422779748910912646336045602258312706888564244993551583793186191882502982965482817667948134171392939213732399181162752896329117249357055153285114664006559601649560285791485980648185099900320649299161371200510978968519359173253265604632081099845407960876005857906246892570604682655868661364353130768890011979252894014613485060580829508882991798872324160000 324357557286160116948781438056318641592954815489762386738237848446186364497972504699476183599009421343869972258845271174933537613523816645224040529557398839300197440689749924652704237401871522862093869932441505500290476022163957807397883198920913845274699461754484671952283746703203341756383995653809441994903363198091750187301986407484058484298821128725938539575927621279590613752299381152389144640000 := by
  exact leaf (c:=182081124396962831826010832552519342024028900556800) data929 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2399.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data937 : List Group := [
.fast 14 v2411 env512x14,
.fast 100 v2413 env512x114,
.fast 809 v2414 env512x923,
.fast 13 v2415 env512x955
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover937 : RangeProof 929 937 324357557286160116948781438056318641592954815489762386738237848446186364497972504699476183599009421343869972258845271174933537613523816645224040529557398839300197440689749924652704237401871522862093869932441505500290476022163957807397883198920913845274699461754484671952283746703203341756383995653809441994903363198091750187301986407484058484298821128725938539575927621279590613752299381152389144640000 303923031177132029581008207458770567172598662113907356373728863994076623534600236903409184032271827799206164006538019090912724743871816196574925976195282712424285001926295679399583870445553616921781956126697690653772176032767628465531816557388896273022393395663952137619289870660901531225731803927619447149224451316611969925501961263812562799787995397616204411582644181138976405085904520139788628527680000 := by
  exact leaf (c:=364162248793925663652021665105038684048057801113600) data937 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2410.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data941 : List Group := [
.fast 14 v2415 env512x14,
.fast 100 v2419 env512x114,
.fast 809 v2422 env512x923,
.fast 17 v2423 env512x955
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover941 : RangeProof 937 941 303923031177132029581008207458770567172598662113907356373728863994076623534600236903409184032271827799206164006538019090912724743871816196574925976195282712424285001926295679399583870445553616921781956126697690653772176032767628465531816557388896273022393395663952137619289870660901531225731803927619447149224451316611969925501961263812562799787995397616204411582644181138976405085904520139788628527680000 285991572337681239835728723218703103709415341049186822347678861018426102746058822926108042174367789959053000330152275964548873983983379040977005343599761032391252186812644234315008422089265953523396820715222526905199617646834338386065439380502951392914072185319778961499751768291908340883413627495889899767420208688931863699897345549247621594600503669156848351299268174451776797185836153451541099444546880000 := by
  exact leaf (c:=728324497587851327304043330210077368096115602227200) data941 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2418.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data947 : List Group := [
.fast 14 v2430 env512x14,
.fast 105 v2432 env512x119,
.fast 827 v2434 env512x955
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover947 : RangeProof 941 947 285991572337681239835728723218703103709415341049186822347678861018426102746058822926108042174367789959053000330152275964548873983983379040977005343599761032391252186812644234315008422089265953523396820715222526905199617646834338386065439380502951392914072185319778961499751768291908340883413627495889899767420208688931863699897345549247621594600503669156848351299268174451776797185836153451541099444546880000 270834019003784134124435100888111839212816327973579920763251881384449519300517705311024315939126297091223191312654205338427783662832259951805224060388973697674515820911574089896312975718534857986656789217315732979224037911552118451603971093336294969089626359497830676540264924572437198816592705238607735079746937628418474923802786235137497650086676974691535388680406961205832626934986837318609421173985895360000 := by
  exact leaf (c:=1456648995175702654608086660420154736192231204454400) data947 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2426.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data953 : List Group := [
.fast 14 v2438 env512x14,
.fast 105 v2439 env512x119,
.fast 833 v2440 env512x955
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover953 : RangeProof 947 953 270834019003784134124435100888111839212816327973579920763251881384449519300517705311024315939126297091223191312654205338427783662832259951805224060388973697674515820911574089896312975718534857986656789217315732979224037911552118451603971093336294969089626359497830676540264924572437198816592705238607735079746937628418474923802786235137497650086676974691535388680406961205832626934986837318609421173985895360000 258104820110606279820586651146370582769813960558821664487379042959380391893393373161406173089987361127935701320959457687521677830679143734070378529550691933883813577328730107671186265859763719661283920124101893529200508129709168884378584451949489105542413920601432634742872473117532650472212848092393171530998831559882806602384055282086035260532603156881033225412427834029158493469042455964634778378808558278080000 := by
  exact leaf (c:=2913297990351405309216173320840309472384462408908800) data953 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2437.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data961 : List Group := [
.fast 14 v2444 env512x14,
.fast 16 v2446 env512x39
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover961 : RangeProof 953 961 258104820110606279820586651146370582769813960558821664487379042959380391893393373161406173089987361127935701320959457687521677830679143734070378529550691933883813577328730107671186265859763719661283920124101893529200508129709168884378584451949489105542413920601432634742872473117532650472212848092393171530998831559882806602384055282086035260532603156881033225412427834029158493469042455964634778378808558278080000 8001249423428794674438186185537488065864232777323471599108750331740792148695194568003591365789608194966006740949743188313172012751053455756181734416071449950398220897190633337806774241652675309499801523847158699405215752020984235415736118010434162271814831538644411677029046666643512164638598290864188317460963778356367004673905713744667093076510697863312029987785262854903913297540316134903678129743065306620480000 := by
  exact leaf (c:=5826595980702810618432346641680618944768924817817600) data961 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2443.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data967 : List Group := [
.fast 9 v2449 env512x9,
.fast 50 v2450 env512x59,
.fast 170 v2452 env512x229,
.fast 737 v2454 env512x987
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover967 : RangeProof 961 967 8001249423428794674438186185537488065864232777323471599108750331740792148695194568003591365789608194966006740949743188313172012751053455756181734416071449950398220897190633337806774241652675309499801523847158699405215752020984235415736118010434162271814831538644411677029046666643512164638598290864188317460963778356367004673905713744667093076510697863312029987785262854903913297540316134903678129743065306620480000 7737208192455644450181726041414750959690713095671797036338161570793346007788253147259472850718551124532128518498401663098837336330268691716227737180341092102035079607583342437659150691678137024286308073560202462324843632204291755647016826116089834916844942097869146091687088126644276263205524547265670102984751973670606893519666825191093079004985844833822732998188349180692084158721485702451856751461544151502004160000 := by
  exact leaf (c:=8739893971054215927648519962520928417153387226726400) data967 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2448.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data971 : List Group := [
.fast 9 v2458 env512x9,
.fast 50 v2459 env512x59,
.fast 170 v2460 env512x229,
.fast 741 v2461 env512x987
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover971 : RangeProof 967 971 7737208192455644450181726041414750959690713095671797036338161570793346007788253147259472850718551124532128518498401663098837336330268691716227737180341092102035079607583342437659150691678137024286308073560202462324843632204291755647016826116089834916844942097869146091687088126644276263205524547265670102984751973670606893519666825191093079004985844833822732998188349180692084158721485702451856751461544151502004160000 7512829154874430761126455986213723181859682415897314922284354885240338973562393805988948138047713141920696791461948014868971053576690899656457132802111200431076062298963425506967035321619471050582005139426956590917423166870367294733253338158723229704256438777030940855028162570971592251572564335394965669998194166434159293607596487260551379713841255333641873741240887054452013718118562617080752905669159371108446039360000 := by
  exact leaf (c:=17479787942108431855297039925041856834306774453452800) data971 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2457.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data977 : List Group := [
.fast 9 v2465 env512x9,
.fast 50 v2467 env512x59,
.fast 170 v2468 env512x229,
.fast 747 v2469 env512x987
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover977 : RangeProof 971 977 7512829154874430761126455986213723181859682415897314922284354885240338973562393805988948138047713141920696791461948014868971053576690899656457132802111200431076062298963425506967035321619471050582005139426956590917423166870367294733253338158723229704256438777030940855028162570971592251572564335394965669998194166434159293607596487260551379713841255333641873741240887054452013718118562617080752905669159371108446039360000 7340034084312318853620547498530807548676909720331676679071814722879811177170458748451202330872615739656520765258323210526984719344427008964358618747662642821161312866087266720306793509222223216418619021220136589326322434032348846954388511381072595421058540685159229215362514831839245629786395355680881459588235700606173629854621768053558697980422906460968110645192346652199617402601835676887895588838768705572951780454720000 := by
  exact leaf (c:=34959575884216863710594079850083713668613548906905600) data977 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2464.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data983 : List Group := [
.fast 9 v2473 env512x9,
.fast 50 v2474 env512x59,
.fast 170 v2475 env512x229,
.fast 753 v2476 env512x987
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover983 : RangeProof 977 983 7340034084312318853620547498530807548676909720331676679071814722879811177170458748451202330872615739656520765258323210526984719344427008964358618747662642821161312866087266720306793509222223216418619021220136589326322434032348846954388511381072595421058540685159229215362514831839245629786395355680881459588235700606173629854621768053558697980422906460968110645192346652199617402601835676887895588838768705572951780454720000 7215253504879009433108998191055783820349402255086038175527593872590854387158560949727531891247781272082359912248931715948025979115571749811964522228952377893201570547363783186061578019565445421739502497859394267307774952653798916556163906687594361298900545493511522318701352079697978454080026634634306474775235693695868678147093197996648200114755717051131652764224076759112223906757604470380801363828509637578211600186989760000 := by
  exact leaf (c:=69919151768433727421188159700167427337227097813811200) data983 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2472.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data991 : List Group := [
.fast 9 v2480 env512x9,
.fast 50 v2481 env512x59,
.fast 170 v2482 env512x229,
.fast 761 v2483 env512x1019
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover991 : RangeProof 983 991 7215253504879009433108998191055783820349402255086038175527593872590854387158560949727531891247781272082359912248931715948025979115571749811964522228952377893201570547363783186061578019565445421739502497859394267307774952653798916556163906687594361298900545493511522318701352079697978454080026634634306474775235693695868678147093197996648200114755717051131652764224076759112223906757604470380801363828509637578211600186989760000 7150316223335098348211017207336281765966257634790263831947845527737536697674133901179984104226551240633618673038691330504493745303531604063656841528891806492162756412437509137387023817389356412943846975378659718902004978079914726307158431527406012047210440584069918617833039910980696647993306394922597716502258572452605860043769359214678366313722915597671467889346060068280213891596786030147374151554053050840007695785306852160000 := by
  exact leaf (c:=139838303536867454842376319400334854674454195627622400) data991 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2479.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data997 : List Group := [
.fast 9 v2493 env512x9,
.fast 50 v2494 env512x59,
.fast 170 v2495 env512x229,
.fast 767 v2496 env512x1019
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover997 : RangeProof 991 997 7150316223335098348211017207336281765966257634790263831947845527737536697674133901179984104226551240633618673038691330504493745303531604063656841528891806492162756412437509137387023817389356412943846975378659718902004978079914726307158431527406012047210440584069918617833039910980696647993306394922597716502258572452605860043769359214678366313722915597671467889346060068280213891596786030147374151554053050840007695785306852160000 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000 := by
  exact leaf (c:=279676607073734909684752638800669709348908391255244800) data997 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2486.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data1009 : List Group := [
.fast 9 v2500 env512x9,
.fast 50 v2501 env512x59,
.fast 216 v2504 env512x275,
.fast 733 v2505 env512x1019
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover1009 : RangeProof 997 1009 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000 7193025062137078890644881613115701376954374091642866077816070009074713004369341502971732149281096431193923277372751433821597086444229598334729063843343877252340444556488998379464636510650623038798360573362596453403006653813986056967391088838919208157168428545678568241737356658368984349071770414019470392662926562905865274845810793597267640195714782572536359567049124085068051609171293633105444417361285409712675061752232489987951680000 := by
  exact leaf (c:=559353214147469819369505277601339418697816782510489600) data1009 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2499.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data1013 : List Group := [
.fast 11 v2510 env512x11,
.fast 78 v2512 env512x89,
.fast 255 v2515 env512x344,
.fast 668 v2516 env512x1019
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover1013 : RangeProof 1009 1013 7193025062137078890644881613115701376954374091642866077816070009074713004369341502971732149281096431193923277372751433821597086444229598334729063843343877252340444556488998379464636510650623038798360573362596453403006653813986056967391088838919208157168428545678568241737356658368984349071770414019470392662926562905865274845810793597267640195714782572536359567049124085068051609171293633105444417361285409712675061752232489987951680000 7286534387944860916223265074086205494854780954834223336827678919192684273426142942510364667221750684799444279978597202461277848568004583113080541673307347656620870335723355358397676785289081138302739260816310207297245740313567875707967172993825157863211618116772389628879942294927781145609703429401723507767544608223641523418806333914032119518259074745979332241420762698173936280090520450335815194786982120038939837555011512357795051840000 := by
  exact leaf (c:=1118706428294939638739010555202678837395633565020979200) data1013 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2508.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data1019 : List Group := [
.fast 11 v2520 env512x11,
.fast 78 v2521 env512x89,
.fast 255 v2522 env512x344,
.fast 674 v2523 env512x1019
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover1019 : RangeProof 1013 1019 7286534387944860916223265074086205494854780954834223336827678919192684273426142942510364667221750684799444279978597202461277848568004583113080541673307347656620870335723355358397676785289081138302739260816310207297245740313567875707967172993825157863211618116772389628879942294927781145609703429401723507767544608223641523418806333914032119518259074745979332241420762698173936280090520450335815194786982120038939837555011512357795051840000 7424978541315813273631507110493843399257021792976073580227404818657345274621239658418061595898963947810633721298190549308042127690796670192229071965100187262096666872102099110207232644209573679930491306771820101235893409379525665346418549280707835862612638860991065031828661198531408987376287794560356254415127955779890712363763654258398729789105997166152939554007757189439241069412240338892195683487934780319679694468556731092593157824960000 := by
  exact leaf (c:=2237412856589879277478021110405357674791267130041958400) data1019 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2519.sound (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def data1021 : List Group := [
.fast 14 v2528 env512x14,
.fast 75 v2529 env512x89,
.fast 255 v2530 env512x344,
.fast 676 v2531 env512x1020
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover1021 : RangeProof 1019 1021 7424978541315813273631507110493843399257021792976073580227404818657345274621239658418061595898963947810633721298190549308042127690796670192229071965100187262096666872102099110207232644209573679930491306771820101235893409379525665346418549280707835862612638860991065031828661198531408987376287794560356254415127955779890712363763654258398729789105997166152939554007757189439241069412240338892195683487934780319679694468556731092593157824960000 7580903090683445352377768759814214110641419250628571125412180319849149525388285691244840889412842190714657029445452550843511012372303400266265882476367291194600696876416243191521584529737974727209031624214028323361847170976495704318693338815602700415727504277071877397497063083700568576111189838246123735757845642851268417323402690997825103114677223106642151284641920090417465131869897386008931792841181410706392968052396422445537614139284160000 := by
  exact leaf (c:=4474825713179758554956042220810715349582534260083916800) data1021 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v2526.sound (by decide +kernel)

end OMA.LowellFinite

namespace OMA.LowellFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finiteClassification : OMA.R_oeis_a095849_R1.H1 :=
  to_H1 (combine (combine (combine (combine (combine (combine (combine cover2 (combine cover3 cover4)) (combine cover5 (combine cover7 cover8))) (combine (combine cover9 (combine cover11 cover13)) (combine cover16 (combine cover17 cover19)))) (combine (combine (combine cover23 (combine cover25 cover27)) (combine cover29 (combine cover31 cover32))) (combine (combine cover37 (combine cover41 cover43)) (combine cover47 (combine cover49 cover53))))) (combine (combine (combine (combine cover59 (combine cover61 cover64)) (combine cover67 (combine cover71 cover73))) (combine (combine cover79 (combine cover81 cover83)) (combine cover89 (combine cover97 cover101)))) (combine (combine (combine cover103 (combine cover107 cover109)) (combine cover113 (combine cover121 cover125))) (combine (combine cover127 (combine cover128 cover131)) (combine (combine cover137 cover139) (combine cover149 cover151)))))) (combine (combine (combine (combine (combine cover157 (combine cover163 cover167)) (combine cover169 (combine cover173 cover179))) (combine (combine cover181 (combine cover191 cover193)) (combine cover197 (combine cover199 cover211)))) (combine (combine (combine cover223 (combine cover227 cover229)) (combine cover233 (combine cover239 cover241))) (combine (combine cover243 (combine cover251 cover256)) (combine cover257 (combine cover263 cover269))))) (combine (combine (combine (combine cover271 (combine cover277 cover281)) (combine cover283 (combine cover289 cover293))) (combine (combine cover307 (combine cover311 cover313)) (combine cover317 (combine cover331 cover337)))) (combine (combine (combine cover343 (combine cover347 cover349)) (combine cover353 (combine cover359 cover361))) (combine (combine cover367 (combine cover373 cover379)) (combine (combine cover383 cover389) (combine cover397 cover401))))))) (combine (combine (combine (combine (combine (combine cover409 (combine cover419 cover421)) (combine cover431 (combine cover433 cover439))) (combine (combine cover443 (combine cover449 cover457)) (combine cover461 (combine cover463 cover467)))) (combine (combine (combine cover479 (combine cover487 cover491)) (combine cover499 (combine cover503 cover509))) (combine (combine cover512 (combine cover521 cover523)) (combine cover529 (combine cover541 cover547))))) (combine (combine (combine (combine cover557 (combine cover563 cover569)) (combine cover571 (combine cover577 cover587))) (combine (combine cover593 (combine cover599 cover601)) (combine cover607 (combine cover613 cover617)))) (combine (combine (combine cover619 (combine cover625 cover631)) (combine cover641 (combine cover643 cover647))) (combine (combine cover653 (combine cover659 cover661)) (combine (combine cover673 cover677) (combine cover683 cover691)))))) (combine (combine (combine (combine (combine cover701 (combine cover709 cover719)) (combine cover727 (combine cover729 cover733))) (combine (combine cover739 (combine cover743 cover751)) (combine cover757 (combine cover761 cover769)))) (combine (combine (combine cover773 (combine cover787 cover797)) (combine cover809 (combine cover811 cover821))) (combine (combine cover823 (combine cover827 cover829)) (combine (combine cover839 cover841) (combine cover853 cover857))))) (combine (combine (combine (combine cover859 (combine cover863 cover877)) (combine cover881 (combine cover883 cover887))) (combine (combine cover907 (combine cover911 cover919)) (combine cover929 (combine cover937 cover941)))) (combine (combine (combine cover947 (combine cover953 cover961)) (combine cover967 (combine cover971 cover977))) (combine (combine cover983 (combine cover991 cover997)) (combine (combine cover1009 cover1013) (combine cover1019 cover1021))))))))
end OMA.LowellFinite

namespace OMA.LowellFinite
open OMA.R_oeis_a095849_R1 OMA.S_oeis_a095849

theorem intersection_in_list {n : ℕ} (hh : A002182 n) (hd : A095848 n) : n∈listed := by
  obtain ⟨j,s,hj,hs,hsj,he,hnext⟩ := cutoff hh.1 hh hd
  by_contra hnot
  obtain ⟨m,hm,hmn,hbad⟩ := finiteClassification j s hj hs hsj (he ▸ hnext) (he ▸ hnot)
  rw [← he] at hmn hbad
  rcases hbad with h|⟨d,hd',hfirst⟩
  · exact (hh.2 m hm hmn).not_ge h
  · exact deep_no_loss hm hmn hd' hfirst hd

theorem universal_in_list {n : ℕ} (h : A095849 n) : n∈listed := by
  apply intersection_in_list
  · refine ⟨(h 0).1,fun m hm hmn => ?_⟩
    have hh := (h 0).2 m hm hmn
    simpa [sigmaR] using hh
  · exact ⟨0,fun k _ => h k⟩

theorem universal_finite : Set.Finite {n : ℕ | A095849 n} :=
  listed.finite_toSet.subset (fun _ hn => universal_in_list hn)

theorem universal_card_le : Set.ncard {n : ℕ | A095849 n} ≤ 74 := by
  have h := Set.ncard_le_ncard (s:={n : ℕ | A095849 n}) (t:={n : ℕ | n∈listed})
    (fun _ hn => universal_in_list hn) listed.finite_toSet
  have he : ({n : ℕ | n∈listed} : Set ℕ) = (listed.toFinset : Set ℕ) := by ext; simp
  rw [he,Set.ncard_coe_finset] at h
  exact h.trans (by decide +kernel)

theorem universal_size_le {n : ℕ} (h : A095849 n) : n ≤ 35468006523084668025340848000 := by
  have hh : listed.all (fun k => decide (k ≤ 35468006523084668025340848000)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh n (universal_in_list h))

end OMA.LowellFinite



theorem OMA.solution : OMA.R_oeis_a095849_R1.H1 := OMA.LowellFinite.finiteClassification

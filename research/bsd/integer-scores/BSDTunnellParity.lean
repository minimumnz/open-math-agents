import BSDPrimeDescent
import FormalConjectures.Wikipedia.CongruentNumber

/-! Binary representations and the parity of the signed ternary representation
count in Tunnell's criterion for prime congruent-number twists. -/

namespace BSDTunnellParity

/-- Positive-definiteness and the splitting of -2 give an integral representation
by x²+2y². Pigeonhole produces a representation of p or of 2p. -/
theorem exists_binary {p : ℕ} (hp : p.Prime) (h8 : p%8=3) :
    ∃ a b : ℕ, a^2+2*b^2=p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr (Or.inr h8)
  let F (v : Fin (p.sqrt+1) × Fin (p.sqrt+1)) : ZMod p := (v.1.val:ZMod p)+r*v.2.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fin] using Nat.lt_succ_sqrt p)
  let x : ℤ := (v.1.val:ℤ)-w.1.val
  let y : ℤ := (v.2.val:ℤ)-w.2.val
  have hx (u v : Fin (p.sqrt+1)) : ((u.val:ℤ)-v.val).natAbs ≤ p.sqrt := by
    have hu := u.isLt
    have hv := v.isLt
    omega
  have hlin : (x:ZMod p) = -r*(y:ZMod p) := by
    dsimp [F] at he
    dsimp only [x,y]
    push_cast
    linear_combination he
  have hnorm : ((x^2+2*y^2:ℤ):ZMod p)=0 := by
    push_cast
    rw [hlin]
    linear_combination -(y:ZMod p)^2 * hr
  have hd : p ∣ x.natAbs^2+2*y.natAbs^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact_mod_cast (show (((x.natAbs^2+2*y.natAbs^2:ℕ):ℤ):ZMod p)=0 by
      rw [show ((x.natAbs^2+2*y.natAbs^2:ℕ):ℤ)=x^2+2*y^2 by push_cast; simp]
      exact hnorm)
  have hpos : 0 < x.natAbs^2+2*y.natAbs^2 := by
    by_contra! hh
    have hx0 : x.natAbs=0 := by nlinarith only [hh,sq_nonneg (y.natAbs:ℤ)]
    have hy0 : y.natAbs=0 := by nlinarith only [hh,sq_nonneg (x.natAbs:ℤ)]
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · simp [x] at hx0
      omega
    · simp [y] at hy0
      omega
  have hs : p.sqrt^2 < p := lt_of_le_of_ne (Nat.sqrt_le' p) (fun h ↦
    hp.prime.not_isSquare ⟨p.sqrt,by simpa [pow_two] using h.symm⟩)
  have hsmall : x.natAbs^2+2*y.natAbs^2 < 3*p := by
    have hx2 := Nat.pow_le_pow_left (hx v.1 w.1) 2
    have hy2 := Nat.pow_le_pow_left (hx v.2 w.2) 2
    dsimp only [x,y]
    omega
  obtain ⟨k,hk⟩ := hd
  have hk1 : 0 < k := by
    by_contra! h
    have hk0 : k=0 := by omega
    rw [hk,hk0,mul_zero] at hpos
    omega
  have hk3 : k < 3 := by nlinarith only [hsmall,hk,hp.pos]
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · exact ⟨_,_,by simpa using hk⟩
  · have heven : 2 ∣ x.natAbs := Nat.prime_two.dvd_of_dvd_pow (by
      exact (Nat.dvd_add_iff_left (dvd_mul_right 2 _)).mpr (hk ▸ dvd_mul_left 2 p))
    obtain ⟨a,ha⟩ := heven
    exact ⟨y.natAbs,a,by rw [ha] at hk; nlinarith⟩

/-- Nonnegative representations are unique. The two possible square roots
modulo p force one of the two small determinants to vanish. -/
theorem binary_unique {p a b u v : ℕ} (hp : p.Prime) (h8 : p%8=3)
    (ha : a^2+2*b^2=p) (hu : u^2+2*v^2=p) : a=u ∧ b=v := by
  have : Fact p.Prime := ⟨hp⟩
  have pos (j k : ℕ) (h : j^2+2*k^2=p) : 0<j ∧ 0<k := by
    constructor
    · by_contra! hj
      have : j=0 := by omega
      rw [this] at h
      omega
    · by_contra! hk
      have : k=0 := by omega
      rw [this] at h
      exact hp.prime.not_isSquare ⟨j,by simpa [pow_two] using h.symm⟩
  have ho := pos a b ha
  have ht := pos u v hu
  have hb : a*v+u*b < p := by
    have hh : (p:ℤ)^2-2*((a:ℤ)*v+u*b)^2 = ((a:ℤ)*u-2*b*v)^2 := by
      have h1 : (a:ℤ)^2+2*(b:ℤ)^2=p := by exact_mod_cast ha
      have h2 : (u:ℤ)^2+2*(v:ℤ)^2=p := by exact_mod_cast hu
      linear_combination (p:ℤ)*(-h1) - ((a:ℤ)^2+2*(b:ℤ)^2)*h2
    by_contra! h
    have hh2 := Nat.pow_le_pow_left h 2
    have hhpos := hp.pos
    exact_mod_cast (show False by
      have ht2 : (p:ℤ)^2 ≤ ((a:ℤ)*v+u*b)^2 := by exact_mod_cast hh2
      nlinarith [sq_nonneg ((a:ℤ)*u-2*b*v)])
  have hm (j k : ℕ) (h : j^2+2*k^2=p) : (j:ZMod p)^2+2*(k:ZMod p)^2=0 := by
    exact_mod_cast (show ((j^2+2*k^2:ℕ):ZMod p)=0 by rw [h]; exact ZMod.natCast_self p)
  have hfac : ((a:ZMod p)*v-u*b)*((a:ZMod p)*v+u*b)=0 := by
    linear_combination (v:ZMod p)^2*(hm a b ha) - (b:ZMod p)^2*(hm u v hu)
  have hnz : ((a*v+u*b:ℕ):ZMod p)≠0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hpos : 0<a*v+u*b := Nat.add_pos_left (Nat.mul_pos ho.1 ht.2) _
    exact (Nat.not_dvd_of_pos_of_lt hpos hb) hd
  rcases mul_eq_zero.mp hfac with he|he
  · have hcast : ((a*v:ℕ):ZMod p)=((u*b:ℕ):ZMod p) := by push_cast; exact sub_eq_zero.mp he
    have hh := (ZMod.natCast_eq_natCast_iff' (a*v) (u*b) p).mp hcast
    rw [Nat.mod_eq_of_lt (by omega : a*v<p),Nat.mod_eq_of_lt (by omega : u*b<p)] at hh
    have ht' := congrArg (fun n : ℕ ↦ n^2) hh
    have heq : a^2*p=u^2*p := by calc
      _ = a^2*(u^2+2*v^2) := by rw [hu]
      _ = u^2*(a^2+2*b^2) := by nlinarith only [ht']
      _ = _ := by rw [ha]
    have ha' := Nat.eq_of_mul_eq_mul_right hp.pos heq
    constructor <;> nlinarith
  · exact False.elim (hnz (by push_cast; exact he))


/-- Nonnegative representations of m by x²+2y². -/
def binaryFiber (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m+1)) ×ˢ (Finset.range (m+1))).filter
    (fun v ↦ v.1^2+2*v.2^2=m)

theorem binaryFiber_card {p : ℕ} (hp : p.Prime) (h8 : p%8=3) : (binaryFiber p).card=1 := by
  obtain ⟨a,b,h⟩ := exists_binary hp h8
  have H : binaryFiber p = {(a,b)} := by
    ext v
    simp only [binaryFiber,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · intro hv
      obtain ⟨hu,hv'⟩ := binary_unique hp h8 hv.2 h
      exact Prod.ext hu hv'
    · rintro rfl
      exact ⟨⟨by nlinarith only [h,Nat.le_self_pow (by decide : 2≠0) a],
        by nlinarith only [h,Nat.le_self_pow (by decide : 2≠0) b]⟩,h⟩
  rw [H,Finset.card_singleton]

/-- Signed representation coefficient. The two signs of a nonzero third
coordinate contribute twice, and the z=0 slice contributes once. -/
def signedTernary (n : ℕ) : ℤ :=
  (binaryFiber n).card + 2 * ∑ j ∈ Finset.range (n+1),
    if 8*(j+1)^2 ≤ n then (-1:ℤ)^(j+1)*(binaryFiber (n-8*(j+1)^2)).card else 0

theorem signedTernary_odd {p : ℕ} (hp : p.Prime) (h8 : p%8=3) : Odd (signedTernary p) := by
  unfold signedTernary
  rw [binaryFiber_card hp h8]
  exact ⟨_,by push_cast; ring⟩

theorem signedTernary_ne_zero {p : ℕ} (hp : p.Prime) (h8 : p%8=3) : signedTernary p ≠ 0 :=
  by obtain ⟨k,hk⟩ := signedTernary_odd hp h8; omega

/-- The actual integer triples in one of Tunnell's ternary forms. The two
forms on odd twists use k=1 and k=4. -/
abbrev Triples (k p : ℕ) := {v : ℤ × ℤ × ℤ //
  v.1^2 + 2*v.2.1^2 + 8*(k:ℤ)*v.2.2^2 = p}

private abbrev Reduced (k p : ℕ) := {v : ℕ × ℕ × ℤ //
  (v.1:ℤ)^2 + 2*(v.2.1:ℤ)^2 + 8*(k:ℤ)*v.2.2^2 = p}

private abbrev Octant (k p : ℕ) := {v : ℕ × ℕ × ℕ //
  v.1^2 + 2*v.2.1^2 + 8*k*v.2.2^2 = p ∧ v.2.2 ≠ 0}

private def signNat (b : Bool) (n : ℕ) : ℤ := if b then -(n:ℤ) else n

private lemma sq_sign (b : Bool) (n : ℕ) : (signNat b n)^2=(n:ℤ)^2 := by
  cases b <;> simp [signNat]
private lemma abs_sign (b : Bool) (n : ℕ) : (signNat b n).natAbs=n := by
  cases b <;> simp [signNat]
private lemma sign_abs (z : ℤ) : signNat (decide (z<0)) z.natAbs = z := by
  simp only [signNat,decide_eq_true_eq]; split <;> omega
private lemma sign_inj (b : Bool) (n : ℕ) (hn : n≠0) : decide (signNat b n<0)=b := by
  cases b <;> simp [signNat, Nat.pos_of_ne_zero hn]

private lemma nonzero_xy {k p : ℕ} (h8 : p%8=3) {a b z : ℤ}
    (h : a^2+2*b^2+8*(k:ℤ)*z^2=p) : a≠0 ∧ b≠0 := by
  have unit : ∀ v w : ZMod 8, v^2+2*w^2=3 → v≠0 ∧ w≠0 := by decide +kernel
  have hp8 : (p:ZMod 8)=3 := by
    exact (ZMod.natCast_eq_natCast_iff' p 3 8).2 (by simpa using h8)
  have hh := congrArg (fun n : ℤ ↦ (n:ZMod 8)) h
  push_cast at hh
  rw [show (8:ZMod 8)=0 by decide] at hh
  have hh' := unit a b (by simpa using hh.trans hp8)
  exact ⟨fun hz ↦ hh'.1 (by rw [hz]; simp),fun hz ↦ hh'.2 (by rw [hz]; simp)⟩

private def splitXY {k p : ℕ} (h8 : p%8=3) : Triples k p ≃ (Bool × Bool) × Reduced k p where
  toFun v := ⟨⟨decide (v.1.1<0),decide (v.1.2.1<0)⟩,
    ⟨⟨v.1.1.natAbs,v.1.2.1.natAbs,v.1.2.2⟩,by simpa using v.2⟩⟩
  invFun v := ⟨⟨signNat v.1.1 v.2.1.1,signNat v.1.2 v.2.1.2.1,v.2.1.2.2⟩,
    by simpa only [sq_sign] using v.2.2⟩
  left_inv v := by apply Subtype.ext; simp [sign_abs]
  right_inv v := by
    rcases v with ⟨⟨b,c⟩,⟨⟨u,v,w⟩,h⟩⟩
    have hn := nonzero_xy h8 h
    have hnu : u≠0 := by exact_mod_cast hn.1
    have hnv : v≠0 := by exact_mod_cast hn.2
    simp [sign_inj b u hnu,sign_inj c v hnv,abs_sign]

private lemma binary_mem (p a b : ℕ) : (a,b) ∈ binaryFiber p ↔ a^2+2*b^2=p := by
  simp only [binaryFiber,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  refine ⟨And.right,fun h ↦ ⟨⟨?_,?_⟩,h⟩⟩ <;>
    nlinarith only [h,Nat.le_self_pow (by decide : 2≠0) a,Nat.le_self_pow (by decide : 2≠0) b]

private def joinZ {k p : ℕ} : (binaryFiber p ⊕ (Bool × Octant k p)) → Reduced k p
  | .inl v => ⟨⟨v.1.1,v.1.2,0⟩,by simpa using (show (v.1.1:ℤ)^2+2*(v.1.2:ℤ)^2=p by
      exact_mod_cast (binary_mem _ _ _).mp v.2)⟩
  | .inr (b,v) => ⟨⟨v.1.1,v.1.2.1,signNat b v.1.2.2⟩,by
      dsimp; rw [sq_sign]; exact_mod_cast v.2.1⟩

private theorem joinZ_bijective (k p : ℕ) : Function.Bijective (joinZ (k:=k) (p:=p)) := by
  constructor
  · rintro (u|⟨b,u⟩) (v|⟨c,v⟩) he
    · have h := congrArg Subtype.val he
      exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrArg (fun t : ℕ × ℕ × ℤ ↦ t.1) h) (congrArg (fun t ↦ t.2.1) h)))
    · have h := congrArg (fun t ↦ t.val.2.2.natAbs) he
      simp [joinZ,abs_sign] at h
      exact False.elim (v.2.2 h.symm)
    · have h := congrArg (fun t ↦ t.val.2.2.natAbs) he
      simp [joinZ,abs_sign] at h
      exact False.elim (u.2.2 h)
    · have h := congrArg Subtype.val he
      have hz := congrArg (fun t : ℕ × ℕ × ℤ ↦ t.2.2) h
      change signNat b _ = signNat c _ at hz
      have hnat := congrArg Int.natAbs hz
      simp only [abs_sign] at hnat
      have hsign := congrArg (fun t : ℤ ↦ decide (t<0)) hz
      simp only [sign_inj _ _ u.2.2,sign_inj _ _ v.2.2] at hsign
      exact congrArg Sum.inr (Prod.ext hsign (Subtype.ext (Prod.ext (congrArg (fun t : ℕ × ℕ × ℤ ↦ t.1) h)
        (Prod.ext (congrArg (fun t ↦ t.2.1) h) hnat))))
  · rintro ⟨⟨u,v,z⟩,h⟩
    by_cases hz : z=0
    · subst z
      change (u:ℤ)^2+2*(v:ℤ)^2+8*(k:ℤ)*0^2=p at h
      simp at h
      exact ⟨.inl ⟨(u,v),(binary_mem _ _ _).mpr (by exact_mod_cast h)⟩,rfl⟩
    · have hh : u^2+2*v^2+8*k*z.natAbs^2=p := by
        exact_mod_cast (show (u:ℤ)^2+2*(v:ℤ)^2+8*(k:ℤ)*(z.natAbs:ℤ)^2=p by simpa using h)
      refine ⟨.inr (decide (z<0),⟨(u,v,z.natAbs),hh,by simpa using hz⟩),?_⟩
      apply Subtype.ext; simp [joinZ,sign_abs]

private theorem finite_octant {k p : ℕ} (hk : 0<k) : Finite (Octant k p) := by
  have H (t : Octant k p) : t.1.1<p+1 ∧ t.1.2.1<p+1 ∧ t.1.2.2<p+1 := by
    have h := t.2.1
    have hz : t.1.2.2^2 ≤ 8*k*t.1.2.2^2 := Nat.le_mul_of_pos_left _ (by positivity)
    have hx := Nat.le_self_pow (by decide : 2≠0) t.1.1
    have hy := Nat.le_self_pow (by decide : 2≠0) t.1.2.1
    have hw := Nat.le_self_pow (by decide : 2≠0) t.1.2.2
    omega
  let f (t : Octant k p) : Fin (p+1) × Fin (p+1) × Fin (p+1) :=
    (⟨_,(H t).1⟩,⟨_,(H t).2.1⟩,⟨_,(H t).2.2⟩)
  apply Finite.of_injective f
  intro u v huv
  exact Subtype.ext (Prod.ext (congrArg (fun a ↦ a.1.val) huv) (Prod.ext
    (congrArg (fun a ↦ a.2.1.val) huv) (congrArg (fun a ↦ a.2.2.val) huv)))

/-- Each raw ternary representation count is 4 modulo 8. -/
theorem triple_count_mod_eight {k p : ℕ} (hk : 0<k) (hp : p.Prime) (h8 : p%8=3) :
    Nat.card (Triples k p) % 8 = 4 := by
  have := finite_octant (p:=p) hk
  have he := (splitXY (k:=k) h8).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (joinZ_bijective k p)).symm)
  rw [Nat.card_congr he,Nat.card_prod,Nat.card_prod,Nat.card_sum,Nat.card_prod]
  rw [Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool,Nat.card_eq_fintype_card
    (α:=↥(binaryFiber p)),Fintype.card_coe,binaryFiber_card hp h8]
  omega

/-- Tunnell's two raw integral counts in the odd case are unequal in
the ratio required for vanishing of the central L-value. -/
theorem tunnell_counts_ne {p : ℕ} (hp : p.Prime) (h8 : p%8=3) :
    2 * Nat.card (Triples 4 p) ≠ Nat.card (Triples 1 p) := by
  have hA := triple_count_mod_eight (k:=4) (by decide) hp h8
  have hB := triple_count_mod_eight (k:=1) (by decide) hp h8
  omega


private def swapToUpstream (k p : ℕ) :
    Triples k p ≃ ↥({v : ℤ × ℤ × ℤ | (p:ℤ) = 2*v.1^2+v.2.1^2+8*k*v.2.2^2} : Set _) where
  toFun v := ⟨(v.1.2.1,v.1.1,v.1.2.2),by
    change (p:ℤ) = 2*v.1.2.1^2+v.1.1^2+8*k*v.1.2.2^2
    linarith only [v.2]⟩
  invFun v := ⟨(v.1.2.1,v.1.1,v.1.2.2),by
    have h := v.2
    change (p:ℤ)=2*v.1.1^2+v.1.2.1^2+8*k*v.1.2.2^2 at h
    change v.1.2.1^2+2*v.1.1^2+8*k*v.1.2.2^2=(p:ℤ)
    linarith only [h]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The count imbalance stated with the exact A and B of formal-conjectures. -/
theorem upstream_counts_ne {p : ℕ} (hp : p.Prime) (h8 : p%8=3) :
    2*(CongruentNumber.A p).ncard ≠ (CongruentNumber.B p).ncard := by
  have hA : Nat.card (Triples 4 p)=(CongruentNumber.A p).ncard := by
    simpa [CongruentNumber.A,Set.ncard] using Nat.card_congr (swapToUpstream 4 p)
  have hB : Nat.card (Triples 1 p)=(CongruentNumber.B p).ncard := by
    simpa [CongruentNumber.B,Set.ncard] using Nat.card_congr (swapToUpstream 1 p)
  simpa only [← hA,← hB] using tunnell_counts_ne hp h8

/-- For this prime family it suffices to formalize the central-vanishing
direction of Tunnell's analytic identity for the Hasse–Weil continuation. -/
theorem weakBSD_of_tunnell_vanishing {p : ℕ} (hp : p.Prime) (h8 : p%8=3)
    (bridge : ∀ L : ℂ → ℂ, Differentiable ℂ L →
      HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve p) L → L 1=0 →
      2*(CongruentNumber.A p).ncard=(CongruentNumber.B p).ncard) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve p) := by
  obtain ⟨L,_,hd,hL,_⟩ := OMATW.hasseWeil_congruentNumberCurve p hp.squarefree
  have hnonzero : L 1 ≠ 0 := fun h ↦ upstream_counts_ne hp h8 (bridge L hd hL h)
  refine ⟨L,hL,?_⟩
  rw [BSDPrimeDescent.rank_zero_prime_three hp h8]
  exact ((hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr hnonzero

end BSDTunnellParity


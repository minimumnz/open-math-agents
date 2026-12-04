import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR119 : Nat := 0x2000000000000000000000000800400000000000000000000000000
def rootB119 : Nat := 0x17ff000000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 119 ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 ≤ x.val ∧ x.val < 119) ∨ x.val ∈ ([120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 126
(br 128
(br 105
(br 102
(br 139
(k 8 13 0x1392735714e4d99e2ab1959cec19ea329c86a6cb3948589674b9c8cb1628f9555ea6e666f065a1d721b56227d7a0f29b11ab91729ca92a123e6597a898a85fa844ed429f2c67da8c959f621e76a717a509298fa6d8212aaf256a70cb2f50e37a6e0e1371f3ec4d85c85b5899d4f3b67d1c9da564484d8af1fe0e4b912a1112b3a48af4ac57a6c58a5c25ca35896a8933c26df69dace72167454f421caf25e576927a9dc84519361fca34487da3f4d0ce29ced2e47d3b5989723e9b67ce572811414a457ce57a5342bd37398f99608b58a9c509669706953936cf0539c8cb8ca7e772323e9d86b57844cec1f4899da7d6609f59a1413f4dabc7c2cd3eaf4d88723e21e767d0b357a3e8d0699da3e895389f29c35936af2249da3679a5c10a9f21e3252512b31494489f21d4ec12aa29cc3a4c1d42c9)
(k 9 15 0x1668b21e47a36a70de0a19dac5161132b11eb4a633b53a4c11a2e5271b53b3c64895a9d2228aa6c1c46b243da4d42c3053ac4da3ecf62bcb529c7d94e979d8292a18acac999312cd6b530f22cc59ac6333b14259b253e20e9114e83a668fa858628c8da76a714eb513e4d93b53ac424e367d853a4e76b967c744b9ee196b12b8b9196b12863a2c4a11621ed5e7d15f0719e1bc9f33cfa97a78b312eb12f464abc3f92e284b12b9ee9f0cb588b10b336a257a6fa08a326c97162af14617258b2cf523e839eebd4d9bc578a132d2e7ba7e66083a257a9b23e3f93b2b9ee9f33d6a17a9b0bd339295360e7ba85863d453d42325ea16250c642d94289142c99da7c3d582488954a542c3029d3cd24ec9b8f88cb04b97ab3d4f23067ac4b909c9fcb243512b54d844a6d3e08fa256a5ca6c4d91e5fa848f8a18aabe8e4ac5ac6d1f09b2842e4b14d94257cae2a224cf4544dbee3f4711e2e4b10bd91ad5365f84dac4c12d53f3733937187210c3958fb9bc742e4af3e8a37dc6c958a31394dac5f71f3b84de072105268ea19982c4a12bed34795c54589725a95e142b12e4b59bc6d0e48c50ac42f4af91a37410815c891ae516136b937ccc4ae2a56636102b92c53b8f8b126eb98ebed2ef3))
(br 97
(k 9 16 0x12b0951fc7ba447928e531f0a367c5c0918f9ea95156509e51e29abd0c798c4498c7c53bd5472314247d1198851c7d112228fd644d94e5183a99ca73dd42f5918fb52ca5c5c8897a22deb2367ce42a7318f8c156e662e4c19589f1ea172f731eb6a329cab06b1dd46478bf3dcf6a1918bd45d1f48c4385fa84f733b79112667b33c559ee56d46888b9146955e9422e4a77ac8e720c188cac9893194c7c67c5c444f52851e0d67745ca731d4723a59843ec67d2e2e56c7bbec3d55994a634b8f85c97d070a12228f0f350a22a7a5b06562ad2b04c9438157850d1d4f7ac84908af47cf54a95b7bce4142539ad1f4b919cc1168d349113c94e2f4639ef1f1ee51a9657926a72467da62bf23e5eb153222e539ef1f28e4f646958f729c8745e9711146bd5c9312333348c8c98e538f24ac08735a7c5d0f4b22e918f3959494ce0f21172a288b8e94944662bf23e8b94191bdd431525212a28e8fa5ca63e0ce47d1ca3b042bebf8ec1e5623c9e8ac9ad2a3d9dc51d42671364ab1c15f4790c1e4703)
(br 122
(k 9 13 0x142bf13e247391272950af4439263cc8751ae42463a8789c912bd9183dc9751af41ad2e79879a5d36b9999bc4d5e6918c9558c5284c957855a0f23599f440d566783b92e24d2a33dee43ae4b39d85cc645cc75e609f50afc2858aab20eb305725cf63145712a97276f755837a6c97998a3a7ae6468b16640c5cced264851b5588cc0d1f6790725ccf0b333e062fd2e9f2427313e5599ef78e8a3b046792f1d19e60c645c8b93052a25d471f15e5f93b9b93b438bf4bc6de62bc7915e21536bf172578855f8b90f6af09b42afe8e670af3c8c12bd2a2be425f93d18b212fc851866e77166559215789b2bd7f070ab28c964d89f18a3da82ab39bdc7ba9e0b33a9435d1667bcec1ad7252d7f4f258792425e9425cbdce627a6b2fd5e9791a6424c879588390ea3cac43c6d56678950c9224c12ce368718a24c875c982f79d82e52e60c846794713695cd53b60c7c448b93252e1bcc91933b60c6de60678da6b4c942bf2525088148532c509528512256321b439a553d29e9d8c239cd44bc8490c6532c110a32919369213dd561b44bc851a0d6f30d74f40ae47bb2646a7)
(br 92
(br 157
(k 9 14 0x930409fe2e9b07f46926a726619e559a4a124d4e2c2b4a062e9715e33c93338559268b12667ad4ee2bc3fa6c578feab8b8cf24c67d3d333ec184898d8a66791b32d57174b9e4798894999e1566792651d1f33c934cd744dd3cee4ccfb33d2e2ccaf11b4baac469021fd3259829a5d56cf8ba544c9f68b89b6789945d5e45caf33cce22c2d6ab42a65173b86d0ab369661dd9e855389306791b3c2a85724690b3cdb5d4cc448853b8da9910a3ccb318c772e8f333cdaa711f4751979beca6aaa0beab27a638d88b33ccf174bac416686c0d0f4593246d4e25d3f2669fa970d43df63ecb3a6f211f71914f1b7992b2969cabab5236a71365388cd9d2efb8896f5a41fd369ea324657ab30d288b047d8bd32d6686a262e8714e25c49a9c9b3389b18a86aaca60a648c4bc74299b592ab1269b4cc4999efb4785096a4495643cc4439698ba5d96f7)
(k 9 14 0x8941c46d1f53aac8fb3c5384dd36cf7dc44998a3cad338a85f8d851beca78fbcc8d8459374b46c578c52854f2bab8a710e8b2ac9b15643a8c7b97e5190efb46e220a77d8af9593667162f31f655a8e3e09b58c1c892cc3dd335189b244a344a1c378228db4b558999b50e40a5d971721e47d56678fb25615d6a29636cad1b53aac7da36cf8893304d9be662ad6acb14e2ad6b1109729e564dc7e4646c21c9799b2d570a705f4bac6562644bbeca74dc7de73120e46d9e2f450a6c2657a65afc30a06770a1142b11ad32af13f50a064a59614235a657a970f6359464d89b25d966f09781b3e464ad231431b1431524617ca18d9dc4ad1bb2a068722a918a18da9de64549a98caf031a9e5625cd641cf312f2b4590d28537572521ee9b9c89b19efb9aaf4519362c46b5790e21d2ecb8bd3c25499368b545cf2264950f62fc6b4c8ab4aabca720e8a99e9312a1e62a2d4fb818f742a6c429ee9a87dac4da3ed7a9091722e17b3767bed2a972493317a6f2ac2166e3ed2ef326a2d66ecf0ab4a946454854d9374d5334bc5cbe25c8ad1c4287d3cac4264a7798f629cb549afc49956f72463d9662062a45cab996f34b94781c854245c9fbcc25de757247112467992b4ce2ecb29e2c4bf33e7e2accfa3c0d171d))
(k 9 15 0xfb0a79dc6c539f71f09f21c31d6a53aae562d4a78d8024a262a9ca850f470b143cec0f562cf7dc44169a3cae2a142bf276c1276bd8d8a309751b04aa8aca5df6b18fbcc1be9699a72284b14e4b2304a11164bac458a9cd24ec83b2d1106f5aa671f449074ec588a151850b04b57bc7d33230b59084fad4bd7b89f0f2935f85e9670316aa32462857a5abdc2d5261e54219e934292381afc48d42398b581c8532222659f432cfa8fd64598cb1ee8e16aa0d1d2383c0c3ed21348921f6cf3ca5d621f4a1206b52cc3ecf659a0e45d2eb164850c844bbdc285467baf432ca1398cf41e06132857bad41972333c5593645c1e060bda78be9db152eb11323a8be50867a9c8399eb50f683a46a13986b24649b148bbec7da852e48ccf41e06bf48c743248aa9de617ea1063659398a92eb112ec98b88acac5ac0c4cd2b8aa7c4c96aab1214cc58b26362fe57170c79f8b11e4998a8bf4bbcc2c456556b53c9338c855ac5921ad1f2cc90a8425d625f903909dca34cc8e3a3249712ecb2cc266ba8b8a1314b38189326462c5d2f210993d8c54b91759a1c4ca54324993d8b4a82aecdc26cce3bd1c0ee8565c5ca791862c5c24d8aa74bac676af)))))
(br 125
(br 102
(br 142
(k 8 12 0x9b1cc4d942539fc539363cd42c71423ccb744a8c32d1f93861926a10c72de565a65e8981895a77030a4a25662458727b199c59a6647d8e2fc52b0ccf2cc4993b4d8894aade06791961ae25d6ecb99824d7e599e7494ec498b32c449ae5e6cb93849afc9daccd733c95a5e59d5f99a7667ade068b0bf32d2232c328655aaf5122f467c0c35cde4b96e49b2d7264849a84649424ad2f5a8b52cc4d96649adcf2890f35f8a76788929c9b5ba46931b1235f9962f59e1415ea77230c99d9965eccc8f99632676835b85cb2c5eafc2f8c922d124badc5a93b5cb3d26524a132586f7)
(k 9 16 0x52526bf08953accc30c37b8b3186f79cc7c17b2725d2628dae29c2257a53a1d6640c81a2c4ba4c30489a4a8c2f52e33acd6e0bd598b949d642dd3659d259f1b0cf4ba662cc5f9663697a930b39da2ca39f8b3126cf17ab717ad78d85fa4ca31494997ab330e4f190b331c4d833a6c8bb1ade0665845afc81916b7061ce542c729ebe0f74d89b31c99a8ec6b71eec30955f98e61a846385896344a6c955bc0c819465b8a52c6a16394f4bb2e9a0fe53acc819397bade7619cf70b312eb744d6446e62b92365396260889a084b98e58c7b53cfe9b195e9193dc4e58f1f04bcfe32bd0958c845ade7b0367c8c2867e4b98e31c2858f2317a22c97658b532cbd6bccc2257a0da8912f5912eb9658b2a82a12ce93278a859c9c6799697186a38f91f14917b5944a5cbf26e26c892e52ecf0bd4d946d717a0d74950b1e36f32321865995e8230cb39c826deecf2dc36ace762cc8ca7261a8cf78f849d8243e9b19113415e84f6d22268225ca322e33271167bce59632cb3081295121bca560a8c2fc44accae3599e53c6c659862445fa24c151822c40a5cae891fc2f48544a9d67270bf509365389b61bde9317))
(br 99
(k 8 11 0x46d1f1ee304a9a255667c448f9465f85bc7def230bf8a8a13ce3648d9648e3e2842ad426910a398b70cacf2acc289888a094265c8c348b16594950bce4ea519e3de6e95844a8c95afc51a46f78a9032565f2b2a4cdc88a0665d3e3628eab3ce4e2f447cf25f9237baac207475196348deeb72367bb3d371d11d46d114a91549d464dd1b7b8285472710e2f52a102a151c6de6d711f5994a2cd4226459a849d43895a4703166919599cc7c4654281a7491a2253d5d49d450f2295434b94b052a1232aa844e6462aa64918d67923e2864e286469d2460fa9d2644ca844ca5652c15184a97a50ca4295159a89b98a731f0a19cc8deec3)
(br 96
(k 9 14 0xa4a850317a5096e918b73cc5bcbc5baf6368a8cf0954bade3e2ccab1ee46d2eb70f7b1b3e229b0a14b88ccce0614e3fbcd1114281c9d7e0e71b06534c451f1ee25c9791e733ce973b24694a330367a94a284596495a692328c7388a0609db44954bc7c8a9234b84bc6c4bd2cf739c4494c0d9e237230979dccc22f458fa8d035b84fa5e7913e4c96ea31273da5566b925229e5e0a7a2ca62e263110a7a5ca61e48c8f8e614264a9e972910d0ee98c7c53c46972f7b89ec8c16e95a3ca52f818a140c1ef498b93d918a70a153a56522548f2cc5097aa7979cc8b8bd9194946453ca53aa30a3ca63e7f93b0c2f62a4ce3230c5255918d2e3cd162f4e6284b751c6c4b94614f49508975ec665e0a15394961947278b8b728c25d365396f3b0e64b8f251cb7518c37b8774aa843dd3643cf76196ebd1474cd6e116a567c0e520da45d2f31a8c51a5e194a1989649f81fea6738d86b81a6e22d7)
(br 81
(k 9 14 0x8fa2a42a245ba22bf23e4a61e91b2c48c5e942f35f91b0a4a263658dee854556e9b1568b89f2ae4624c9186b55d8c94a757e206bf0489acf78bb2d4b2704fa2e55a248b8a15e956916592f45c3dcf74716a4ca94a383de8e933ccb629c79899919bc7baaec62845593e514ea457e22a42a06891034cc5e92fa4bdcbe23699ca450af69e9125e17c897b87b9a4798a8f74cd2e1554e8a119479275134781a6d6f1d0a6c8d173f858a6c3ca263e117a5a7e97c654e0ce4c5ef471562157b6317a49893978977996c22c3d92659255421847ba157b4d5f92711d7ba4c1b5eeab21c3789a8df4f4b8ab93c8c8d9663150e4e4877bc5d9608fcce9a0bf03a3c744dd3147426d2a2cca68e8b88540e5f4525e9c929b285f21c246369745462ce622102612367ba157b4f5bae455a5e475491a247513152962e79852a6449a22d16291113e5589f2acf217cab27def1d08da7f114392729ea6bdd3f49cbc889971727e46542f35c8226228a90b1b4cd035bb5c879398f8b9264a12964e282bd266460fab92623da46a12b68aa469124e4c515296969922e1b4a593850a6647633391f07f24e1e5ba944d63e32ca193c5424e5b81c8cf247c98a2e52e530f2528fa5e91c0c1f692949a2314bf29d322fd43274e91f23e2954f94a630f2633923e32d4b2723a5089b47ca19cc8c2864e8f8659432713250cd62e102a1286bd91c55eec3)
(k 9 17 0x2ac9329491a6cb19114ed4a12e9b11525d36a13263ab71310ab24cb78ec55221e4890f6c952b2c237291431d5eb5c52a62919232d9239388f9eca548ce62646594a5b9e4a18ab0c30e4630cd78a96625ec3474d76789b29c93a1c44afc2cd0e3cd7f3f24632e4e1865994f2797849d968943879a257e9d0cf3b92f439ae2e4c335e1e14ac3126bf14a4d62acb2ce4e7912f4754e8b84f90eb3126bf938f333d2f6bc6ce6126cb28e9189352b0c8ba5eb316e6196630cb34397f0f04f54a8aa6dae2e5231672f9882ce92bf8ec6cce2fcc32cccf1266196610eb330ec62fe1e32e6667097ae50e6b8b935d9e24f2f3cd7f3f14e4889c91d45e929193891818bf17e3cd0e892662a9d23e32e662ac61996919386bccc51e9232eb3278a93b25ec3123270c32ce4f1d35e06790b332c97d264e6b9231672f988bf2932f8ec6cfe3cd2343c978bd91ccc8b86ba0cb3979e74b0b9439ae2e4d7679232632f3cd7f3f11252a3a2332f6ba7445d239392f6b859cbc5ec8e62555595244993626e92bf2c63b1b4b93f4cc6599f4b246226233119640c931e6cb48c9c19e573c88bb2c8aa328db3d0e24d7eb90b329c9ba4a6693903122cb33d625252725e5bc0d335fc745399e40c65bccd629479c5481b3cf223645e2b434cd0323246d338abcd0ed7458cb4d5272e44c8932ac186b2b4a942156e9b44888b3ccb5ccc451d265256e2ac934c53b4cd96244b967c748d89798c83889338eb5c4d52f4c69612665942a59393d223310f228533358ab0deeb5)))))
(br 121
(br 95
(k 9 16 0x2850330c284931662e536851ce360a14dcfc4997a509671b4b8a0c6d3f81c7412e25e37315089a9ae0609b8ba5c68a668cc0c25ea745ce626cb34bc6deac127e2457a45dea25e0609923a912e57a45deb3326f032067a8f58bc6cbe26e91b145ea069b252465822071d4645392f1b45c8d937232368192e4b4cbd445e964cb0cea264998c14ce9eb914e22a81d3ca7488974dc74267373783b12e4b4c91b538a59fc978bbd48b9151ee66c350a8c29250a642256a4c94f29c12e92b550c754a119a5cbc4a4284c3312169e68c6deac7065d5c6485965cce2e2832907b24eae8bcce3646515474c59588da9c8d8cb998558f68525d3253bd45053253c7646af1154760628cc791864acc63a863607f50a1c26eaaa82a14398666244aca3a7924224e3ab9282a49498d8a0937acc6e1a5649bd263a895a9034cd2b6184d99660a5c44982a3043acd2e1225c9ac8951c6c3fabe2ecd)
(br 100
(k 8 11 0x2368710f2717212ea593b2cc322e8d87f13b90a5e3e49d962328712e59c8606d708ba5c4f63621e4ea77a850c9c4d8a143c0d86206a52844b84ec86069b1422d52eb311652e36938a14ba9daec1055a47278b89735e361672728e8b9334eebed790893aaca09969743923147506470314191c9d62af15e7a94f6b8f530ca5296618a57a9ac8da5697a4e871ea93ac63223697b5e1a12b509a327236939a2d790b1c23e975a84bc8490d7c46d2f415784851622d5ea1638a161849c6d2309b9091b9ead493b0c284f5459273d52e4f55f170979188b2be2e26c24d5f3d8dd0566cd)
(br 140
(k 9 14 0x32c4eaac5c8936789b1cdaf1b0b95992761927679414ed0e46ccf13627d666796daf030cb52893b0c2e6665064e97b5e2a10f030d64994f275992732c6b86555e4f0367a2caa8cba58cbac94a236b9296768e8a4a944593b4e89996cbd8dd65ae970a1277035c8970a74592f277a8a529c9b1a297678a1296558a145c9c256522ac9b21e8f036187316616b3b4f9474ed3703142286662864e2844392c7a9bc136b5ac974a581a2ca5a7627759688a505b4f97b5999a5daec109712fa5a9c4b94e43c5dea28aa5ae64e1624dd2760bd59e25f4b22a29d83330b6294c155c9d862965092755b0c51e3e1174781942b51478192e5589350ae4948a588727e668309f999a297ac877529271434ba3b05aea30a4ad54a2c54124e8da56a77a855c9c5394b2b618a5c9c14e52a2e972f0ab2d4d612f2f53c6dae47493853d2e5e8db5c958a53069e2ce82f506b2969630490a96a5958b3304a593b0d42c7142294814e8b949899a0c50aac9743891b1cc32e49194ec14a9472749328e99a0c47e8e1824ed1c9393aac4e91b53c8d46106a7246a1116454a55ab2d62af)
(k 9 14 0x146b91161743dcd54648536c111b45d9a28c45a2e8eb3536b312b8e853c898ea2c2259b4123a998db1c8b893688993458a206b9608f524e46dae9923ad1638d126493b0c4fc794564e0bd449a2d78db1c455424c91b45c65c9d62afa0aac4d897296a77a84b94eb922e538a5a9d2ef56085087aa847a97a894bd04505eb1766822d72cd1464db0426d7224ec15385cb05a29767867127509fc49d6226693a85728b17a117335ca5d96504a11329724e8dc5c50946a72828191625e668ba4e66845a2e93a8562cb5781628ba7a844ad2753d42af02f513411174f50b358f2306b8d72ce77039092b49ca78b99594993cd41174f9c835af6b32f8a9491673b8d844b34c30a4a25423357ad70d74592ecb8b844b3449d1d5c89b2259b5708da259abd19a28450912cd8eb1c28e3e8e8b91671d8db3c1370390851a84bd8b86b26cab0559362dd64caa38f95927640eb3214f6361164dd5c429426519abd8eb5e6e1ae9911d46d9a6582059b1d45c56cde40c6dae89052512cd8d8cd8eacc9789ea5e9123640d13596b8d72bc3c9127d08b2bd969193865ac63a1426b8a4c9d96599e42f5ae6592759a259b15a0825d96284cb528b3139564f2cb57c9c6388197a65d651231d331d09da5cd62bd4e08b4b9ad9604b9ae068b12ecb67ae4505964dab21025e9962f50d63d045989765d651217a26d42b31166392ecb162af9c86b32ccf5cb3646b5))))
(br 97
(br 145
(br 102
(k 7 10 0x53936f719e94c0c4d9eebd0b79ca52cb0af8c88ca52953c86d2542dd2a59c0caf0673dd36bd46b0414b53d345ed063249cf71eaaf256a79c87b8953c9ac63a9e52a111746857acc8f528af2354e14a94c0d3645c5792153d3429d1a3dca542c9)
(k 9 16 0x4aaac4dc7c2dcf653bd426d1abd272a103d1fd962657a32cbf878cf2ac45a842ccd65faf4274fe0d63cb3d16cb938cf2849926c23cd623d325599e26cab32cfe7912b8396e9d0ea5587741d321327749d0767a2e062ac9b2968147cbd1164da85eeb517a0b93599c7f7a8a5a561e2541acab3986b45a844aaf64e2cc9b1594799e7920e2b8ee5ba5423c7b3ba0e938b3ae4c9242a1339ae06142a70bd28450a9e966b1ec50aac2f62a9b7bb046795629cab9c9219486b23e819969d314f21eabd08d6797a559a44ec646791f2458a4e9e5a20bd4da352911f3d4bd99c644a8b71de3e26e067a9e58212a2f522bf2d44589522deeab5c85ea9a32d0394afc32e4f1922e5b9ee9b14ef50ab5c9278cc741ed2a459033dd4b3bb15422d43dcf6bf0d74b1ee9b0f755835afc53d2cc2f509b3387f1acef031ee3b94f1f1317b859338513041e91f308a2f73b94ea14ca8c1374b3c8a5b24d126dee5188e9e44e4f2ab4a89d254cf0d14e92aab8889d2cc8f04c96a753ca6c1d49d55a5606254995e84595721296909e4958f22ad3a45a544ca8c4dbdd42c70f750868aaeb215695d74142f73da572113d359ea564f514264a7b81adccc5583caada211a55a6456deea17ace4e628eab4ac8396e2453d2529eab27928e8ecb818505ee9907d286322fd214cd3c55933598a89ea826b51c1fa5223e2e2b8c5132bf284f62644cad494a6a9ca84d75b0c71a3434d44acf539adaac648a53c92211ec9284915589109d489427994b2e4eaf))
(k 9 16 0x3255e7bc5c45e96294b527452abd56295932724e519ee8bc3c988a132cb1a6e2a8388aa6c284b9b694a60c5e960cd8bc1c8e849cf2cb8ba0e1e422d6a57a662b411ee8b85cb2ca4a862b4b5f8f719632d6a49d5e4751f45d9aa519b0709b8b866c7ebe14ef547e96c16488b22ea3334af454458cd45d5f07051af6b28b89512aaf2f652c18c850d4e41b046095e7b1ea8b10794b2e1f331425f8a1445822231541c872fcc114e1426794b361e09d1ae4ea541c4999613b4b50c5445d11a5a1ec116a648bf52d42cd45850c5464c84558c1295925a8458f2a52324c54f9488788b05434b0a723264c7443d4b2950b358e3245385724cf24ac3c8ec8429264b164e464998aafc0a58cc745f90f4854b295088323435a84bf64b355f2b09d4357e2745fabc52942cd305920b341cf245a8420ea13cb1c5299ea314a59a0e9d23e93a66af16d998ab93b063228445a329e97e95996a52cca398e66c1c1ed2ab2a1ac18789eca432e1e304cf558cf5fc9d2b8891541c41cb393aac2ad5e4cd4629499d7c9366c64958a166b2441ed665915999572dd0795afe3a4550720eb3090916cf3b89b2849963d2ca58a16681fd361dd07359e48389952d9e8b5a90752d3abf16626d4a284af8fea5668b35a93a2cc19cc7a593a9b60b265f03))
(br 101
(br 145
(k 9 15 0x3c9fc9755c9c12ebd14f51e06b14863a9b24e206b72061e49193b3d164ba9425cde0f28b13b8d91697679211e556b917e1e4bf1165aac54ac70d24489731d36455031dc8da5cc78e868a5c9e94f87a9699c5dea2f44d8bdb19bc43cde559dc9497a2f53e34556970c54cdeb175c85f9b4294b98c8b95ea7c285727a917345221b4909eb172d4d13c8914eaac3457a5285fa2cd148b3e4ea30975c84ccf697276856494f5089f12768aad222d45aa444890a5596ab916a4e90ac99e91525d030d1819334bbd4a6aba2c2aeccd2f3b0b534557272522d45aa76b21acf52669713b276484f9f4b51224f92e429ad7216a565226b1920f70325eb29d68cf4f249c689ec939a2ab5f8adc9c5ca7c49e2e5a9a2ab51850529253694e61e4f5412835d8d9394f42895d31d045aaaec62329f08b5cade66850f250a2e8ec54a3a820af471927d27ad17a8649f43c992509ec9e98e9f030a14f88b9489f8b8c912317122b5345572758abc588de57d475b8912c42c893a7cb725cd6b92329889dae64294a8424479252a158857a342bd0790a84a6a42975c9f69e11950acc45abc419424a451b1cdeb10795890348adc46489b191912e898daf6821625c9fc8b1423eabc5793f271424587f4f95f070289bcafa9a9f5c97a970bd4b8974595eb7998638754bd7c25e8298a329caf426d6226d12b75a84fa366728c8ca522dcb33c9298da5c8da662329f13e5793a2c4089f508b529aa093ea158abe2ecd)
(k 9 15 0x5896f0f0578a12c58eab8d8f728c2cd9a51a4c59a06b787866c3cf71ae166cd5bc6cdf410a3498cd2bd6e2dc5199a5bc3d195eccc8c883ccd7e878b3324939d881a36c926719081ac55f0f5b99e8b12b5788da4e81abd922dc7b962af28e1e43c93cac8ac0c95adc10e7ba5d5f3b33d160cf93bd4b90ab589154eabda249c5245e8b98a94b479387ba36892e662ab2362a71b98adc87843a5e362c457a964ba1e4e173317bcec4c6360ab18d234b93b3d6b1113b448669337ba256e12b24f3b44bdd560b5988931295085acc5122252948d4e831b049ad48b50cac2e53e2249497a91554b95bccd7e12740d6241c975b8589274eb4556af16e48495a76f755ad59217e66cac95c0c3455667a772716f338cc7487855a959226c9712e878a5172972ae36106a525def3b1564585c99e9717ea512252e364eaace61cc8b0aeb959c9c5f897998972c4bf8d89da0d337bc7414b8accd164ce1e16626e673d48636d75a8b52fc4ce1e17244ccd7e9f10e8797e22c21ce6bd10eb50e621e66bf4493383a845a8738797ea51725a8b92d50252844ccd6e972362769f878a1236894bacd9a4ec52956274a53dccd0838aac61e43c8349c359cc909417ba5d934312164acc22d6e21d9221d02029cecf2c9a6856e8287b25195294119b198385cc3e2b3357819f2735d6b4b24f0f0a4d2c2cca53c8b344d064e43c87a96531b08ca052e2f4dea694143c43c654a0df0f8accd4717))
(br 129
(br 90
(k 8 12 0x9b33cb30aca2d7e59c9c22d0e5552626422cd687ac96622d9eb917e5999e17e5999f599e85999eb9166c990826d1259c345996e13659d651315a0b34678a52329790eb3172cf9d897afcb333e4e28c51adc8da1ccf6bc442c4a50afac8a1909590c75d58a6d6e19e8b12148aacb3938b32ac838bf1326b45966cf5c90713b4faccc709dac4c92765ea2536b714641d16cf66c8c639662be9da951514241eaabf1079dacd3e26c97acc2ce5ebf49895cfc1ccaf958d745d7c44af4499373b5b82ceab1b0b9266aa485199da2d9e24650d47aac85571d)
(k 9 16 0xb717e5ba8c2469b5f88ea6d6e0f550afc8eadc2ccab7a8932365ba46b30b3254a13caad4a6bb1c638a31234da857e16244a6d6e2372f48d66cda09bc10750ac58e1731907b6bb255e48cd721e8dadc91b3d46182c711d4dd921128396495476324753b918b1146a119ac9a0add360f597a46c71264ed6e3265e2844d93ec991b3566254af19224683a5491a8d423d4af58b1d567d04fc752f0359be3655937235f8f54647aa4ebf679ae07a9ae5e91a6c93aac7aacc7a8939eb2355b3c67b5d824ecab0771b5413585713e6b59c8d5e4bd232465054aab35c4999e505562ac2ae8ea7a6e471d63a6419219d9a930c9ae8cda0a1e7610ec9978939fc9395c1bc5766d0646464c917264864abc43acd9a27d833b6b84b89741e66173330a13fb350e166cd49cbc938fe99c8d7e21f291679d99b230c958844b259b41088b0592334af26e460c958abccda0d1c3e9123165659a4c8c99a6ba5e4350f46676066a0ecf3b919198eccd6e2e4f528c59b346286b0d6975cd3c16baac9d22111aa93d4d69eb9159a594f91bd5824a52366afc304b119ab9a7c659e8b16e12735cf467c84bf173115584dadc504a3a6e3aab63867c85151726bc4433d415fa331d18e26cf55b9214744b96ef567c8d462fcb70b717ec939aac64a7643c973256e454c155c440c96288358a2c25c794a8c91e5629b5b8b123c608b1243593c9929cb144fe3a9cc7c6b55c8d5ed1))
(br 89
(k 9 16 0x43c9db241aec75599e9927619a509576b14255cee3219b3b64a9c224a14da4e6b946578c92924a97ab766d04558b7142156a13c85bb3513412657e2dcaf28253b35922ac9bb3c66ced6b1d19e2be82284c91272e582ab539274c45055f44931a5a7aab23e14e87a5a7b3b1ae52d72cf5ac44285463258e28c0faf52e4cdaaa9a33692a125c3d5820752ddad9ac9538d71aec71425e889292a13254e0c2a117e509e456cda4ed27a4a1ac949b36820bd4dc745c99b1913b33642889374ed265ed644c97e04ba6ccd5ed65133122224d333d05ea6e628e8cf214976ba4e2d689204c966d244ed4a2f5ae29c4ed9244a4d9b415acbc838d7335121ae668af9eca61e5591d222a503cb04999ebd4af01cd2737d2512cd5f9414f4892645b5ae4ed27528bf8e8529028966d244467ab95a93d3045fa7aaf04b98cb7adb3452a3a2fd5e26c6b56d9b4127a5253d7a96a578af08d2267af566a9d931720e44441d6a4caf6366385ea7eb531e3a31ca5a2ab53248d91649cb75194163a14338fe49d8ea152826d7a97136a12968791729e2241d42c10d6b6a2a2971128435ced4eb55c8b712e9914b26d2e5bd0406b5e9bc449323cb3e964f6371713f8d8a12244e8da308a1464aa99142b9a5a9ca584fd4264a9c8fa7e8da5d27ae9210a7a5cd53d2429ea6b278bb05ea272bd11647cf5252a1b68a13d88da257a2771f2f4a107564bd54f5d13e2556e2770d14f1926d422543f94f0f7a843cce2dc970ce2d8e6a78da257b410da4f42d9173b9386728c8b304286f5a0a725da59298dc5d9a27a9085b58d9b3b141668c99ec6c14e4e8393626e466769ea826b8da7c28cbf24e6b4c8a115b5f92735a6682142a3142cd539ed5f23)
(br 85
(k 9 15 0x2e4af35c63893b1d2649cd75186bc3c639aec9aea64a718e4ed5e16ea36bd0433d5f14a2fd5e6bd0516286c131d4e49c98a6cb92864f44bbdea62928951b5d6a4ec22b459bae44bbd467c9c33d46d768c442fcf72c49916f410bf39b455e113431a21e4ba4ddee44a4d8e2921733b13749989aef70d7a4a77215a84c913410d167cdd471d0d75a9ee2d49095ed7a182fca1a4cad3b0a557d04284c15f9af5350ce61aea1a9729296a0c9c2fe3a7a8891accf6bcdd47172962de2e52d213dc45cd13c87325e42575eeb909b46c47ca14dbdebb310b6458908b7ae9a33b26d2e46cae93d4d62ef739bd4574d18887f22dea3451108fae87325da2f567c9d823449093b3c9eeb92420bd44a6deeb75a82f4a15f94b2705e942bf28268add231d17a265423456eb909ec5c35b454193917265417b8a58c593c5cd1678689cd6ef55187bc7ca10bf609424ccc45a8c9a0a3e12b4150a958e2c48e9eac515928e8ebf06b938bf23f1d63a64588bf508a164858b1cc93e893afd334106b9e9397b8919089ec6c2e56e48c85ea51d4193c5c3ca3a5cad43c9671223ca5d2a4e5ea12a564f33f18a35c84971465cc563a13a7d23cacb146b93b455f23)
(k 9 14 0x2d44764ebf05069a2e4695eafd378e8a5244cd0de5f92f1915d6b93153d0a668cd13330b5ea70f94adc23ecd35e3226ebf8e8539a2bf0d73c85266ed744ad622cf132284cd19acf1ea0953ea5d9ab71213452e5c8a15bb5e3229289474cd14b08144a5d0e4cb5c68949448cd52d4ecf5a842a5d270f59388a91327538334b95ea152e3358e9324e3452e111aaa4449b354ecf0d1428b53452e2f62a1130d17a5966add7f2f1824547aa5c895b91d264b91378e99e10e8919e52d2c4299a58d1d8acddaf495a9291119e888d3e52d7878a5444284f56094a6f19a285554de3a25deab719a1654a4a57a88b3d7f1713219a3099d27050a2cd1266b6f729c7e1ac7ba2e590b298a648e8f526d32a10ea2459a50af4de0d1a6a2e49d32f5172bd4f866a9c6f638a7ae453c744a6628ec444753629d9a29c4a897429ac9b5caf42e4972863a25d8af50b9254c5286b62853653cb535abd6e14e5f96b311a25f96b1d1314d91966af59f23)))))))))
(br 104
(br 123
(br 97
(k 8 13 0x64c7c64c5c9887f7cc3c2fc4eb262e0c1a59369f242c9829310f645906f91f2cb87ccc6ba2e26c8b297475f8a12627b22e1e0915794b4ebe593130c73054e262835b83a8a346ce47c94247d4e57a444693a24483a655ec91114f864a9d3a32448a7c46906b754d2cd6234a109953c3c469425b8b717aa1adce447d114e959222f554890a729957b24f633c992bc9d1ea88a344ca8488943390a9988f5a5c3c3155257857c16860695493b4d0a9ada6626c94591147c82cc498d1c4e89d50ce53723123508a4af53a099a0a92445729f13e5253150add8245496c5d2f25e91d0433e2f39062cb448d073d349731102de3e91d8e0a10f4bd0e8388cc55245d1502fa64c591982445315244d531a397e2a9f22a25e878887717c10a6b5b8be50c562f3912f88b5c1b6628bc3d46fb)
(k 9 14 0x2845262e67afc246f55b95e3e43e68698ae44c646f55fa7c4d53d7a8b798c3c2d65e2d59ed725a2e43dd1d7e262b78793943c5b98e8b91852d6eb50a129731a3a2ebf242a08d613c85454fa505215093b2866231c98ade5631c5ba8673234dc4c2929f5192628e88c8d3627c459472345e261471708991cc41129f98c45722c71f46ca3ac69cc4515272147398b898d1c54a1c21d473932623132228a9164552622b4910548a1f3125e17d4d9194f8bce546b95b8a393a3ac8c08b28e8f314389b91c4d8e454589531111b456629c84eca2c8d1649a7e22b9054a7e220a649aa67313678a3263050971069f26d6a08398a7c4db3c935493124c870b93150f2f51c45aefb1075c9058aa221930509764c4410705548915a8b51214451f64a5d72939d85165699abc54ae48d89721f319dc444cd5ef95b9116788733c9c89c9d56e1d4876490f8a9330eb3b7cabc579494e437a450f0e6c94b87dce50f51ae48789764bd62ecb))
(br 103
(br 81
(k 8 15 0x3ead491bd42f4a791b0c45dea4644d531a590a819f4214fa48e629b0fa9185b9f63296ce626832361f34b4384e64f237a865c8c8706b1f4bfa5c5c828cb918cb5f9572761a7c40d132931b5f899a4e8dafc8dcb461a27214e62e05fcb64f1b44df21971b2267a92781997211565bce64644c61a07210b789d248b93d4c626f982a448fa328d862c164e23f052062fe6693c65867a88d97c27f3182a32f989bcc65a064d8796185fa469b0c79189131e06ab2462a48996b2ece32cab196526371716a5f99c8288355b1cbe3cc30e2249d967ac8c49d7e5ac6c33c0d162660de9b2ae7f1313f47d57031378892d98889246931b5bc748d91b60812f1b3ce3e8888344606c18c8b713f81b14a591f7992146606c1828b72224456f1b5594b106ab08b96a3ef325a4548929e921159b9f45266e8988c6c8d91924305a5c0d6ad7)
(br 99
(k 7 10 0x30cfb16a48d56227317d84d8a72ad8723226fb9c9d4818c37d87da74266db2d13b152074789a0c54a06136a96192340c91b0c4b6068dc4d562ac4e96e2371354a6c4c89b54b0df71d23282869226871f6c3548972428ca0d6244c1073b8cbfd6af3)
(k 9 15 0xb706ba2e32f30ff27cf313e4f517235cb2c81899bccff4588190383a2e46c3029cb64dccd8649de649d9616c19e4e83c8c30d1d99b2c93826cb7214652399bcd160f343b0c799228ea2c6196ecb81c145c9221ac8b8e893315ae23246e3e9b2068f9214c4b2a2e0a08d45d9632b979891922415234f86b414958e91926293c15e6b965a5c24c40d16b74888b1e6974d840e3a88a4c40d16b76b91547424c79998f39fa5c5b84bc741e63ad749c0c6b92e23a935bc6c4be3659632889332563a26242c162a8b5c86735c97a1d86fb081c8d86123939118dae4388d6c34f851d1581a364fae42560620f2345b0e3a2435512a44cb51720646e6246c6b90c8c4c646899864860705489130b78ea231b6baac09f7a8f548c9c1ad1f5c8f948d231b44d5625cb71473fc4c47d114fae49891b4ce3227c9726e22d77d81fd57270f5446468b6188f84cc9b4bc7e6209b4bc7e43050d77d92d3e43b97a47d3d35cc47f9726bc852e5fc6c35ca749ce6458d72e49b16c9e8ff35e96771ae4daf52f197982e48c9f6d7459051ae8b61aa47a90648aae06c110616632476362e44891941bfd1d2228e8874152ed74588e9fe970102d78cced2f03035a5e7625e3693081b5e4235d3d8d847cf449bfc3493381b5e324e5198ea2de640c10319445ae971134748ea5e6628e5bc4c4ec76060bf4bc7636932368c89f8891120b318a8888f3a4c6c5bc0e3a26681c6497c6c2769781c45ae8b7d834c9c35a3b1b24282a3b0320627b1b4f849c6c1ae430348ae44749181c4c47426b3d4592f118db5d5613a8a8975f9390978b9e74993a441f66749d1b4983fa064f52193a455625a8da4446d271d11947516f34bae42628b24d524e51946c8ca73034ebfd96b5)))
(br 138
(br 97
(k 9 16 0x990c2a12665f9f687a444390a489322854e3ecfe19691a84938fefb33d8c414a724d7229d321333924c232613da9d425249317e50a9d233f0bf4985fa643390e6ba858a8b16e1f64461eb92f4fe067a49331d2829cc3c5ba44d7629e46598a195f6418819d482906428933a9053150f6350895a9c9b3ec4daac87a0c1d505499051d47b53848974754bc6290f34c450ea19f8978872de0a7da4c829f6879fcf243c2e8cb05032a860a9321e9186582b1516a9156090cacab9fa9d421432f1427dcc44d8fb4189350cfd52c718a87882a44464d662aa5061353ea6444e8282a44c55589126aa7a46995f93307b91d6c48e0a2457f2b1414e61e1e4692452b829413e53948646c550abc244d78288352cab879f62822660a8ca0cab10528d1e20a97a46751750652caf28c95a970f43851be522a153b041f43ec8d56106a928df6246993e57e49c48df2bf146fb07db493d888fb15ec535c8f14744d5e7d9cc3cf211143e62a91f74922e538752ad8e44491a6b1387863c4df7391394d61e2731391be54235c57cad33226ff10635d46285172f0ce63881a697a4c8af19d2729cea29c509064c956c79cc8e329d)
(br 101
(k 8 14 0x25cc782cad1b0b516a9da4a47270bf4e840d63391235fa0a895a94628d412432311705548a314144afd231d15627c932160a2ac22e8e935a88da7c184792260a4995641445bed0f4709f58c8d1751ae454e0a49c9391d81d1d5610f55c445593987c5c909194f93946557234e81e68f0525688911939398eaac4ce0a2863ab721e90a8243e731711715cb751e8a20cab548794857213f052ae3245cab9cc8d62af14240e0a22c931164dd3a5b90f0323b1b5a8a91168da8421d6a5fa758e20b430832448ca72759bc0c4753958c8d5eff)
(k 9 13 0x17b3128ea124651dfeaf11648d5eb716e5f84c60aa0a4d6a1392fc8397a1c419525fa4c41add42c724e15e7b24d4e21c93638a5a7c936b88297f3323282a473f0d75097a1af058fd2c2857a4e63e45c3d6e126bf0b95fa7c4c5495b9314445bd257f1d16e2dc16f4ba4ad62ed78da8c4f94117ef948824682bf8e93d04de22898ba8dae2a71b27ea309d989539cc3c9a939639ae4ad395bbe428c936391f5b8638d78ca4e98a2c1828798a8e8f058992716e0ae7d47d8f1323e31cb988c741f5321428b1428363891106c74e8a90f33962abe46ab23a23a5ca4e5e9191d7f895c152344c499235042655f3955c748ea72ff6388fa8c2668fa4d2b82abc1164dccd2f0933e893316932b82c4c22c9b9cbfc44e720fb13a0895c16931d5b81e4b957c148790f8e8475368907957a4e0ab711941431ad536ff6bc0c439174d92645d2340d116082f53f4724e5263b175191120649905609494cd39099d1e0b3151ae48194799a471312223645a253623645c4c82ae5524cd7511363262a4c6d471d5b84e6471308b5b9562acb74dc758e222a303cae546931466397a27ea34988da8c44b1e22ab1368191654982267494e488a249351adc559060872ad425bd241fe371151c5daefb)))
(br 98
(br 97
(k 8 12 0x48c55c1c52e0a559f67f20a7d87f55c0ca0a2229e4683841cac438feab98c3c9190344c81c8cf648d0583a2c23f39799414860a2ae220a937c14bf14745c3c43d1f79aae6240c829317985ba8f3f8ec4c8e91d7d8b70f2d782c7cf61e4508f255ce43b94ea9081d1d1f3b94e999190545c4c60b272631f24e98a3f0f15687c8df2a3064aae2247e0a1925597f1d12b5f957110a9958a92463f053d855b2455aa440d9255c860e4e455c9c82a1f331139ccadf251c89891908915f89123d331ec8b64d6c828f99e903909179ccac49eb64e4a9a39111171dd2b398faae46af)
(k 9 14 0x3ca5d053255eb712d12f056383d93f418a94bc14888b782b255e5fa4c5b8b763849aa4b76bbec5494e5f822d5b988879cac487926a921e1cd1d5f88ea4ed782a9d8ef325e91843c4c87bd5e61f613291919bc2463a7b08925cf241522930bd919ea49d4789a7c14e918988ed244ca1f317abcd7e4744e63ef510f7a84492f5b8ec6c9ca46fb0bf29705266fba3896a46691e48290581a263a3e61e48d0f10efb9cc4d6e2dc2de970543c0f244c156f030f62971347e0af313e2856f1b2224f9e64452645d116088ba3aada242068988b056efb6ba8c11f2256ea323e2250581b1c4590f5184ad129cc44f927298a5af363a1e2623a87a2443d12c11321e691a6582bf0973c8519cd522831344a2246c44c7489d1de6c77a90f1531d3253d47c3264e175523e6731314790a3a30623030888972a6830f0f254c743a8b187ce4c9ad939274a92c49083ca549dac95250c45c4e72c7a391112a47ce63f235791d12d8ba22a3222c7116578f9222896385068ec752c0ab3113d123dc7d471308925eb25b8a38b84592ea915b47d468988c6c24f1345d1b1392f9f31f5189ca6296c4d1b63bcdaeab))
(br 143
(br 101
(k 7 13 0x49d1b2367cad4a32627cb1c0caf3276794b51b5ca5c48c48e72889e42acf34b8975ba5440e93055c8b924e7f9e44b931475367fc14938ff81a1d6a474ff638499562450e23a9749d3eb951a2446d034d88da6d523fd8e21eb90cf1d51828ca940d338c95928c3daae732357ac44d90e559463fd1da685162eaf15f1d4b8ab474c33cc24d6aff9890328c2ad36c725c566325643ccf4a39cabe469d)
(k 9 16 0x46c8e9630310344b042732381abc608c124443d1d9191d81a5d12ab2267f8e6548b58188dbec2c63a7fc0d2e44c8e94d82c0d5e93055c76063e47ca46364c51325b1d7d92352d0f46d4e3ec5c9ea9f26e9192e2728748d177d8f95583eec73182a447a8f989c3c13955c3e26818a6ac6657dc751217257a7c91a0b0f0f71d58a8c4155e182ff4d94b43c82c0c9792f5bc6d460a113a44a5d36c11054e51223a6f21d2eb512e414973e44d4f6a1608975aa8de62bc2b65a96f2d4fd124ea8c44c6c24282ad52e20a892d546f355b5c41444b24fb8985b9832f16a44982ff818c9226890f69d91857c8c87a3a58add4620b1312b829374b5123fcd74bc0d261ae89cfc3a9ae35e273115e43cc9899316bc14226064c496a26271d10f4e626f90b74d89d57c8d56c72060d73dc646bc15463258e5789fa8df64152303dc3d239fa8c2ad051563ac8e7ec70753d891cac48d527b64abc8787f1cc87a45562444d232612422be327550b054e1ec6394631e460f6a787a349c9f2474d723b0325f2b146f30a73a89b1edaf4b8c8889f27b878af29cc791a849188e9ec3dc8d524ac3e61e919ed5ec919228d394651110f9cbce7e44d1123287bce62132f344440d2779c65821cc96a1f3927a96a332752df245ca70f6c791aac81a4e49c98a1d464452363bed3ac3))
(br 153
(k 9 15 0xbf0c1439261ed7e35c932f4a15b8b78da8c60992142c18c8ff2245c8a17aa8c285eac15fbcc3d87ac3e7e43d2310f3dafc23b3f3da854632441521839f32b0bf21e91aa67a7b5790546490a468792752e32a160b0c5e881a1c4ba7c21d2ef35a8ff27c908811064bd6632f36084fa8c7fc0c8ca3a91bec7f851a66628cbcd7e11991af44d92e4990eb51078b9214648ca427b91abd96126a93e441d3e539393e5432322e27ca7918f90f6609f25b0d77cd2c2bceb23508af41c64468f348d5247465c8e7245d1d8c87927298a85f30f10f9fa0e9184f5f32b12343e7a7b246cb57b241034cc8e429886586b5ec8e32bf61a74439fe25c79c0d365784752efb11d4987d459134753703206a904653d91a6e06af15e47606a35b848e629b2627aaa42e53e45d0ea311948441c5e0e4e5190f2429534127a5ca722b36d8ca82b721e8c92183a0a7b91abd96b1)
(k 9 13 0x1eb03020e630f325ea4db2c458475164dc0d6e43c8e9ff0365ad48784da867e7d91381887cc41bcab5cc8d96a31312763ee2281a245192628d035585593179a849310636a15167d89898a428cbcc2d46f20c93afe62cb7f8f32067b055d063a88a25eac712b8387d2ac9f9ed07898416329f9ec8ca8307818a30434d8793dc0c20d524667210e06324a143d274f823cf250c0cf6cb13215d925492740c47aa62249e322a4508d703909191594758f4344e72ab91abc3fd2640d3640c932069b0ff3d606a92267a887a7f133d506a35b8c9041cc61e64bd49b04dc8d317fad420e46a365864c6c419570325c0794dade06206792154640d2755815cf22428549d921e4c92ae727d1194e4a924ec9218b50f30f21e93b24ae8f232418a94f8ab9c81e957472dd1b649ad9723579113d42ddae304d755c6c28cafa188b28c28e22bf9885ba0c5bad4ab6bc4c51a1e3d5318d810b1b4bad4c16bbcc48d0f09d5fbe54648c879f32b578ab60b0d4f3d)))))))
(br 96
(br 98
(br 125
(k 7 10 0x21e79879c345bc3e76a516e2de5611651ade1e29de6b90cf4b8a15387b25a50bcd462668b0a1a5a8c2751651c0d6ed70594189740d6e638a725c9f69883292449f46796e81a4626524890a35b89f59d3d2b5c87b19e5ba2ca0a1a9e9424183da2f2d4bd465931daf11)
(k 9 15 0x48d113d53ebf0d7948b94a666b71ae5f8d782b3c35e7a57a621234b888f987844b5c29e96b75083ab3c9f13e1a4f55ba2c4c8b749eaa2428896488d2e8e7b5f848dea8983e8bf4cc85fe14299415296bd2c6b96e3d4d767a2e0628440d11678989a45958d6e3e4891ea994fafc3fd3245c4cbfc98a8253add42d70f94f89893194d2c3ea5d6f0f8da8c419294588b29c5194ed7262c7116af8288b29caf14b4de5229ca3a2c9998a8c11598a52a545b1d423d429d5f2b131899153588ba949f096998da8c8aa2621c4cb1c949f24c542a78d9ed7ef31237a8578995cc8ca595e81c147aafd3e2bc7a95ebf79850646af1e691cc43796e57ca42a5ea27d731187acc9395e81949133214c444953418987ba1c88bd445abe560a97bbd451d16af0a957cac9095e7ac0c1eb23908c722e6218f23aa8a72bd033dca396ec795c4d062e52344453a2f292362e4af919454f626f90771f2a15281c54af92a55e7ad061e44454a462a622f52bc485118b93148532b94f891c4d2708b579494f64f291277a84ca942663687bd57e25a26542a53d58f3179aac3cc8722c97a4679a65424452f21f2314296bccd21165594e69117b98a7a788ba5e56a1256a7c0e76116539a49795d91a64a5a4721117348a4c5d13110a5889112829092ba4a9542f98984b9163791143a9cab1234a5113e5570f06f33c50a7688a1d4e9110e21d5646d1f10f3b13143a854ef35c8444f9a5a8c1dd462852e9111547d46f3111449337c83b873454b7314ca7dfe28cab24679a9c878f3518f355a240735390ef38da1e9909fac91b40d3221d72122b911b3992e1dc9f25e069991851a449f2e4a391f4fa65ff2114a4f912122b953c45ead3))
(br 103
(br 107
(k 8 13 0x20c9b86bcc1072199c0c9d903116c35c844c6cc39891b40cc388ad4518b97992918645ae607050204b6974a4a9bfe3e888ff4462652c45ccd8646c548ee7aa2c99a960b71b8f9eaa304f6d74917a998d88329cb5a584da76f509f2a481ac96cbd99a5de604ba64b5449294ccfaa30f327ca323e96c32ae4f69e9fa4e2d49ea9e979d866ca6668b0f34c8f35aa660814bad6762533314a5bced168381c647ba2a2932f8d84589b256664cdef0d1361732d4596f1b21b0394832aa425e7e3ce367725e1072f19b334baf429499a7641ade53038c881a2c9713f40d1640d065911b7ba6e22fb)
(br 121
(k 8 14 0x264136ff13653ced4a2fd9b0d1334d94e29da6206995fbd44ecf54b84cd371f8284f6068b5a8f540d7e1ac8b0d69723e26a2a9b276a769ae42371f187034a89b29cc31a6cd86812e53b4e1b3b097828a769c7c0d68b4b97f035cca43361a10d69ced1f5cbe45c93617b1b1372d4b9234a44c97225c2f6661dd32cd4d8ae8aba5d373b53c6d156991f2f43b91b22b3f4ba6c19b1f4bae44f47a2f51f32a9df61525e8fb29e3e89266b9829294b4f55fcc48183e94a7aa8d323d66629499bd51612e63a95f628c81a2d861dd0310352d3299bd57e40cc32668b0e6818872066b45a7c4596a999f6975c869ae469b0c20d8e30da62e53b3fd2e7708361af49992f52d273583da5c41b4e7627697a66972668345bd54e2668b11f2f4f599a8c1dcf5539472f62ad31498da5e9d9f64ec5b14a40a469dbd42c676bd99a5d3719)
(br 79
(k 8 13 0xcd20666c8c81a5422cc33c8d30d64d8b3234cbd448d562863d4bf48d0535a2e0624705296b5246ab61ae447cf56991f7d8ab3ecd311230cfb5ccb44daf51f032aad32f591891a267da247da3eb982cc42e5f652cfb618f5335a647d2717a81ccc3ed7281828cd2e47aa062e26681a9693b0c5386b4ab3469a6c81a3eb991822d8727226a30734553626c956194a7a85e9648f1371f66b4c359867d88b5c8b982c0e8f1909b89933618c317e69b361a1471319ad31a6c34a93511f55c4c55b0d72f914a34d3617e6993d32a961a26d123ec7db0d2a30c53b4dea07924489a18891e47b9b64689aac3c91906b32cf4892fd17030a725e361374be929b7b94781bec11e4653d3586b524cb4b5a87924556262f77db0d7311)
(k 9 13 0x4eb4c89a8c265eaab0bf2acc33ee6234dea2aca330c4398605b44c7d9a243234cd2f7ab4e32a70bf40d4617b314658614647cf553c65a60d3668a761c65f69508b4eda6454b77d8459199db4c254e64462afb40d4a4348926244632611f66989b5ec54889f22644da26624444daf6334b2327dc0e261195ea8c8cc0c8fa92416622f4a3294a78cb4c91a0a25eb12dc69a9e32fb6691914b0817db4e32a7255862269198e81aac88b4c29da681c65ea12f8ca22fb1338c933230a76987cc7c69c44fa31ca327a1f53a4f4d88c9f60713119296d353b0c909f23ec81a8c1ce5e91a9c14f3b69ac632cd09d2068b8ab26e46999092334e2230d1323e29e5ed340e32f5aaa0c34e3634e261dc918cd1627769a6e3e888898737d8cd698d320a1ce22fbb1cc5121f681ca469be4445f694cc52a08b5fc0c88aac132a7908a788b4dea131485114a54ed30ee40cd653b0c61844a2b117d882cc48905b3999b2969a6c4f5550fa32a2c449b62224f3516f29486067aaad7291))))
(br 123
(k 9 16 0x16f4b16e8bafc9e9ea50a624c6572309f5fa1e43c9b9185bafc444f55fa7c4f9315b92e54c3c4de5ed78da8ca49ea989721eb17262868914ad4341324e624498c3d462524f62290ae48f8892e622574a950cc42ba89264a99887d192a78886b1f4a190bd6463e44d531a3c449ea4298a572310d4c4f51213d532a1a393195d044f5f30f0bf86827a4f417a88bd2454d0542c989aac49c26ca35bae4d79492f1ae43d135bcec4a4b199a5cc156f1f988559634dcc415731a39931313e292a2a8d6eb911b25e9b4fb5e22fb0a13e42859329869110ab94a84435119d895c7d119187325f154fa6e6244458cc43d91743889285564f1f24d53d88923989851589898a7c7da563263e08998a1a9f21e76a721a9891710ea794a859a43c539467d9371709b9d90f88a1c1b522ab5c92115626cab19b0f98a432310e5589f11f9d92191aad4f117ab4c4a89f5c8775090d3d50512398a52a11427ab254e121afb250534c27ab94899323129649ae2531f4452a0b54153e6bc7d115c8c9192525314a50e6513e649dd42445eb4b358c90f587a54d720a878c952531329233b887993237aa84f62970d246f51234f89ec4522b913121e64cd6263d53191a85562acd315282ccc1119ec7d2f25f314f91726313a39af4b1ea157119e8ab416624f4a1242f522331a3c8d3605b9594fc163f3121a2e4c98f8955e84ec550d29f0f35c3ba1ac950ca413b499790d0a7a859349948959e86bc144daac4d942879af2998c45f6c3)
(br 88
(k 9 16 0x2ccd366ca41172b81c44819f6599035f9a640cf357a5417f3381826e36b1a8f234cd5e1035f964a907fafcb254bcc2fc8195e0ef3b69a6cb2c9908a91a644cfb40e8e03e985a657c4e7ac9888ab3ec4ee830f19af30529c429da6899d848aacb393b26530d13343df62acfb4a58e598cd29d471474d9a487a1a48e0b2969894acc1849b4a52a09f669234bc14b544b4d7a1f6952527d106226599a6a714b58d36fb8291515669d1d6a898890f2acfb132d3166265a61f6b31f60decd53b4d130507f956d344ad63f3118e698d35e89588a06147a5a4f1140cfa3cca3206b312ad317e3256651a062cc8b28da67d7f844cbf2cca988a2ca31e6970871fe4f4588729c7719e7610ebd8a91f1dc44af52ed328e7fc0d363eca317e0fb3b53b4c9d8671656e34d2a26c835fc0c7d9463ec95818f36397e77528fb47c1f6667dc0c9587d64827aa6c5e3e1b57a894f929033a253f1f53b4c9da2e7d8c927e061129f43d7ab3669033cc5f94e7108b5f841992b7334959e7154d9f422e0622de69557c64598b33cc59c461e10f49d03a0a3eb3559110ab45c8cf31473ce427912e48d3381891a67032c8f398a657e2ccab1671725e52d479187d99c3422ca71f55646c3ec7d671164891aac29c41a4e8b63bcd031e648cf353a2f1f06179cce32f5)
(br 83
(br 148
(k 9 13 0x2bc2dd42d719218e9b91aac0b74be32a16b88c8899eb5c50b3592414a117a50b343dabc66b2646b30ab2dd36254284e6bf52828d6e9143d72147170a5a8546b76bbec439564ec4bd0e9da854a284558a143cad0f5c88f9bc19295cbd4246d0f236a19da1d9ad31f66994b3eca599b2b8786ba1f0d1a695a08d335d0f122b9828d317a1a71f4abec2f666a5a0c7dc3c7db5c2f696668d34acae3249c73334264caa90d64399b0d64853c35c66973322a638c764a1f2324e31e0a2454624e87c652afb1213355e52d0548435a558e14ba490f2f4849510719ceecd69cad42c30b9828c349cc94642e5a73b3b88da4f190ab3ee4f051870f10f5c89561a76d38f88ca0c64a0a4aa5c86afd5e0d651d2cd343c43916b911b7d93346d4b8cb5c6b972484955290f3b05fc56ba17f1b1465fc3e6a21ca32fcc3868c335d2a18e87b0d53311f64151f9894f534a925632464fba4c9d42f3)
(br 138
(k 8 15 0xfb16a50469ad6222d4599e669c145a8fb3ce0abd0ab8d9f669c451331112908afa089aa92b512346d5f417cc3455832cc432c860a414ab484f95a8256815a97ef3578fb34d17122ab22e34d0e55ad43ecd340c1622b90f31e691cac995ca2214a34d2332d84227415fc35f21f679af4295e67fa6430e0a3ce8288aa44ca22b9988f345c95c4428e3628e262fde74122e4ae2214b3179b4c4ae22fba4a8448df6559236989d20443d4699618a312ed734de60d330e5e91d6455986f924648d867fa64b65241f6564cc89cae8a24f13a4be48d9a613243956c3156d33ee8e8781ed4645c4d1b3edae1f2a491349e427d79d054230d2326689bcc48cf3598a1619572724635e0a48d9afb0ea40a8d7a20b334acff257231364583d90ebf8d893d354595bcd5f19)
(br 143
(k 9 13 0x4ce4687cd48789b2ad9282cf45c844d12c97a849e26c99a861a26c9095d2d86d33ee9210f8da8ca5844b2636b32ac64b0c449862e54955b4cfb9ec44a49724ad4b0ee95d549ec35924ec284c9618997a9d49727697a2f4b0ea4ee2ecd69826ae60b210f330e1e264b955854cf4619dc9b2e5f62ac48d9a618fa991329d698619570f132d31234cbec2ada6893290f48cd321e31e46699dc87a46f50d39587a9872354a74798b331e462ada6335f6895089b1a67da234910f4391355a2469956b95a86b9864d891b0da6156799872b50a647d9e659863cad864daa4b91e624ef35989f2accd698d37da260b3112f6b9235585c99b4b4fc7fa7635e5f1b598a5166b90a35bb35f610ea31729729a9dc9c9eabc4bc6f1ed2ed7798409063ec41c8d3ac7256af15b52d4249d0f24ef37da8c55847b1d33a58c749e5652d3f1e7277d9cd8627c4bbcc50a942768179ae43a8954f956484954cd3b79bd4184979cca3a5b0c14d44d8e2e25425a7619d36894f8952469961b35a719)
(k 9 13 0x3262679c340c393cbcf38cbec2ae36236f36b9664c50d3eda73b0d38da1e153550c35490d46d0f4c996461572323626646d39081cd5727186559e70f21ed30ab3ce1e89a08d343d2764bd446e2e919234ad8648d1b2468d9cc43d6b2724e8da5de6af0ab91855cfc51d2e2643d861aea309f5a843a2592b30b3a4aae3612b43a2411b439f48964d2c276c9528c97a986610ab4be469588ba77498d9cc97698c91464bb5cc31a634d4a28c83325ae43d86590ab9f9178da6c152b7989874b7dc443ce7a30ccd49d130d33ed9a89c35422570f17e61c5d131e648cf36983f984cd61c35ea15e46d1350cd53d1e63258669c35f22fc09f44932d37a97b23050afe3624e54bd61ef31425ec16623cc86b4c519e661abc073a4a62bf799074ad8628c4590eb925cb2b35a6a10a313228572f35f8b910d79a5c91b35a6f59081f6b76ba8c5c843a2ca36bbcc5c94a4388766b4c5949d39879d2546c304aa8d9a3cdae1cc152a59d542a361af4518970f67326c379060972f28d2ed779891a8d860cd4fc8c458a0c34c212b3b4bbcda6f514643d2b2468ba0ac919a54a0d8610ebf10e8349c4394241aa49779abe3333))))
(br 78
(k 9 15 0x166699e610634cb7489e69b7dcc40defb0fb48aad7e59c9c29f19798f38b851bcca58a381addf6d711e40dae0d781c64fa1a67dcb4445039ec143a907194a869c5d0740c52e564ae1e4ad0f91cc481931a582232b40d0ea90ea95308953ec6542c30599a6b53ec1a6b53ed1311988419e69b1f6d70f3619377f85366eff3cc61ca5af038c91110561a22a90b77d90506b95d2d872907d899fe16f2953428cb77dd1dae535454c4485f294d1d87191f693a267f844e3244df7471112de972b61881bfd1730cfb6bd254315146232d712ef559831cd32cc59b5d133117a7c851ade92a11313fd362cc7fc0c4d95951bcdaf195a82ae26a31561e673454974db4e2e13d89c4519122528ab3ccb74dcc5f60694dad44f52b26c63a0e0a4c498ca5f669a5488a624842dce66391127d2e920d2388c93e906c718ed340d36a11274782ea4683638836b8c740cb3256d73e854adcc706b1bcb264a3c63a0c939277992981a1c6b98e7d508699f6753cc9f18e834ac64908a18889fc0c23cea6b8c741d2e32f561c7c226a15187fc0c518e681a44c94d88727c5e89b1fe8750c54465ea9769832607193d48c90669a5428df24c65251d2332632464f920a2a6427c90f94854ca4a2be6326f1f3352dac94386b26d6ea1619193ec44a067a9035ba2c8a9314552e0de7310e9ea5e321e72113d79c660622a4f632f37da6c44d164c56a64929878819ac5b2529b129819ea50a2e32c31f613e40cf579a0e3210379a2f195a845a1c45936c30e64aadd42a36b87f9e7312322dd17116ffa4a8448d16899497fc0c798ff48c9f45cf32069990822d3f2345c30946f38cbd57f33)
(k 9 14 0x2ac2329b81881a6c66a0d2efb1f6206b1bee8e3ee1ea3064a6d6a0b7989929b7db1c284a93348c96a971e694c0d36414b544494c0c3fd323fd6b1b20a2666216b1b4ce32f351b5c4ecf36b896a0ad712782bcd0f9884ba4ef340e321fec92369d89dc65317fb5c7f89714d5667b036ba4ef35aa2e09779a6c93a1e0b69779ae41025ea5de616ec98cb35f6b326227c136f38ca5e663fc98aad6a17266bcdf6136ff055d15e6b9136292a289ba6a7e32cd8bb4c2d53630c4d97eab8886b9232d536f90b54daf4899e63cd364dd2343eb62fe36af8687db0c618fb30e2257a7c57855cf4d33ee230f16643d05619f6d75c8a30bf9192389aac44e3648e1eb313e63923253175fbec4c61e1f24ca6ccd4fb4c45df6d71417ca524a432cd4bf1365f99b411aefba486990f3ed674f1477da6c14a499490d4cafe62f350834c43bce1acd2e42de063ed42d715659935798ff2523fda67d9275d682f3a48d33fc879f6f316a998d32ddf7058f85bbec7d98ef32ac8d87f25de67dacc3ccb327d9a4bcf34d8f37fb4d7b311a63cd366b8b9334ff1e6d72d85997ef344c48d3e4cc8b3ed6ecd0a94156e4ac565360b75951ccde6d726e1e723a0bfe06293130b334d3e91b3469869a653e0fb4179bfc19b415485bca692d750897a267f9e69b1f62649f6990f3ed66cd2b27f91b2d56626c97798f37db5d7b190b77da4e17e69d25fe103146fb5b94955a4455c3c55a2e7da7d720a4a8e6f1b16b0304dc0c4da8d6efb6bc451315)))))))
(br 100
(br 98
(br 105
(k 9 14 0x22e499eaa712eaf13d8bacc25d235786b53a442e65e45c40c8dee22626a123e25ca7918b30639da5e2e48c4bc5d5e29e818e87b2cc8989ac4294f22941e4872466b61abc4b8da41d233587aa950743a9d2214f1b1f70d14e61cbd4209729e76a5086a2d261b49153850d3c8694f3b4bae44894a4b86d25d4eaf58ca49185c95f1740813aa72be273950be425d424bd2325c4392650c1d2215b4cbfc48d0f44d32f55988ea4643542f5091bdd42c314221d0b135593d4bc3c92224697c34c2f512e488c2cb1073992e4887ba5f0d30a854a08ba5d233d10b135790d1231d44c4f92eff12648e724288dc5d2eaf58d045295e4356229495a46f52923dd137c9f5562bc4f55ef909fa5a9447cfa52acc4f5f247cf79d91b7fa5e2e10e4facdf62745c9ea2ad4a43d2c4889dcf54a3d50e6125e91a3a25e95a9491a082973b97a95f67323a2adea29458aac939da5d4e29cab11357913559ec3d86d55c8c95be430a5e40c47d2e264f5eea561c4429c7d4ba06184539ee7314e47cfa50a5d035289727683a9c81a5645ec2a514e8babe3a2ac3e94a48a069f11648a9c81abe2625c4cacc4b89ea5cfaaf7f90324481a84489f283a9c4f4fa4c91d50aac4aebaa5a06a561843932b30a145932ab0779d98693126af132498b30c2a51b51641d22a71eeada660ee35c8c9e9ef17a783b9ec9e9adfe4f52b07d5799653126539ee7fa3e47e2e779da5d7321)
(br 87
(k 9 14 0x11e4b88f2149729aac9d8978dacc419274e41c5563dd3d40962a94787718c8348841adcab4b858a7c4e94a8314a870a2428f221ce29720e2c4b0c86469129b2c94a428887ca4c7b798a7c45212224ec3ccf642a5598919f311485415587ba44489239cac4a2a4e9c8592c69f1103ca95621632341d23410b13690a4b8594e9222743ca948b82894d2b9da5c91a494f49c93c5cff10a45d2f3b10a93c8e7b21659f441850afcf620490a9424c879da36a959a9c2fcf74296289a4621c8dc5d235987cccc99859cdc9743cec3e666b72862424ee7af9999671715248893c5ec2888a18295b4f49eccd6320a4fc9e421dc2730f8ba4e572dd632365911247210b748d22509374ae425f85ba8f2b58ca41956e2de473381821d233d414a0c4c0af239c92329652b179a2c48c873e55211748ec339409230f62fd4a8390391ca52229224491a157f292464adf244d237b9233e60b395087349c528f78e883c7502a910a20f3348dee24e8520ea989a84bb8bf1e7139f865c5e4643e0e91a09270b649d1655c4d031562fcf62fd4a1533d7ccac959473dd5b459962fe522a60a2849d214828d67baa557238888b2be5f8911227b0f65ba2e475b24e41e664f5331423bc9e46cb02c8e7275fa472b1234ac831f5274e88b5288ea1542ab2569c9239981ae5665c8c65a0eaba3c0e42c3)
(k 9 15 0xbf11248e22b705fc4452c86266baac5bb2cb09427c882ccc55c4d239092353c898731074b529f291cf47ca46bf88b0c22cff43845ac414f1b43c45ea1ea871f693206889ea8b5284fc8c49c1c22d174ce427b8fb0534bc5c91a2e79a2e4e13e67087a4cee4fa2c8ba5cf79da947ba522948792e4fcec4fc8c58bcd1625c8b4462ef53fd963ecf3090a228b5288b3cdf25052eab1ee267173cd162ad2e43c8bccd213ddf2cb6b8a5a4655c84792229ec1488a1c598f65583cc8d960f248ca5417d87b1ea6b32e667f13e2454e41526414fe3ec83cad0f0f1074f86b2ccfe2232f41449957213bc0c3e6662223da1c52b5e562265720a9ea266727a8991152b5cca2852910f117a856d4788cad2323a829f20f22c8bb2152c9c95852c868f033ba2ca592d444f59193348cf650443c45f66583b8ff2355890a22a5266f91433b9eb2345bdd86a9)))
(br 123
(k 9 14 0x19abf19ab722666b4c2d54acb24e1f7112d4d3898899f2911f68da27116baac579ae214af274a98982dd56226ab6399a897d883c74d709dc1cc6458f98babd9610b13699114748fa4ef923a3d95665c1d86a1149444a54992326489a471711388ad55622d331334bc5c88a2e558f944526b5658a4c4491c8488cf58610e1ac9e942cb8ba5c22e76959f637888cbc47ced0ea712f959f6256a123d1f1117cb2c44512fb9da4c5288b5094b3ed4ec3113b39234ad137c8a4c449ec84fa32e3e32c90a93075082146d9dca489be44f67689c451eab69ae493844d4dae31ca929c52ad51727293be6262dd1718f290a563852aa5af117d8ab12f1707daad4a0934bae4498c258a956a1073ed0443cccb509eae6f93a9631757cec3ecb555b5d96194892844b8ab30962cb11753889285571311753b34459f61132f0a69732e76224978b83e5973b49847d4e5aa2f3b55ae5a6129445f6a72ac5793248952508a9889ec909172ac89cf6224cc50beccb94a942accb94c1c272a5c7c1ed1648c9e2629cb91163da84cb99be5870d11729e22505172a422682c7898504fabf284a9918a92848399b412822a623132828894e1d5295089ca52a166894a85532361895adc5892f1730c45cc39491730e22a96592924629696a7030d430d94843a9c52b0e22b91429490732c89a3d0d24683a868247c23cdb2388aada6f5)
(br 88
(br 122
(k 7 10 0x40c87a4eb31e6c7246939033cc8b9e655c8e8e3cccb99abc998c7308659671729d3354c646582ccf566116ab13d91b2d5e63c441e6972468b40c53c6d660a722cea42acc29516cb548276a759c6d0323622d3f86bcd8e48d03246f31272a5228388f21c8352852a142f94a791412de0e913e8a50a92b96f2345b2d5f29)
(br 92
(k 8 14 0x13345bec4dc0c7990a29cfb485198f9170938d90d81a2c8da9e52b304ba468b8192345d56484a7ca5e612948927081adc57a387b94d751627cb799927116858bc8c8ba670765abc44a4648c5599657c5e7a15648d36598f34bc5c2052e19d12a78f8a71ec970a74491f4bd6c4b8f353c8e661268506d4f5334593d4cd2e6128e9995e22479a2e814b89322e99a5d0b398c91713b4ba9c8b9f653d1c538a510a434ba978bcf62229c45a843695f190db5509b8bc7c4894f4ed2e24c9752853a2c53a44933ecf441d264d8a541d4e1aca14bcce422ce6b2770d28420679528a12cd0a2ccda1e44b9b61a8b0914d93da2845a84cb2be9f1722e166851b50efb112488af10f3b36a9e52d3)
(k 9 14 0x23d3993b2c4e49321566cd09b7f92e4283fc4dc5cf38fce52966b4c10e42c4c9c91f4cc6125e42ff6988b2729d0ab9093345a155e26a9c895a0e7d90b4d9aa10d37f88b2d53657847cdab334ca1668439fe1428b2cd4ac70a7286260faa72cca1528b3285fed31a628566cd3091f0b36389b266a12cc4dc7459bfda61f55e810b366845b1caf2ccfa6d9c893a06af11f4ed03335a63355e9b079a2d8e335a649ccd57a9c819a663acc44cff698a51a6a724e7d57857a3e99b4d9aa19084d84799d4a22d5ecb0fb29e3645acd531909b206a5599273fd9626c0fa8b52b2d6a1167d3fc285664ed1b49879ca516a563832cc281a1c59b1c5a8da14cc2a7142971424d852922a7284c281c4c9ca660774ec9e4ba6c4f92252b2e7aff6990725c5f959246464b8973a8da8b06d25de625da6a720e4bad46988745c8baa49ebfc5a8a145c9d96a51968da7220e4a646cb938a51b494c1e067d578fb2820de792bc8b94c0c22d2979b1c5792e48c2473390923a0bcca0c5c28517294d93b20f172824fc8c9dca54ed32367990f28503948d31a7178facd9b0d)))
(br 83
(br 158
(k 8 12 0x22e268907dcfd1b88845c85115288fbcd2ed72361e68dae5262273f43c529731b88acc1168da1cd75990d2230f61887b0c88acdeaa907f619f630cfb33845d12fb2cd163ec9789724e42b38db340a9408e28b2423896c1ec8b38902b1c8c25dfe43e2e91c6d662d4247275992e8114a204fa102975cc8491798a93353317e1667cc4cb658e475b4ad86af087498a5274444fa1854ab5112918993925c4b96a529230d57848be4a561847c9da4cc28120e4ed2e7ca4491a36898b347e772114a4ed2e4ed6a25d23115c8246b3a0984a089da470d94a440ba97488c3117a8893d44ad2f45d23a09c445cee4351b499ea9114a4ca1a45c935cc859ad3)
(k 9 14 0x895b90d153194981ed16bf2a542fb08ca42bf57bcc509ea2843fbd59a1ed3a12186a327ac8c19a592a4818c927274cd0ea4eaa5427b0bfa48f98c9eb2b57b0c21e323cc44a1d72334669871921a9c84592e818c95543642b94989da2666c34488873ce42b95792f112839f31314b1854a838b94bc844ba0e44b354209750c6479987417ab4c21c93c4ccd9a8af34c579a6b918e579a6f512e57845d9a8969a4431cd39784eb1c598f6af34e26112b366a867234c1f6b330d9aa925e2bc5c95ed382a0431cd3978c7127619e6af828d32cd9aa18c827643ace372f1523ec91b0d3a48d5f05030d52a13d44991b55a258e0f55996d1b26d5f1313a5994a448f52731330cc24152ed3888f334c799a67712f2b1662acf334cee25e575516a46d2e15f9daccf357955584b0985a6b9186799a630c57bcc79b4ec225d370d12f4ed6613b8da5c4babde6256af618cd4eda71990c7c35c43bd5662741ce32869eb3f618a1019553192761cc6254d25431b0f52867ec3668619c461c445f8c3669170d1567988c9498dbcdae66866cfc9d61a846191b79bd58e4651748c152a13da46464f595b0c43642122b92860a14273142975fbcd5e18630e96870a59da3b211124454a2968750c6404f32c854a2950e20e41d0e910d6a561c341b6220b347d0d9da34999085992f2f0774ae7624c61a7c854241c21a7dcfd07439b522b91e66192f41c59c6d0ef51492650d9088f926b94888d25e8724c1cd4ac350b35a729))
(k 9 16 0xd31ae40d1b59986186a56999a30c1f4b35f9c55e166cd4442be36978d743a0a7154c646588b6184124445a95ae1036bbccc3639a609da6e425fc0cf330d5e1662ce1ef30bf528a9225670334d9b0d0ab11b5fabca9388cb206d72fd2230e22f50990714ba2e0625de60fb11484f359888a3c2951661c34fb699212cd9ab90f5599ae12f81acc398cf076188c90d2fdea2fd4af314a7ac6c95b0d8e12eb909da9e8b2657261c85a611b79afcd321e8189dc0d160a9a0d251905545d3e36b31039f903459a6c366a84137215786393b57c85662de662271112f4ee4244e226524ecb24244e229b5a8cb21ea93344db1caf34d863342be7a97a0a811a66193d4156b1115e2be6632c93a76b35a895b1caf34d87218c8a929479986d72cdea12ecb27a1e62221c8d99c9790acc237213ed66cd2427c897242b34c89dc85115aabc5794a4cd2ed35c8485059fb0cc7242d31a661966cd5084dadcb31960b755c0c599ae35e7e97b08b72ac8db2c8d92eb388ad416689c456a22666a85f6c70ab3599a2cc2ae2e3cd177dae4b5b088bb34ab508ab14a3f92eb314a5cbec0ee63d75562ae267fad622d344c7c4b96e6b8593e4bf8886196f332fc99b5e422dc69a4434e7b114484855e69c5c5b97efb24e8ca4649e0ec30cb579a62ddf620a8cabc63c8cf961c7c3e5074383db0d6e0e6318cb93c8491a5648cf98c8cb1ae0ec35781ae0ec35fccd429d)))))
(br 124
(br 98
(k 9 17 0xd71114c61e5fa0a50b0c989ae03de6252d051622de6d755852972f31265291b12688a2d730f5989e9ee98c3c45a367b84f9e68b3de0a46c24e0a8b3de1eb93fc999ee2ac9387b5d960ff273dc3f9161ecab7bc8c48e6248491a3f313f883b2c93a0ea145898c8def051119e91141d56050c4cce7999450c1d1655d0722c679587927a82a2cf765c3d86a9046e3e65cc435d9661c461e3cc226631335c4a88fcc5523cb0c4f9866bb2e0a2e48799f132269187bc4d1f49c7bc8d3e49de64461ec321e7994144626d755830c44899fe90818586bd98a657e2e4ff1e691a1e48e623b91343c98bcd7ec311730d3365915798458f73948445a2626d750a8c87956264a15f90526290afc49a4650512ab3e88b252286624453ba0aac156f798b2c4c57e4a430cc542f3529fe112ab156cb093c4d5682bcdaec704853f2365890c5d560e232d2b88a0a8301c6661c6469f65a5c48d118b92744d2b0f65060e65c8d86ab5488b11661c3c45996958f382a0c45d3348d969740848d564152313e91c1d962570544de68b24e49e2619707998ad99655d05454e6464e52122abf0d30595b0d42af051d234ccc50a88840a1412ca34c89998af4184a314e4ba3a8444943114384c8979da4c1e676cb1564b91622cf213e4ae774121e4f91b79cc4c2a152933504f31e6a722a4b90b1710e79a855e0bd1ee9645d219d9968310e8b912508a1485314ca7dfe4ad233fc93295211235e92344d0b310859594a22b2b57a049494f41e6623d0791889a468898491a268598833c4c9086789c54459154451e79d2e56a16185788b2154f171058aa4c44d0ac30a12154e579644a542888c31bc4990e4f55d5555650a16630f1024a54243d1b98bcd72d3)
(br 80
(br 123
(k 8 12 0x22e5b926bf2630f10f5b97e246b722abf4dc4c146bf4893e4c61e16e63cc64610650522b72564c61ebf131879aec789aac2fc21c9f4dad66213ebf2f44fad6264548b9498a99c4ed2655c3c5586149a4572d30b722a5252287a4c4ae1e8bd157222e8894143e1aaf10e1f48b2d526b99d8185725a9529da4cab1535aade62172932adaecb28a47e5a9488bccc4cd27a39ae9cc4e9249c9a84da1e7313868b51ae87aa483a3e91a26879ae610a593713a3963919d452ccb87ca451d0f5f9234da7662c3)
(br 138
(k 8 13 0x6bcdd2b514a7a57291139192b3cd6a5195e0cea710ef369d8448a6e0f330daea3186b5a583cd6a2d5234189857cac998af95c4e0a0a745d464fc6d133cc22e266195f2b5f85fc5c79ae4c3266ff28e9c861a9d4795c4da7491862cc5588ba8c9f8dafcc393891b2c1fe9652d2f9cb4dfe22c5996eb514e43d6ea32bc4e4f3a08a0bce4622e1ec710f3cd8e24c7f29d4657afc9798e4e54ed389c3431cbf458ff3cd6a2d70210e8787d79c4cff0c728e2679b5e821f435d6f332267fad421e6b9e67d939492fd4b1f545959491f54599b0d3a24282b0c6b96a2a45fa2d8669cac4bd3f1b1414cdaef31865a8c32fcd7458b7156d7518f32832f4858f1349855c8c2bca3a46a33d90521d1655c4ca3a9aa492744e82f30a0c4de71b1e614d5155290abd8630d1369cad4f19)
(k 9 14 0xbd236b70ce0f719519070593d9531921f2b57b0c4867627c3094687898f3245210637994f4ed2643985722432b61b4c308d35e84da32a35b88bd2d051238390787cc41f6929891352c69a972b43e8b1961a744cd362dd5e6b85bd2495a662fc39d2e8e5b92b91c65862664ee1ecb08b28d725f90f35d8ef321e29ec779c6c5e97e3cc991e687a764852fa798572d323283a5687b0d262ac87a36b323245a365195e5f8bf35c8dabd8ef308cccd0f48d466392b57b0c5f95e1270f12242caca4a76a7bcd724ad86d353ca428c2bca38ca9de65e8236a90af9da371953ae4899e62249d9fe98c66364dad5661ff2316a519ff1b08da7e612968da7e87a2487a754657c4d6e3fcab46c43d1224c8daad4e22448e729b5ac4d8e1aea92bd17087c15262dc82a4e62484a37fad59643cc7232658cb87a8c639464652b57a9ca594b415499395e4d8f34cc999e6a32672721e639474b8ca75871f)))
(br 92
(k 9 14 0x82b0c8288d91b2c2d5861ff3748d969113d88c3cd710f147376596a3cc5994655b5ccbb091728cb588879a0acb12f1709765966cd16e6b9e645d56a310f3cc9165ad63e892363cd5e46c82a1ef321e8290543de7154582bde6970a36baac2bde6bf4c8a32fd862a454b2c43c87b359657a3420a87cec116a982bcd96979990f08cc6caf90bcc87b0c3ce6626e678d82ba261ecb12230e56878536332179c556a930b559986414b599a1e17ab1c8c8296b33518ab146c39f84557f1311387acc499aef3458464b57992987acc8aafe3617ea321eb316a4852e48449a457ef357a9c22de644ccb13345bce0a4cd1b35c2b31b12a8b9993322e0af34b889c5cc31869f226d75588dacc4597ef36682642da05671b1336191b65a448a9222fd1990bcd6acf16a5f8bf10f22e9f5fc6d464c489a469f12d86a628991791a44d75584da4435a62a911348afc48d46ab1313e902262614552287ad5861058fd852125a2a60a20a935acc4559175f94928e24d13310c324e8f2d5aa4455a0ad704ed273d4892d23f3d8882d676932ac559465ab0e630f65bdc4c515498a7c8443927317b921445554c54e26c264b52be2a93105439118a89da1d9aa72c819a6f21505308c32ac5590f3b538c324c91aad3b32def3112b8a9317bc461e23c26682cc4c290a2a9322a4f5154089e93326687d5e0a850852e97e8288741676619893127b3b90a9c8c93b9089b0bf2166290a9e36cf7993143486887a4e62909318294f52498a1a8d2630594832d548d4167aa7252253174469226c8991730e22829ac7d23e7a4a61a2229d9968709b42b0c4299688aac9da569398bdc8393d5562e525315563614f310c3558988b94e5aa253d88b3d22d3)
(br 68
(k 9 16 0x799564cda6226ab5b97e1eed35ac34232a7638bd3fc65a95a61a6a766863c655211965adc828cb8c9a6b316665ad503610f3236cb34c87acd9a24e99c641173b65c3dae0d77993b5999c5a8b366a2c334b38ca1b1b2262d4b366b4d4e059a64f32ae26c72dc518879af192ad8e8d866b1cbf799a69319a3cdae31c97936d324489b5c35cb37984bbce3627da6cd86af4879fe6b854b5c91a66cd9eb2e2a0cb669135bcf42fcab8991309f5eb35a70d7bd04558d733c89adc87afd4635c89adc6b99eb31fe43dae294d78cb2d52232a7638b317ea5122bd6988fce433d474711367c656b111e620a4cd2ef36788db35961ee45b34116854190f8da8c41851c4d226baac6b91b20af766b2d6e1368ca1f1323e7bb2cf3226879e644daeab6389db3446d23878cd32de729093c65e689a36cf11b44d8e4650527487c6d4f1f5988d99646c9d236cd79ca48d9e6cf23624d1189996f75f8669321ee931eecb5291b0cf8da4c67c454ebf25267acc67af5a62269b09353b4ccb2962369b5b8b755855c3d664ccc728c24cb766c3c668cd95a1f1b65c7c29656da7139c8d332e8ecf23631cb74d8186270f4ad562444da762ae272b11655c3da616e559271b51c8dcac9d96e4ed570f65bdd6b31)
(br 74
(k 8 13 0x19a9920a32e1ec31866b8c32acbf578bf66931698b71aecb20a87b0d532905bcf62e2de662a457a448f91f968bd47c41aa60b3108354c65869d10f5997a21e26c9191a36a32ad6e2ad8628c9eabc915f821656c327a40922af69a9c2fcbd4c8bd2fd222fd9a44c79acc6bb2c244f337956c3548c311740acc48af5a6cf08789155c4d6e15e88c4d7e6989dabc34e2ecd35d962bd111238292d699ac32e1e90a227d20a2457e28ca965d0c87a0b1f0cb87a0ad76185599691196a919628ccd4cafc548cb5f851c8d5627432e1e47e46a98291321f2d69b0e620b7878a0a457f132762dcbf669aecb0a6ac6a9659562457ec301be82bd48b4e1af7)
(k 9 15 0xd31669d0d32cd3ab50f72760a275a6558cb1569d5b83de264a636931eecb2757e34cab32c618cf3dd967504f4d88db3d7e9d5aa448993629c7baac44d2353b4d8631c9d34d661ef1b087ca6364f5a62268dd05057ba4d7e990f3638af698698d3539aec30a33eacd3a33c10ad34394aa71268f8f3678b315ef319e8ab4d4e7d5a8bf4c45f9f4335a66388d9e625679c862a7d5f889c3c29f156394157bcd662ccc36ba4c618c3668f348d3b1e71b6386692e4acf35fc855e262bf085988af2154ac312157b35a6a709b2fcc32ccd7336421842d5a7470d3a3a7cd71a651bce62cf4c84ed3330e3ecb0cd878a579acc3cd29a0932618c399b5c3cd8e6b89db5c49b35664fd86a719630d3e798f34cdaecf18e598b323e99b5d862f479b1c8d91579acc3fe3645a66cb21e4cd06c3498c71ae24d9ab30af41b0d4e35cf3679c55319069b0dee538678f76587d539d44291b4995e22d1b34caf53c556a17e31c89b0cd714abf3352646c4b97eaf5385fc4cc37bd0446d4e1e68dc645f9472d678b509389afc96b0def314c9230cd6588cb34414994e32cc31964cd86d77bd0420d36529866bc44798c322d1b538d73cd9e30def310cd538d726266bcd2e1aecb30c6189365a945989365b3453861b2def318787999643e269333c659aef7559c55232c6588d9655ebf15e698c36b91b19b0f34d963cc43de68dc557e931862d5a66b851c6c1d4ab98c4d7e46c5bccd1726a9da62b516a5f8b599b0d96f712346d6e6185259ac313b7bad5a611721d1655c4c1655f2322b1b5fa9d230d))))))
(br 92
(br 136
(br 90
(k 9 12 0x44c8d956d71265590e43d4ad313f46dae46e1eb309f4641571b6b93f3d5993d1a632e1ea525c4f93d87acd2624d1d43c4990e48b2c49922d314628d9643ca346d56d744c7c12e9f35c9a2ac971869f1866989365c3c44d566590f61b5e7a292ab2630f47425b1355b5d12f704f8ab8e9af434ae4232d0334cb1a7efb9a8a9bdc30df6699565717e46d661266769d7e6240c34dff4b48c40d6614e4999da75f196598cb46dfe2369f2adaeaf9e834ccf051f64ae0a9f12b82b0c30d2229d3e2364ddeefb6baac3ddf69391b6bc5e93150fb52d163ed4e4b89da05a60fb49d3c48def61126bf2362a5ee236898f77da4cce898e8cb34cc30f746d96819a646cf711b3de9281a25f6931352a482a267bd25122468dcc53b44e7aab4891b3dc43c0c819034bb2c4394e07f8dcdd4ab330c459ee2449722e36ab6b91b1e4458fb650c37b913296b38d8d755e073d29622e063ddf626e2acb3a597f498dc553ecf)
(br 105
(k 8 13 0x1633b44d230b19193d26c4dbfe2a67c5c7b84da1d126287bced2667bec7b88ba6e2a6798ac312e4692661882a159ea70a52acaf25d8a21c2950e55a2c975886728e9d92efb22a52b0d2628e574a525e769330c0e6492154a2aa87369654f2b0795556228e8a93b4b9157ba4c162f74d93b4bb3df6454c5091a2e8ecf1564991645536f7618cf1b445556679254f1d0ab7b8ab21d621ef3b498f721df628c629ee8aaae2e14a42cec36aac4f46d1ee859da1d4e3ec3ddf695a4c5191e43b1495a9d870f1622c4a325c7b87f25d62ab8b84ba4c893145f90e21d174ed2eb17d91f0daf70770da8751b15862ac7323e82a2420a7dced260db3b55a5d4e45cc33ec4bac46191745aac18a58ceeaa82a9d9e91)
(br 87
(k 7 12 0x91a8c62acc4dd0f8a8c5142b191b2c35e06599237b881a5c5f9564b8bf28497a7c8d6220691a5d8a13e8189395c1495c3c2ce7a2444ba7cb7a7c8e2a8b19628cab1276585f15c9f0c69155ac413e976583ea7d56c5918bf0bf49e46ab20a8788b28c3cac646cb8a88db15671722628e4643c1ed4246c8d66a7)
(br 81
(k 9 13 0x17f1316f2316e1e61e1eeb735d425fc6c27d7e8790591b2c5890543d238a90f157237b8d711b5bc3c43966315aea109f24cb78a88daddeebfa7a2c588bf43d167b8f789835d5650b144f61ef71af158d9474e4891422ab1b4b956b10b13dd2e559b446c8fb2d2e55b1647170d72cc48afe2621e48afc43cd754922a18da9c5f879878bf43d262442a4f6a15390f142458bf2853655c8dee1234b43c3dc8c21e1e153234553e6baad8ac309c9e56e1664ba9c8cac48799625d6e194974f8a4add22898f85b9622dd2653a4412653d163298a9f0f0919f843cfd4ed794817e7d48844cfdaf050a735d0a3ea8419c9f5486716e8b9c8a4adca727e8da4d225849fa37316b9944f9ae4dc8dd256e5892345c6190f4735cfe30c8dadc9fb5d26798a81ed22126914bd3c5090a25c9f10ad754891a7c8aa1c4ba4d226513e27c9165832ce432a456e2a4856ba258a45421e8eab45c10a8926e8a1949b0f226c8532a268e25c1228932cc4246629cc569eb70c54f8fe4c4be262653694a272a4a626526c87d3e2ac31314b515a3a1e4c63abf032cdec230e9e1568544b5deefb)
(k 8 13 0x32cb391c5455887a4d96f704fa5c8eaae46cf040e0b1531443d26f765882a1e91c54c55989191581a5d9f4f08935c22c9191a26cf558cf14b46d2e31517236590f59c5c48d0f08d87c6d66a713f43c5996f1b4486ba4c6b966a7948b71ae8727e81c162a126a71269721c53c954bb2c4553e4fd2655b5d8a0d745cfc9483d9e51222c8ea5cb735ccb031374551f4f9158e897a2daf1b67858646cf11223a6bd84a6ab0e6cb24613c5389a6c4e5961959e225ae1e5158ea4deefb19e48cab628828c550d2c5399e62c8c27c8b6798aab938fb20a1fdf71524635df655b14195f649c7755b3e061953d23a9329c4ad0ec58790f0f5458a14d9572310eb084c53e4999c525314f94e73131b19fcca4bcb190e674dbedeec3)))))
(br 144
(br 105
(br 121
(k 7 12 0x66a7632e669710d458a523e50a5d33290ce4392f4fd334bc541ec6d3b8934b8951b436a5d3213649afc5294257a7665a1c4995e8f84da2d4297998cb47e2eb12528f89ecec9494b998f59ea2d4a28457ccc7acf498c7c86a7a99a3f3b4b88b23e8ea862aa716a618a54582366b33ad5262648b1326b4b8972464367608186bd6668b2328a92266a6499a3ec34d8491ea8b0b52361a8fced4ecf)
(k 9 15 0x22d633b14230d3649881a1c99a4cbf1504084d9fd3315132b17f9ec1ad268b8b17f8f72c48bb16769725e47d134ee2eb3050a6dee3d53b5389714265ccc3eabc3da65632312e16a9959845a054ecf29e41d8630e0a21e7622a5898a7ba1c98a922768b528daa7978f726caf29e463145889762cec8283169e97978a513d98853c158a8fa5e769318a53b0c5894f2333cac9d95d335035883d93b67d748399f03628cf2469c99aa725e91a2e67a5e6633440d169db149dacc5390749a865211658cc4589f4539462949db3d164ed2ec57b8a6a8f2b28f03126cb09330e57498a840a6c991554da0e3b93b5562eb11165195ec51464d8f51ea8b22a9b61bdc585555262e9d986a70f652a0e28e65a932b20f038aa4c1ea794d852a76792d52625a7accd034ed16cf2c84598449a5c20ea149ca422c9330a721bc934bbdc22ea1264529329b3f94e28f2b49c549196612a8b29d1750848d16cb4ee62aaac449849a9c9930d424bd1730d161ec939db144ed2e4ed264cc7aa675b18a58ced16cf33c749892f2b6ff4ed2e19a77132971430794891ce497a7691a2e977b92323e612472919b0722e46d3b4989355a5d4e40c9715e48d17659178fd548fa6247eab055887b0a37f8a329e0b311465794f230a1a5a07070aac6d2b498f532c509ee46285fe8b8871ec53a4e76976290313658d5496a7a58cc449853c4dea1574723691cf6066b1551270553b1445d563d54e45c7b19b1b4dc7d9e91))
(br 90
(k 8 12 0xc329682957031fecb166818ab5788eaad97230976589da7c5789dc652ef35987fc0ccb2567fc648399632e5625e070517e284af1668b8cbce2a9310e8b9467984bbcc5292eab6b89dc642be460658ca2de7152464ec40a2de73d59a9c46d465588a9571d4ed176591d10799c1586122c391bdc7fa3a9d866c6c9bcede60d74b61835e970309f35eca132d727e7b1b5991b2328397e38a46c322a4563246c93a6e9310d1acd734cee7af30d7b28a592ef309779c8e7a25d0735e2b03459150f21170347ce247d329f1239ea0e91236d75584cc9137845daf3d40a2c438f327ad745a944563a79a4c4f50748aac489158e88b798f36ba5d96cf)
(br 87
(k 8 15 0x17ea317e1ed62f30f327e0a17eb131646cb12965a32162cb8297e2cc28562cb91d3c82857918bf1e70504f9226bc0e0a256d7465e71549855c750516e55c8dee284ab0b76589f2ac32ade07051225b8a14f957236284f9fe7987995e46a12ac97246157238e90548d22bf58a2c48dee276465e697498ff1572312e4568e25e46f358a6425d237b88a8cb91a84659e6bf25c48de655522ab588a10b726691a7d969722691aad8b17099cede627699bce0a47425e7af39187fc4d2307bb387b50bcd7ea7)
(k 9 15 0x2372d41481923659192070549c545984fc8d9655b142dc9d96f0565bdc82893b2e4648c8289f24646cb048c8d1a4747fb5d2f03a7b3c465e65b891a3282a2c27693093299ae8b8cbcc9b67820f2d5bca462c8c25d2611647d2e935b91512332a0ec54fc1413b32c149d9e482a2d2ef324627c8b08ba79366f8280a6c5a7937050a64dc8d2ecf65ccc22c48d3e972cc45a36ab628b31164ed1d50d234bb2c458d78daad9e246ab20a4b956cb7bc5c091a2d1a22c8cc6d2ecf79845bcc45c8c91c6d66a709f3cd9e0d6f729c27d96cf918953148fa528a9ee8d19e47e4e19f552566625483a2d8a32dee6f8292929691a9c83a0682a46c520e50e0a91bdd4209f819174152345b1424606cf3dd56c306b9ecb3458f7314b12f92318b035b879a46c32cc999eecb37881c749f13253bcc79b5c27c5898b1d8dadc6290510ec58bb2d2e22ac322e7fb2c539624cc8c5894e26f1b16253c8d6e18a53c8d8648c9765c746591548d869114b53986f31ee12e99628cb8289925279ccd1709365d3e6e236a78cb5d4235c990d7628cb8a9ef1709f35d8a48deec3558206b78aa4c26493488a5a36a179a9c829138e91d13e4c9569191bdd7ea314e678a70b37a859a2e06cf9187ab3ccb26635d4e67963194b881a329329c919294988b1168dc5d6248d4eb308aa2d1b465264cd1b2324cd2383a2d62cb50845b3c6b99f031427988b81acc48d1609793a2c4bccd2626683a2c999bd62cb828cb1e62068b12ef38aa4c23b1b51a9c0994fa2e0679b3d7ecd))))
(br 152
(br 105
(br 72
(k 8 12 0x23696b3c49a5e91bdd1f12e4144c88b61957237b89dc6d131564bc7d9e4bd054ec67c7d4f3d105499237b8428ee5ec4d1b678ff26c82946fb2d45aa0aa78fa248da1e8f89dc3d2624c8da1a8f8cd87a9d1a52453cec7dc7c8f85987a4cbd8292317e21e663351661a4c83a9d432911621d862840b66d9da1d4e264459966f12e7b12e932268da1d46c517a658fb8f87fd5c29a5629cb63bceccb0811746d4d8ef1faa8930ab7b92e5390e3bcec7dc7c21e667daf60ab1)
(k 9 15 0x464aba76a3c4c47c578c8cf89cbc2d63e5262aff0c37b99e4ec815389919629e333358c8c4396220e439ef154992955c61c7d3b5388fbdcb129c872763093b8285d6af190a766c6c5ac565e93094a5ea153b0ccf2b0c324dee5399e29c49bdccf308cd214264a5678652852661948334fe5fd1c679270719e49bdc50a3ea78a866a6c93284a30ff48d969da2d622ac1865241c978aa4c5fa0e214a3a2cee25f1f4ed2eb10ee48d3b4bd2ec525e284cd4e68e226ab30d2fab8a34be3e41466ca44b8b6b19da9c3f92e428952159a4cd1644ccd2c676cf06d254fe428c332d0233c93669134b44be5689d5d164bccb9dbdc963347ba845389330dee67984336ae9d89333cc31273b30ca46792b498ff508a13fd964ac49a6e3f1512e0de8b308a144cf742b144ac9ca6e3e3fc53b3465a728bab8cf9dac4cf1d12921df641d2914e5ad1d5618a538a782c4cfb12653cad861dc3b912f710544a9c23dee414f72c54eab162539ee879d8ab20e3bb145f8de55ac46188f13bae9dd56f7276a791c3c33c33d154dafd0a334b14588ccdc8914251986c52fc49916cf338cd1326111624e5210a30c644c9170fa3ac451d1651d46c50b1214cd4db3c61c7cee46c21569a3c5419e854dcec4ce3206da3cce2acb438cb1617dc7c44a7a28d05308a12aeaea6a86986521f75b4fd5f8aa4c45a7617a45ccc9dbed36cf0bd4c82f9375747d3b9992f4ec565131f7dac52e08b286571514f50c6c8c850c665625e3687d5c9e962878b1232a350c7c25e0a51d0f438368f428516850e29758ced4ef3))
(br 90
(k 8 12 0x1fed708dace773d13623687a4e562366186724596939e891c3d1d2467f922cb19655b5d131f027cb74b61896c8d135588eccdf612233c9c8ea5d961f632e46414cb99a2465882cb4cb91cf5164f49e865cf50e5fa2c498d727d66cd8db3c8f91b97a462ac8fa5e3ee3a91b0c24e1e30c54a4e3acb3081270f65c1461c8e7a016e26ab24e3acf0a49531d55b5c2ac40a4e3acb44bdc415561ae8ec6d660ff0f10549a2cf7618679eefb1f69587da56939f8c324d1630def05a4835e0aab33c82b0ca3166673dc7fc6e3e17ecf0f76188b67927053fd9715)
(br 81
(k 8 13 0x14ef33ec8c97e878b1918b13145fc55e6455f6674fc5f853b156f1b07ba86363cc99c4e0a09b50ca43f9262dd371520a897d8f71f68d91b79ca450849a84999ef0548c557f4911b17efb30e3a3ecc39185ba467fc6d3311343cab8e8a12ae46c362cb43cd1b4b91b6b8919e6972854e3fd23414d799848d6c9b20a918c5a5a324da8435c77629237baad861ef1525e4f9e62ac655ba242c5e661844a456e9b12e588f3539865bc65f71f2462fca18d88abfc62c8d16246c5618878d78dca419c8ba3c55f612e5fa7cc311961ca454d3e61c1418a974f8df239990f142559871d0de5f95643d1561c15eecb)
(k 9 15 0x3cc1fe0a1fca72571f87b0c538cf29cd7398d73fbec21e4bc8c4ba1f0565895c3c99b3c5095648c43c161ec56186596e8933df72d08ca1e9512e1cc7f089b1c3cdf05658f30f350acd4e284143333164f0510e24ca73160b0f618cf0f38ad2c414f38ac9c20a936796e22a8c89544c15973325279c3df66705ba559612950acd4e47d1504ba263acf196678a1539ae2cc935bca5f71b0d73ce3246df61429587879acc87b0ccb828d70d710ef394acd4e0d779bec5998705186899561ade630e0b5706f2360acb8a8cb19648d86a10f348d86ab1266583b995870562899bcd2324632c99c65e6972ac8d92943865c6c8e9e7194abec83933919154b5f6233577992712a46ccd970567a2c44d235589da2c9311d96a76414a3aa69d92e3788dcdc7132c7526cf19e9d91d4ed5643d2f25a226771d49b5df620a9314225293878b719e12d6e6f82ccc4996e559293785b95612e37c15271d44bed962530f043d966f99c148fc8c9699647d054a4ca19d36fb61bdc4599e22cf75f822e0acf0974999ebf798f312f1b21e0cf0f919238da9c67926126f3455428b598285630f46cf70a3a85623ce2a7ba2c399233f89348e363cc82a4c3cd42b145849c3c4996f057bccd962dc4d89732c8ea1e79acd131f16e65ac44596e25cbf1162252ecb35de71511f9f93b458f31ae33854bcc914baf51f8db3c9d842adccf4d88d414bf13b44b5c1963acf49835d270565bddf6cd))))
(br 140
(br 88
(k 8 14 0x45bec45b3c3391646c87bed2eb310f3c916cb050a068725e9e7da2e3d494a854e3cd1711d9cbee3e1431346d03207332524cd3efb5b8a10de4f90f333ec4fa1e99c5d96a31561e6851e6499f57e1567d2843cd434f2464bc5ed22ac979c90d1f42469f3cd173304cd969f3ce47173cabc7d8b33ee528f85392ecf998ab28f2914e43ced178790f4ac4a9849799e7fce467a9c8792f33e7251e574f2769793991853c7d9f33266879294cc4b9371f9588fa5c8fc8c8facc45b3e7317338cf1328babc51ccfa791f8b9dc45d3365a064ccfb9da1c4088b308a54283d36a9c9d94510f3b9989ebfd458b93b7da5de6d3)
(k 9 14 0x3cdf62d4cd8fb2c4f9e6b31164cd2ed710e5291f79b4c54986252a934df617ef399a4c5a87d8b39da66d73cd2e4a533458f3578f369a9c13f6b88724ccefb818d76685593f035a89da7c81a66d73cd2e1033ce9299ad4438d766aa51616af369b3c598ff116f36b9a612e4ed66b511727cf32ddf65aa8c28de6d38f86b8fb5ba8caf34c7d96a891f613d8799d6a276b557acc1975b998cb5a869bcc5bc152f7da5c1a6fb82849d336b9668b79c552646c2cd1a8b23e37a8c59abc415661e6d751a5c455e625d463cd152371f59ad4599178789da5e9323e9ec5cc33393b13b8fa253d455e6d3538fb1966191b7d903266fb45a7c4592e7db5c4ecce8d88290f3345bcc27cb640d1b2f86bacccb12e12f3d8dbce7627c81b5c46d339ea2af345ad44ec8b5385acdd331f73b1339edc5e6d367a044b9a625d46254a93086b89920673051a72f8a86109530bcd2f175879ae25de6a30996996632daecd19635cde32cd7458b735cb37d90f35d86a9948971e691a36a3166af0a379b4c699526120e14af341c4f9e723b2ccc2068e49d3313f23a2a924acff0d395a66f312e548af34d051e6a340c8ec3150f635d6628ccdb48c235c6ba8cf330c43cd73ccbab354ca54ea1))
(br 88
(k 8 12 0x1234bbccb70977983ccf61eb30998de938287f2468b50b2c8e837c8e1e1e4a179905093879e491a8448aad96143232070523681c3c4d8a1a7bed6ea317e508bf28606117033cc8a8f6cb87879a4cb78285ba2ca317e50b2c4ac918baac2147d2560a50831c5cf2f391abc8e8c59d9322be2e09545b2cafa784392f3b7d879a3a83a1e86a2c32e7a8f92b47e3a2f435abc598a562b2e9f1713625c79b2e9e3dc8725e76fb3c883b14fb47c87a3e6f08ad3d8a7da3e932761e66b12ec52ce9f2382848d1621cf214a870f29333cac9da9f0f0f6a387b528958ee4eec26149c745283bc36760c2574f25943495a7bcd42d3)
(k 9 16 0x6bcb43ccd7459eeab0f335e9619e61c74d77bbec2acf348c79a4d1653abc29cab24d169d851d3b82a149d9e63a22c52a76459e5e6d321e0fb2dd4669a248d87da8cbf87a4c34cab30cfb7bc8d071567d88bd1da6cf9685fa4d150c37b8f553c8c48e7a66866c7da6cf46869b3d1541c26d3b8fa6e9ec8e0a2dc6f43cbf0eed31aefb16e7d9a6c522e43d05798f33347dcec79c3d261f6935ba5c5f95661a0a40ccb30e1e29c93315a70711730e5a40e0a26c657d9071f71b25a7dc5c2fa771f69b3ee22ac79840e6f153588b33686bf0f345d9628c7b2dd7e33ca7468a730d1755c8c126af799238194e24cb748d870525a7b92d3dcbf35c6591549a2c8e862af493a7add46fb186a7a0e30cfb8f8cf41e3a1acc53ed1d8bb4ec29123a87893a9f236591d43d6653d0f0bf52c75a66b8c3166fb1076588b599870517e30cfb5b9036b853df6b732cd73cd2e16e585ae6516ebf8aa8c8184bbcd7e46d964dd0f59b349b92f4b91b4550f43a0e21c9711543d0ebf7d84be569c9e6974c8a510e5fc5486a5d074587721c2457f0761b4d260973789345b2c4a86f48d164990ec316e61899585ae246c33b88d8d6fb246c30971edf6d7246cba78c37aa8c3da46af12b4b92324c1654b3ccf2a5458974c9071dc8761b4d8a10f9fb0c459239fa36b3246cd0f643d4b7988b918d72ccbf7d879afd238da8c48d66414bf79abc2fccd95845afc43b360e10d97a76934b879cbcbf5290f59b4d4e19669a1c65a4c7dadc0a38bb2c7db0cde147519225492efb46c69cad263ed2b5bc5412733658ab24da634d870704990e953385390e8b10e792ca944acb69b8c3b092b7ac8deea1))))))
(br 88
(br 140
(br 105
(k 9 14 0x2ad8e117175f9170daab538a74548accc285115fd1d3e29d1140d9e25e8baf429e8e284a72cd033b40c14f39678a728489a3c450f1313ba3a2a22b2b3cd2e48c8fcbd1525e4222c970cf2ca74339322c912b59c87919f3917b1528f038987929c4f33ca3c0c3ed9e9c8f2978ea6c3ed963ce4224c8743c8f99688a7c99a3e21d96f330891a2ea1445038988719653a4c53a7c6794e284cb4f818542a779d2c32d3e6394e8518e67c0c979d82fd0a819f4599961e542812065920622cc2958ea944b842c8ca54a89528532083295964d9c48a88321d4aa15a86b4e51525d4e2fd0d2553928f03454faaf206222819269f12657a06f35f8b520e8b16635c5d9626c5ea84cb1269f0a0a865ef38a8c70f61ee962234b45afc9d97a9c8bd8aa069b1164dcb23ce624c676cb11610ecb22e0e24c9f21d1220c9b1ac43a2d4a22c993da868e16ccb272338ee9b091ce4974d852a7d97178f89722c0fa999cacc4e92e40d16950f28a88b2748e932799c92e9b67bfc16a91a66421f6aa9b50d3c91724d2333c8a99e91a7cfa33c9f40c934340df394baf5122768722a5291791a7c8f97acf2c84fc0c4fa3e8522e25df6bd5991712624e5e4cd3d51ca58b99f5714513e41984da45e1a09b419272f45e431f14a21c86a4c41b3ce223e9351d232cccf3e8419472d9b424e730d44ced4e26c9f1174d926711261b50e4cc8b45d3e89658a54bc25c8752c5c3dc8c107212f65e9323e21cafa3bfc5e9fe29e4648e6629ab5264a7247178f83ec84bda3a7d42cd)
(br 87
(k 7 11 0x2664ba2cada365aa8448d330f2cd456261e491ccc8b0b24bad6069b147558a30a545516f328eab50845852a2d4245506f353b1c44c4c9168bc8d56132ab8181f68b2912b8ad1c44e4291cf49eccde6bf083999474cc4ed233ce8e2de66832fc48eb625449d4b21246cda38a548cf399a85162846696433503a388799c1c3fd422cc5486921508ff45cf32ca956acb)
(br 99
(k 8 13 0x48c7a9fef344c79c6c9ca8e9d9133fc51d429da4c2968e8aa2de65584590e2728949bfc3fd4222526cd23aa3a7679a9596b508b50a3624e0643c2849366a3b2933d661267d3d4b50f24ea0c2f4f53d91b49afc4552614a932cca32588328cb508552a9cd6a116a3fc3fd9e42bd5062949cd1c52c55428b79850a1c8aa4c798872952a4853949c28646cda38919e6a18aa2d974f14b6593b81859a0665a961e277038e9e63fd1343c2844588b50bfcfaf38a8a10a389aad031233c916cb20655c98a468aa85033e9eaf3a3d049196e6793b7989dbcd0e07b9dc3d1d1476589d1e4a3a2e76f352841d1cb747422cb241c8d9afb)
(k 9 16 0x116295f644c87a94f559adc4b84394af31f703459565983ee3a4ec55e773379a5d36cf09b8188310f529366f33820cbef506f999069b11d49df621f471f73341a9516cb0a54587fa4e064cd1546c9705716c597fa3b034d915116fb21e4bbcc1e6ff9e91d99c0d7e40cab0ff79a068b67821e06126509a516ff2362248fc76069b16e0a949c3cce127a38b7998f36796516a565ad44d88f9e5ea08388c4c89a5223afb8fa06b31063ee724b8fb46e3e28e99c76069b12143d034fd1524281cce262068dc7dfe44d033ec81a6e3aa122e94bd56e09b99bcc25de71b053cfe268dc44bd40c49e268189779bd59e23a9b24e2d48ba0d12a5041a3ab5448a3a1d42ff266f565a8c7d84bced1f3d44cd167d82ca256a13ba3c3499964f3034d841a2ca308b7da369b678a11ea53a2e971427aa2c45c4c27c6fa09170312e29e1f1b11f9c9278ea1efb598b727c3fd1e4388923c9b5b9334fc0ca3a1e8da2e5a99c4391733a36a30b749e4621b417f89f13b7fa0e7a1432b94827e472711e869f627c8750c0e8e21c165429f112b799a2d96cd))))
(br 148
(k 9 15 0x87bec5392ad320a5f9972712340cf35f9a649d0717e69a9596af03cacc37b2e1e47cb369b34474f3558659e6c75f8b319a5fbcc334facb8789d8c728d96a526df612b3b1f6cb698ab17ef334c2ad8e69cec225a6bd17e14b0f45851aac999470f7b90f244bf2ae3613648a55a6cba083cd9e5f9a6911967d8b732d4633c266a59bdeecb548bd2464ba55a69b0f3599962f5a63eb360a2462468b659667988e9e69710aa7043cad0724a2c4a985a6a50b77d9461e68b69a6c59996185a679b35433111632dee698f734e7641c972acd3578599970f21e79b4d9a3cd0f31cd310729596af0bf32e1f270cb87879a6da6cd3c87993b0c29dbcda6a50aec8cd39d8cb4ee1e295e6af1a6918b334ccb87845acc45a9ec72bc45b4de6cd50c3410567996a319e3789741d26d348822e1eb3116cb045bee3a32c8b8783cafc45a85e6c70cb87865c9df6a309248822d428fa065d32c0f297509974f8e831df703256979db4d4a14145e46ab082add17030b73ca0a41d4220e49e471755b2c8e8a19193d87923828ab1ed7ef32822963a46d2b12f3b53b4d5ec50cf799170af4acf38bc8c40d8f4155893abc6393348d5ecb24e8da071d08d96781c8d5ef35f863c0c2be071d4ac5f94163bcd42f5)
(br 136
(k 9 15 0x558a74b9a625cd37dd5419e98a0e1ab50af91825d5e9b2962fe8f1317f2786822e4689afcb30fa5fa460fa8ba94b387b2dea7907dcc491829421650d33c7ab2cf220c29cfbb4a8479638a1206869e495a071328e45a2eff1471367fc54971fe85b4923316989ad2d0f09f88769d1c8aa3af741da42fccb33cd3ae97a9111b40cd348a1e40ccf2fccb1fe21e62d341cf45392740e8f0d5aa245a9a62d4d37f95e196538cb45c14972ac106b75198efb053c14fad31a665845bec93916cb2bad344ad66224f0344c81996b50f731e26fb0cf2621e59e594d8b544b4e1a28cd31663ed8e69a1c598c72d59669bfc2467dadd465a88b262b569a6c91a1aaf508509571331c2568714e9122626d312e5095622a4bc5da6af62ce422e59bd61e1eab31313d56e8bb2c658ff2bd8a2cccb98c150640c43deab34b8898b37ac5d5620687cf49ca7a31d0662c4c26d5622c65bdd07312362249b7b98b1d7d8cb27a136cb98a256aa9)
(k 9 14 0x2ccab2d4668b320aa79d9052d63ed30c734d32bf16a1fed312334dfeb51fe3ba562667b96537059cb2c244af5597e69848d8eab2fc7984daa5970516941676265058f882ce596d398a5440d365f8cd4ec4eccf4dce5a6276cb2fc4d8cf4a8cb19e9b2cb4dfe334d332caf1a665a4465d54818af55848ad59747918af226ab15e31caf65936b50a63b93d1dd964ed4e0d2555412cce4b51fe794db4c31caf4cafde70d15e246c721c8babd560f29340caf5f881996ff244818a965abe0a21caf28282a4424cfa8e91d2772b529032464b99f39489e4439314893b21c917fa65a6c519e598f345c6599f2312328d9663d05561e6c71fe919e62bc79a5e2e3dd47458cf4bd233ceb27910309155c8c4b89b1ee46f357a657ef51073ea3a19669a958a51cf77a84c5362ac3da46a3bcd5ebf123a390348c7ba47798e891aae560cdaaa634779b1c3fcb325ccdaa88726c4bbfc51d3e91b3662d34c87d1a73119669b34818518af55c8d8e44c91abc8fbfccd699dc28caf2d56e1167b92351cc5963347fc345a9333169a6e72a1))))
(br 84
(br 140
(br 103
(k 8 13 0x1f6cd14681b0c7d986a703ba5586cb26c2cccb7f9360a398a558618659c859a196ff3347f8fb66a54cf39136668a761a7c619294ee062d4c399889cb5574fc6184da5d967dcce62112b530c25606fb88c74a796a13b63a9cb534881acd0e08b49acc4b916cb5291b25d36206b313ecb26c379f69502dacca5b2e4e32e668b61bcc8d96a22df644c2d937333ed1b1e68d9f699a2c9da6e99a5e3fe7a1671b22e628122627a8b27efb81a3711065a048b5ac84ca40d133ed331e6898578d9f63cc5ebeccb99cc42d6362d60640df71144855c6c998b64a5f7030f340c65ccd6a8b1e665a5ce2d7)
(br 83
(k 8 12 0x3ecaf08324df646caf25de6bd27e4583688d28512d78d8b1a3645b3422d12d77dadc24e26335f646d3b284d72bc34a363ed1b6b8a157c55e6c711b7a91b4389da973d276f32527f89da52a15bc6dae46c94ced5e4bd2327657cf491c7c16ed78dca59ab312b46828e9631caf95c554252d274ccf52848f8cd41895b1c88c3d1a48c51a1f29445f61d491c543361e43d1d51ca5433f0833892a2270f50a741651a4ad234cd42af3d8578af919e75b0f38791f4a58f4b126508a5a853a31d0f9fbed66c3)
(k 9 14 0xff0ab3cd6a7db1c19b41819454c4cd50acc3ed035b8a12f65e46d037f91b2f5e6d714a252b708327e8227d4323668b73cdae0d766a0a79d05fecb19619a6bb2d6e32ca38b8f323691cc451966146d765a041e4a365a37115a84758e9b0b328d6e16e55c758ea50b3438599476346d6ecd7dc7c6593231c8d91b66acc7f8f30f28dced4a66b2d6a24e4bb2c66addf6167031ae97a0b3321e939059fbed861ae35d16b719a6b846d2b414cb1c6683363a6bd0606505e6b326619ab735d16cb1965bbec879ae21eb381863a1f3135e564fd0f7d84752b8196e7b206b341d42c394840d06c70af31e2681a1e10f1b2bde6b311b668999f6cd30e0a799fecb1e68192f3ce662cccb4589499463a0d867db5c16ac78988b23665ad5fe1bcfb22dae0c795cbc41e4e4396e63c15862cc459f6d711b5ab1c3390e63b0d9aa18aa4c4d95610e9b2ac937d8ab22eb314a6bbed6e14a47c55d1d36276a3bcdaefb638b7050b5d6f330d7a5a3e1aeb799c5c9e9aefb658d718e9b25e45d2f52e3eb31234184160f33106af658f318f1f5988324c41c7c41ccdae711333ecde1d5562bc48e3ec741a5491a5ea292f416623cd4748d050fb9392b63cbca3a229196f4b948a5c3c1cd6e414f343c0c439ae41b1caf8f90547494a0b3124297a0a24e6f35c6bade531521f0715f2399a85869d)))
(br 136
(br 98
(k 8 12 0x1ae9327d96a116624c9f6599e971662b73b48d9635d574110f2863641566a71662844894a7aa5d962bca508b52b5c5548b91bd557171ee246a5b2c43cae1e1ed2b10695c1443a2b4b1ea95c3c3d8af22cf74f8579ee7b5388b296458f6f73bc8d4249d0f08b9e9eb130ef030774a91622c3ddea7f878af3dd0622c6b28c51bdd3f2311320c9521d5e1ed172b55b0c4b92a7b8f767844a1e261564f87bced2ecb1133dcca488b0bde3acf10f55b1d4a4fc508a13bc0c4f50f0f0489948343e7a2849f43e5a27aa7a0c65286720fe3baaccf8ebdd862ac4f9563dc51c6d0e97097a8d266188dd65573f055a2d1b51a7a2acc37bc54498934b88b4b461cfc6190ef7418f710ec755a944b6061572d7b832a2cab8db3daefb)
(k 9 15 0xa511355b5c9499eb322635d66a706ba1ca38d8b332c6ba1f1b8f8912271d0a38da26d767855b5c24d2233daecb7bad487a3635d9610e89c6c439aea35b8ab44c35d478aa3e876389b35c63c4c8dc759e2ac44daecf2dc33cab4d827aadaec77bbec1f6d75a82accf5aa94ff08d9eeab23ecf5ab5d960cefb20c91122ff10f3dd96a520646d5640c8387867c0d1b7db5d6f3d089bdd6e6794e13a7b91f3dd0e1ae4d827b5d12f755b1c6b84ea36898f84890e897badc3dc1ed1b4db1e3acf7d89186bbddf61eefb4ae1f296186b95ecb1226b94e3ec931f689bdd0657adc3dd561970f57898a46f741b0e7a951860b781b5df609135d12b58f8c309b22e268dad445a36fb53816ad755c4c8b96acb156c30c72de6208343b1e2612f9fa62836182948da2556c7112bd25ec36bbedee3fc4c5f69b14a9f0c355871206895a861bdc4ee530309ba4c6df6d767c347d8fb2cd4e2cd231f691a1f3161822566a7126518934756610598a4d96b50b721c63a6e62fb15e49887cc49b4eb0e3e29cb51aefb12b82a962072b7db0c28e360d746d6ea3415f6053a1e9629c9d82cad87318a849bec2628e844cc5aeab7db1c7dadc1f715488fb8e89b98b2c8e88ebee2a919291dc89a469b98b0deea10f76585587baae46b72cc559eecb8b8b30a12cd6f23538af142a712a4f531558ab4a542f723e157237bc3d86f5))
(k 9 14 0x1eeab0a3b0dee2ad9e9d9972311f5999625a658834eccc9592b4ec7c91bdd87051fe35c528cf489af1755853adccb156c30c348a768189165b3e473d0cb33dae33de632c57a9c599964bb3e4609526cd763a6435e2a7bd04c3558d7137031664db0c538d75984b68ec335d3665bfc6794f23022d9b155991533d96539154dbcd6b0d16645d961971728e7bb0d56266c3186f716628caf3dd86a791bd429d6a226ff3cd231164556a9323691a9d66454f71ee20679c5526b51262571579a9d8e23e93bcc79bfd230c746d33379163fc79c556a932746b9568bbdd961af334c4f50ab32dee6f1138a9eeb523659a9d6e10740e532d25681834c5662aac148aa0e91a3a15f2de0a91cccc7989034cd4f267237aa743ba0e31caf9587a99c9d2be46a70a0a0b079991d8989fa86f591bdd86a123a6b8d723a3fdaecf818ff598498cf99cec8ea77176581bdea57acc4754a27d5e27c40b3c6f48b2e4610e6ba8c8e8939d9fe91a2ecb0ff3d8459be0e14f2b146579ee819dc5789145c1c8b92b94bd646c3508af15eb315ecb0a137a468186f6590348cee48c7b916659be0e2bc37a2c20d2324e6f8ea62a195b0e0a48c4754a6ba642931d5291d6bd046b88335d4a32d237ac5c44ca3cae3a8b9134ae824ae0a3dc95d1c1dd078e9ea751ee8320e7a9ee9f91b0d56c5)))
(br 80
(br 140
(br 83
(k 9 13 0x4baf497a4645d23518af79afc1131335d46b70891124848730a956a4bd1748c35bcd7ed3030b4caf5288ea46a3102829e691abcf6c308da8d6e3ed8e12152ad45295ecd6987d9846ba7491abc1858e10a616995ea56189db4c556969f8a352ca5cbccd9cc8c51bcc9d94b888a5a9aa4b5e5f1b18643d1d66bed671f17e5b8a4c6dae2741650b3f618f31e691a56c3579231ae5789552bcc95a46a5b0d8e12aa515e438610d68552afc12a732154ac369891acc9590e49b4c9184aa9656c366ca45b8a307395b3435d4669d2d861aefb0a331cafa396f130d75198e57b0e0a46c6b93989acc8999ad31460de4094b2b6388720495a95a6c397813a7ba5a8ca5a2c292a36bc6dfe3349094a668c734d8657d1c8999a90cac639fe2f59a31cd36187b57ce64607b61a8c7da56156d7102c34e8525212eb5cff113a4a95160faff35ca4a9636c70a7a0497a42a561b4c5f9168d92144cbf95abde715)
(br 78
(k 9 14 0x35cbf16e7d1e669c5c2f5362f5aefb10f28ef34ad0a3ce4e2dcb3a588ea8f072ce0651e46c31fe799ae5f891abcbf0a389adcfa204ff1027d0c72bcb78984d997397f92f3cdae694c56a24679c4c24e0a2f5e6d77d8918d3979294bd232de5631d27799ac7f867978c7918579236399c6395e5995897b1de75b2264fd274ae0a4ae52121639a72b97a4c4c62644d21919394c5e697a534761c5469863a6df618e698a365bfc5ea42446628ea6c3fe2a4babc519e62dc51a1d96d707f9e6af196d740926b35a879a8cd331c579114396e6b9ec6b8d77f857d1de697c545b8b3230fb638cb57acd871f09321c4bcf343b4d6a0b54392ed335d7a20f1723b2320e4765e931237a8a3a6c8725e62f35f8439293ce8e939af310f393929a39af1509b698af41a1f0708f2bcea418cf23618a32bc0ce2cc151751c4c1ec6b26d4624681339074c4b2c315e618fb28d025e8892cc7498b5d6f33)
(k 9 13 0x7fafc7d8c2b72261e64cafcbd7fb4c35e5e9194735dfe22698bec6b90e204fb4179b1c28e8b4f843e1b41598b332c993ed7acd0a32ccd3978b332cb79190317acb0cd2bb4cd708769d1dfe5246ba4f4d505e6b5079184fb5b8bd6987db2cd31a67dacd9a21ccd638c718e6b8d73cd0eb320a5199a06bcec51bfe9682a050ecb0a37fb4c4d9310f2ff35d05658ff35d46b75ac7c35d6e4c859b35f612f95b1ccd28d863fc6386731da646d2f2f127798a6a949718eb37fc844492e59c1419d12cd5a8f346c12b753ca37030bf79d3cc318625c8b0f37a984c35fb4c40c25d7ef37a87daddae49d0361a8c4c97e22d660b381c750f08b19cf631d4b2b61b36522fcb735c5b9aec3079bfd7e3fd2f61b4c8d91b4c9133cd1607d45c4d1b0554591b3ebce8244c4865e82cad86c708b6384ba7d7e1ae8b5989f1a6990f2c35eb3431e5622e268d9316983393ecd16e63a4ec316d9f91713828a0c6dfe2372f49c22d8f1379ad62a93)))
(br 148
(k 7 12 0x2dc8dacc57b2c3d57e3155e439261aec755a2c3d4d724e7ac8d5618aa324e87a46af35d9635d6669c5c1aec7559662fc95a1d3b276af24695bd5a6a710f10f5fb4c34cc724a6c5f8a35ba4662262b716d1473155b1daefb1f6918819f6911317db5c53c53d2e630f13a5389162c8d4614b87cac21f314e9eefb14f2363895c150f1eb2357895bd49192f25f4b958bf87cc5a6c3)
(k 9 15 0x5fa431d2453118e40da6a50af3d4c3918d7246c3246af113619f6d33dce435c35d1355b1cd37d886aad16891462fd161275fabd867d87725ebf4ada60fb48d24d344848d4669a9c6b9a6fb1f69195e0f5899eda6c39cd6c06116ad35ed2e6232cd31a6a72965196646d272634b6589f14a9369ad49fa56a59a6c32562748ea24f232cc3186a31264f98a25d7a61b4d22fba482be46a708926d661ff4b65ad48789d91b0c226b718ac351889a1cc363bec24d6a44c44936b38b859c4df648c3b9ed86d39cc7c0b5658b52fca38d8bf1566ba8df626c16b2f51e5687a1cff69cc40b75198efb18e5991d35d461675f5f8c755c6ca98bd979fed398de5122bc7db5c3ee9e95b0c30e5630d057d843986812f5a7319c84ad5e45d162dd175ab2c2d6961fe22ca755c757f1b15e5b91d3fd7e2bcbf4585bc756b0311b17f2b9892b2fe3a8b9177fb4c5ba0a519475f857e36bf8e8c70c75591b5ba8daefb1a68191f7d869afc11e5954d174ed2c5786963c1656c3a4c5434c91b0dea2dc34ccb4997e0d7a9c6cf544d57352f4558fb2d56e2f53e262c71a6f58791b32cfb0c3138e82adf6c72d5af694489108b29d571d35c31d122256a15693a2455cc57f1315e5f91612691474d75ab2c2d63a22626d318e5f9635ba260b7428e68925c4da3e9bc563a098a2556c713eb56bbec8e8c5276620918fbee2ac3a48f512318e8955c4c63828d131314b28d6398851cc61a9b5bbec6297ad316e458af8b9f6cb1ea28cc51369d98832936fb8a93117af591b0e72f7)))
(k 0 0 0x0))))))))))
(br 102
(br 128
(br 105
(br 127
(br 141
(k 7 12 0x9da8216e66a119e43acc21cd60f9439ad2a3244e53d35c5d334eabc378af0d64e549679be2e0f66b47c50b3cce1826b47cee43a8c658fa59977166aac9c7c98259d5cae27327ada66283278fa7c33cf9282928cf3e56a77ab88cad47cd04fb93a4c304a0ae4d647d66284286929e949284af272bdaa9ae2e0aeb31667533c5ca4c569727b0bd5093d599722ccf26b3e8a4acb454f4b2ce4a9ccdf697)
(k 9 16 0x86d248c89124733ad8853d47b0f94e89d489466ba588cad596245f73d27e9188f2ccfb3d5f3410cb8ba4a3263a14c95324f9a08246770d476935d03ecb59dd5632a09335047dd263a27c97133b5a0e892743ee3b5b0cfad917a58b37da76274b922596532d67dc667a32cfb1824499e1b6333b92da47d9ea9d99632d0744a921ecfb2cd927c94122e9296b3b0569b5494498250bee33451162ccaf35ab60b15695e599f45785aa3d665b15a1dc53588cf5a85759a2e7610e479165aacc8b96b236594947d650875992f3b7dce4504c315e41d433317a579175048391f3328c23d46c350d2cd615b4cd72af2469294b6194999a84f62462c54b182f3a4a851608156a3c2051ea3112569729715a589395ca4c4dd334b8bf2e546bd2d620499af69a47e821031f9c8631644b946b10875191e4cde689464bfa4a85f60bd45e731f13e45c8c4e889518935a879524449b6820b136a24a49e68b2765c5412ea120eaf9987a8b9578b5d554d50cccf63d458a8441deb23149325425cbcd1615af50fa61abc99986a11ea5148b8f51dd9f392674d50a2c578af5f83d8de4ba8d7220e3dabc4594d99afc8ba9aa314953546c3509ae9627caf142bf1063f93eb315a25d72162673cd4215c679625359a2c09764ab4b98684bab4fa19ea6c9542495667b9d8839f3170b19c972f313a48a73232467c89f21c7f59ced9721))
(br 145
(br 101
(k 7 11 0x19c839fd3616240a6d5e102af24eb5478812f48b4bbcc5f91e28426cce7d57857cce0e142af15e8f938bd2e48b4b9ec518b12e423d6a81a42672421727f99c1d174d890ae4ad4b9bc8a925878b190941495332b8a12252e15c58a2c9c8b1224a68ccce4e2c45895a59a2490c662e9f)
(br 141
(k 7 11 0x3d8de45ca4acb2767a8c8b91767a6c35936494274a12ba4e839f4f6af0b12d45733844962489f42b93967ad64e16faecec60d262e9f06b4cd7a7a85995e9f3cc579d4998914ccea1226f35af4cf3e8a12bc4a59e1226f35af4b7cee2e972daaa9425782d48da4a144286b46a859e2ccf5378a13d53ea7)
(k 9 16 0x24287a7c970c610a23d429f39a9c4f9215385ace5215989f299e622a909ee9f10731a9e564b1218b95e53859ad490a72a724e2ab174952a5395a533cd3e24a3dd6a1cc60a154e9f4782d4f350a7c7ba3c27d1ea79596c12751ad59e1669729e93a8cde23283a844a91eaf0a18aa4ea36189ca52a7142c312e5787ac842349131d254f070bd50bcca79867a95e4e62a3d45e95e7ad864ea307ac9d465396a578a749d868fa588ba5c908c6a718629d6a8f959ac19eb329e4e13f2724e29c9f2ce729099c8f3ce764542b562232b19cc8416b193053e61a3c45d865259ea3058b3c61d36430714f6792e4fbcd4213999c150711e2e4c383bdc618ad2e4b3b09e62cca730e0f217a8a12cc569429f13e61a3cf31870781a2c508c33ddea24e25d07a7986a104e9acb3939eebd14659bd459c0c5992e8387d30e4eafa58458faa1166f528249e66bd142c320e2854f5048f3e8a161abeb60fa9714287a4e9f13945858a7caf3ed6c4b8bf27c3eabe4e2b5ee5328292ace767b117434649f5e6324f645d3922ef3186a6aab0750883ccc6793ea7142c37a8a49fc604fa4799c9709f965625c8f2af1e63cc1fcfabd339392934d9b92e5262ea103cac481a48590b533af4819c8b98e92513e2bad499a5ca7acc7e2a16a8f3cc79cdc3e8de142bd619219b99c30e4307818f547ca58a18a91f2845e943699c99c2f4fa509ec2f4a199c1c24a99a7c449bd7a1ea4cd7a6f5c89f5aa3dee9b)))
(br 121
(br 100
(k 6 9 0x8fa3618647e2e7720e41d17589fcb590a6c46e82136b924286ab66626c359428fae48fab62e9724a12c5b1ee4e1b4973e63624c4bab4234b24087b3ea6c24f253da8642af)
(br 73
(k 8 12 0x27ead17ea117a8915e2e43fab4af2b857ae50f330895e9292255a07725eaf1b09551937335c9bc24e8aa84f92257a0da79225620af8da2b410575790e4bccd727d12b2b44564ecb5884ba062864f1d12f335ca2ca28da27e978f88725e6616256973370b9bba5e3612e65ac42452e47546b91594bab64efb043a84a3a4e7911649d4740ae62a1278ea72a123ab967843c6c0737dcfd0f1510567865a1e2b27448a3cac3ec845166f1b49df2b5)
(br 64
(k 8 14 0x47ca29598282bdf33d5562e22c509965ca5c35c1e3b272662d63a3e62e1f24495d331ad1fa09173ecb12bc488f2b92d68a28c5189745d36b12663ed174cd3651ae48babcb59cc6c9c84bccc8b9f67f28cc30fe9587f99afc41c871fe6695a4eb5a485091f274ac5887922e7f50ccd5e069a489b9ca844d92e8912e51ae57a51e0646d2b1462e52efb1391e4b94b8798ba6e3f15162475555088bac4b59c830abcbf15e5fc5c53542c33484a8953eabc65ad5f20f6af25c51ad4aa95e6594d8fc5d7321)
(k 9 14 0x49d3344ab422d9ea107da5d4228c9731af45195e33c86a255a5049ba4f2524efb30c57ccd427b15e15f275184ba255a33d6a751275187706d1ecee67cdc99c1d36276568ee2257a50bed2eb10fb197335c8af27e81a6ccb5889b5a895a2c8abec44cccb550a1c2bc4d8c1519ad1a22ab9304ea22d6222a9b6788fa8caf2b45188f5095e8d15e5684791715509a5862bc4d95e8d1394dac4ae162579432115e16543153d857c9c5698216a9b28c5aabd720fa5aa6d6221c619a443986c124a619ec5a8459a586cf50c848f93147cfb4d8af1fc8b9f68709b3faf44ad9e8b50c54974717e3f88ba8cc61725e89c9dd629b2b8ad089a0a858626d2911b4dced9e276a0899afe52a11334d946b94391522e890bd8bce4938cb8bbe53e147270a12c4b94dc842f5122844daf6727cc568e1054891544af4b511f43512ad0bd21d464dae432d3e17afb4b91b32c4ba2abd0ce3b92f1f13e3bc0d36b124a8e86792f1d93867a6c44a7c8725e3628c43ad45ecce2a2e41a52eb116a8727cc390a86b25d0a0c6c7ca7d7a26d6a41ccf5691b45d2723699a3eb523e8da663ee4ead4489b11747d361eb1b47d2aa3608972b67d85e9eb2735a8c8d88dbd66608d90d5c8ad1ca3cfd338fa6d726f))))
(br 139
(br 100
(k 7 12 0x4393f3b0b326ca77d8af3dc162a747cc721243259d99c908871625690a9f9d95e524af09523493a254e26d0e49d3f3b33dac1dc4b982a12cc6ba585395a9f14e4face7614ec195850b053b4cd37570a1a5c1c4b8875385aa6c59a5c59a7d0a2cc31a5c9f1121cd0ea75086b41c53acc86be55f1b)
(br 64
(k 8 12 0xa148450490a850e67c6c9d89b2be3627cf9659632964b33c65d4d47391964587f5991b32d5e3ec67c6d46630cf5f8918d94b06bafc6e4216297136b3136cf9c83fa5c9da364dacc8db3d724845799f1b7cd549d8a13dd0f339961667c99f274ceae2860e0ad284b32ba663599f498d8569665313e4b93b1ad5e5999c4b95e598a14ed9f1b0ad59b2e727908acde9a48457da67a2be7209f9596c519aca58bf2cd0a8b26290a729bab89ec9d331f299c8499cc4449f259ce59613db4a3690a72b32724f6d28915e4fbe416c534f9164db3e76166285127c8a313e44a6d9f451f2598a367ce414d3e3e4cf4dbdc28c7f4d88727c2b4f23fa6c4cd0e67a8d421ac9b57c545795a6793b59850c55072cccf2c8cf276b334c86936b)
(k 9 14 0x17e5994e29d620a5a2d42485374514e5193739678b324259a853f571314e536439394faf40a35c912871127ca7e8acb1160ae8b18d4e182a72cd0e1428b2aa5b1f24494c4490a214892dacc7cb2d3e1827c967391125155560a1ccf4dcec5394624ea707e9b28cea26c19e4ea728d1a296a726c4dc1c1ae96272697da8d86022566679d96c19d428b095969a9c549dc84ce9b162599127c8898cb2d3e2cc93a9ca309dc84ee3fa6c83aae8f97ac31398aa0e26d7a12133a6e761729b28cb365a1c459579591f55d360a1224ad459365999e76464f965a7cba06ba5a8c4dc1c5189b29ca33ab3c598bd2bc4a94244aced628aa14860e5182ca84a326d968719e2cc33b3d4226cb5cac2154e509673b1e582136bd276b328ccb44a7c97472962ce362532149cfb067ac4c14d95a5ad4f1b11b3ed4e59a169226c51bee3e25ca313e254b91ad4659c6c5991f1ad46fb098dae2a1ac2455798a529cb3e361124d555290c1244891fe636b99a6d7a11a972669b13341cea35a444b9362b4b34fa244f9532676b4dac5966f)))
(br 103
(k 8 13 0x27661c7c22d43073dc1b6d616b36a9e7727166285262fc50accb145895a4d472b58703091285365992626e0e234ad1553b9554286b10e4b50dac44942485729353c6c5e849c6cc3538fb5691b29cad5a92b16b1b0f23d93761974464ac9e53e3ecf7470b53eeee4d8b58f85a9e636935091f49c22c50a9e5615a53a463614e4bc6df75913b2cc259212ea85165a9f62433b53d1d62236a72d495a6efb1622596a1ec8f7d9274854f471bc4ed4e257575a903455f629c538eeb58da4d731d028d37218f8599ec3d54e6b9381ae4ea72427ba6c2454e5693e27d7a16243a9c9b0f29fa392c215825a95a26ca708753c857227d7a5d04bc55f611e9f5aa045a91f2455a242a714e6716a8f5ca4e570502454e5ac845c97b1595842926a716a59d2d3b93859bec9d955428b949a9c24d4e10aa710a939dad636f9)
(k 9 16 0x36cad033ec1f67b5c9d445572bd24e2f5ee818c914eb136865c3d13291363dc44a1d964c42b4a793a2433840ad51f15958448c95a4db270da5a97a2f57221ca758c55f70515e5393665833c842d51f159585ec3c5a9722e57b157dbe429d62508b340ca18c83dccc95c0c5a9671b3c90316653d4c8189729e375f649151253dc9c4d997331153c9153051f2b0cb9389b162cb998c109b3e94e67162cb0b5649828f95d4e0a2f43d93665ccc90a2b2b7ca7c92925a38af182a124eb3b590f46d4e116a12cc5c9664351b60a9cba2bc92accb58731b636a76484dbdc23d4f0f12e538fb29cda2cd5f278292732d470a793a4211ea79c9742be1e4ccb590a0493a42c916a999332d50226d920b64db254f1b7c8599e4524b2448f28cac4608cb1e513590a76091917b39495125d2723c88fccd12810678f9ee5361e4964ec90b512e59da4f22c6323dd3125c53acd931d0c92042ccfa5a9e61e1f48f16a53acc29e730d938b32d53329e36f94f864ab4b9284939f45c9628b23afb023ea79fab5922529b32c2331b9fa9d626d1167d9271f4fb3d8ad0fab965a369711b5391f04fd6e661f76936c9c3e96a4c48f53c3e0a890b59385c96b458ca422bcb529c5c95e5a8b52e54e858785aa9c2bcfa5a94e8526e36f949cec454939ec95c1d422070714e90a074d64899a56a741c99947266933d89b29c458f64dd1e0ea1146538ad3788fab68e2f4a72b6ad28d268921e8f94750895c7ca153b044cd4b3d83063f4b10790cad4e23e86a250756b265226c8f926a741c43dea1f6ad29e3e4cc47a7d7a49c2d51f2b06d47ccd268923e244893d54ec114e0f683ccd5ac9828bd2bc5794e4dccc878a329e4efb12226d6a5789d2249153cadf2c3))))))
(br 129
(br 100
(k 9 17 0xf73b42d2625292a428b133948a51ee4a90a0de6af112339231bcfb3f95e0de4a5e73329e928f399c858242d232d292bcd6a9b0919eca14185aa9526246ad3ec97a4683ad536c70890c735a952621693085a84ce83a6cde12797a4df622497a16c10f74fc8d16bf12916a89498ad23a954fc7d93b35e665aa24226764e93b4ac8c4e92ac14591f42d410e7330b4cce4621aaf19c7342c3393b233d8c744921063398b733609f499a421235a61b33449294952121b3360a2c8690d45a0e0c67915331a247591ad44484eb1c45cce461173360bed36b70894e87f24d4a256515f69d093398fe1e6869dd16a54a87b29a91a2d0b14d4e92612e3f2b23a91bed5a25e9199cf730443a7494895c7521a698253529919e68b06b839e6297293cd233dabd4223eb723a7b1214a4f33f8949e58e4752133a94638c7484ce116339d499a429d5bc8c33c1c2756ec14db0c1ad3e24a730fba2a42674d87d99d2619c90bcc90add161e7234bc91c643ce7e5a65e41e7725145619471173f0ce4396f3baeca6da48415e164996f29474909458584dc85e613f3b8ead48e819d36793045ba2e52c314d97a1651457136b730c185163ca4e521fcaf99c9f05b49ade7725ab9212469dc745b8b756ca452e529bb0c8ebec48cf342e6e3cd0ba18f39f88b0d64999c49abc2b55e7f9dc94f628e7330c2d98efb0b68b0e244ad44ec75919e6236524909f8ea4649c2dd2a55cc74dd74368c30aeb74ad16520ce3f98e952368fa6de67923a4bcf3a291d15b29252439e6a12469fae9843cd234a61a4a424c9f3396f3b8eda682b3)
(br 125
(k 9 16 0x28b590bf2dcb333e931b2d222e7e6093f49c7f5991b67c3426e9a24ec4cf45ed045ed351225622c7f31cca5fa945fa8c2fe4aa11965997e2fcb34a8cf50858b5cc7162b74d9e44fd6146e7a26e9dd745bcce4a27a519d54d11e35cc72dc5b99d36bd8aa26b235c45946b75c8cf0b7136b1244ea2de7667c341e4c73054a11a5aa3c2dd36793a8d731c99ac6b73188f23647a859f15a485893a519d4cf5053d0b79d99f250d72ded22dd4646d6363d3633230a3638a35f8c7598b335cc75889b2cca35e84ecfeb3146d7162274b344b1cf61625cb5c4ecce51d3b2f64eb349893c64911e40ea5e99e8e2cc9d9384ec9c47cad8e5349b7ba25860f27b17b1529413679a6a762768b5293b59ac4518f68a966b918618d3646428e9b1ba76792564db1c58e822f53bb4a44ce4ecb48586d34d1bccc9da44b545846ccb4d51a256e4647909d9eed2ad28aa52e45f83cda55a9108f59916b1147339ae12b45525ee63a859f1d)
(br 90
(br 92
(k 6 10 0x21c91a7c43a469b28cf312f3ce2a9312324635912f351b5c2bde643b2c0ae8f7991b26c26de66b4f82bcec9bbcd2625f1508b97d050eb312f2331d0d647c8d3e09e96e369f59926cf)
(k 9 16 0x2c428e1acf19f1d18e59a2a839153f99e27e7f33d2258bcc1027f798a31fc7ba0e8b678f71fc1ee83a8516cf4882dd3665d7c26d6f3b01fcda9b6b8af23d96f3146cf58c8ca0832c9b7ba7aa0c54a0c365e85879d064611e5b8b379d0461883afcb7459415987f1aeb14dc8e3a4ec59a2b410b333e1b2f04dac479d061a3ce2b232761e6b3456822b49b11b319e667a84458b74dac6471da485f8cb21a879790d858d72fe7632c9b18ebf79a943cd421e72508b52cf5961ac659e6a15f879b5cb74dc8c5f9362dc6597e87978f7136d70b14dade4614b6597e8708322d5e4f836c8d36d779c544389da4c87798f34dacc9392fa59150a15f8a123e571d4f646cfac9e483a162f6462cd2646c8d96ca31474ecb28b6789da950708752c2c22d96146d72dd360f2592d2bd47c8c51b3d631929217a16e9b86da6824948d9164ed665a5370d016c929b1374b5e87b98e5ba6c8bafc56b225f152b325059d664b37037ace36868369e48b18f1b8ad05e616667937b4c949ea8b198585b9e69b0ae5ba2d3b19f1b16e978d779a374118e599866596e51a3635cc77984da36bd0b328dae63bce8315276b2969a0867986f711e4db1c9dadeb32508b5f9464d8cb478a32c69da2c5ea1a9b5b85b9e6319595ea6dae17b0735c4fd1a33d4a5759cf64631cb31ae1bc9359bcc4aed2c31695dd3f1375f31a765eadc618bf31c47acd264fc2ca2d3b5b851cfc8b6797b1905ecf43dd7b41b4851a048dc342dd36bdac91b3cc9fe0426cde5285b5890369a486ba6ccb28c37a3c17b7f4d946b7aec8e3a89))
(br 95
(k 9 13 0xc12254665c3432cf352889519ac4bd0e1e53e5186b49a841fc930d685a1d421e71b0cf21e9679ced0b44acc454c12d893858a318e43bccd627cb70894e94a8765ccc6583fa94a33584d947374fe1a0cfa592f48d3685a25664dd2f1964dc8d0b27f1d26e9f8452568b2950831d2651c2c4f9eecb18235a1a50a6e6648c359e446d159791579a46a105ba6e1a32c9b5082dcf29b18f1b59a26826f20e4f8b349841d1550a1c509727f1128a966939792741c41d42f713b93a0e7ba7e464dc60966878592f2771d2cc978c12464ea3123a4894a5f4552d3b83a859e2748389dccd8267d54679130d0a344acd6e8b19e4350b146a4c8cd21646b3c86b48ccf0d6a59488ea32a313a1654a6b1ee4588b3de830d1419790b9b937a5acd124dd4119e998cf49d0795c749bc2c498a4a2c796794144cbca68a35e833a928b67c8c22d12678670ceb333c4cd17073785b22c67a8d261e4af1366752845b2c4599ca391ca542c3)
(br 80
(k 9 15 0xb31825787b27c7aa3283a1c6793e1e50e5d59d64658872247f59a946798e18f1959a4c4f8cf518519968d27c7b578cf26e9f15e3f9ed6723126518936383dabcbd21c9f65ccc5989b31c3facd266784face5e32cc70813dabc4395e113372bacccf858c131c5664ab37982f536d70f33facc798c6c7252798c62cc2b9ee9998cf6af14f51b3c2bd36599412cd211493cd35969f919f442d231e691af4c14d88ca8d9e24667a8d8e4a451c8c4fab41fe46bd65826de622617372171927f2309b94a5e9189b3d43fa242d9273f98e7979d05666f216799155c9820af2b85795de6282a4bce4e4960f236583fc8c6b87f2bc2c56a3293282f320e8ca1d66224f54ad25146589734f182484a3a7c659e8b0c733e569994724a7ad2c51d5795d1445a8a65c9c83cce524ce1621c838874492b49ca61e41d4915f0b0d23c93a44bcc08937b0507ac9555354b299b88cd3423451a2c7b5791f2913e19c339ac31c67ac92794a751ebd0c7479464ad4b45b3e46c3)
(k 8 14 0x1961e42cca536b70b4a54f22bc9b35c92acc59936c394b0432d7a1cca35b82d8fe6f11e518fe5ba0f25598aea66b4c9452a4f2916e5e9671561a24598aaa7ccf0cb26e66b7282b345ae41335e9cca35b851c8d0b505661e491a169d6189b33c17b334d946d706b9195756616b314d4a9335e8aba6693a565216e9585b0d822cc4d93e6796e49a2d7210e4f96e49acc2ccce639bc33d662ccd75ba2c498ba2dccf2ce161b4c728d219189099cde32ca484f5493ccccb290adccf45ac435e6635ccf928d72dccf4ce524f46bd34295ae4856f2585b0507191ae5998624a2367aa0a24b92b2a08b15a69a796586b87d22526b72cc4e95e378af1333ca756ecb05694a32d66794487b2cd82c39485b9ae5189d28caf65ccc5181cd6e8965860a0c5b93752e52439e567250f2569962ae7959b0e170f))))))
(br 141
(br 89
(br 90
(k 9 14 0x13e18d26ad09f428cf41d0224c811269b9c89f115a4a72cf12f4ed495fa4cf22769f13ebd2167fa1c5c485d650ecf0c2524f2938ca8447d3e2bd3632c43abc43c6443a6cd627c57a1d4e2149f2859e47479abc7cc6433a6d26b923e2bd1f4d93d4ec21d1f4dd04d611618d1a43abd4e4ec9dcbc56bcc8c95a1e537570faa749b249da92a087fd05318a9498e8534664a12e6321c539bc5ecfc33a944b95733a4e7a23e49a6c5392f3b232ff09a3691533a1e8a2344b94e6314e4f52eff0a2b3cce17a8f98d2e811fe7ca7e18c7fcfd4e2f5366f1425e9f2409417fa1c505496389ea8a631fe9dcfd2e42d2f2bb3b33a4c920bd3185b37a9c286be32e8a870ce933088f8de9b1428718e33a4cf223453af43cccf5190e2f4634ba043cd3f2469faf52e284bd4d8a12f54e6f02f52f5b2b8a725cda29c97afbfc4583ee5e63055318db3f4b95f33cf36390b4bd3b33a4e7289)
(br 125
(k 7 11 0x1164989344a9c4985724de6970952850e214a1538ff3cc7f9e69345879c7c4a942cf1e69311950a9cce2dd1723eff2a67fa4c1feaca263e2e526f34bd1427aa78bc3c919e65b92f16343bfc2250ef38f9490a1535fe9196b97c64525428953a8c3fd96272ff3cd423fd4e1414e50eff8f8791194590e4da859ec7)
(br 100
(k 8 13 0x15d0b18e93a4c9d8937993b4a53d85d5c909239ebfc13663044ca68a98a7a5715ba28a2a769baaa7b0b1453d652556629e9aeaf1707322eae45cff4ee4219cf5116a18587fd7e3e2955e31c6393baba2c7993bababd27250a112e63a4c5152f1f3796f56c49cda63a4d1603ed152f1f13635abc2532f3cc7ca52799f52e6383ebcd5e93248abd6c9d9ac35abc31c2d95f454dc7c5788b2fcda49cb687844c9d8e933c89f47caf14556d1faea1aa11165798e9330d0452676948484fa4adcd49a686148494d14524f9a296b36ceeaa2435f2be4a0953992ea111aaf8388b25c4ba4c5285946abe7a12e36a1f3b0595268aa113b36a4cb59454953d60436984c13194947d3b24e525b448575427d1492a9f2891168d2321ce4a19c739890f9ea54a68a9a548d98895949b5eaa7)
(k 9 15 0x929ec872768fa7c9328a51849abd722264a15eb9538af29c4f62e2bd4f2111260a8e4642c35c8744d047a88744c5c44a9e1e8d0ad3d53d7f8930b1aa91b234654e14f211ea22529ad8659ea6f8586f53c3e2e07fd16324f61e17a6f17aa74fc49a8b292491f32c1b61ebd9ca244fc2f6472944a322b429e3e5ea2672b105e9975b47d123584498d4e49836a1e8917b199cae456d1f1ad0a578b748d96499e682971ea5786b24e82125679ccc70932f64a24e82610cf429268b4490b3fc2cadc57a171715f2560afc33c56bcd0b9ba462b49186b7f927190ae25d0f31ebea2a243585b31cae24ec749a2c526322a64696d45448ff0b64bcffa2a263e23297232a331cd61194b96d0f2a63ce4ec7499bc5f8a2a563215d452329b90e63d7d1261a0822d9e243377990f0f7378590f31e47592167fa473918e83a1e91ca427c8715d217f92648ca36793b2b33785c664a485450df0b28a51a426b145485161bd46cf21e28d0f3792143d4a4303599f494de8a9083589b2fd9f4951a1e5d8b92957ca343c87c1c22e94c8444a533149646f528a1ff45a094d27759928592f6da4eca6cbc4a8b329bc8468de3d92619d9e4fdecbd2169785b7fa465924697c86aa4bca2ca4454b741a4c654ea1))))
(br 101
(k 9 15 0x12e6f0814b8bf2771945adc4bd174ed2e9f05ea5cde3e45cafc4b94b1912efb438bf112974f94c2f52e284ad2940eab54bc2cde28444ad42fcfb5692f42d423e56b591334bc22667175f8895aa950e13a5294287142af7f8f910e8921a2e6aabf113191172f52f0f5b9cc4bcff5091727e1e08ca1e8952adcaf11fa9a6d6a0ce4e889488893e516b77d98c23e998b12256a56d337da1e5e2443e6aa81122588b544a962e31c5c9630f0b137c6616294224878c9f71516a7dbe5fea310e98a2a4ec872254a224b94b93b1bc5565e9da5df21f2a5172489432915b45542869e494a6231c97508975c8c72d5f3555f9331f26b0de4556b1f24e116a52258e4ba8632047d2eb57ccec3ca4a4ed6a272bd4ecda31e670b878f91463987517244b02bd4bcbc938ceff7da4c45d5e1425714a509bd8e0b544a942247121a456e15f1716a2355ed7048a2d1a19c9eac445a256ab731d360675a98e5798c2c58e6f5188ba2c6ba6249ebaa08a30b9226630f4862e0b94694317b790c45c538795c2e64e838ce2df4f0a1b7c5e42519ac2982e51a8b16d6e2be0e6bccd3e2d43585ca2cb521adc9086b1d43d4d6bd3e84494e2e9f09f5c8a12457a2043cc5d290b19eb3326a52bd44848912bd2b4b53a9bd2f23)
(br 81
(k 9 17 0x22e2c5aef505b8d667a44c13e8cf4a97253af429d8e6bc3c4d9825c8b9304fa35ccf53c641234daf4d76082f41bd7a7a96536910bd4ab04499497aa256e12ac157a345e8bd7f9e63ccc16b8f91fe5365f1f13347d365bd2f53d2426d2226623491a4a6d82194aa891a0a6d195caf56efb07d0bd2159ea70812167221e32d7588f924d1f1233a9378b90f4908524d4ecf063294b710e77a49153fca0bce3ed7448ff15ef327c875cad44988943d1985837a5c8926635912fb7984bd2489465fe2046f9185d204304b1a488940c5c5887dac4ba0b54b8f6b116a8940bcc5796a7da2e2c4819994f232324cc29d83492dbfdae4bc9786f8bcdcae89b2b62f2325e7fa9e5ac643d9263788991c759ea113a3d4d63cd26678bd0f333cca1e6234a58b9aca71318b94eaab3cb34928a3d6622f6821642ca348b9f66550692f905e9ea8d0b7419888594a45df2919bc3292a48ca72cadc7c8f932a4c2f4b2cfaaca5222444a922f511aaf60845c5c7726c4cd7b3110b8b8ef0d3ec2f6664cdf6b707d9ed0aa71415e85eadd0a16e7dd55026b09517a91378263295b9fe7b25d0a25d3779a4d722d45aa14639e6930b55052625eb5a4c3422e855b9e63cd26fb44844a042ca462062a609bc859e67f9233fd4e7b037cbe5225cc779a4c45912948379643d8de19cd28b16a1be2e81a4b3d42bf)
(k 9 14 0x25c5c992bf4dc35d2eab942578f97a97b1905eb3c4bade322bc22c81aaadd927319e2c48d2e4a798e9996a7524a99921a7ca55e0ea6bccdea0915b98e7d29cb55ec8c1164ad5592224c916c97112b58c82d95e4b9f4b529e1e27e8b2bc29c44ad50a975f84dca49fafc3a90e5ecdc539422fd5e2850f0f02252a7cd16525e89bc969b1963a4c33d6a5b97e214635385351791afc91b1c2d4c78e891232c791b3d4223e4badc9ea3a2868acf0bd67a3ac70a547cbd679cc2f5f217ad72de5f3307b98d6e16e91678f735cc733d423dc378630df59449338cb5c8c89748b3c282a4a44b531adc27e890a1a4a44c6c75ec8d361b48b49c970752f52eff12e2f63a0c65ea5dfe0ce4b98c4b8cebd7cadc474f95c87cae4b6369594f4a4bfc5662af90b7a497b1d4888156442be49ea72ff10b1d5ab3d26fb0b122d425a92324a45b255e0975e846ccd5f230895ebec25d6222b492462b6bd37ce512b516247d6a48d5ec94d897090ac491ae516a10b1284734d858d25391498ea445cd152efb1ae4ac89508a4a84458977dae526b5678ad0ad4eabc324fb5685aa244cdf63bac4a79ea5a9ac959125ab3d428b044af4c90cf3c912b550a4d8e25c358c35715ec712e21ca520557112294814b95f17b688d3ed3a9b040ae4893ed2e12564861aaa943b88930a8450912b563a4d7ef3))))
(br 123
(br 101
(k 8 14 0x454998b79d9731d13330d125cc5c86a2af921a8a90d455f2224f96185298cc38bd2c5b898c3450931285125cc76661725bc767618637cce2ebf0b92b431906b1286b528a20d6b3b4388f25c578c7438b858a0c20e8b3b22aab84bc5e8a5ad0d6e47c93ad43e4fe2c4da5acec368a16385cc556b2b4989d15ea16185fcc5070932dc6f98a0eb10814da0e23e934bae4a48ad2c4da2c44eadcb2059b4a724d1725aa3d025a5075ea244b96a0de9b24d724a55af999c144a6661724a55a4c5627d1457cad67624c49ae4a185999a2414a5999ca42249399be56e26689122f90a5284b32961840adc630de102b739cccc38bc3c24cc39385b87f61a263e14a9d9872714d449722e42c97a895bcce3a30d330569b4acac28144d14a69873909708b31a968a5a6671d12e5a54b0d978224b64598c5095a529cc5688150b0e2efb)
(k 9 13 0x11545c097294892163ab79dccc53858b3cb79d8cf50c8c044af63a16d5f8fade660b9524489413cce4b6b716e5c882ade72850636b98e5252f67a8423c7b8a96322a16f338eda43d96f594494153572bd91a6c9789b9198e136b14ec8aa3a272a4c5646a1678325458e91d2550b3b122244c92282da6cb216c9cab5024e52b1f5ba0c4ecb6225724542da671d23ab95e8998c949d6b9dc757e4350508b25e671d28e8f91f8ec556e25715089284b9a2c759e930b5a9e863065e284bf13e5390545c7f4b358f507aa260a3d592ad20ebf17e25f5b4494a83a85160a186a1f290895390d568c922cbd14e5917a6f50c142bd9256d431d3d82257ab51ea1fd7a24cbd488f52f5830510d94a3a45d1aa14d8af11f4fab441a842f51294a9c4a883a7d4228453d0e966b11a255ea5e8af509ec7a9314a5415248aa735b22a829eb4b50a2c5e8c11e4910b72da363e25ecf50a6e4624e8ba9c49e0a29e3a9309cab4a6136b50c95387352d1539978255825b5bc7c4bd1248d2f1054bd12c153af48f84d99e2e4e64624f6b8e829e8a7309ba4a3a5b97a85f6c3))
(br 135
(br 101
(k 9 13 0x13b12eb730c4497323089498c75192e52c2c276932dd2e24cc35193b52be4262898b849b0e56162488a3295133114b2b4a616186a6cc45c9f33d50461ca495a2e25ca35a87f61ce6460c395be43e5273b16aa09860fe8992c8c245f24f4b5cc449947254494b0bb199c49d173e686958830da938589f13e5b918b71f29324e618c33fa7e664cc61cac499335b8a161c1499987290c34f966112b34b89f25e6717129529334a526167174cd2f0b14235d064793e4b837a5ca6a7cff23ba89742c47b0c3e54a2cc452052eb724a2d2b1266b9829f293b19e44f92640893588975b8948f2b105316c733cadc499054f96e61998b71265bc144c4a52cd261ec3c9cd6f0b0f64f96e2ddaf23929392e25ec65f611e630a5205122ccf29f1662d92e42d3339ade2e48d170b32905d2fca52dcb21fc9f5e91740a2447a85869d1455a8fe30c7b11761a0427e467f5087b2469f2dd7218c41d025b83da84a327e467d11e51ad562af)
(k 9 16 0x27c0bd3d4ce3c9be82112bd0f99ea82f58b8ad3d64a15f171123053e5ba9e765b27a7a93b3d4324f553abe822f43f94ef514eaf929ec2bcf610a2d64292d0c16d2a589f429d0a58cc453c7d6e0fa9d0cea70f91ecfa324b153abdae4fcaf26228489a2ad43695f251315e8531edeb336388f964bd2e4224961855e952522f4f59891715ea7a69312864abf17e508a12264a2bd4ec7518398a1306731928b291927a91f27f311932944d742ae6f272879f843c7cbd24eea4655eb50e63d4de214bd3d4da204a557c5c4e982146c13684e94e7b2529357c95670b15e3e5ea14f431127c95e0dea760a8c509554a54e1fca7a1894a9d47232527c853b057a324c13e5ea15a4693a50abc3398e53af4a697a53bd6467ba5847a847aa3e499e48f8bd14ea13da7450860af44f97a1ecb2a1539266715a3254e48c4b50b1c8f8a76081293e9ed1f4e926ad0768f11a20e591b51ea76487b48c918a5ca491964f6a750abe560a1a6a947a8a75e8835099c4a9ea49893509e448cb355d421cc568f9252895396ca38f853a24b32d63cbe5ea224a6a325567294a857a9d1421fd661426708f943394c6d69496d4e17a9528546c10bf1e69a0f22dd0695608731668d166936484094a7320c8750abe16c317a0db3b08992af56611e53af5861872b28aa697264cc430e562cca6b0e3f39030ca3448e630e731fa6c6450889112878f89d16ec15ec961621459cec9f8519262cd134d3393d16f4d4e8b324ea360af49c843926b311e51b0c449824c6c6b7a6c7df2fb))
(br 147
(br 101
(k 9 14 0x14a8723c930918637dacc9323d427f0ff5a9865f9f691a8c49852bec9cad5e6970977988ba5c4b8b351ad6461e6a125c45d0ea37d82d4fb79a46a10a4c55fe17ac391a8c49a463ec5c912b579a5ec667296455070b627e96b3828a15f82b5e715142b37d83e9869f91852942b317e93638f324d2325e9191579bec59c5d2e791662ccf2166ad41d424b8a125e3225c3d97b3312f17142224793fb0e4627c8749451c5c409123fb0d7e1fe812f48ba0a790b21424bda57b1907b919fe45d033925e91831a8ea38b8a18ed25f69d1668e933079a4bce2a4b8ff113171218385d3fca58abce9614a49ad48ba3a4992945e6610eb39da844ed26978c91541c8a9662b49f2c4da456665b13e5887b1748199840a7cff83d2c2ccf34085acbc5c96af349a5e0a27693142c30f61125d2053e11221d425d205864a4449730549ccd7e09a3cc1449cec16675415272f0c71715a518a1c552621d630af3b59bfc294d62ccae0934cd4b698e9412245696252d647f926b916a1e56252d262af37d8ad2945f91e2b45696aff3f98c56879a054223d4a11947a85625714a1667f5093a7b0a1569392ba90a856220a5b2329cbd48b881829e7215ca7c9ca5223c9f2669ca860ac391a2c11ab98287fa8c79a956a4ecff3ccc32b2a0a325996c598f641d027f8c32d54b4b508b545cf34b835b0d7e25c8d07f469333ca7c23d6ab12b294a72a48ad464b64789cc152961a8646af)
(br 125
(k 8 15 0x11713b45a4c1155a98349798979e6b949a8c9d85396a85286464ec7f87913a8597a5c20a7b3e6767f91d2cb0597a2d2645c5ea92ff2925e9265b12f45e929d51afc3188b142a0a92552928ea75462f6461498aa3a52546a1146bd79b1c2b945538ff29d2e3fc7b3f89710ea723a7f14628c7b4e88b98c873cc7b3f837c5c8753d250a12e0c69716d1e274c151bfc2d8ad069aca24565125b4b80ed0e8951bce3e22e671ec8abcca287b9cab492a8b192b21e682a2c744750d979e749508ff0b72f05b44bcc8c8b129caa33850d253a2351960a8d7a1e4799fc7999c4ecf25252f20b474ed3a5b12f3aa0a2d50d15c6d2d31d9d9492931d79a2d26b30a7a48f38f8a5292a10b32963e23c871ad427908f5088f5ea758e2845e942671198e8a1a4a748f97a50b0546c3)
(k 9 15 0x1ec28dea57c5c578bd3d4af51a0e11733e92a12bc10a46ae4c94bd4ef511e1127add4ce45d3a57af4b615f413dd2c539170f6a7579412731741c7b3f835abd6a2728f1424e62e9d0c92d6c2af2dcec16a8f41e7622482a848ba82f53793b0f2193614e676948af3d60b5d3d8b52353b3d4a167a2c3d850ae4b54587b14724e0a45d928b57845c1430516a106b5c86b44ad54617a60a8c415235889ba462571daea85728b06b4b8792d946095d263a83a8516b56785aa8435a8c82891abd927b03c9f2ad829923d5070d32b2ba4ea0aad246af508aca929ca856a8b6385560a12f1da095d1427ad0646224c915a8386f7a915506e7051261131d41d4337b5a2c3d60a0a18ea2e8216ca115ec992832489b18d6972bc4151d4b8ff4f42049fa0ab55e5b10715dfea0a2d6b3b0d645d1a50822cae16d121a45b3fc5d9250444993258286795e50a2c4487f33e0a5b17a509ad6b4b59bcc14657cdd4222ea35f847946bd142af919052f4a12fc5097eaf3cc2849d5e95f233d828d824153abd28419c4697e9d11ac15e879232449823ce92a3509ac2b63e224911125fa757a52444ccd425b04facd925085291a23d3ac9284f620a94a46a135abe961053255a22497a53495fa4c5f859a3582246ad64abc414de56d7e22f154169621b2906b44c5e922cb052529c907b286947515a4b3e465050520a4766e15c83b3ee76b22b4b79a85162d4a114a1ad427906b5087b64a74324935697e141a5c5c9bc75052d683afd428b08f6488b9e682d2c1ae0b37508a55fabe56c3)))
(br 138
(br 125
(k 8 12 0x45cb18637f89d305871f23e7c91f32e2e7f9e6970937c8bd106cf918b37f94d33ca497b2329a59c7de63fc4e5592cb4967c8c6bbcc934582250ef33fc204de35c5997f49508972fc5fa9d7b2351cfc28dfe0814ba85e6112f313aa35e8ff0a35896af31e6bd6b88b1471f089608c151af56e24679a5c4b9e45ea74498b7918871729735de68b65ccc8f891b2d222732310f2b50867c8c4e54991bfc9ca6695bcc2c4a5798a5286ff53e46cb458c33fc91b2c829f28c891a676946512bd13979851ccdfe91a853a166136cf91891d25fe4ad390b34497e95d25e6a1091419234d8ff51af67ec7)
(br 101
(k 8 13 0xf34799bccff172225423ccbc5c91225cf31725e0b945cbde67f83e68a9ca92b8a2c7f94aaf8bad431de68f94b296af8b8ab94b172bc459e45c8f2bf99d047c8438972757b2f99c640b94bd2cc79785ba8eaf162c7958a317a5c96e9716e174309bc935086f28d6222e25de66f24c7cadd728b09731d265882352eb744a742347b21c9fa38b95babc4f8b124d0e3e45b5b82c93f073f8b7578af2e445add2e7999c14618678b9ae0df6308b37ad45ed3d174b8ac984a32342d5ae1e62eb115935e82a79414e54d8bae4618b52b92e49541172b56b8b55bd8d5e1425ace4112f945d0422cafa08f32f64a0c67f15e9f4b6387f25c26c9f6b92e7913e35cfe4b98e9d0fe2352e26d4f639674356e8ba2c2c85745cc727c79a2e595083d9648d5cabe6723)
(k 9 15 0x2d42e57a50a4aa319e8b22e495175188ba5c5062ea35085aa5c45d47635ed2c18c4db3d42c727e22f63ad92545e96af17e6091d415422d48ca3a24e0aa163826d1ebd284508a19591730453a2ea1a5abc2f5124ac9b1192926967a2d42c7918ff4155731c4152b449825690531c60a8d371f089112bf4e88d60af4af1361ec5397e3d8a745cd74b22e9b4e88922e9b17b196088741c51a97171fe2b905838bf8bd5d1648482d244646982a469d638358f73717f2320a919a4839e491c655ea199b0c0bd6bcfcaf4d92f4cc932bd164fc7912b4bd8e6b843b5d465c92b4bd9e8b27ebd05b8b83ca84b99994795abe964bc5c8a13cccc4adf23c9722e44ea257a266890c39586128e67592e48bd25434b5f850cc45e89faf4934d93924d172f0af16b3f4dc7c5781a6929ca858f2b0af8385ea2457ae57e08ba4a72a163cce0a16a8ba8c9733c518894b84ce2ea325d42bf0bd2d4284bd4dccd2e26c3d9334da8546d71464aca794fa4a2d42c727a56a56495333d85716250b1d1615c9745cb18f91e666d74dabe46f3)))
(br 101
(k 8 14 0x48c6b90ea30b55894929b1950b1c24d725a94a97123518a125626e46b56399c244a12e47f246b1a582d5e72f0f3509272b0b54894257450d3ca358c8d8e45c8bafc8bc6418707509075888720e6f2dc935cc14329232305b9870725e0a30cb791d8e668b16e4b87f25cc750851ab463946b1828a515599c1c9998f231338392e204c391a857e126bf22eb330c45906b18ca740838f652cccd214b3330e52bf03ccc3acccd2983c144ccb530e168b92b4edff1911753e964e4c3b184f994839ee672350846646a109f1ee46970b5859fe2848d2d6467f5c845c644cd4a107338388b0f73345e46a12328384d9465991ad562af)
(br 97
(k 8 12 0x64a74c117e7a8c12fc8720b07252f518241d7f5750a2c11f56c14bf4889b2358233d234745388ca9d833350a8c29cad4896a2b49529449a2c8fa759214a7328c85a566716642ca4aaf2b52894cde0e4990742c52cac408de34c8c91c659e8b0a78390b598a391a7542c712b4eaaa5a891a5448d668d6086087f9ae0e41cf733272296528cc2ca58f34a6ae29d821a482ab294cde0e4654b2b129958832354e52cf723508a504aeae6b4eafc18c83a46594e859c2d2346a9c48d1621a18cfb333d88b24e1618452a474347e56ad2163040fcd707998f30e65343f35c1e562972b48c3091b333da8592af)
(k 9 14 0x4fcc72bc1eaa74b92945831bfc7b578a163d7450c7aa9e97170cf0855b9052859f3f41a4635c4baaeb71576ba866625c8cb5c08694e668b9fafd26304a7064a14a2a84935acfd6624699a846496a8f8aba7f0750acc4cd3f5fa321373382a4d8e284142cf136b7828b93044fd9e99a8633570b72cc4d95a599b60a1b44fd4e838cc7d4612eb705aac56e8311912f555bccc3d828d544a69e7d2d56f2305cade0a20e322de4614e7b5fa8c23264d5cae20f4b232ff4384654264a9c64c94f6b313f5c8a711659ae6322d429d2eb10b52fdf22dd4355d2e59ae60a4ccaacfc92ceca1a67291667c8bf9fc15929357c2c4b8c94583da854625c50a8d6213350a8d72172a314a64a6d6a034a85625ca2c5088b5cad59e3242e542b522e2e4a14fd6a971230d2ad3d5422856aa3598c927ea11229d3042e56a97266274ab8fec18b849ae56aa35f8a13245689d324a15fccc2b60a12b5896495966695092b2cc4ad633fd42ad64a2c45833e568b50926b5639330a1235371728e7fa46958509a64a28667051729287348e2ebf246958509ec50b1c4db5e6610645a94b313b9fa66276967b9289b8bb244f88326d627c82ce9691a8c91a6c59a4d7210b49acc1d5669b64ad55ef3))))))))))
(br 124
(br 144
(br 122
(k 7 11 0xf32cc82b0c57a360d320aa469895abcd379ae42e5a69182ca4488d711b1ade6bf4c83cd06c38f828cf356b1c41b0c6186b578af4db4e669d21e5f91943c4f49b3eafe2648c87c6d6624699a56832fd8613ec120a48c91d54eab920ec30c38992383cf422691a56c3359672969a9c13f51afe2604bae66705799052fd86226bf1861ad82a72268394eb92cda6cf)
(br 92
(k 8 13 0xb58989b69abc7f84c9af6191b2c43c64abd6613d99cb45aabd96146bf146b3116648f328d7e5aabceb0b13f46cd35a90b17e87bcc8ab4cae34d1b25643e7af317e64c2c7985bc16168b0f38a95585ad55e2169710f5a90f46d2ecb2263ce2a11b4595e8721e79a5e16bf0f38ab4d32022eab0585a5cd720a5a92d1e7054bb2c8ab4e66931334595e46c8dabd36049c4d232ab0b57afd4649d0f1198fa0f1b0755a90721616e370f4689ea3592af5984bd1b43cec97a769369a9c4cd134d91b59825e670512645ad5e620e48a572d2664ca4da6cf)
(k 9 15 0x30cf332c9d95e65b4c61966698a7579970704ad4eaf5f9922bda7130f63ccc34993b539970f0af918b330c45ca746abe1e4fd0f256539feaf5f859a5d0f16f3364c2c6596631cb70992d526bf32cb3858bf2cd3a20ab72fc42d1f82b0cd31a6236935fa64498b330e3ec953816c9364adc64a464ee1e24da6a7095b0e1f1f09369b3c918932ccc387830e5a771329332d7e22f1f4ec61cb5930b4acc447d4e2cd9e1d52630c69a76126d3578c38fa9cd708322cd214e8357885a5c8349acccb38869966a719622caf6188315f0f59c2c5999661c7c2cda6cf4a8c72bc12713518418c787a4e16bf11533d7e10e49a9d5ed30934d857b4d4e2172d216af5fb0c639a65551f879aecb4c8a32cc699365f9661670b4cdae2ccc38fa749d861a0d5e28cb330e3ea709535e5a30e3ecf608b310585a4c1d6160758daccc38f93b34caf9ea9c6991f618a71866994d1a73d28abcfa9d64c645a88fa759248cc9858cb0cb4cafc95a3e2055e65ad62a11f4999eb50c38fb2424d96858c332e3e99828810f63ba6448ca430cee518b328c51b0e3e22c22de62d4c9619dca3579d430cea16af34145f9ae9913254857afce27585887a3689a465293236325058590b46e3e256c31930b57a9c898bf8d93f2d63e46c26636bf09985a5e5acfaa8c31ae8fa4ccf23e42d5e2770b47e9a42e5a7519614eaf32c93a689332d331525a2cc8fb0e9a1268fb0d3230d929d8c82bd869d24c8fa9c991662bd2b157b1c2d862c69365c3c6b9e642d660f3b190f9da4d969707f22c95a16af6187f25c49abde6658af0fe459465555f0b33d024ec859e69310f3fb2d22bf18644d2615ec3538999fc6b96697079a05268b116619579da2e1ede6af85b267aad)))
(br 96
(k 9 15 0x3ed9f1717e699f630cd383a2f2718669bdc4ed4e2cc7b93b53b4c7bb0cb617ac33dca73d8a322eb30fe1e4b6c38589cc2df70f1462bca315f0f5987d97e59c6cd3127a39aea318613e27d7a95699af3309f698bd47d8645cc31f5670f4e94d1473d0af64a567dd144f9931b186698b31f6c35e895b0c59c2d5e10ab313e42b4e76216a32cc7db0e3f0f0b330cb61f57a1f55f15538619f62f5a74718669cac6185ea55a69f1f651b5d9f190fb2cc6b9f669a6cbf8a882992c304daf430ced3ed37b9233dd1b1ae5fa8c3264e8d93b46e1eb312764a1ec327643d7afb04f90e85a4847a5e8da1c184f74f50a9f9db4d4e35d1346c41b0c2a52e5fbcc8dbec4a94e10b352053ed325a3488c9a6955ea8d9f0d0af5f9136788fa9c99896a4636cf7d8455f6cf7990b048ade3e2655ea75188bc8cfb23687c2c3ee4e8d88587a9d6608dced0ea714e4dbdc4b48ba36913cd362154ecf69ae46188c9364b5054651ed399891acc4353e4367ad313b5992b6189ecada70f10d2771943a3f1b538bf14ec908fa9d461398fa9d864b44b9e5670f85828c86a32a793b4d9ef5)
(br 152
(br 123
(k 7 12 0xbf05b9af339685f8c79dc3c2de53051055b97f2d49c2c24c43cec49a6d121dc935f83250e37a9c48a6c935cb4c69849aa4429262d916b76488fb254e1dc935f88ba0f3320b2316b134d82d5362957f2d85b0c24d222e45fa456e43cc310b4c9868bafd4a0254c2835b8c71bd26225870f06f5c9130534d521227d21e47926b92164ae2e2dc3fb0c9387a256acb)
(br 141
(k 8 12 0x26cc70c94dadc5e8fb4998e21c9f3d49369a9c699262fcd395831d26bf798bf2cc69966a71665b8b3132bf79a4e1f2907d96a9365864a1e9327c449f6f35984db244a94e659670f14d2f52625664d353a18e18c49c4cce43d474d44bed6f1f08d2d51225cb54888f9eaa716a93879533d5923246487524d22b511943d26a76390f07517a8953e1e24d22970ea44922b5658a3234f314f0f11224e1eb513b53b25662cc4389963a4c2d57a65837c5c37a654618f0f2535549a4429dea49b2417a37a8e2e2aaa324d32f35fc2c16e89254b94652e4cc910892a566c77d8a315248a6c7983b92e37a6ca748ae44facda61a67992627cf35ed1429d721e6894e9325b0bd24d32a31a6147173ed7a4995596a457e122bf152b31666989149ae411f7da9e72126d395a256acf)
(k 9 14 0x107465170959462cccf478bb3c414bf899a6798bf34cd716682bcc34d7a61ccd3a126bf09d22e46b317e64b0c26705ad9194151795b4c22e8e86a92274675ebed4e3ec7dacc28d66f30a37db0e3e414b52fca5acc5a92b5fb0c82bcc52d3e44d22798b5c6442c5e56d367c9c5182f56e2be6779bed6616396bed862dc3cdf65a99c5ba462dd8679cb5964ac28e675996efb29a4c93b5a8b53ecce51cf396b2c4c9869f81b5e6bf2e4c369ca5261e64ccbf6996647cf56196c6187aa5ac3999ec5b8b7112b38fbed3a2464e849a24b958c3da7676b30f5998c92526795b0c49986273474ed1f338a396ebd1871f4ebec4993d7a9f60b933a4c43926859db4d4e14acb16a5494a9317244a8c2dd4e5f8a7618a749830d136b41844a8c26aa4a56584c8992454ef50a329d7e5b966951e6658b5498a7618f532d4616a4d4a4a559a26ea6706f5187aa9c0ce8553a4d6e28c51886639e6935f85eafc398f5378f533a9d873f1863d5665f879bec4ab0c4a973330e24a9729949824d96a912a5ca8c4a99241accea2dcb30c35496e59934126a35f96e61cfc4ca762fcc379a95132d0935b8b70b65e8837aa9d862f45b28c61a0c3e8e2935f87d986891eaa959a76170f)))
(br 160
(br 123
(k 7 11 0xbf6587d698d38a847b4c24d5257986286895bb2e1e21e64b0c27d7a47b4e273d11714e4d9276722687a3da635ca39af150bf5ba8f1716e23f3b49c3d96b905f8a5c7d93136188308dd8d6a5fa441865bd0e7a133435fc3c43e76d7658c314e9c89f4e65b3b45c9c84daf53e64cbda70d)
(br 138
(k 9 15 0xfefb17e1d5665b226798d70f396c3d337d8bf69a4c2ccc33ee4e35e6644cc33cc5996efb8789f21eb369af4518f32467dd8e661669f3cda62a4a512341acc999e75906761a4679d8e1ecb132226799f68da4c35ec6cb48879a4c5389b1f679a36bf4987f65a4426cb38f92910f59bcd263fd6365aa4ca166f316658caf65c3c498a9658c75ebec2a5e6d33889746c5f875598d330cacbcd6a30c8dace3e5b0b32fde64cdf627c5fbce364bc5abcda693089c3d6631d0f618d731cb37990f25ac77d89b18ef32ce3612ef327da6bd44c3430cd32bd4e16693266cb15e5e8cb3ecd31970f1f6d7499c5522ccc316e46d0f5990f27cd730a4c1e4676190f35c7921e677da3627da6bd18e6993346d3e5acb7266c387845ccdaecb44c64598bf2ccd779943618d74f5f6286c32929ebcc9ebecfe16661bec9b113599e60fe79618c32ddf62ccb78d96e3e11ec317ef305fa65e671152a75786b8874cdf6971337da2c6b8639ea448f8c718eff21e2de67637d89f22c9728c4fccdae510de3d8c64cd0e2467f9ec3ca1ce27f65846c8b658cb2fde61fe35de6971fc8b7ddbc79a2646d134fdf6a90f346d6a46d7e17f3f22d1b7da0432c5fc6cfb1ae5fbcede9149ab425d0f46d662cc6b96efb34c6b90f46cf359c7cb6122b717ea30975fbccb321e79b4d7a17e4dc4c91a36b30f687b4cf3578b535c9fa4ebf43c5fc6c244b34cd3fa3a1e3fcb76bbec7da1ed324e7d91b5a8af8791b5f843ccd1b4bc9ec9da66bbcd2635ca343c9194648cf38799c27cb1adcd799a2c2dec71b21e2a5e6d321e9782cda74743c31d8c37b5e4634dfe7f21e4cd0f2531b4887dccc79c3d1b1e6d330a4d96b9)
(k 8 12 0x10d20a5fc4c3cc915fc6c5687d35d728693b3cccb27679a249d9e665c34aba765d5971913b698de15ebf32de6b930c3c959f616f2b0e65195a5d5665bbec9d93d267193c8799aead96b2e1e252ad26a256ff96ae42ccb92b52e1d4615a8972dcc764c3432cb330c663628c3fcf37dacc8c87f28df6c31234ed6661823ca36196f197d93b1334ecc38c9e49ecb5970f12e4d94626d8e3fd196590f5251910f3cd2e6489d9e6875ac35671b44c7c2fcd394a2e47c69bd60a3ed291f71f1666193b699f73d0fbb0a53458c891afcb72bc2be76b31193d6663d464abd1f95b0c4663e47ccefb1125c90a13d9d9ea8f959f6d3879492aa699f7190fb326261124dceda70d1365184fa1a891931959c7c8ca1e2457e59919126b969ca636a7)))
(br 72
(k 9 13 0x2369690544c5fc6c8d8f30f78fb0cb644cf346d264cc7fcdd2365c5692ad23646c8b9a6f710f65c7c46eab0b9690b32d1b12665c3c899e687b4e5224ccb0bf8d9e614f1b2f48da4df648cbf2d4fb65d262ab929232c5b94e64c6e3e324bf85830d2653c3e5242cf332c2b5970f0f36389b6195952596b5153968cb9c85ecfeb21269ba4bec96943ac88bbcd1ba4afe2a17e6b96e4cd270b22e5256acb1339da5e14e58d37498bb4c94ab232ca726cad192899c85aa0b6332692c37bc3425b0b87869a9d1f42c5f9a7298dbd47a861bdc53b4ccb13d699492729db4def2707ba16899cc6e1a2b486a2e2770d45da645d0d61bdc2e5a61f6b98db3c9f8930ea49c6cadaa85b98628c6badd125cc3e7a7a82d58e5b9431333745d7f1b86c2e5a1ae5bc2c5bc5c27b0b44c659870d7b867a1649d5636bf1e68990d85c145f96e2f493618c32259630c9d8b77bb2e1a0d7859e69313349b2d730f12d32e2e8790f45d2a46dea14e37b3c6794f4721e935c879a4e1ad39485fa4c619f6bd17e879337db2c619f630cb72d90535cfb4992d1ae3f927373ed96ad15a30c8d9e6bf2dcb61e68dafc2de369b5e885a37371e70f236fb4983de2f2d4dd1b21f3365c362b71)
(k 8 14 0x34cfb053b1df66189da9d0d69ccc5983fbed871f2324650d69b3c48d7e64a0a324d386bdc0dab925e95a46ad6595e31d0b17ef329ecb12b3cd72d34c82bc8b82c4c57857cae0b0b07b57c8c918af95b4d4e3cccb2161e48b2bd971917a3cd5e51c5cbcd96d39985997f2716f3334c599335b98f1f067cacf3698a92758ebd056a2d8e698a90f2ad99b2df7151053ee3e21ad34159e15e61a5489ab505192829a70d7b87994b59ad41ef4b56b0c5b8a35c8c728d5afb05aab586858b512b5aab60a1e6b9698a30b328e8e799ae56c9c5c95a6b88b5bccc5f8f35cb4df69316a2fcd32d57222c48cfec321679917050899e6166467f45a56b556abe2a81))))))
(br 122
(br 100
(k 9 14 0x93c341428b59c4d1b0b3868b7488c32243f98eb350c0c206b74d84bab5a6619294e4c121f3124e1e69b8193b87d05662b46198e69a2469a5c30d1b5090f40e82b321f3149c7c4585b22c7b9189d89194c350727298a5305698a085b99cc11ee632313d60a6248cf64f460c7e56c323e4d4a0a629cc7e76d3878c1043b4d821a6c18fc6469cc43698e698a189ca636a7046e6294b1de618e7b0ce504f25b1fe2b9e629cc789a2c495e616c539ec3ebce628cc3c14f0f9ea3231e531b5982ccc18f8b791c34a3a67191231bd3626c48a2d6e6389fda449937410fe8b59ca606b10c15b96614e912858e1ae489429308950982c31869294225ca760ace1e1d42cd12a121e2cd1221eb33ab0431ca9a2ac632126a72dc31d6631d26a1136498c759ac4618b7918d731cb159c0e522c4a709353afc488a749adc1cd4e29cdab31262ccb14589daaa9353b1c2c4bf2dc9da9d260cea76187b236a712e4994e6d59c3e630b122508b12842857f3f94894afcb713b87a9e621629f8b745ca6062e450a52ad060a63059d8304b645c365e41646a76992342c44a8485b042254286d048ba462969fa9e173113253885a9c8590b53aa6624c433c8c35c1c5ae6691a267b50ca586f7)
(br 96
(k 9 14 0x30e1a30c9d3dc7bb3e2633cc348d2d85a8428d9e1af2319e6bc94c37bc1414f0b5192529c92c2d663dca7123539ee7b4ac4189d22542284f30b61c3c27c86bcc87b0c35a36ff8f90d4154e24f0d14f056790f4349581329b92a3e4686c15eed31667992d858f733c67c1d0b508f342d7e35cb327e99899a6d3961bde0a1e629cbf85a8c8ba8e4f51b5392546cf38f88ba5d3f85acc59942538f73da5614e8328616c3878cf3dc919e70707b4e9ee18c318de995385fa75e70f0992a54e2648929e3e6789913647aa5ef0569cc45189b5b96669850a8d8630c5493650b4c45d46bf998878b789a8c91acc1073382a1ec320e1862a53f338289f1d41f5333d91b4d4e10579b5c87a0ab3588a3105518a1136509730545844d46bf28532f3079a8d42c3016597a6b6baaa2d7f031324a936274c32654248d0d44d055381be664ca6c414eaa75cb4d9f2112743d66818d720ad314687b0c5184be0a87a1c919314348f82a7da634ca343d86a72c6660ff8da8c0de898187fc6d4e8bacc7f9332649d12182a1ea74fb4c6992b81a1ec38f8c324689829e429d828757fb4c6189914241c846d4cd1635d4703678d716e2de5622c99a6daf030de1bc7b3c829d06b75186f0f2870993396e8361c3e1719)
(br 140
(k 9 15 0x4cc65c2c91a0a8fa525c4d716e4cd8e2dd462dc931bd965984e8ce8361c3e173120a30e4627f0548d3a34cc31868bace3f211333a859c0c5989369c7c43d6669a9e8234c29d671f04c9d5a6cf90ae430cf630d1245c81c8c0f72182a46c34e89da3649acc6992345d662cd2361a7469851c0d0f1bc878ff8da9d175990f61a263e16669c9c49c6c48c9fa46c34e8d718663a24568ce6b98eb349c0e520c728d669d1666b8a363a24638b331d5a26c1bd8eb36bc6c17e7b4993f24d665ac599875918629cc39fdc53a2cc15cce51b0d130f858b314625620e66c3147134ec844a66618653a74a3898186834ec85fed31ae2f53330cb6256c36383da4c494f6b315a33b0d3a135484ce5b4584a4f685ab4d751c0d9ea119e28251c8d664cd9613e6bacc7fa16978d9470f30b4fc658b735d4663a246b9415b8d799947231ae8fa1631e8eb30834e8ad266d75184f96ca345b3e061ae638895497a5186b89998a0d9614e92a0d670b8790308391b2c508670c29d4185ba0d16b31671f091a0d9733026d3a835190345b3e42b1)
(k 9 14 0xa331c49b5cf31af030b335e3620ef740c3ce3650606b32661fd3328e06d750c8c599e6658b748c6ba4c3793383b2dee24c1129b37adc2d34735cdeb308b3796ecf0b0d2d4992c8e07050d340d2a34e1a2dc819e6bf25624d5a79b4cc229c81c1497246cb21679a06cf083b2dee8d89333e0646de6bf04dc8dee2670d4981bd3707037ccd37136791312691c350733d4ed3488b33cc65849a2e0632def0558824d6667c4c49a0669cac4989329da640c83b4d9e910d34993367bcd42b925a879a634c699873f828a127e59c1457986d39490532cd312365a65170919660a44d0341d235090769b0c6992e3cd0545cc359c7c107418f6f36392315e6392f056580df299bc1d231420f6a146c158620ec320a7f86b1ee46af69ccd3a09fccd870508d0df295988328451a1e57a35872320e41e5225683b0e0a30e46d353820a99698f31a634de70594a5c45acc3fd231363da0f135f815e8d3a93f232370f5990d2cd072524be0a9311b2369a9c5989fa0a971428685092f3382a2de62642ce464a54227d7e8b8189721a2b49183a6c2061a8396641d428b1425f846a6ca183a26992d686891a66959338fa460a1428b83a9da6cf5c84cb5cf314194acc8b9e659899196f341c3c31c3fd1683b3de6166f38792917222d4145ca794acc4d8995190740d16cf91a8451e2e5392951d1612937916b31293788345b3e0625ca12522bc8325d32d7116b324a20ca112eb945b3de622d291074fccc4e9165792394857c1e668365c156321))))
(br 130
(br 140
(br 138
(br 80
(k 8 14 0x10317e26687678a49ed4e8b10e30d16c70992be1616156d8ec314663bee46292aba8caf0fac78989b31ccb206cf0fb2d59e63a4c19f5781a4e5795748c9363b0e566709fa9c53d1d4628cfb8186714781a1c49a5d96618671759ca8c971233fd6261a2d9e484a957857c0c49b2ca6bec26c8b8999632df7390fb67847b3d236193f49cad8e830aba0e19e49d5e4e8b2bd8612399a2caf6588b2bc22caf65a1c9581adfe49d5e6e6781a7c22e0e4e6662cc91a66cb14645b0c999869d08b6598eb126651a4c28e665a8c761b3e9213ecb08b21cbac327440cfb1274fcbac343b3c9c8cba08d29354851a4ec3166b12669390b9fa4c4ccc39fb3e42ad0b529ccb918a49493da8c8b8992b4848b19eb512741818832be1621c8b24649a8c3fd4e85b1df6d7)
(k 9 15 0x47cbd16e9491ecb166618932f5a6818672dc47a7d97410932624be8385418cf29c49b2e5671166272b35391f98859996579d4618cb5b8af31d26831969fa099430cb78185bbed961f71f5391f3ec7da267149881acd1f09b8fcfe42ad16a9b88b3ecb5958d75e88195e27c99add962b4659f66149aa44f9aebda0869af6620b335d5f0b32cab85bcaed7030ad6793325f2b49b4e42b90a37d891a9c9727da63ecb31f651b5c85b1c25ca78fb4d262ccc71633ea8c2cd064f8a327cfad35e8d70936bc2c7fa3e13e9b3eb4d5e19ccf26e3ee8eb309d56b1c5ae8e90a6e8f9139983c96d6a7dadc1e69211e5b9e4a35a9f626c9328e82d78187d9234ad169997a7905ba2cc734caf41869cc48f958af6b9c4282d727cf23394619c47a7c7d8dab745836d1cff27da68926628df66526624e8b599ae7dab596b11f64ac831129f6984dd2ba689f106b7a0aa4a6a832135e0626459aa55e29c7d9ae5998669a257ac1))
(br 129
(k 8 13 0x63c8cac97e5bb0461a46608a918659946a149ca43ed66186a12cc7d986c14e82574d1865bcfd53410a3618a31f66759a846196e6bb05131f09fc8c7dcac7dc9e9a1674d90869cfd2316b458fab3a281ae6d9fa4c1b4a308b36a4e7eb748e5248d3f11d5b9ff414849f8a59bd664fd235ad163e1163d9064da4660ade66b1091966751929d908b30de598d73da748950925167450b332c5aadcf29fd356219c8724aa68a92249dacadc48516d760c2c117215c84eb1c4ccf22b459b5d3a7b1f628a9fca5866707b42c41ccd3a20cd752d0b9fa8c242b3112b5a38a39488799a2d420d751cfca3845a86ab33608d324a7dacc9fa66a323a9594d2d745a3a2d62cf)
(k 9 14 0x15e7da8c3ed7a1b447b1e76b30fb498fb59a46cb093568c14c4fb538bd59898a4caf16936a1c2ca6259a7d96d30c3579a628cc334d8232c64a845eb053a15a27c934ed4ed31234f926cb58ccc499660c943cec2c6769369891ac42b6669365824d42ad2aec961ca4116aba5299b0d42182c318258b4d7acf12b6193b1864f8a92c5272b6987f926b31fed3146c37d89f112ff30c2852e2c4b569a4d971f041cac24e8b2beab236584f89f3dcec83a46af0aa9653e5545943b2c9893195a4da629263a852325649b4d9e15ec30af588c34eb2c588ff296cf30d0633cb1cbc53ced26d38f841d5e60a9c5698222d42cf11f569821ed2764891ab431cba8324ec950a745493248c9741cc13a99e07553aa43aae5262b456b24c14e897c7c91abc9da4d62d30832aaad097498f6a14e898dac1bd166988334e0e27c4595e8391d5562cb9995516624ccb99a5c20e3e33cc1aba8c1264d509924c89322d623249dc9432eab334eb1c598b3a3a4624cc348e5624cb39d850d6432464962838383dc1e475599abc9da3e33d424ed1f3a883166ad30461b24a7955998ad324832ae6761a853a33caf1068fa8c63a4cb358cfe1721)))
(br 144
(br 92
(k 9 13 0x117492bc4596b57c0ca5a0626e3ed309f9786f27cd729f619188727c4fa3469a65fecb1a6264d309acb4b9660f337932d31ae1370d69cfc81ace5211695a66cb2564dc0c4be56d30af338bf34d0e16b612fc578991f5a72b4b9aef38aa4c41e524551f1bc9da1c47e768aa4da6a724628c3dabde61f53f14225de681a2d6619c51a666f20e20f3337a2c8a94f45d33919293cd3383abd96123519174d9334997c519362655e7b0919fd9657c1c519174dacc2665215a95a4caf998ad3cd2b8fa5da6b1136498b7518b124d2e25cb345c2fe6333968a313625d264b546bf1075a90753ace7e1466ba6459a9d8217e24d6f3f09749a066ba6486aaa5ad0d0f681d557f3316e3cd67074584feb20f6979cd3c568b3649ae51c49d3cd74c8b353d844cd2317f3f3d899a86a6a7e934b91729d675557c2c91898cb4a19990b59830536972d4ab93fa49070c150a6e668b798b5149a78ee2d419d3ea19594319c9f5fa2e06116b31173ba3e9723ea707b998b50d68fa9e569312b45cee498a78fa6da6cf)
(br 80
(k 9 13 0x11b4940c31cafa4bcc20e8b46b2c2fd324fd521ec6f17e61649233245f966639be530b0cb4b8c95984d0b363cfe162933f94842d8e13695b1d873f8aa4c31d2614f3da0f290af328c983c2d664cc19d8f2b0ce51c2c4387b25667468871ed92af25299a1649e56c161a9c42cf31e7295f8f31ed6661892bcc3d879c1d1ab308b494f625cc749b2c41c7baa8c714e63cac9290b4ceab074681ee5683d5441e67250f6ad93b0d5224c60c0c2b58e4955e5fbcc217072667baa88b20e29caf999ee4ec364a74538f340d1661a721e6436068b30e521e69d20626683907596928b79dac174b345982206b310e3795a33b0c459664d8839366f61bcd3b5516615a6f1ec77256676183dab445cac4ba6de73f083acd162b4608671ed3b55435872954b3c25c8b6784bb1d264a456b1d462931518f2329245b3e0626c971234da8ca399291abc4ad5e1ad0b518974987fc1c7f89643877554d32b45b1c5a8959a52952516cf7990342c949927d29c7999256891ca60e8b5990331c8b2bc4ce2e7f86391a8c3fc63c2d235193a49d164552357ce483895cc52315b1541d162ab2357a644550748d1657ca596b1)
(k 9 16 0xee23e774db4cb32561bc775193e246a3155a38eed34db2c275961dc49a9c3f8eecb69a64598c72dcbf2ce1630cb2c2c8fb4d4e30ca74e84d916b312626e3ed358b24538d30cf4d88359a755215f0b166a70f683a75921a6a7126b3216798d781947698a3b4d6a9b12b41da64d93f6b83b8f334d3731079966664cc1d9634c83b2d1f42c45b25667d58c94598998584595f0b30c47d22d35381bd2633d166512949b2c94830ceec72bcea4fd29498c307161b4d9e9b04db0c8f9270b9f8859c55e194679267169a9d5212eb328ccf166619a62649a94a9d822bc918939db4c1949f9dde6d720e064d863e81b044bb4ccab313383899a8f07578871dd0769b2c1e71f40d8240ccb458f320e9fc2d235792320f3327679c7ccf69a6d630d0cb40e924c89312ef312e25d26b39f89904c9ec9b81961859bc34932974e879b1cb3081a469937b2d162c2691965908ba8c9325c24e76a73488ba8c9f0ee33d234ccde8ba6c99a8e3ba2c37a4667a9cb34908b29e4649ca44f94e14e499b47b13fa3c94fa0f64ba4c9187f83b2eaa25e3e9969832cafa19669fc548a93a30c49bcc799864b9fc7c799864e92653ca42d5e61433d9366f618b55991f2cda6cf2168f8d36788593669b3c858d367acd3b2514e116578619fd66162164dcfc4db4d9e4b48b2bc33d26d394c344fc8b1164babcea2173f25c85a52b34984cd1f61926d35392330c30cd332e4f3342d1f2cd3a4fc4987b8192e9d12b49b4d9f5554845bcd0313649966d309379886a4da6126d3a786129c9361ca413b032c8a7274639a6b1a4ccc34d2e24c9b59c7cac93f1174fb2a4a24d030ee20d234fcc2afaa863a6457a2c45b0d232cc97b0c2d92ad)))
(br 100
(k 9 13 0x34c7b1167d8b3928b386c9c2252213a44b0d4231c5c912d3588435124ea8583331670b1f669923568b715ad312350b0e9218efb0a144b0c25c7b58982d386bdc126b718669a9e1a2dc24d4ed35c856c86cfd270b18ef3056a2d6e6b92543492c8cd74dc0c459258782dd368b81acc5c93622d660da44a4d4ed35884884dadcb323ea744c35821270b0935fa46116bf60c0c5784fd270f5f92341d8ef321e49c92c3cfa4583da0f0f53acc24eaa22e1a3061e1ec3b8c143a24938187b0f72341cc17bb0d43290932ccd31e669893285872918630d4234d273347e4e13abf0f694a3eb30a124e528fb0c47c9353b4c2856629d862dca735c408e2205136917e770b740ae5270b878b931c94afcd718e23e935b8a127e935fbec45d3b47c4ae5e9da4d4ed31268f842d26a72757e3050714e5f9ec458f72342ca298efb50b0def31)
(br 96
(k 9 15 0x9d33c34dee2be2a33eaab919e618bd6990b598a742ccf1f648d86f750c9434dee1a6bd0f76b966699956213b69ccccf42c7d8bd618bd10e4fceda6f744c344ed1f699862de0687853a14a916253a4440e8e2dd2234c53accc3878b3798b328c51c0dae89868c3186a718681b3c19ed7818b330e1f25186418b330e1e79c354208a2ce3e33cb789d74698d395a1e266cf79aaaa90b71ee1e6b9e70d5cca48784ca9ccf3dc54ca46b9a6428d35eac61a14ed330cb716610ea76985bbecd37bcec17e3ed1759a04a98aa1622ea32a59f2d0c3186f716661c3c6996643d6f45368a334c92a2e3cdf6b34084b53369a1e5b54c7c538d72cd2e30cb39384b8de53a16b3045529a5a165b53b0e1e22e83b3c3ecba26c5437a2e7dacda6bd448d30b710ed37bcec26cb328e1612254b4d9f2d089519153dd334d869ccd531f5c83dbeca322af312779946d710799a267b8f74cdf61364b84daa5173379879ccd46cf1064f86f3f94641e4e1bd0b29e1eb319e3cd461e64fccc3ce66a39396b47c3da750b0f695a16a78789c90b87d65237bb0d4331)
(br 92
(k 9 17 0x819969da8e873cc7b88929d52b710f698f334e7e44cf38a98424c49c0c40e1b0b0939fbcd7e1ee3de9e436670b0f722a9322517035b90b3cd036789333c49a466796c41e1a8769a449186bc8c6f8589b0de4ce0ecb7b90b2461af2393a1eb353824616799af3f0f3659496bc541e74f87acd262cca71e648e068b0f74d84da2de73367a846588b598cb116b32bde66788714ecf698cb13367b4c65a1b0b3790b40ccb0d68fa1ad320687acd2643ca4a1b33196699662ccd72bc977989b678df5d919032075d02da2e074919632e1e22e070d5bac433cb77d9662dd962f4cb798475270b3ec67848bed26f310b599e63ed0b3cd268b9f827c915ea6c933cc3cc44cde7d9fd363ec95bcd263ecf345b3c499f645adc3f84fd1d170def345b2e66284810bd8592d19c5ea45f6b70937db5c1366f3a86f3e8a944b2c51e267da1619de6bf5183dafc4557efb099a2d9ef32cc47e5a455168384993e79a2e66cb938bf3cc2fcf67994f25abf85a8c2d67685a9e2533b83acc5a89f24d3225c4b8e6b723e663cc4fc1cce23e5acb87899b3cb7286123335b9ae9312d2a4a16796e0a1979234cd1ecf12299add360eb33244bf22a8eb3c4499ed749bec8590e26cc650c4592e23d53335b8a94e52b10b3fa665ac743fb5c5890254c3d26cb7b91f14ef745491ac4196f7455f617a9b32e6629c53936f717a65ac6466f1ec3de2e4ae2a87a1c65840a8c9b8f840a1c4cd029758bcc2669b29c5399e562163a2669711a47d029b7988547d2d2f522cf0b516b159587d9364be571f48867a5ef70e240c563a14e58cee1e2b665c3c938812a50e1c52f1579a4da731)
(k 8 13 0x819034ccaf13341bdd9629da6870a1639961e48b5995e26cad69bcc7988b819a6cf1666b881a6da6262f76592715ad302ccf6adb591703678a32cc6bc0ccb859bc508f31317ba1f0b1128ac0dae1ee2261f311493e95b156586588b79c9c858c779c3c3793f9291703598cb29c14f0f9890f3ce1a8923e86ab5a69308b508d32bcc799903928b329ecb26c50a4aa7ddcc643d27063b2e633316186d745095e659ae7b89fa96a4b5e07253d892a8c92acca714f50a2c3ccada5a56459366367856a8c9b0ad51b1cd724e53d2587a06b313656b4c69b2cdf232268595e658ad28c9da16b3126cb87892a624fe1a9328641e66cb7b92b35c45a2426cf20f29b379170d04d9e4fa32c4e9254ccf29b378b31b43cd250d45ab606b7))))))
(br 100
(br 123
(k 8 12 0x11b5fa5b310bf63a5b290f68d8b72fd162fc8b94c0c4bd2613b98a4d7e6382a6c21b562935bbec23ea7116a144847d4e4bd0b50a258256d3f0f69911fa1c5d2fa08932172d08ba167d9cc8b44a86622850315e50a264fe068b035d0d2f142819ed4a98857a9c358af3da85834b15e20c97a2d422865a2853115ec1a5c2e52c30a70a72b4a1b5ca5864c48727e7629c989825b25227e768b12661bee5e26216cfb60a9c989312d9169f13b29a5e2ed3)
(br 133
(k 8 14 0x2c5822c4b544a6c9326649adc2b48958942c718eb31424ed662c527190c7508bf276b731d27311522bd3231d425898230cbf27eb7186578af63a8491a7eb109b225aec194c0c2cc58b1ca73d94b059d2d164bac56e27e3f102348c32d498bf0fa31caf26a7a47caf53a6c3b94e4b8af6b98e930fe578931858e27ec747caf53b0d322fcaf1dd3b17e59899578ef4b1321dd873f1660bf3da655e2953f459845f96617e3ea655f3d0af25d7e24a99abdae2cc9f8c2bf63a4c6395eb1798c34cc4ba06c10b34b87f1cc7b1dc9363cfc3b92629c4cb1d422de068b0933682c5367b24cfa24c24e9e7b4cabe5224c59c6c59c0c599234fc774d926c70b62fde614e695993f2b5263ccee9705b95a972ce5a25c991b526252b72ce068b0a95994f4fd261165aacc7b14e5ac1d361ec26cf72341d320eead4babceb21)
(k 9 15 0x22d0f24e87859cb58e2b72157c4c2fe7e6395e276bf276b32be1ef327679b4c4d8ad2fc911a6a1b4845c8445a856634cbf2dc5b9ec5f96e185673b0b748a6e7f030b731d3643c9493703006f2d943594bbce831b598a59367f0d64db1cc161849e768ba7c8da5c4ba2e9b698c72bc4db0c2ce5f0310f5989b57bcc79a76d31a66389734caf79c6d271f15e2bc8b2972708f2d8f70f07b94929878af1432990c8d6611f9fb1d2723f0f1424cd239092924294d0c87a3e96af6189792f48d3da49399da2d0f7d8fb4ed0f2472108724e5e91a2e1d49f21c36a5e939dccc4ee431f0de21f3b4389b61887ced2729698fb11243926d3030a6234d232f49860c5d5f3d1a71f8da9c4855e7d856a2c41e3a4cd219182d9e4af0f2609bc60a468b94a6e0609b12325d371b57bcc1f73f499230c1a0bcc1e65b608df294dc0dae13b28516fb08b908af1ec9322e660f73f2bc56a2e52f363844d2615af350a2c45a461427f31df7270f629c7b0a76096e76284937dc3c3cd263ce3f1b123a085ad0e5ba2e42237418f8930f23fa6c9390e5ba2e5303598f345d270c190cec97a7679a4c45d3614a4bc5d4eaf12156d3f438a74b853cec29c9b43cbcf34989f29c1ed07909fc1ecd2389212ea5d421ed0712eb922ea722e79a6d5f3309b46ebe12f2f46e768b83ba6c9779c7c24d725095e25ca1599214d9071272f53ca5a6b1)))
(br 96
(br 148
(k 7 12 0x11519e5bc4cc325b0b21661bdc28eab0314e4ed9e19f134ee72d30f729d8642d035f893a9c284bd14f3bb5ce5a6910b129d6e14e7b14f3b5993b698a140c3dc5b50d2d870f0cf16e51a26061124aace1e246999670b4bb5c8797e69826e2abf34d4220687acc81a1ec31423d932bf0b5a850ed34484baccd35884592e51a06a104da94a199a0651afc152952e44394aa1458a161b4d9ef3)
(k 9 15 0x1ae892c444c3c619a6f70cf19f1b3dd0f449948790f34d62678c334dee770455336ba5ca37d8b112359986a7878892c4cf69af47d9a63f8a926455d5b8ba8e897986ba5cbf85848da69f35c28ea34485fa8d3225cd354bcd9f2d20e5fa1630dee27c26636f3678d305b61c8c34d3e2671b79b3d0b19e69986f744861a4469a7d0f0a33ee922fcd33f99ef38aa847fa4613341132a17984b5e6bf8590f0b9146ca30c9b4ca7723246d3539233cc858999193e22c4d8f69930d1579a8485a0648d3e26ca306b4b9469979afc1424daa5234f8286469da2cc379b4d9e27679aa4991e70f1e61e69b29d52d358c841131533de6858f329cc326ecf0f39b90b3cd6626ea326f273dd8689508c30c344962f3878b128c1ee76a71e63fa1653887ced62b3216539eec325a9dadc50a367bb3df6454f711f4496226dee811ee4389b5e9bc4189b40b3c26e66224a7136f733c26d7b6b3788facc4cd3e9b40c5c17a50c5d1f4491f1031758840ced9ef317226cfa26d422844cd7a79a2f151e71f13e53bdc5094e51b3d12224a70773ca6d6335021d464fa262a4ed6267bfda7391034390330d3230cb718669a7c7db5d0f5e8a321e8bacc45d3ed321ec38f899132d78584ee7a4cc2c2f617151172433b69a7c8d89785899af5f6d743d4e2068343c51a0646d034fa1eb311722e9b10aa74fb4c819034d88da1697598fb51b5d622168b1f645ccca334d030bf8d91b45d3548da681a7c99883ab946819037db5d9f19))
(br 92
(br 144
(k 8 13 0x1230a791acc15749b5e3235e5b0b06f9690b4a526cb2825899ef309722d263cd1b22d6221f0753858a6c99c1d961fc79a5c4f89b41c83c8de68b67a849f845c0c94b2cf38a94b4fc146ad3ce9621cb725eab33142498eb4f859575ac9b2471b1270b5389b12ef309f81a2d9ebf1fe91879acc7f88b2bde71549891acd4e12e99272968972ce7a2ceaaaca1c4d94628c9b599d4598993cd2e9385846d029f1e64763693246858d727e0679a2d9eb51fe2843cd0ea31e648cde9b25d6225c99bfc9492f3b0f64ce2a22c7d4bbcd261673b25e9348d4e4ec4a8a74996a50c7423b1b49936ad083a85165abcd9ed3)
(k 9 16 0x4492658acc58926cb1e6658d7093969eecb48879c8d62970b7819960ad49c0ccb308af7988b2173f08aa4d9685cb44396e1373f49c0c858cb5b90342d26f748afc43d0e79a464bc8abcd26276a70de2251653a4d2203bab4f34b9174cd36499e44552691d0562d30819e57e6987b42d031077bb2c49b4d2234cb312683b2e1e2ccaf34c4fd7e69a4c819a6cf79a8446d666984feaf0346d261a647d6691c6d4e34cbd40c7d9a6a715a6ba1e30a4e2a1666992949c3c678b332e2a9f50859a5c8da07571168185ba2df665ccc6b8c28a91b3ee72a30fb46d4646d6623c9365c3c81a660ff519d67225c7fa2ea35689387b4d631917e0a35faf4a1051afceb2d35e1622f33658a3a8c8b1969145c4b946d77d89fa5c9f946bf79835e46b30b5a39475f8936bbec9792658b2e4e3ecf31e64a6767dacc49962cb8791917e5aa9c5b9ae1af2353ccc538b5498d78b8d72fde7150d79697e3cc9150893126b332cd75ac2c1e6a19986b93eb323a935ab3e362fc44d7e25abf49c2c5b97e25ecf2dd3623acf112d72fd26fb0bf26cde12937a5e16284b5438bf5b89e936b525cbf49b2dee29c2c62f334a4f716267897a4def1d0f77d9969188716244a4e770f06f455261268706d8aa66975893367bcda731))
(br 88
(br 140
(k 9 14 0x28445c5445c84116cf31d425e849b5d5e23e9da5c20e768b1aeaf90c2c455272468a8a193ccd1641d1548c8a90f20e0e4552191ccd5ecb1666390f35d4633d3316665c3cc73c8ff2929dacc9cb2ca49971545bec2dc7db5d4633cb7136d710e5b89f2ae9b6b8cb246d7b196c5992623ab727691b5d363ec6b99f332d94b4ec49ccd8f753c8a126465a2ab516a65c1d5e10791b2c7d9064f95a55e3ab709f50b3d170316e25c67a8d5a2cd3e32cb310e7d92e67a8dae27b214cc638cb285165192ead242224978aa66d791851adc56459ced2ead0b34bb5e171b0ff48d173ed4624c67a7d6a2469f8d867ad6060a732e469f1234f9e4449365792665aa66613e1b48949cec65c5e1e32cb514197ccc33e6629d46ad43e2a11f9da7c8733c9dbfc4b8cf4fc8e421273b33c99a7614e4bced2656d334393567cbc67c5c65a3e21e2a67bfe72d3)
(k 9 14 0x578cf7b883bdd962b6067989b20f030c73c8cb31d16ad07f33caf31e06f391a8451879285e61ec1426f3d9e5663dc50abd970f1038ea72077abc0de60f29b1171bd3649848a950e656591d4e50f59849ce5410b62cd550f5383d99723197171363b92ef333c368d244a4d5a4e48b99e29d271d1268b916ad1034ccc216d16f30f64990e8b94f0f50b4c29ccb57859a7657c8d2e2ccc713685a8c136cf4b8f333c6394f2351c6c67a062b507658c74cc9fa0f2905d4da0ecf79851a4ecb093a655ac720ecf91a2c7fa164ed292664641c83c8de6af50883bcccf11b33d46a715e46d46d71468185192f1b6b89957a6c83a462b68aa0f2f3fc5bc8cf3458264a579c543ce8f071e622c7f4cc8d5ecb5a87999f2f19f3b2462b6762b59e32ca17983ac8c4c5234f8a548d4f3b091a2d4e4d88b50b3c658929953650883a6d6af32cd246784bceccf9785a964cb09b5199e3ba85e62cccb133455463b99ea17fce40ef3b0eef36592f13f2333c4596af34d849cbd2353aa445899b3d2353a820ee83a9c3ce0e8b50ca5a721))
(k 9 15 0x27665a4c9d95ea7059bcc9da5279b2d26196458ad4ccb6163cd236794e9718e5995e216b3458378ad45acc22af34a4dec7252c349883b0d4e116f327e45b0c4cde6186f394cb44089f45c8d9ea10cb96a369f89320632dfe9190332c9379a2e2a18640d668b4b493126639861dd070eec74d89b6b88b21c9724d66758592310e919170b10e49c6d4e2173f2762b6172d14649c6c6b8e2539428b67ad425de62d6763ce2a2bcc3948b5a0f291272f13e49ced2353879a8496879a05429b091a2c9353ad4b30973d89b4091d4ed2949ab59ed327693a5a24667912ad35c67c76662b2d78a90b21e63cec30cd344af4cb4746398665a6467a2a46e17591a729988abc0cd346c94a068da4c4fdf66986baccd348e36a702f54e49c6e5e20c752b4b0b5c5e94f6391822daf033edff15a08c316657987592668d9a64edfe25e1693236106af9191f12f3b12eaf8589348da6a71264590b48d2e4ec49a7691d65a6cf908b3049d7a9f8d9fe2b28720e171521615ad399883146ad81869ceccb87ca43d85ae768dc7d6643e5230c4595f0b116fb34d0f1a69f8aa9c1ff15819f613649c0c7fbed8e3fd0f27c94a3ead6989396a21d461f6ad63a1f15123639a648d471f0a326e7e43e5a43c9f69883a4e63c55173361881a467d861ca48da1d5a4fa1f151468dc7d66236b528c28d5abf27ec30a330d5ac785a2434e76909474ec51cfe061169f8d845b0c4cd5a4ce72d308b8ea170346d122af0b14663917472369f21642eb23ed1b3fc639474f9aab62a267030a32ce068318e42d4628e0630da6ad94b3d4319)))))))))
(br 105
(br 128
(br 138
(br 92
(br 60
(k 8 13 0x45cff1e67f895c860e7d090d3e4e41e6a9b890a5e571d0933e84dbcc931e691aad6a26c51ca651aae2eaf1e6509462bccf498f322e673dd36156b30a6bfe96ac9b49593616d5a81246f747882bfcab3cc2b49b7f86b26de73319e79bec4d8ab20546485e7174bc7c51d2653c4d92e3146da79be2e26c9710f4f11f4d92e6f13d93a4de619c9711e4bc9e464353d1e68bcd43ce6a8692349cdb417fb2c25e9e4d5412569ea1b590ce4d50f4f7986723c33c9395c1c4d92647bdc5599e22de6978ec0c1f48a1f44da34b21165a94b61aac7d92b52d6acf2c6958a31fe97179a84da3433d1ead4094b24f451174b9365595b4124e95d64db11)
(br 54
(k 8 13 0x4c5966f22e79a041fd962f50330cd44dbfc2d6625153124c446585acc622266cb40de75907f5595e32c8191765a2caf26e8390f3f4d9112bd4e5354528a999173cca0c8ed263246799173f4bac413f7994d7fbed2e22e7f9ac79c355e48cf38194d26299d4c4c9346365afc61903679f24dc41d573188832e8b2b4c62e19c9fa9aa0a3e46f729aa296a8c94d4c43d8de43d0453966a69112f66e4398c0fe43d057a3ce3f3f2487b2ac872049b881a0a62bd1315593343b2ed23cca745c7fa1c11cf725c87a0af425c8f91a663fe62cb079d656a0ab47ab6828cc7cc2a30ab536468b94d52dfe435e629f231324dd1e0625c559e68ba343fd23a7a9aa3a659611a4bbce3f21)
(br 90
(k 8 14 0x3aa4c3fa644c8f71aca35591d0f3a0c35268512624d467d196499077b87f5f9614f56b27a8f35a34959e61e6930f341cfa875083e5214c9bc7f9e6931267fa1d9648c7bc76063dc9ea1d07476228b0cb3789967840d27b59ad56264378d63aa347fc342be7a839f50eb30ab3e51e579262662e224932354e1fc49abc46a9cd611b1122ecb08d53bcd7e3fc2bd561126749c9c93a9c2bd0a1fd33175188ba3b6b27a8ec45ee2643e50b0d1424d49abe4c228ca27d0d653a350e63139273113389ea1e3629c8da663ea1de64347d12657ab54614773146b2a4c9cc4416d4635abc43c0ed629cf712667883a4de6bf14e86a1c919fe439e6a39f835a34439467d1f6458f72dab51e81)
(k 9 14 0x1e7211ee5f90f0332c7b90e5fa842857a284ad10e7d90a5c1acf61ec40c852e4785064ea394e5b49947266f32829ea9f1724299bfd0eaf0fa15a8132841c8955bdcbf1175e8ff3ea1e82296af246cb15b1f12e4caf60a17a7bc1c45d234d57abf509fc23b73508a1264438f3165267d1fe79a2e815782255a631648c87da9c7da3d5a818f88b8b2ab28e7fa4c8b9277fa1d9617e7b1427f24e7b8bf9ba4c508a13d9023ea5c414fa50a1d7aa30b19a9f219c5fcdc7fa1ca0c9c93a46a70f3458f77d87ccad1b53d14b6086a5ca758c7c5890e26a49a1cb2cb1264b95e4daf6661333729c31c5c8894f8b89b7f91b237174ce7a87063a0942b119e918638bafc8e94b8ba46f714f91859204bd99c14fe1ed172d6871f6930a7589ee11f2b43aae1e2045396621cc64f4b24f5f27d0c64dd1729cf72c9031d0ffa0c340c22f8df3f2467998c8fa0891a2e99cf60a1f6ff8caf5468521a186a72ac4b9426b14e8188ca5683a2cb350a1c18c7c8a79ac6542a33e84468a90aac4da0621c83afd428b0973588bc450343acd1ac1))))
(br 127
(k 9 16 0x5997e9d2d418e8ba8c88afc47df7055991b17e63bec30d4682c7c930a31494f9e4facb5684797e5198cc31464da1c51c7c4da4c519364988f2cc7d2973143b2d6a13e4e84c6969b5aa1c267393e8b32d663052fd7a89043a8c8ca0ac759852d21619e4b31861e536b51664da8e3e1ec8dacc46d66484a335afc2cd1d5a98e9b5787d8b54da1c21d318d8877d936bf08cace3620c7d7d87f4da8c248494e5466b5e92114b57c5d070a34f91e57c9c5f86f51b1ca587cd4e36126a32d64e8765a64485050c74da8c3ec4fa654682ace3e2350513e21d36b51f6a598a22e8da4a8e2228c51826cc60a9b5eb049c89d348b5448bd2bccb4c8b30cf112875193e4dc441f4875188316d3e4daf452d0e2644ca7c8c9328793b2c3e93662abed62f493132c51057da223ed7ab319ea39492be0e4445aaf50e4ba6e7e1f4931665686725d371f1665691f4d89b3e85fd25f71109728d8aaf15a26c5998a87a28ad3494124e90a473d10e27cbe49d174914f54e2f393eb2cf2b123219683937315e87d4c56a1f43ead467899cd6da22e9f26a6318667a068aad3c84ce8e1829930ea69b292ad0bd3f92360d3c93891a4f494d4fb19034b2e4622e7f27e93a1df76708d53440ab4bd338c72f4af15e47b0cd603fbecd23e8eccb15e6b31d2d461418c89d297374ce922750d2f6736b049a48c72d6733f08e95b274cd41b489d2b50d9c8ad474679f69279588ad41c1e6d29b2924fd33a6bcc32cada9e9ba6c8c3e89b2b67252565b5863986609f69b4b908498c61e50e9d133a293711b26c8b3ee9333c089ba670d116ad3c954a98a4ccc83a234b31cc4909322374f2d35b23651a43493cc757ea1)
(br 97
(k 9 16 0x147112bcb517e3dd4b4147d96d4e20a16d46a78fa0623ca313647c443cd365648747c0c26d0e82a4d6a0ab4151e7dc44479f65f9ef0311e29c6d8287b7b95b52cfb51c7d5a156569b410e5319c21eb28f4dad49897e5651e9d5ea24909211850247e46206998aba99f7351e6818b528df74720a930a735905136a38fc8f0241c83c74f30f728caf5398a40d7f3517a57a04c606b53abc5196a568a362af503b58b51f28727249c151e2d491a3b031360da7f27c8f56c7c0a63dc7c8f56abcf29922e27dee6384396a7d23463a76222b2b58189923423eb22d4338ff0598a245a88f519f57a23c3e9054ec454ec111e8b93349d317993145d2b11327888998bd95a3c0f6899394b51e571124e99bceb214e631e68edac3d9e63cc4cc760e24ef31331db59ac49d4779a1e4216a60bec8b2469b044c450e7b24e3ddad077b88b23a839e6b526a2bf3545936205e69d5f819e8ef314933c8ca4c4454e6a26c99a32f30891ecce1650efba3831e9b5b26c26e8eada2e478121e998871f6a72326b93dac63a6e3ec9b33893c64d68f15b99856c305134988c9c35c5e964dc9aa3b2729e29e97177d98d4611e28d7e34a7452d064853e24f3315cf7459170a3679a502ad10e4584d99cf34f9f48b840ab64e9b89b15f079089f7b822c9b95c1c95a66f35fc74f2a1)
(k 9 14 0x31d7a51d976b958ab33e0e8f85a9822257a9f1421fc9d1b64a5388d896895aaac1427d60b3e2251c32c44af4de88d4c60867a8d4252458a0a892657a224b165dac10e892656a2644cc14a35e81bd46bd1ee51c45824d8b84ea846593ab11335a53a494da2d31751af42fd4251df682b05e61234dcea45867a2c559e649ad67f490b55893f5f8b57ba4218f2134a8427d6a27c83bcccf45d7e44495c0c12f2b888b53ee068fd647d94f45c36bed9e27d6b49589e46597a508c72f4bf2685ac7ca19f8cb2069fad6422cc6d07b50afc839eecf3ca663a9b17e2fd8a4348ca567d5a84f8919d47d4d926b52b21f4c5b49a44d88509b4f62e593ece45a94e29cfb1909b2750d13a4d93e7d658932750d5f87d629e5620fa792ac4e8d228cbf7c851a227d3cc5c3e95691856d14f90f28dd262e16ccb15a4e9a4205463c9f5e72717e908b10c321349170817993eb53cc754213dadc8cad9974710516721a3a6a197612423cd2646690f27d0a723c3e91ecb285e60f247b2ca11968dace47592461965a9ac8f16a65c7c2d47948646b33a83cafc3c8c3592569ba472150c7532af))))
(br 144
(br 129
(k 9 13 0x33c1b566609274ad9eb92d62cccf9d9472cccf7aa642e4244f695284ad678b5ab2b96093728b2b035abd3a5155b4783b0c95857c1c55ace8e1165ada67605694257d1e5707618559629113ba7ae49daaa9907928656c30a14889920e935cad59f1d1722e59e2e58206b5c8a39ac9d7ab045693d55572cf4c893c1ccf92895c74c123a21d72cf5a835a8f0714226d3a14dac9eaa113da394743ae4d6c115a1172b50b3d86f304dd1e3a2845098c5095a797a83f9ec3592e67bcd7251c31ae465c9c9da8f1d1422746d2feaa2b4bf196af19eb33cbd53232c7a832cf2ab3e8f527acb26d3207d3caad727f1362449d142995789b3789d175839e43693a1d4a13ca65566b11b48972cfa7832d232715e558b367ae483a7a49e76a3907a7c756a28ea795a50a6c1fcaf359367b1634586292a50b3c1dd422752a6b5586b4dc1d8723)
(br 75
(br 139
(k 7 11 0x1ff4b1367fc6c14d4dbcd720c12e66679a6dff1f1e629aff29ab9a590728c98a3af34d833d37451e64dc7636a114b2ae0e2ade63fc9ba671d14f458dabc2c2c547cee4754523f4d34860922631664d9e4ce2bcb913d5c90c5c956b1192284f29b8dcec2445591a48899cd4dab93583cabc53d3ba688fd34dab923a9162899035ccd1f57b253acb)
(k 9 14 0x11d8db3c8d94547656f30569074ebd6960af286bf1d182f5a4c8c3396747de65263633c93abcec3e63647d2b1f28ec6d9e49c98a7aa5c6c58982649432b79927284af0ab31bd64619e559a4c908d679561b527291220ba911b572639d82e6af3b065ce43ad5e762c4ad2e4a132de72709332676284c90fa50ae5e72b17206d5ccecd23cd420f6799e5ea65c8d1646c46e3acf1357aa4e49d378ebcc8dbfc22c6b7f94256ca70bf3da366b5784e8da6317e46d8a46d66797a92765c8c49cf6273276592b3feae0f27d285e627b57127378d83cbd465c163f3b4cd743e43c97264c763620a8ecac7c8932863b1b6782ac93628fb0512664c74588fa53c6e76172f528416293285331b172629422c4a12e5163ecedfe22c6295a46d4e9121a98a6c46cd33b0991f49d3d93e46d9ea111b1ecd653abc3587b28d8a1ecab156c12e60e30455a646f17237a9e36f518a15a5c9bcfe132ab1bcd6cb91d3c2fcf68d8ad6583e9e57246d0e2446487965abc5f982f54f84f9724da8428450afcb9314f6af15a5093e2bc9f1bd8a1ec9f6085757c359bd72f515a1326d5795f1b5723d482932b9378af4fb2e46142c119727126509971d21a2847d6499632e4e8eabc4754257a3e658633041f526791b676b9035a644ea857e14e7d2758247ca111a369ad72f57984ed92ad2fc8fae408e995f972930b90a6c53d8bf2e49535936af15a0a6af62857a657e2bc569371f5ca342658a18a35942995f81ad3279cd53b06d35d7d72f509b8f89d7a90d1374d50b05ff33))
(br 57
(k 9 17 0xad82c94c333c989566199e30e531f41c568f95798626c7cb2d6aff0b90a15c95f450cf35c9c26d8267bfeae2842e68aaf838ab27597172528e8c13e507618305075592705474f9a3cac29d9229e528e9290b549c759e27a98b262e26455e4a2bcb34cd34aba97177fc6c1831f4d83692760c7d5649d9620a2e4ff5a9871fad83254e0a75fcc53daed5e361453d6528e8c3a6d5d3f061d366229dea8ed7c3d4a1aed1e562b45c927618b52fdfea10f60f24a9f4a1838b9285f2af1453e62ecb1322b4a1929860c6c141d4ef5a5bcc43461b155a1ad1d122c3538c11924cad53649d4f29cc32d431d8629cc38689d2d52b4fd278ed254223453a745aa844eab21e63a9913253d721ad6b6513261895264d60d6993685094ec94e84fa6c992356b815796751c631ee79147aa8c52ccf29913e2655e1dc678df0755d3c3d8a12760ec32aa304ce53c2753231d2e0e122b92aac17994f8da9deb2311da39054351dab860bcc6297267ab455d730d09991c754e3050f59c3167279c9c5cbdc5689333d7259d5c15a9d3d9f22e4da67966608c533cc113e4399eb33ca64798cfab83f9275731859abc43a8449d669d24c49b3cf2b523e3049333eae8d81b6cf233e4cf252c179a9eba06d4999f570a13153e2d5262d59e671325aa1cf70c133cce8da9e9e0f61966d49843c9d669928ec117e5abcc24e4ef915e13af993b2413264c1459c668e32cb3182678ce2ba6eae2b4bf1f2af1424cace4eff9284eacc4d94232596b50b5508ab2cd92608cf5c93429d6a5f8f91b57229d8246d5759859a75966307d285f22858246c6747c57a7566172b3679e62f3b)
(br 48
(k 9 16 0x2974d4f55e4f5ea9d09da46cf598ad13b6798eb37f85a966cb166f543898cac2b4f62b59f1f091d2d4e56bd58641c8e9b4c70da63a9c3687b4f4f52c86d0ff24df291a74d6bf15d474b28f8f948cd6cb2b43593e18f233d90eb357a6432c6920e0fe6956acc29a9d34afc43ad5fe2b40be9320e874eafc33c879d9fe91acdea3e4418f643bcca69ea1ee3b4707b798b31ee77350f34c9564f8f7230999eeaa0f74da58a6c64ad3d672ff5787abe45797e7b41c3d6724ce9a2734da3bcc559163dc8c3cd23a68f349e3b2b15d535f26789d3dd2d86a10ad1964c942b37f8ad10ea161850ccc3bcec6294f14e65cecfa50be44c91b2324621e76b315a5087915a539664121e7627aff0b33c8b343cecfa23e7729c872467cb0eb34b1322b5262749f24cf2314a72849dacd0f2757b245f9862bc91afcc32470d475421972317f3b33cc35687b1426299618d5b2318a1a55acf9c883b0c41d6acb20e67b140d6aac8ccfaea7abf1ea6593f8fab532284a7142ad15e48d5acb21a7a93b0f72333e4ebf15e41ccf5392a56856a3b0750b0e52284579867a91b4ed4e658a120a6d2769d5fd742d29d5f9973d7ca449aa1a142579975913f79a67558e8ab4ac91b2e7a33c3d9673d13394a770d0a1458cf2cd2a49d367212a32d3247d466d0f659cf4599594a54d36c344d54d3699e3d8cb45ab6963fcf532c2ea8419723568cf50a2c3696667a5479a7618c6594329918a72ad9e194b5285057ca4426b5510eb5324da56a644ed6a3d87d7c92b46d3b2aa9967a4ebab9)
(br 147
(k 9 15 0xbf25451ae44cacc4a97262857a656616657a647a9728b20ec350c742e5170d15e4f8c57c8af2ae0e45caec8d3b599f42467b598cf4a8b333d3e172cb3d516ad0869e52a12aa33e8a1438a10faf545b045c8f54ed4e2bc91a76a71fe8b98218a53bd64628455a76a77cd74fa12365d5491a76c50cf498f634a863a19723868799570707b6294f230f6cf56a4432d0e32d261accb4889f196871f2284b967a4cf213e9111d2b59e930fa86a1cb629c8eae4ad25656a1a3cd078ea847985f588ae498b343b2d16b512a2fcaf5889d996bf0f294b15222bccb192a726235afc5f9eab34c83d90eaf32c4ac7d72276a717e5c94e24d975509f2543d6ba999dace3a197230af4a8b54f94f3b86830c7d3ca7c1e6ab8f9bc30d2a33d2215eb34c9ec629968b18a8fa4d5a6d0a7648b34c9624341e68153bd4cb5c843ac461a648f92365ae54617ea10bf58a4c1f69665a8c9dacc509968708ea2d42f50ad47542c31565192648c49943072cc49942cf45ae4f228413250ced0eb30871dd1a4c89936aac254daa707fd2e3e435427aa8c3e9723495d1870d509ea8b6089314265a1c21c67a2d42c31462ac2da9d1a32d0e285163e479a76cf49ae56a196a3126465494589965b1c56996598cb5f9a428cab2ccfa2cc2ad8e24d7ea10d2c1458ab53bd42fd426585f94ea10aaa2e8e9db05ea8717e8f8bf20ea713583a1d42c34e89dafc3d86b1ed86a132c2b4ee7a83dafc2b8d6c323acf5087fc1d2365a2c2fd07b59e63ce563e4cf9d9969306b79923ad84399ef52844e8949ed8a524c5359de9648d96a30c35097265879a46a132d8e23aa12b59eab1e61eb23558871e63ce468399e8b10745e925ad72304b5b3e526ba58a3c151d9584394c67982f39da9d223d)
(k 9 13 0x67cac21c7729d82f30995a869276771bd831716a2d676508b565c8c48d8e6792312351b1c24536cf58835a8447d3a679629b608a12467cb2c919829b5a865c8c6790f3b59bfc1eccf14ec18f91f4cd2b1472350b0c565224eccb918285024cad56647d3b136539329e95a9115a285024cad59e48c4cbfd0d2b226dff1f045aacee4350e1f486a1d4f3b60ae45097233d5a24629d9ead488c731450b0cb34e8559e42c891a8cd218d55aea7491cf582f51566793b284cb918cf07733d1622cd213aa6a1aa143afc264ad2d51a1924cad4ee29a56a859e9b14d8f8cf3047d26443ad54226463a2f233e596a37f867a9c7b14e4c47fb04eea30ce3e4b51e4a6a1ac13b891b15465341dd223cab59ea16182ccce9b21a60a9c122a7608a73699e771362cc9b33a36182ff51c7c1233fd16518cec1a683fcee43b061aa10917c84f53b8ba1d6622f451364cd34dacb5c85f98a47cc50c553b3d5a9107995667c1d162469d538679e586a11f226a91a8cf29e863aac7ccf491a8d3ac113641d1619cc11b5863046d53ae5eb4b))))))
(br 96
(br 147
(k 9 16 0x4ed394d4156699d9175085aa2e61d2e23452723fe4a292649f4286667bce66a10761a2e1f7177fa842e9197fcec0e6bf9da2e2b68b1adfe1ec8f1ad8711a292329d332767fc94997aa743ee922927da9cb942855966b9819350a329cabb48a329c9f99c8deb3d22e7d84c9ecfb4f87add54645d113fc30c7d21eeb3517599932f5508fb24af559af43ee92146a12545088751a258648c61a2f113e429d8629d5729488599ec28503b5a1c40ed6ab5c85c8a329c53aad232917aab94b88cc488a2e2fe4628dff490858b8911231b91cf6d211161dac8dc5c3d9568dd4c11e53aac9f16a53a1d233b1059dbfe730d10d53828636a75591b6782ea84bf435f213baca531f82850ca49aa0b1f798a713b539dc852f4a3a6aa18b88b2ac3148f9dc149dc351b9185a9168728c6793e5593b21b1b4390595a9c8693abf88864ac4a307751b1428cd228d0544acc5250a22cb328cd252622bf7f8a59f62657aa3129193058f92b88a9c06ba5a5711439334a87b2d5ee2473721c88a1a891dd46a1618a1143331865f887538794148755a4443932116875390347c52caf1155ad4868ff8fa22a323e4ed1f9a81bed7298688729ca3889b572147390a37fa0b1f27691c6c4585d538a763891d25460ab45acc4ed0e41556a736c45eb5d)
(k 9 15 0xab33c67ad359324b5939ac992f3272379931717e434bd4b90a17b254f6725548b98f29aec8c43821e1b3b53850b3df60e686afd3d8bc4421e961e71fac8bf0fa36a1e2227629c971b5e75927723a6852e76918bf88cc61a4ed119eae4a98c99d826e7e87888519bc1bd467d0f93799236a9c4b85d3254f3b7989b1570715d4c89b99a5ca791bd445c974cc25e8a264888debb315f93b28aa6cc44ba2e2547d96a4ca6d8f39a5bfc55846d0e9f7a93327afb61888a7687086c1676ab13e29d562f49d4ec29d563d43bd448d16558f547c33a9e5647d117db0e72082a7aa79da1c9d90d82aac5f94d828a79ebd50b0f23e3ecae9f73b8891155ca38b8aec94b510a13f1faeccc9998e5254647ce64626c7d9371710d45d119da1c45d36cf21a8f8b55748bd16222462ba6d88a3e76ab5c8284f633a6c8fa9c48d361e63e5e923117a7cd50d50ce44f5f647e664451fa591f2f486a8672611f68f855ce64673618ab2969cc951f13e6194b92c444e5563d8a329c961572529ce60993f8da51d7417b69a5a732513f334d89b1424a9367961c8deaf70875a9112648dad6ba7d9230973d9564650e67cd69e4644a93d3cc8c8f8872e431e3e87aae52888ab27c7b8ab2d4d69b12a2d4d68f91d658614d9ba769ac651f1253693909b7b97f2548861a54bf87c8deb03))
(br 90
(br 156
(k 8 13 0x24667c0c45d727fc345999e4444ea0457be4bd0f929e770d3fe3613b4adf30f0a126caf7cc6c1e6b92be36224f94ee4f0daca1c48d723ed86133171f2af2e48bbfe361423edd43ed42c30a17c966af26656a1ab993a8c7f9362bc57b2ca726e4649cff136bd1367fc3512146ff67ac430c8d986cf4c62232c21d131133c93ace2e3eccb1126788759c6dfe3fcad8b93588f65c9c358cb7f972b308165889136995ecc6473d1669193148cb35c98619656d6c32cab15e6b24d725f07d2095ef933c29cab8890a2b455a770d4997a2629323c5ea1d9689276658b91ad3257ace4f05)
(br 162
(k 9 16 0x3248bae4f91362cc4ebe55e234875c8b906b57be5231b0b98b88bae61e3fe3645c47e22b91175cc3c7f821e634b2fe231bae845d730f22e88a771b9e83e9e467ae4c919ef78ea1445e5647c95d5e76122509125ca1c3fd424497241ccf3e53f48afc4ad3b5f8b39e90733cff1f2afa59e636730cb284498933990e890b4a742ba2483a4c56b3d031919659b245f942f97f81468f47cfb56a24438a310e4651e9d7ca0e0f32b67a85863243cc1c4f90e64acc4089d50be55e20e5999f713e42fca3369174ee7a22c9333c28d5679a255a1f305157172971146e044f5e62060a112cb15643cee2e1f48115667a147999e938eda40daab448f3126ab838ab598a124cab679e5722e454cf3a48f35cc1c23d5a2b5422228b15a815cb3c2c6ba5682d99687196ab4ea242fca74685d2fc8f2853af948c9c4385ca3d562ac9da8e9ea1d66172ab156c3838c32e59e2cc1d5863dc1c4594dac557070bf2b5222ac8b23c7ba4d72cf8e91f0bf56972cf232136b18ec1de703)
(br 174
(k 9 14 0x44488c8d174745092304990e6b50cccc2c321a45d239ea6224c9f99e858eae459a467c88fced1748c4993b43957315c8ab3e44ad424acfb5fcc5870f0b11e64621d6621cbf7c8874f57232523193173e45197e4ed1143ae6620b93266233c7f21d673d7f8990a742926b92c433d224c8cf24d7219e853cafe3b1b1662fcad2cd322cd924c41f6a398b0d122b3254c5f24c4f9126cf2cd723e459996990875399621d66c90cf1969dace7ab910e30c7cabc59a1d3248cf92cd9223a9ea3c98a1c4759e935c98415e6b29e465ac4994f1b679052fdf2911e93b223312473d0b988cd4132a315a50a7c65a2c8f919660f72c69279122992e59f1dad86491f4c8c926596ff112c3047b2447a66463fcc9599f2af0f24c8be21d1215ebf7ca4421e2221d963cc8757ae4a611e4451f4499ec311eaf0d63c8ad2f8ad6791b23ccb449f29101e4ad88d2c56a8e6a48ccf2ce3a11259b2caf9eae5572717230cb96785ccec5596667c9e2251c3591b32d23270f2c31355f855932679dc579e9eeb99182bd964dc8ccf0c7918246372767afc4d8992e64667bde3b03)
(k 8 13 0x869239eae51d079a1eb22f457c5cf31464f90eff4ee7a13d9dabcb9a589fa7698afc8b9e6918877fa773d064c96767f9113fe634b399312829dcf4518b95fa7b1d42c6c2257a156bd98857a746d122f911248af64a18689065a1cc344cc42be468b849996812f5fe7d0cb2830733cf222f49156bd44a44839962cd5e2be0ab99e9591133127ab92227f8a341646526a75b246532a62453115f3d91aae1a122bf122f72c42157e27650abd63190b124ccf5f907126cf5086b27d66790b34f8f74794e49956c90a74093b5593d21acf49ae63b27093c1d3b92a1a4ed27888c31275fc346195e49caf24f074890d15e812ad733d919072cccf1726b27630cd612b79c1d262e49167afc57850cfc79993074dac42e49b918c324cab8388391e91126b967bde3b03))))
(br 156
(br 78
(k 8 13 0x772b479891cd55682b1c0f72356b141f29f4a9424783db14cb3b8a141512bd12545d7a638b17ba6ca391b798b33e62e18a65a1c59e2e95196b1257059d87c92a588973e4b382cec4b9f2f3167170cb8b899d560a0813eb2e7b2393abc0d651a66465684d5114491b7caad8e1ec9da5c4b95e20a99ae94f2310e46d235190f82be58a0c78da1e4164eab10f28e4e4b94f235982cd12508c510e952244b90ea1999844a50548cf948933449bc48d9659a657af51f61ad7a2c48ba473d166578c74cc159628caf2cc59ac4145194a9121333d5991750af40be7ca8499a6962a5b1e36ff04651f56a6443a84f627a8293250a3c5395a4d9422fa8c4d8a4c155a23d32509ee463dc919fea31237b8a75196c539565260b1124687bd4439275191748deea114247af43ce3e91c0d12136579431744414e8f959117dc3df2c3)
(br 66
(k 9 14 0x49c3ebd446df28683d92e1ac7d7ca6596af23252d367a863cc49ec9c51a0a46e7aff11b51a1ef54cacc0fa4ee1b670faa6a1b4b5787cc6cb3c8c29e374b3ddeac50cb9e93b45d0586853c349fa467d578599973d1f70d7fac47b8b143cfa43ca7d9cf704cd6d4f93a4625d2333e570514e679662ce1e25ccf7ba36ba1fe40d2cb3859c5d2382c3c8f8519bc37a54818b90f28e46f7a691711b7f927919ec972368bb3c3ccff8c8ab32d339188b2ac4bb2e2f6721e8ba233110f4c91b5391b8bace7a44453905112f74990f43cec29cfb2d91b3fb3c5053b8dbcc4452e276ab4494b4f56667c5c11305999f6ff86ae41f4891eec50a327e6695938b3a550509662ac44acab1f26b4a96727578b31ac2cd32cb1462ce7b1b7f90f46505043c452324e7649cdf4120a9191b47dfe47c4654723b39053de7624cb387a6448ccf488fe2ae1e2cc5f51c5c28c9b918af21cf626d121ef3b4bccd72bd)
(k 9 17 0xc388a06102a77aae4206b91eec39a91119f173e68a2bc57ae448d5e0f2a11f70f61917629175c891abcab7aa8c1ec8948c88b3e4e48ccf81ac46195e7a893444af3d64f05ae86b30c49e4640d9eb110391a2232e2eb99e9f429c67a858633c51a0aaf6286795e53a0443cd419e590b2872226b9e90f1660b5d5ca346387b95b51a2449d1e49d46f9618f33fccb5887b2768ba5d8a1dc9b0ee40d1b438ab939ec8f8ee2ad2681a242ac879d9e67f8af284cb8ba5d730d2767a91b7f84794e8baaccb1fec723ec34495f196415273b0f58dbfd174b9052548ba0ab92b62ad1e6399662c9c65bfc314f228c954151ec30f78f9963dd0528d8af59191145c30e23031569d862c16572727a589493fc815192b1b67ab448c515791b49c93c5d5626c31abc7aa7c27e6661a2e22f67ae94461a969583edd5eaa11e6558ab3799e21ef933d8646e9625c35abcabb38f52a112cb1174b9f2af1175c912ab11b9994b8b90352d2b61a850e1ec91c0c970f624f23819174b94445d2a5698a86aaa3d5895b1eaab22e91b2c24ecb56cf591c3c4c5279b8a143923142f925deb1b5188bc3467850937337ca46c327a2a68bda61b27026d3262d0646f57b891b0c91cec91bd44ae629d823d3e55cac7bc8deb0f099ad9562c44b9ac48cd6af4a899c348f5683dcec2b4f53d8f535d6d2b62c9e0abd)))
(br 72
(k 9 17 0x11147c7cc5c2acb90f6c38f87db0c286ae21e22b932e2e7323e1f2b98b833d43292e63a8523a4ecfb888792e4cb1295cc462e9712b6191723f3b4ad722768bca4f92760daa7558ab8bae50b0f20e4452914288ae59e2e44e8faaf7c84fd07224f923acf53afc83a2e2fd4e0daa743ae4e612953b1453942448a194afc2565244ac43e517087538df29476d64a483c74f9498fb19ea710e67c5e22b9428ad15abf2c42863b5911f3ed5a50a241175fa84acb163a79093508ba46845568c53692b293e427a63204f94987dca51dac8fb26f1788ae52f1b05fcee3a2fe223fcf354e0e22f3b15b116789dc7465c5d114b83eac488a748ba0a1b622ad4491b4ad3b2228b29c56bec4ec65aacc3369e682a249d9e69714e659861865398aaf32de7072228f82351d539a58a0f31120b1f5691d50b3eb23fd172d2aa8cf5094f45c95b0cfb3cc7415b4b6784499e53afe762accf618cf8bc46922fc5fb145ac29d271b629b53d04ed4e30d5ebf2c58a41c6199e17526bf50c747994e2fdf63cd1b1976b988ab30d12196f330e0e9d1116191b3cc49bee7e3cd174b8c38394b46d3b45cc367ab652156a1083a7542c32623593b7d88b29c61a7542bf7c857c15111561eaf38fa36196878b8aaa1c67bd6226d11b4450e2be0a46d114dd7e22e9dc46fa8d11b94a76828cb2be2f3d222444cf479f630c7dcfccf8fab48399e33cb620e4bbcccf9bc75732706f276fb8ea221e6b12fc445564447bc75167dae67e0fa6591d1f572ab116505295664af324e8ea5251e56c383845c7441d86ab1163eac44a64a4ad867dab44751647d86475117dae59f03)
(k 8 13 0x45c42c3c5987da5d7f1b18a5f879abcc35391727d672717e1ea7dafd263e5111ea8b29d56204cb2ac5790732d7e878b83ed2ebf52c63966465961f28b10efb5fc9dfe1cc28d2b0d645afdf283c9c49d112572983c0d86a109740d36107659f44bc5d5e2d28ca149729245e3246597277fac45583e8a7494f914f93bcd1155b1c4facdea1f68dacc508de25d337d86f27c8793afdfe1117dc3c9891e13e479575b8f86b1ec8f41d432711f948a183c0d868908b94e6392aab2c458957034d84793e4bc9c9391b4bac5fe1cc508a79887da9df3270ad3dc0d861f41ae06c30733d94f3f14e0d71b8ba5c23d051e64e0d61e4fb4b8dbe55ec9)))))))
(br 124
(br 138
(br 92
(k 8 14 0x7fc6493cf414685146bd32cde61c8c5e996306928cccc1ed5e50851d04a15ec4c4b5828885ec9c5eccec2fb236304fa1528729df60b543c6ccb508c14785a8da658855e8c361445210fa23e5ac12c91714ecf30c93226889828f1827d0cf264a7468cf3e97aa10bdb0a228297efb17a21cf73698288a42c533cac8b92b1424dd46fb6195665855abc8c942bd32ed64f6230f17a16aaf25697952715041f6329ec84c1a28bf45c24caf82849abd7ea70cb3688dabccb24e822d54226687a858287a78bd049d04a15ec642856a608bd305474915e5ecf64ef3)
(br 80
(k 9 14 0x2acfb230cb9590f4ad7f170f61ede63ce32242c59597e45cab43c86a7c6096a62bcd4b2705aafcf79694d13648d8f252965f9ef493e92b10e4dd2c4dbdc3e8f2bf5e848e8a90a67472330f3d9230bda3cac4f8792d6572717a256bd2764e1ac6396afb4cd0f09b4e8b51e57b2b43d651e1f719296565f72503593725919f7390fb8cc3d4621cc722e87afc05d43a6690d1e575914ba48ab3ecb986935d2d21928fb0d74b8c94b2c221eb2b5486572779b0c7d925998c3196b529333119519275fbecea2f44e97a26cfaa313690c943f94b45d33518874ce5f0d9c87f2d45e8fe790fe6098a1f57a5acbc4669b2111b2da425aafd3eff2660fa671ec439865ccfa6510e10ec77f88f10ea319d86891fe4bc16cea33bfc3ab3d8e48dee9b9c8a7b0d238784394ecf093b0d3aa697a8f0a7618539f59e6707d0fab553cbe5607b6082d84b639463ddce4a306928d09b6792f28d0e0ea8f6188726cc32bcf69d173a589f182674d821d467510e6799d8e25f6d14e60d363219f6b1866790ea31827ba49f420c7f21d460ea4fa6c24afb3c89d1e4d6c3478fb11e5fb0c9b0c27d3daf68f13)
(k 8 15 0x11125a1072d1e4a52a622c30a559952cb09b89986167171fefb4468a185113eaf43f94e2bccb9089b4ac1fd36bd608ff15e63a94479f6799135e92d2bd66a909b5eb04e209f899febd1266584fc4cc35ed041f69f4ad861465fd1dff1144c9432cbd44846cf352afc52952cb14e4cabc2144f9e49d18ea98995e3edfebd3884e94d3ccfaaf32e424b424efb61a4c5385ad3490bccfaaf4083e91353a1431ccf4d8fabd60c64879e65a8558f74f987415e86194b41548c31e6a50ff4991b57ad50227cf31fe52cb444cff4daf5830d2224ad471f4a38ab27cfabd89851bec52952cb18222e9bbee224457a21c30a8c992a5969f7f8811560faa34c952bd0a51eeab0c29ca8d122252b0a232cf55311618799e4a292753d1329a7b410f665c849ea571113e798f35f87d29cc32c31714ef395a055ec5)))
(br 123
(br 137
(k 8 12 0x111222c918652e5687992a109d5097a4442fd3aa111e50af64e910c39891162888aad92192ab30d421933d48a144f450c968e28450c353187aa49a89d22242a249dd76621529b1232b0cf27c87aea56a19290f86ad49e8a688f9eae4a19484acc94ea8495b166a49c358bf17ea13d9374724e4ec4ea86d32b9293349d0f3261ac10fa6290f5c8b9315522e4c588892a748784dd1e4b5d50c843e867c34ab6389d254539f50d6189513645d3b53c358230cc10c34ecd45589d6189b1f49d60c944a58264c354245cab14e435533b0c15391122264a15567d0a7222ab4290d50b0d8a122950914dc3488b14147239289186a857b39)
(k 9 14 0x20e2f62f3d16a5e97f2516a4457f3114b929494b5258b8bd4b60ea11392857a5f8a7608895ac349191143552107679269d5f92b0ab44a14a95aa6c48e8a90855864aae4731968ab0c955c8c325572725a628612745aa24c592853b24c59ecee2208b1ee465595d4b6761573b65cc61e13b6097f2509b5a97f31043ad64aa128a5093d88b149e98a314b52fe62cb8b92d13e45cab64c9c878c52d4c16490f27a44b265b3b86a945098a868495426299e2e2629b2631743c5492726d470d24e4b55307999310ce51c950f2c2a49399298a98c144d850a1e649eca355891224a13157b110c521ea1458a48ee9ea5ac9558a94dc1e46c309b4860e4f62e4b454cf6224f52d27b171234bc97b6a5a11746d15214b67b110a2a5b494c62e90c1493c35225152d27aa6a5b2112d5a854cc4c590c1414291a295796c5e5627b1727b1111145d2e6188ba2283a15572d20a4c62e4b6221574b05355c9e1ab50da316629ec859212b499865b0734896a1bd522775d27b4542a2c2f5119e93d0854794e760c52991ea995aac10b3b4983f91f3b55b2e1eb9))
(br 103
(br 144
(k 8 13 0x59a746193b4453659aa43696a25a9b2cd524c4b34ec642cc5592b41cf354b0e5a0f354b0cee30d26950a97f8a94151161b14123133fd1a22e4cd2983b0ca59064955548bfe5a1ec41bfc8b8a992a6c3da0e41a5679b0c44d079a907968ff51d3324f07147a5c4e4a914ea8426e222d5424b6664f5199d84ed533d898278ce93b04888da9713d2e846a9cc306f2ea4ccea9049aa65ab59592d049c6e5b552233d48850c1de6b91135c98a26429e2683b04919e9050b32869707968958b92ccaba5c1c264f229d2230c4d1a2acbf13f82a9c41d16244875392b3cd86a1053c4d0644d3ec527629c9989acd3af5)
(k 9 15 0x1112222273161a7c2264a9ea44f320a888a98c93144481186a94f93128498aa6560bd54c65e612ac32fc9892a27cfabd1ea2f62e88a0ab928e95a8523451428883ea448b8a5a2c6b83a26a1928a12f450d36321124ea444493b2b98a1ab52223d492a7a91b188b1ea24aa13d4f713445051ea5e94319a3892a3288a3c88a0ea1222c52268298b3d958f5285e6c10305eb33868c5444a10c527542488ab60bd62624cbd31431582f582ce4aa9e627cf31315c93e79aa424ea15f8891f498a54b2a223ee522272992a857a234a1049974bd94d557291a2821d432b3fc5f9314493517e89c954291098d365679ae56a2272912789a7c44626938b9a2cac86bcd8217ab293a9b296ff2621665e96b314492a2549b2261a214c14458a10f255350d24e5594f2b10e19c916394e89035896b5538ab639dc63a6d43139cc6c98925263174a91720f2550844af4419e69d11b147175e97e9108ba25225998ea94d81525aa2622255822967d93747509d43ed662fd6a2cca5ad542830bd4a91145d1b030c6eaabf50a45fe2a4bf0fb43531548274b5989857e891170c240a74a998851c5d2245d0d465829521a4ae22266a9839332452a45d19518959e6b522e83a457ea1618992049121aa11568ca1ac17a8c11074dc5c5a9f711107508a929654ad6622aa9ec5d8230c6d17eb588cac26cab83a5e30cb6bee2222e26e6e25d0e45d7f558da45732d))
(br 98
(k 9 13 0x9890288a7c8bbcc4c62688b24445931b1573d662262bf4f6230f22e86a7a43451895cc67b0f618ad9119ec3c4091b4bd430d7a844993310ab44c4421d4e57a045395ea6a1a14f4d1870d7aa86261eb051ea3d54e57a0461a1e15e53cacf589a844ae26619ea3267b114ece44c464cf62e28498a7e2614298b261a12b988c99ec5c4c656285314f8f564c4c4f99311a2892a622be7b171424f55e2857a7ac4c7ac44948a12d29f0b6c9ad8a14c49dbd6670d9c8c93cc49531444a627cf353d1499a764cd4b44d5e29c98ccdeb398d9111432907aa8d973117a30c87509418685ed143790f5d98c4c28e49abcc32e682434bd2766305095d5ccb574619237ace6623d491d16233d87aa482905ae8a39e8873d67227aab9582851189a1c43542a520a435053693351bd53e27b17415e621cf51174388744d572b1fe2854a21c994cdea9f17229deaf38d89da1c88942a50a379859ced0e445292233d55ae409f89cce6a49e8222cab4ac4ecf345957279e91313b054f672f587b042bca13268a8287fabd3b11714287a28fa15e83b254b47928af29ea2c3c82a7c0f2531ed0e4ca0b471064fa0b337a89d1262754265bfc95942c3019307b0aa4da4ac9f3253a3eabc12baa89764abc87992cb36ae69a325050a55089dc955e1fe918af29677474cd971743c2757e2acbf57c4c13f23828932952319747879414d53b13b391554fccc21c993389d3dd1e26f5ae8cb2bc45c5d1f55e4ecff65a941567d4cbd4294294a728e464e5567d7ab044ecee21c95578ff27d96222c33fd3b49aa48890f4995e1064fc4d072569d9570f7a8528fb1124c528faaf64a767b21)
(br 148
(k 8 14 0x30ca5495310f343e6248a24262915e891609072468ccb460af44f522af61a54988bf2ce422fd22132bf798898a983c8586f51e643c95a1eab0fb5fbce6a2627aafc7b1f6136bd2fcaf3d4ba87a3895c1c55c5d0f125579eaf39188326ca323c44d1e691ec49d2183a2687cd4518f64ae0e87c8d86a10f579a1e50882aac2861e20e8da1e4ebf09ec9d1ab90a4a753d93b0d222844eb0e720fb87a1c2bcf579b1c13b134f68e91b0d522bc57ae4a127af59092704ab0ca58c94d4f57286a145293d5c8a586cec246c34e8c32961aa160a9c1f679cb6321223d5e72d1420c350c9d233986a362fc1f7455fa942a52a29e1aaf13995854a54bf285f6c327a20a5fcec2fd1a2e8fb5e9319ed152220f0527a41e0a6f20af354ae61e41ca12561b49d17e9118665aa45f89d61a860ef50a72e91a41d0f54ae64293)
(k 9 14 0x619929d15e3ed865caa47da2e838af82a1a910917d90a41d052770d7ab0410a7acc511057bcd93394887acc430e73114e8c31bd5225629676854445490a9ca4e1f46190e8f95bd5830f20e7989b0c34a9723ecad5e1531388861cac3389918d462566f2ae0f2324e87bcdea126673ce7721038982a99288115e4b9532110ac18c8c3192b50f354922bd988bd152c3232829e6c17a87a88c9ea4f5226b57b0c49c41e4b2d4e48ba0a52e5b3148af4428c324f2513661c657a11ea928deac14a843c4c3fe2f2d13643887a1d6a26d135e92145d1325696c3d8731043a6e2624c9b1e6af121958c154b0e0f250c9438bd30536087af68b271e6c725664a1e79a1d8632443ad49aa8a96b0d5f191520ba7fa1d824e57a24307087a3c4c98c3d86f5508a130c18713416ba30c98ae67a3d49eb249ea1ac39ca44226a16486b26d869d13b46d0e7990d2bc9b06b79bd58e11b9da1c8ca1a82a4c82a1af35c84b26c82a326b43586a923244d054657210e82a144394d82a4e6224489d5c4be4e9310248abc43898a260b3b8692728c87a0e8ca1a871174ed0e4353f1350ad486889a0ab910f9ec642949f14a879dc350a53449519439869d2769398689c35421864fc4c10ea14ea7b0f464a6a7a4ec14618954153e49c4f9929cc6d0e46de70d7ab0482a625ca322628cad4c30b582ae5260e230cb51272cb24fb2513a3ec643691a3ea7ab957889a0f4d1e624f19439869d50830e275d4f4465e63e942639073cd869d7ac854f33))))))
(br 136
(br 138
(br 92
(k 8 13 0x107539294b62f6d5245392347d6a8b8cb136b57fcf45191e94a5afb05199c794487d8597b8ff6d46a5a12e559371730d7a1ff1718ac32d4539672ce2e2d5fe759ece421d8657433b0e421528729c4394782a4c439274592747926cf1d56b2b126558ff12b49d7c839eeab256cf4594e0da9b0f2a10f73f94eab24648656cf6185fbfcc326e23e8ecf7d817c478bf5f499d48388b26ca723deeab0fb20e3394f2b4592b41c9bc6c674987547b3d6b1d12d7b946908559464b9371730c23ceafb07fbed2e478f74dd1722f073ecfe8b3c8a747c8f28a51bed5229ca314e8b2569314e2ad46499371f1864999efb19e1b556293373aa3d6aad1f691828e62fb8b891cf52b5582fe62fb083a4ca7accad870f)
(k 9 15 0x7d3140f28b56c9c3c89b33df662c7419e694a48952892af49d112b54dcc42f6629283ecf3374955a3ec0cb6b8ba0a5ea7d1d09b8ba4a41516ad24a46d2513e4d9f48b569e69226c5ea241e62e7dab672ff0a761a924ad0f13629cb33998895a1cab04d2f4fe9f0bd338874193e1949ec154ec32722f53eff44859256693fd8ac115e7f84fcc4a3bfd360a721c92d15f6c31167d9865196a21c7da7e4aff087aac9f6589321c45df7390fb31cb543cac6097a9f4d85aa1c43a968327dfe4ac95a1c36a7c51a0a43a9d87314484b64e8ea948babc27e2e21c52a7c9ec75f6ff12b4595e438879468521d4e27d1222c43bec1a60b2b41b0d8a29c8b12667bec8babc31e4a26d6a4944b96b3d28a9b24a697d916ff136414cf3d87b22d8a107257db0d5aa904fd256a48e4a8389f43c5acac2d65627cb57b8bd17e588fe7bc5c41b3c3f97e589ee9f7da6e620f2ad2be4e0c65599e8b29c4d84dbdd3e67ad42fcf74f94767bee3a14798da4a4ad2bf11da4c8487d645584faf6b60cf4947536136830f25aa7c4dd163dab696f725620e7bab487d664a3dc870ce7d2749bab4a3a7f1da4c0c47844ad5450c795a1f594382a7318b8ad26e6e671edee5f8ac98b0f2b51d51bed861fccf2a7252c64bea64b5354c69617a9f03c98d172f66e92ab6d2890fb9b897a42ad25f1db092f3ee4a21c9f25f1d98aa446d4b4dce43c9829289bc0d162b456ce51b8b813a679e55b4b618608f27d2741e53ebd474bf7dd25fea1))
(br 123
(br 92
(k 9 15 0x25ca324c22672294971b64251c86ce50f60aac139a5cbc52a1e9cced0e41d4b2b73b1123692e47ab72306d64a3a9cc4d5627aa548ccf19e51a1e85091aaccf909b49c95a8e9318791d67aa6ba8b2929889110d3046d4886d64a1f3b439234ec85039c1cb2368599c89790a441b52287b0556a7136489924353d32c9b9d84488998ced264b48691654a442a67b0f04f20e859e893a25078690d4b4dac924e1de4644d278392111f454b4daad12311f073ac75560ad476769311e4852d488758e836a3d5aab67ad46099e2ac9b91829a5c9899e8b2ac98a6c9cb2e7626252a2c9c99e9b12251aae27171462a50344c9c8a567a275b4582b4c93bc1c2463a21d9296c4c3b8649de0e10a7f51c8d564e456cb48e91d54929226732324683a5f034d848a9cab12f48891d9ca14c4ce9b089568a5648890facf9ca2e96c311d4c48eaa4c1ae8ad9824b8adced133f898cbd1751c344b99f1d9c852912b512e91186c104daf5225692f4de3acf04699287d751331a28b0cfc61d6c269133123a548ad368ad5a88f48b3e5afb)
(br 100
(k 8 13 0x4c453b145aa2f0d0c54f94e031a7d8ab12d49893d49a9e761f4a7285571d0c1244875385496b311125088962a44485455895a5a9f53e4345493ac528429d429110e48c7b2253e47886a7a61539f5571312d4489f9292c6775d14f072261a0c2b50fac10875ab2e7a13d53c849eaa58a27a5388b4f62f2156a944e4c1558a9458ab2d7452baa90da4ed0e24f0d1f4aea4e6d55b054ef509127556152f52ae9630497a25f627ca59f6a72149d07da48fb1ee1a7ab04474ca3d87b839eaa90773d9214b60eab5082768afb29652e2648eb68b03da74b544916ab5684fa74a593ea512352cfb488839acfb4ea9c1eca54588b3ec3ee7e899ed0ea912d428439ec4494d074e88754aad8ac3)
(br 84
(k 8 13 0x16a32d13254342265a4b67ac512d44892a2f2d6292d2441b5825aa7c4ee2e31df7394dcc418b2d1495aa2f0d096b3d699d969a5c95232727a5e93d628c514290c968e4f44ed0f0d10ec59c80dafb67a6d5b130e220e755095a0f61ed167da7c7db3d8a1f6c552849b1c49ad47daf45aaac4bdf6cf4dc74a58c17d9314749ea722accf8ec35362441b53f252730d13e1749d9ccc49c92f7da9d1220d0707ba38bd276922349d4189d4b60f2512212251a26730d13b1d508c733c94a1a4fa2c948f683a4623aa14359e9b096d64da4492d4759efb56851b3c51a7c48a1e870873d8ab1f655a7c1754687a1d1210e9128d9f390f640c43c4d1655c858ac3051a6ccb2961ee76c7136c1928c713ec15383d905459214d957230ad368ad1133963d2d86f5)
(br 96
(k 8 13 0xab4c4c517b250f629d570d139558b55089dce54e29717296a73ec6287da74bd50d1c7d89dc354f394883d9f6a32ac315562ad4f393ec4c2fe4a62a1a9ea948693d09f2521a44a7c9e8a733c51c5e1b3989867853964479b556911129f27633df62772f19d5728e2f3998a6c489393e8b5a0eab20afb44892d1d3911f3ed3e2ac9f9892581a24b18a39cc35364d49c93e9ad244689b41d3a5a50f27d7b251694493e107290f651a26730d50b0c518a34394718b3943d560faa10fa4fa6e4a21a87cec9f13e8789d43486a2672ab53855a2444ce49ca6ca590d274bd9ca8586f5)
(k 9 16 0x2fc7daf48e9061ecab45cfb1f55b690ad7d9e441c798ea1e0f64f1cc2c8cf409e55ac309d6184999e61ca43da255a2fcc518a92a6283b0cb20c33e95a8931456ca66a2fcc31f49d067b0d3a0f6bf62c744995667a2e1cc67c0d86ada4849e4a8945c33e064bbec1ed8a296adc9d03448a5c9652c35ea44459295f9296189b10615689a252956b0d3a1130ad2ccec9dc34bd44c9498a271719e45c3db3d7e5ebec0ee7b4d4acc341ec779f87b89af51243652c348cb433d2340d8e2458a1163d91d4dc8c3dc4c4d996494f73b5f867d1d270ab8e949aec8c24e97c76925268f0361c8414eab638f5628f545d7a2525e957230bd4890e7b03da457a2f545a4a622f4857a843946978a34beb69186a240913daf50d449362971348dea0f69d07b89a927956b3d873914a4359e1870715a8eb3e9222c9b187072944d49d9f71da4a1acf3c896a0c5ea1a9143c61ab512b52625244dcc62e14a4d9e64a47c40e4a7d22e40e4aad0bda0b152223a9b29213ebf13e9b3c9f5312ba2949b8ea840f29b294cf8ec345ea1a895a881c944dc342464a62a1a0f667c943d916a556c9c25d0312e81a6e931d28e18b47938cf81c4e4227cab146cf1128704b99486a258a19f173ed5a9119e3ee3a33c4ba461a0fa9d98a6e72b1)))))
(br 103
(br 144
(k 8 13 0x29415d2ca95160b29d6197e2754ef51225289153b1417e53a1c8ea6c5aa961a294916284893925d3717122a756ac427536598a713e8ea6e1a2444388b528774f5232545c9e88b2460e0e28b9588b27d1d244eec3628931469126c4990d4db0d5aa911d9593b869ea24481a7461122a9929473fe2e0d2f51397ac750d5390743483a443ca94868ad9c952ff5a92920e62aa44fa730d0c262ab71d0819ec77488899ed524a4f2ad1021c51620f2b4392b52d0620f1340cf69d61a8448d2b8ea1a3d50d1624bcacda2b456a5c4f5369125a3fe7a8b8b87523a8695aa923aaa9b41d6aa50a0a915383c8db2b0da4f4f31d0f254926ad0da56a458623a5694bada3e751559695b650b3435161ad1f49cf56ab9)
(br 150
(k 9 13 0x2fd4b170a54497efb2529cb0c1864a136ff8b852e265fa6c5fa1df624f132048361a742f64a4a62e4e48394b89ca49ca533515b40d1294af586226ad12f44af451d1294afdf6910874ac61ab42f663474490d9c94b106a50fb9ca0620e96c3041d2df6878cad4528852961a5f828f314362e619f69b44851d128cc94529feb514694c5c5fbec435122b843a460e3ed4b41b0d42156890a34894b1714afb62b0486942598a12b56a4ec4d94a284ad0d6c548d2c28e8793a272b9284f97a9b1574d94ab314ac58b841e628943486ab48e895a1d1383a845586b4592b52e4ac5618b32248288f89ab4a3c742789ba4c973587f96c959b43b9129131d0ec57daa43aa5648a3a3689b25c6292236a2e2e14222c875499cad29655936248651b51631542916191d514c12a4479364b92b439b424c8f5488f569364b94725d7e112a943a45f60872cd4a24cb321d526708724d527515654a443ed2644d0547ab56ab9)
(k 9 14 0x7d2b430d5aa118a29d5a17e9d13b5fc74ad186bd508f54157291053bd5423d482d5d724e92b2b423aa14154ef548ce48b90d256ad61810e4fa2586bd4748b94e61ab68a21a8e99486a252b2b6baa924a95935142c3ad89d1b45253a256892e4daf5ae8c35e94956d3b86b045fa962f4569b60a2b4a4a8b5b8389c8a12c53e2ad5b5b86ad42a5397f843a84475394d90ea910ec15389ea94ad4745390e27a9321d733915a9888ea84ad2e6aa9ebfd6a304b516a9f1825898e5cce49ea442454e638910c635ad4c79cc4c2b53d9cbfd1d1224f84f6728923ac52b5522451d136ad5c85997244c914ece4ad47543457dc6c869825092b4f4c1162915c8a909fb498e1f522c19286751cc714a272a9438c748c4c44cb1272a9a3c74246720ad94a5d47a2ae5f61075590715a1ed7b2950a444895a09d56c4d1921b2950ce48e9f623a6b62929508fb27d5a1233d22443652a1105448eec513ead9caa45292224483a574750b0586225192e44789323d72ad1194d4aaaf55d11e83c7542475724bc93c14418ee1725b47c4d5b4706191b4ad73573b90e2974583cf56b03)))
(br 98
(br 96
(k 7 12 0x27aa9244a5112f514b4ac594ed0e28e5955ae4439fe1730f559f42ac4868e8710e9f89854a1c95aac9f5285f9474fcedff252b649e9695a360a97aa753d2730d9d93d2a48da4f0d3d53e13e9d1f4a53d43aa1eb955a9c9489f1f441eaa878994a29c971665192d4f50d45a1c4f483cb4ea87aad7246dff171723d8a3ce481952a54f85fcb5fefb)
(k 9 14 0x14e5fb0c538ff7d92761da48b9867da06c914e8b8539cc5ca5df63ec3ed7e738789dc944fa9cc345c5c986bd9383597efb14a8388b5fb0e069122e6185390f1330c449664bae5f6172a730dea3d45390e578569eca4a6a8961b253a45c5ea1a7d85ea7e2e2f5868913f7d903619ec46d4e7da2e9748ce4488bd92889ca62e2b7133fc4a57ea57d8872ac3dce44e90a5e81ac735ea4485ada244350a40c3bbed232961882a2648c9443889c1d5e1ad4a48d0748c5c82a26a59079a835a961a4ac89a94ad2acdac3648911565191625ca348c5c5594621ca348b0c438ada452efb5ccb48190d9c840e5a86b0e5229c83b0d3a434818a745e7294a45621553eab49da2e9689da9cc386a94528ab839078b855c1d4e48ca510e7b10f0761a7427e83c9483c5c93a961ae06c35792545d6227691c3435c1d4e9164822d0ea528ca71929722e28d8641d4e45d2e915cc846497a8e83dc4ca35685685290f553267afb8d821df73d8784993efb1071dcd6c38188d966a745c5c90efb07721cf641482a7c86a1e8744b0e7243489cf41054bced261ea9eacd0743a9c2bc9ea1c2b4f6919f94a2b53d83c94568439964fbfe7b171561227721cf614756cee7b9187b20c9f5289124c1ee8eada2c86a7a8783b0e4224c9f2ac95a2651e0e8715b8287727d5644d0743b0c43a4630c932ac95a9687838ff0af83d2cc7a3c94518ab438a5a1cae30cff44c57a94d694843c1e8f1718e2787b30c9ba4d4625cd60a39fa4c1ff3d9fd1c358ee30d3b44d135b43bee5aa9))
(br 143
(k 8 13 0xc97aa44c113b5489f60c949d9053053e1629121ac155a9c15d44c16764ed3e1633b23224512569730555ad49da4a2cc47926cb5abfc21ac115a9d0ee538ad156c94793e89a5a56c30ff9c8ab12eff6089dce44fb0425e912ad72574a96489f60bd54e1633b24c52a7c32662324932ba5eac6aa9ebfd6a25c4d97a89a7c5157a224ad63bfdf71b04fa95f661829d86fb5184f8f73b58856abc3054ef516a53ae495b0e0b0f19225d721279da94185274faccc15893b1364eacc4db064a26c60cec56972ab13b52a4c59982ff5a85989b60bfe2e0a97a87b569429d6193b12ead27659982b918612e8da449327e770d1521b572122ab60bd54f21)
(k 9 13 0x2f492cec15a6d306aa0db194956698c142f6629d8498f71d7dc3c574fa2751d508a70db5d5c90704fa728b1ee262cca49675d49676ff56c848c9229098251482a8aad0b92cd571d256416935d4587d32ca15a913475f703043cc4890ee43c356a4c42b95598bfe2e25c9ca26873fc7fc5df61f739246152b392d1424626c10875288710f1360a0eb58189da9465abc45e72b987841e063fd927d192b3122528c11679d9e43febac93e883bfc60ced6b0d04bcecab45cff3c89b25c9d64ab441d264887f8b381a0e5752e794584d91707244978bae64225e872ad1708789a3a324c17a9d45a9833b122428c90872ad0ab95a842ae4b19c861ce49d90e61a158230c41c8f959f68da1cb154c3c435829c88da26246770d64855a2e9da5c13d4a0e6ab59ad425d023e8eac15c86098659bd4918c19dc35532153cf45095a17256c0c89a061925695e4f0d5890d4c456a9481ae526113608c9a2c0e4a44c89c844e61ab18b8b91ec6399244d424e5628702468abf52879057146879fa625153b4ba44a95ca4df63d4c95745552254ab421d9212243b25822ad3b56e730d28a0dab9439318b8c9143392a5eb1b0fb3054a5787d93d9ca44c113d43aa5730f1565c8ab41d5a15ab9285ea44d23272575933b86c854e142529aca2a6c9ca432b21e2b6720ee911b65a0da8754bec30539868548a336982fb87848c342570f48ab4869528d10f56a1a6d90a9c5392740d0f20653b25127a87b49d450f67daa55a10e1228760a47033d443e8a554f590843eb30344e5b0750a758729))))))
(br 122
(br 96
(br 123
(k 7 13 0x1372141c26ca14ee721ad930d07f244a389a1e4ac9b192ab2722574d259870f9882acfb3913d275323e987032564d8a0cad570743e432304fc8d0f324a293229d9254cf48792b43e469d4366213e55cac29cc32664ca6e7a266c51528f29cc326d3a2ce9b1328f5ec8c4ee670d9c87531499a770d14e18a6f30ca79c93f548c54ca764305)
(k 9 15 0xab21e2f45989b4f95661cb60b3113b8698613e6195651c3e46186a0c35e61332f1374b28c5e8a34cc4dff392068788697af31369f998571467731d87191051564fc847fce64a15c43c838ca72c7618284bf48e1e7fcc45492e1e697155979e691aa60e2a6272110e4f8a321cbf87c6449d4630c8726d5218ea32a49b9c8a9909278cc16669d01d64679c860e4c453662f387843e62909b449e628c92790a760a13f210894fce49392743b244853e64c8c43d0e618894f93164c148d88b4e452a5ca990bce1a0a398a7279c3c32556799318789d90c14146f39c92f4ec52bce430d8f827cc986a36186559354c99254c8cf387cc487a0b3921a87a360eaa913a998387d2e50f0815cc35e7219ea9c9692d8389f3ce1a3fc9f0a95385fa65fef38d9051e682a644388782aa61e27b0f11643a47132664ec8b4f8ab28c8da9de70d0c7978c7a3822e8e9f25af312da3aae1e12e8b4cca79192713e13f2753a061b059c821d4f3b093a1d3b4720a868a940c539170d4fcbc3a87543eb620a87a9e56414a309d4cc1d16245393d83ea647f25ca7558a92653f230b92a6663e89d4cbfe42c509b2ae462ae4e22527829273ce1a244c70a3186c796c4c9a9e67fc3499a4a4cd4e494c30d6a78993386c16723cd1328e79bfc2f52da3891a8e722765614f0579c9c51d572d8ab3698f038c8829d45394ac51062e5024a90325d322e4a13a8b92658b2d14e0a52e5164cc8e0e1728b30c91a66073d27614f2f0f3234f82e67a8b30c26c8b9188129676a779c342aca70a1348e627a2c9949e0e18653c8e26272c749c62aac23a3e47cd2a78284cb14a181a7642cf))
(br 100
(k 8 13 0x10f5c8a144c7c50a1e23aa189b1455bdc3884be0687a27414cc142ab3b850a258ec38f90721c2ccaf2ae36aae83136280c2619b68250ae462a0e18a8b18a3160ec3388c341d42ab7bcb44a4f755827af398c3d05538af12a89aac82cc425f0d415272913108989a1a8188e9be0f4155bdcc59690d26c8287d62abc254918fa63c4e3e174479424ac7482a3a7d435eeab15d3e9238e83ea261e1f455c8e2625e79974559e69786a9e72911e697896cc60a23699c1c50c0d059488992e59ce487a0a26a7b311267990e8dca54e25a9114e4b586a104bc352225f0d0c33dc4d43390a78d88d8f399c350f43836cb60b3162850ccc31d42c318e21a9748d221ec87c8d43391331acc329cc58e8da187238393b4ccc386853ced2387cc5eea9)
(br 92
(k 9 14 0x89c74539270d23a33e2629d3586a840954352661a088b30d432d10d1ee49cccc329d42a92261ef41839134591f19f13143075384cc0c918a767c4c29e6a378a72b73349c36722276112691d0489a0f3396a4413330e3e85266a949897a670d266a95399f190f34ba062d33340c99bce1a51cf30c353e3aa113379c360e30cad83cd0530d6e664ca5c54a963e4353b12f528cb4ae0e9311d52a0eab1053590755c8c4752f5290311d4daa60e22cab23a6b28646c37b823aff3da5c51dfe87091a454620b233fd2e559bc21e7641c86a1e5e1dc971466f918919c4948a1a09e4879ee5768e6d55a2c99146528a33689310f4ae0e8754b0d8a3147991b499564ecf340c3448cf386c1c24e0a2530d7989eb144a6929ec360e2768759aa4186a98ea0e3ce1e0839d667230c33a90f2f4ec918ea8eca445a761d6828f88711a7522d3b94bce1a6d53850a4c258ad3da5c8392e9b0753cd1a09799bce1a294970c54bccc53d2b4deb35d8ea2c52a5226cab468a526c83a0694a863a2549b56b0c12e89d765614e4ec8b4bc35e60e69b21a975689526486a5c3596686a2e3a6d0ad4992e25d3611b0341c9b2ad1640c4dc1c55c4d32474ad44d0753a459f21)
(k 9 15 0xc324ca721acf0b367a66206cf3e85fccc5fb3d1633d0f538a731d33207290ff9692114e63c4e7231e06cf61a7421de689a0a0a181b0c988c350a4e520ee15a7b24c7fa258ec38f8c353899c1c2bd3225c57c1e669d3dc499474ec83cbdee32c52942659844150749bdc2b4de10e509ac7b126cb30a76664a50541c4ed298686b83bcd4ec720a40c11ca195c1e5227a8720e3db1c4592631c3d9170799a3ead26c638f30c749a472983a853a41c1ec774a90d4d93f50c7483a072f09b9fc141dd3650c8dee43c5ad2f86cfc46c8c4a5474cd3d35923435370753b0c94a0a27c879789327ca520a879d89f91820c8796934438874fa7448cff4b93ead4c89fc15071054f90f3b10e82a0f2f15e20acb3793f2313e4387537932ff9990720e2569382cbc1b5262cd0f3b13f23538829fe7b1fe1b60b3125297a944c91723087358873d8875592f28e919dd170761b1642a9))))
(br 130
(br 96
(k 9 15 0x4e48693962b1c13a6299f3140cb458843d39a3ac4cf4aaf42d45ac668e67c0c40d6253b244f5314492d4f481a74588f6359f6bd4a88917eb11294e676a7868a31394a676a710d948a79c9a445c0d8a2722729d33d46247293253958a549da3e4a49dce61aa724e4b67281b1626911034950d3265240c95252a399e99c950d9c84f9c4a3c0e3228eb109b1f10d4844ea1b399d8a2c8e3ef728e7989f3cccf1173ce3e895ec5420f47266f345c4f9e68b8ab3cd2f1f44933123231ec2ca1c48aac999f6f3266c94e82cce4a924a47d2e83a2e8967cb6629b133136cf9c89cac4cf8683252a9d0b326d7ab112a3cd52cf0bd19279cb6661e72d67819c974dcb63e2669f3cc79c7c4f9e6bd8aa2662136bd079a729b5ec5427d66455371f136cf8c89905b4f896a65e73162bfc435ee2a52918f194e854a730d4659e41c98a52a9086af672f72623de3e4c57b151ef034489d127acb3cf7081a1d3a7b898bcd9ea9099b3cf75e919232ff18e93d663ea34a887cc5192528c86d24a8ca76b24c5190774ac85931f53b0c87a1a4359e43d0d7b93d042a1e1e21de70d0f3878a3aac2461aa790b144ad4e16c9b4388f4c498a42c543556f79d84a90f3cd024cd5d2ecf4798ab878f743e522cc9726e428d1e70d8f84ba3430e52a0c7c2655621d86f70b555b3c7d9322accf9c90d26642c58190f4a4409531513943d66194751214c935460871de8e37c3c909d556c51024a95216d2294862cae4257cc59cb3e5ab9)
(br 100
(k 9 16 0x2d4266a73dc5493ac59ca0425c895389515624e8953c349ea1ab97b8a929c4b9233dabd8a043586f72752aab2bc4491f4aa1aa70876186d4e54e10ea70f691a0ec357b14969032bc4dcb61ab994a445491d49c26cb9458a953d165211687a667bc745cc9c8698a49cf73e9f73f09b29c5794e632ac65a7caea4a7b3e83da458b2310d5a87d42a243598a2461a9723a12eb91f50ab39cac44999624eb909393b2dee0ab29e3e24d1f3ecf49ead4a90cb3e87bd5c8b952539564d9871f32d2a9da283bc745c90f499973d0de32d6a2e49b32d6212e9353ccc43d5232d274eb142c63a4ee1a2c447562b9428ab30d3a23a61a5465b1552f79c8c32e4891225496a61844a4422556b55cbdc5a843b0c8b986ab4aa7430d3a1a491266878da870ee348dac354b165b3105aa6cf706554922a71220a754922654dac61a23210786d9522263655aa9c8f898ad483abd962bc36a0e3f53a7424f31464da8390720f0d4c59659899a97310b598a4aae87b99a3e4f40d36b13e898b0c61a4c23f2761a7430e3e2750d7baacb30b39d8c38fa9c8e88ca62ff1313ba6d3a266ff3691f23f3148ac52a4a48f84f9f43b8774ea6d62ff1273e8f3538a70c2939487b29c938fabc30a4e539551270d94949435ee296ad9ee3ec35689720f2909748a9c83883aad2ef711d43522b15c84f89f24d1d5891f24c49c754e910929dcf66592e2a49759bfc4f9264747d589594755224653246cb1eca5c1c9291729ec3274e93f257230fa7b2970748abc9781dd526d98a462bcad11f8195b919dcf6152932be0ec31074984ce9f0d1747d4b883a9c8b8faaf48ae58b21)
(br 92
(br 144
(k 9 15 0x19640b15310632573f4992e7d0933e831a7e9325e3ead1077b94f4ac7741d8a1759e15ec511f55966cf4a8b116691b151551835a3e86bdc56ac44695a869178fb3d3619f2b15e22e061563db16771d3cc7b88bc7d9e4351f58ab52e1ec8ea5622de6970c34db3c86a564366707499e44350e25d561dd8641c9725635a1c8fa562aa86ca6666f0f68aa0e0d686a2af34ba2c4550795b0d2610743cb41ed161bd2e1bd271d09720e938e88724e1f0d6289b1564dc5c4693643b0c3a92b9688ed3c62cae068b1e60b34f95883cad8611933a0e7986156d6c4b8bf2b10e37a6e669367831495a765d49c74276932e849b3ceb0d03a917334ad3b49ab49da354ea912749a3e26c93095a4d53077b82649b8e90747d5a7f0f357a9c4ad073e87d27f1f56a4e2a29c9595a83aac4355253a2c999e60d62699cad95a4d9eb51ee126f72c4c598893c343bc7c2fcfa56ac44ed2340ceec53d84ecc31f0c2f7079a566f21b3b49ca4b11fe919263d8531ee760a71f5273b95b152e18aaf04dc36664c4c595a4e0e25229f292cd251f31462895b169228f2b81c748388bd863e9892b62cb44a692aa9338fab59e91)
(k 9 14 0x898a3c74ff15087d6d07156498c34721b3942830af43ccf3498a8f729c8a8cb879bc7988b1126155d1c8790f439152d84bc748a96cab90d83c3ce29354d042ce3a48d552cd7a1d50f24e1a524ad0adb3a1ebd8aac42be7a868aba261e59c9dc7c9191f67d548ea3ef70cf48d8624d6b7dc0c2b4bd44a462f60f0fa291347491d54b390343d8b3d0ba37843a249da5d270d9c94728e8948c459f6cf15651cf64ba464ce0e7110787a1e5a910f316c59d1d3358899b3c5e95a2b6a6a534549849c7449ab54f4154856a1a47566a70a72b502cf5a8f30f31e56228c79ad5027d26695849d044b8f2b179af4588975e893548cf24c57c9d072567d95e2d63ea740ab62b192666790d09628d2e67a05ee4cc8ebdc4aeae658a724e770f5889721e892560be4b9363a87bdc8b9f64ad1630b3e5a43cb1234499338fcf4156b187af49d844bdccf2c50a4752643d7b3912e156bd4485590e49cf486a25ee41c5b2ad9e62cb5221273321a4297acf09332e7a86a3af717a2f522174bd40b14468cf5e883a669329e1f451f6618c243d1227a9311e6121e897b92b47499984b190e916788999c6192643a444992337c3d8b2d5492721e891268fa1ea71268f88b23cab96b3c55a2e436c62ac55d2d272a6564eccb11e9d9863a21444aa61ef75a82c9e64ae5a1f4930b145a163b490a38fa5a0b72b11af30fe51c750f4283de3a87a8c8fa9c839f695a4d6a8110a14e5946aa48ba3a26cab25c99aa6564cc5f7987f24c42aac21cc28ba8ca987af62b31))
(br 88
(k 9 13 0x67ce45390e4d95e33e3a33d7aa918a56c54818a321eab5e8a391d67aa5154d893856af68eab11692913b5b3d226f0bf2b4c515a2244ee1b3962c9d222a503455364fd074555e9320e9c855af64e4d879a550d3155f2323a9889f23aa73e8cf8193312a568b365c5c2bd3bb48f27d0cb5ead44395ea91161e68933d6b03a28cf18e4e96a7d1968714eaf2464985a9f4fb18eb3a388716a7d67c0e7248d0313ebd2065ea1c8f9961b4549c47d5ea269b23e29cfaaf13a136b5262fb5e8754e49f2fc43a6cfa146639f47d9a55aff8ac642765fc3498a06952b49187b9d84bcad3b499475254f81b1448d3b8697e4352a23f615691f19f032b6a3a769362c9d2213aaa966ad2669199f0d0da2555225cf728c7723ecf4e93b22a54b2e3a1eeb519ea986cc53624c4ec64276328fa54928455e69348c5f94f478c9f49d84fcce470d27648d0d488fa0f74724c53c8e3ac557867c944f891a774948b14264499e58a929f42cc9b928b317e3bcc5193e867ce53119f194aa742669332e6256ccb62c742fc9b99a3e12a6926d9f0d13a4592626479658992aaa4ccd2514649b2cd24548fb3d3647c40e92c548ab5ff21)
(k 9 13 0x14e67ce430ccb12b3ed86ad498c353d043cccf7f8a761cc42263e67c0c7f95e4e97a568bd14e49ab68213acb13620e9b30d12bd98c547b99e186cf4e89d538cf5985993632cb3579869d8c861ca4cb1032669361996f7021cda266713ab0d36cf049b1d224d95e48c9347c4989347d367161a9e1a10367acc839317b857bcc93538ff4759e4953ac70c74986b578839ac83a4d4e94903435317b8774fc4ecc63e4349fcc4958f33bc7c8c8ab22e570312f41e569367b0d2a1e6a724c92b3c598cf86a6c8f94e49abc24a7b8f9262cc9b67bfc33d2629c931273304dccc3388f2b49b3eaa3dc4db3e1a4ac3ba2a1e67767a6c1deb67b8fb0d5a1231273b868cf1ec9d99e935689d9dd032569da4e3a9113b4989dc94993b849522439dc93358b665bfc27e060f71f40c67a0f2b5acff14683c8cee14ead10d48c1d0320e0d76b67cad26c31fe9da0e20f2529c3da4683b0eb248d07434494f6ad4889dc35552469dd252b8eabd8b21)))))
(br 96
(k 9 15 0x7bc5c28e2e94a6ab5b3c94a9419e6914ea59492f45c5387d29d36cf9cc4c538892a4a114b8f942a79cb0c58917629ee16262c8c62bfe4249c47ca14ee4ea7948a717253aac5398e40ed6c31621133b538a761cbc0dea36293b49d4e05b53cec2054e51becab0de9b7bc5c3d89b58bfe729113b528a591881a76b1315fe17e7fc54b11338ba4628d1b2668abfee28916b2962e26e46a99884d9034554ab118624f214554aa709d9172752b3e3222c4f54e628bd44a4453a629b1276794e7bb0c22443936818989da044ddae6223e9ea9cb113b539424dbdc89b15231727628499a262a2cc3ba6d62ff9ca7c9d9624b53b6281bd72c545642272c5276a714d9889f29e77330fb98c544e676f78b829ed73b0bf5894621d4e24ea755a444ed0e3d86f45c5ae76a755ae48ba76314a755a94448ab285ee53b0e530f18e146a1438fe2671914a50ca59e538c5136cf2ae46e92a75c84852ecf13d9090ea712d6798e4394e8c8b50b928516cf17294a32a790a96764cd292c442a72286ba4eca190a5acf03fc5d462f65e41e7e5051799c54518fe21d422a4a32859e53b0c28d8a21443d0f3b13543a854e235572433b242a167ae490a5a4552d428cf315292522fe931550a9662266b112d8ca722668b4ee42cf31425d72266fb5f899bec7b22c4cd8e4b85cccd0e6b508998fe90c1c9725e99a7e874dc55fef30ff5989cc4d5621c1854a43986a124e49e773d1124a92222693a1c90a95432924e2ad2189c7d4e24e246523cc8726e673b1370324e29c48a7e2625cb326dff1f588a72ac9492945e624c453ca5219da945582da9cab8bc4c538558f72950b0deec9)
(br 100
(br 144
(k 9 14 0x12f3b0569f52ef31272e66679852a2e7640d8729093a1c939d452cee5e4ec759185c9361854b3b7993b20e57c8c9dbce7a276f38f883a851d23a2ac8b4ed4a185726d25e798932bca183a4652a71fe91897a0857c8cf35393b3fc6595f23ae8ff3cd2341ca7122528f33fd233eb2d6a44c4d922529728b0b948891276af276b936a9e5213f2f14e4bbcc9d9e69296aff8f81d56a9b196538a741d36912e44d8a720e9b5a89da9cda4f0cb4398e48d4e83984458f627ca648d4e21d972715a14d7250a5c2bc91a7691538f31ff3d4d86f21d2aa999ac489a3a2ac49e669f21ca79d81ad22a71270da39ced4a9f23614e762672765a1e5e25c9f0b94b8ee8b29e464944b8ad9ed0720e5357ccdfe4bc5695e939233b90e7b050abcf655c1d86c51298983da850320e40ed72961893a9e81a2ccb978559b44f956a514c568534382b516a54fcbc5590ecb0ad458b13e9ee76f7)
(k 9 14 0xc5162f70af628b92547726c7fa773158853d2a50aadee7b0f71e68bc7d564ec4ed0e8f0c3509754e1e71f3de06890c55091f3dd563155e40c7fc7d3345d6245cf323f1b1ef3b53a5c658d612722f1355a263e20ec30d6a50a54fd5b41d0e3fc83b0c83c5cd6af62835cbd0720eb9226a790761a2eab7bcb43792f618872626f22c18e953d899a6e0e1b4c797b0e524c51f4f44a90e21e1f291e659ce54e10ea110e9143d412968d93d87cc46194245cc3488ada1cc33fc8bc4e8230c8b9bc79a1d131fe8bcf6632d0f345d5e2667b619172529d9e67b2768ba5d23396289b29cb315e48b144cd364393148a5453a3a27687988911948fa6695197310ee29d26578af65ca64e1dc59ce45295f290ee65cc61f5d58887116ab0a527e7655c743ec8b5287dc9d0f2f0ab32e6232d4b171563ec8b97a2e47d03262932b4a70873da8652c37baa44ed0e89893a4d3b10eaf9e89e93b3fd121571396d044bc539571344ce63e1370346c4ec9b9993365cc444ce56212f53956b932c83aae96a7612655cf4b165cc5eeb5))
(br 92
(k 9 14 0x2af13a09430f0ab45d2f41d221273b45c61c1e1f2d17e8386115b44e9aaca9e7958a82126589434f79c543cd9e33e5a25f633fc25c8b36ac461c3c8fa5e2832f7f92f4cc2bc934394f41a7bce2b1916a7ba5a314cf266f71eeb58e8cb4ec45deeb522f2d22f1587899842a9c3690a97588a7266975f8a7293175194126687a4c42952a1266cb43c55e7312824b9414488947d3d5392f087a0bfe2a2859e3fc45cff3cd4699821e9e9dbcd1787a156214e1eebd32cde6125e225ee930fe6784392efb4989733cee33c934da8453cf22ac79a5c3ba8ca721e6f4d444a4d0ab10939b90e1273725a81a7624df68714e2e9273792749d6d122668b8cb24df65f10e49a853b4ba465210af716b8bc3c97a763fc43c5e7a0cb9ec5e66113177ba44628859e88ea2e91216668abce633907b61a7626c81acc24e324db3e5e2c4b310f15276cf7f93b41c29cda24d2e32c9383cbc62a3eff16253c8d2244cb594a49b0c8989399b3c4999f3b081bdcfe5393346d3b4989312661a6d9f2f07720697588af5388da5c9b67c8c4b8938a89b1164bced6225c61a6d9eff56881b0c4994a53cec41d6253c8e1e41c12e795893b53cf4938b14b94f3309da9d56619034ed27290a526ccb9d883c0d8640c52ced56f709322d521dc7b1d54224c99a06296768b3c80fcea935ab3e3a12e8b4ec4bc7c5065e9fc542a60e1ac810d6a922d2f330878aad436a2a2bc9d9fe870f635a5e6617c6d10799a1c9745ac4548531ec9b4b9231369ecec285373345897a7e872068b6189321d6acf23e25e932668aa86624bc1375b97a67578e8910c68fa526d0da22c875ab3c4f56aa59da9de721)
(br 88
(k 9 14 0xa593a071d3cc49a46439235787b3cccb52c3c294ad978a579843ad425d4663ab497bcdfe0f2a514a32d5f0f050d3d3f52d4af394c5450897a77595490a23aa94d899a5d15578892069d89dbee4f3f4889b22aaf22a10f1533d6aff8cce4137132959e1a49129676065aa454a4424cc21e59ead52cec45996568cb48c9e5e1314fa6c1f53eaf11628503116cb568a12bc93b2d3ea509dccc81b1692314a72773354a52919187d0da5acfc9714f230cfae92215fae9e519308cf3689b5484990e6140ca95aa948c9521b4a94dcc5e609b7bd2433d4b290f7a48f74cd419c824e7679d0652910f73e8f709352b142854acf458f333c4b99f39999e45799624467a6cde29467a6d1624c49cec9da6caf53aa441e069c89b5484daa66626cab14b3b7b99eb58e87d22c568cfaa9a48f9335f99662a442b68fd06be4fc4bd6e766788aa2ca5a068a9f5e633e3a7928245456936cf3c8ad32d224ed1533d6b39282504f233cda1428b1e6cb27679a6d6b190c526ccb136cf378474f34d92acf4588e9e69b5aaa5ff21)
(k 9 16 0x29c61cb52114a146898f90323b2701ae5f5b619ff3967ad47992f13f239385f96b51c3c28d5b2314e41cc756a732f23e41ca706ba5b1e5ef361861a8c5692f14b4b21de6c71e643ad4a09865a9f6930fb569e6cf7fc5479879b1d4a262a0c55fe28cc705d50a1c6387751c7d862d4adb0c285872925e798f33ed417fc552612923e97bce2ac3538798a356a043ecb57f8979e72d4fc8eccc2065f3961a848e852b1cc379cc59e45493a77290f33fd3b254cb998dec7065bfe2ab514d4bd1d9990394b0c14b3b6392f13652ced6a5ad2f1424be071d61bdc49a4621e767984d9e69da4d8e23ef324679d2c919268fa6d86a70911d50f6184eccb4fa94c3978a5116c31863aa7694a46461227b21c9f0d63d9966f30dfe15e7b0a13d9069f0cb999bc27d4a8b13b49a9c41d5e819231ed0750b0e3ac515b26d867f89b137234f894b0c48d869b5689b16aff0f64592d47c21e7ea14db0de629c61a545396a61a4c48e9226d4281a768b8eb3e42a9))))))))))
(br 123
(br 97
(br 128
(br 129
(k 8 12 0x8b2966b20e8a922223154e9112973560a6c8a9212b2c1243074466eab20e4752290a2abf0bdcdd3613315658658d6265162e4994dc569619f4b49c60a0e224b98acde22112cb2ac659371541e3ab520e659373d98e23b4d1373dc853a4bc45b2d075a894d2cab60b240f68ed353a23b69049c768acf5a91f8a84e63e93ca419d369ca4f2f60bec27b2128c7b558304f6565472728ad4d46ab16b4b3584c97b1531c1431d9085ea8e2a9111a22b4950a740ced74694950b04ac81e63b49289565e851d64aec75320febda5ad5365242f5475d3053901e69a5ea74c14d8c73d8639ed6e51c55f723)
(br 125
(k 9 16 0x11f22e8f91f4bd173991d93a8c88a3e9891f4d5054f64623ead4358f390cb5283445994b2c648575133194c4452e521ec5b64c7cc2263110a7889971714f2f14b10f53244a744c7ce623e892964e22247d113d94e892b682a2e0f653a26233109128cc750c8e729d07f5299e22e2463a2263f45308197174751f328934897a8907719d7b2306765942a593ad431e520c794a6e97c4429cb651c7c14f118b92f8f9ce8a44487ca517094a9cf71f29a86a8a19ca71e8772f4524bd446d2a2a9ce72fa588ba1aa10fa4e91a2760a23429cb6952767a14e51cbe1b11117a287b29cb7a6c7e7229c86a8494c7c39886d252951af64ec126e939694e4659e4da49d1748d2226b118791f26aa49a244c4426482a2556cb3f84d55a539ec448d31124c44af44889cc453587a848fa1e12236a1e2ecb3991132c88a9c4c92747512bd1365697ea11023cadcb61120db315cc449311151d3544932cb13a9b88720c9bb18cb26a98a6f11a599c4dd315c8cb50d6b4c89aa1c9326d124dc50c9c8ba2325143353c96d6a16e5b1365934491a8426e2e0675ad6646bd09b8ba6e1e4894f8a51f450a74b26884de92895ec45822449b8ad439568909d0fd1214b4b4d9a24d5395696f1f1224c8ab2d512bd23e19e6e20c9b91a858e0db2726f1f28e8f86d5266f1105e9436b938a12222e5262e57a50dae6f1d29e29f1147cbdb1836cc45d5324494335ad96117a50902528a7cc622591a24497a6594335a1c5c2e4d1a08ad9c9639b8591b50545e222751d205421822fd325c934d15ec8d4715)
(br 145
(k 9 14 0x17b812945593da598415e912f54b3591128516262b935d57270e65347b26eba2f4a14449b1675dcfe5a8d11a29f1a2a72dd0c538d1359372f0648f2f5137311e8c27ba593d27b0513d829ec50aae4ec1022cab1e50750e4eaf0a139d252214d308a1142618e8c52854393abc4c83c9335b39bd4f7210956086b26cd728455936c15e85ea249b222ab12b050594da853a52c24450b048f9ea9d3d8ad51aae523d44889f28c9b6081ad3e4daf4a74ea35a214d60c7c12ac12b60b110c756a846294222c7b56abc1a26b2ac9b4882b49b3463e88d65273da745b47b608559ed3af53cce42d53e41420ad7449a26b5189f274c72d696282a5ad41fc6f204379b6b6a34d8448da4fa8d5622ca4c142e4a329516304a34db3c9b82e4b27f079ada7d46ab8889117e990ab7c8bf4ca943157e0f74b2968b569e4d1578912345c9362d512d70b92fcd62fcf622556274b5305364d3457a23a8b0f645956890a355afc2f4f65591d13255d6516ad0ce4452f5a98e0f3114e94951a6d4315)
(k 9 13 0x43e42a51424ca0b1519e3692f0da3ca43271be2a1f3210fe37c561ea323e8ba4217a8902ea1c7f2dd1315829310b78bc561e9d0992b5f22bd4a4c482c84c217b0517a8bd2e4e22d63122509324496c568831bd13050871bd163f8792655f4b1174c48bcd521458ad225473fc3e2ab51294754208e9eeba6149cc76486d14d8fabc41d4256b1e0a0ad509293e55f4b0af828af32d7f2714982c8409b51c35f221a5e90d8f8af65be61e15e5ebe60b3948929474bf07c9ee7220f2965c3c8f99626f1d3d88b32c32e3a7b90b2447cf65251f4887349e421ec2855a4dbe4899cc153a4a47a8538f5509ee970f1293d8af10d94a9e96c90835383796e950f5b5a9c449eaa13d9211a31f27293dac3463f4b3584ebd4bd4dc15822944db046595af916b9b97e28a35c7e963e47ca634b659847c85fabc83ab6a1458a12bc44c7c5faf4d622e82afd4b65c9d6b33))))
(br 124
(br 133
(k 8 14 0x2862a9d1470cf2ae22ad92a62b53240d14ea867214298d741e5433954850b5c43543399486732c50d14244c750b5e2b3709d35cad50856ad45195aa14c9390a19c95aa341d5607f8ad1c50ce4d70a19c831546a1a3d157b2313d92a429892927ea1c855a24a4f4ada1a1a9121ac12922f49d92a1aa1197319c89ccc498c8ca1a632164891a2a90a7450b05af0513544521629a208aa736d68ca66e15e5eb051128a444af32e9f219e8a14444895d5496acb98c3c3252a24b110d691448b55c94949542224b93449ba9213a1dceb474e64aa1067957119fc36b22b4a1a840a691568ad508bd252a568a7450a1a9eaa5ae2e44ea2426d6a41c894e94d549344e8c92ac4aa0d523260e5fcfc6ba8e8b90755a942fc679bd222458e4eb46632d)
(br 145
(k 9 16 0x2d4344c541adc4b60e4e4d7224911d62a16a50c55074c8a2a2a96a4496a8450972b50854453a2bca99ea5ac98b85ad1488a0e68cb42457e28d420a148a8da3155e93916a609344a98a509e4d182850a7c64d0c28a9f8a89d2d62e9489f82ade966b0ad20cbf20ac92855e43c87ca44a943055b9071392b52d1d543150c150a648a9224b51550af43049a688569e46bb45462b4acb256f05ad9ec41cd19890a2fcad344c557a22274ad28b0750882a2331284326267b25a2b4d157a22b71056491187d0e9641c4e5431520e2862a9913a5a92d509154b55a2229d145486233d4b593170c52b4a19cc16b68b0a1608ad5a85bc5d074145ec453a13a96a846bc150a2630520a304d792a85520bf2d57a889f42b56b1f1a2d70c73049da497f4464a244f62d4c7244ad15a9d5b92524a9113b392b4d751a862a9b25aa2a722bd062d4ee324d708bada973909d6bc145698a508c76bc550f29643cad25aa2b24d7a9848cf50f35c9eb244eab4af113d9311e437a449887750835a7d8b3943c224b63bb5c9087f316221dd42ad5185265ac943e0eab)
(k 9 15 0x4552d12156c14bf05f5f8793f8df0f20a45d924e53d4b458e7b214c61ea91124851556a2e4b50d1133187ad44965a4b5255a86b32d92262b5089989319e93196996c98b894a444a672a9272c14b41ac7b32d5249d82c91161228941d7249d5a4d996b58683588941cd145883aa5369f02b6659cca98fd665a2a52790ab498a2e2a45e906913044996eb5a84cb86ce445d1647d213d931484449a31735898aa596c982898a7420da2c111f4b5a2989ec286ca28483a0e5a8b08527a915788bcf50d08996abb3154844cc56acb87ccc315463143d93f51c367231c8a9153ea8dae22cb922a9b1722dd434b12550a22ad5a857c84b54542b532508a1455221434717a50c553a495315ad2d7e182549ec8b0c13d92145aac9984ecc68a0af2ad0a54cf6435f10d609350a14453b31a284889186c7c4f553319cd2d9214298a74c12bc2853a2b4a1548d12855e23f35143151830db59ec9896b498c522ad15784edb5310bf3d9470d50a2c86942908a32b53d8f94b98aae1f13)))
(br 136
(br 84
(br 125
(k 8 16 0x8693b690bd234896b93164d749e8195228986ce44f844942bd48844a3444af5af15296638a5c36d216b630c76094a98d2c8fa4a276630fae93d07f31d12306530d9c89b10a639cc98d2e5a1973d07f6593a1fc439cc6726cc44693aa114f96843cc53ad110e94887acab62a8326219f3f1133913944cc4326ba2db4f10e67d66732986887d2c2ef319f95929531a5d764a4dc35c9b868b0cfd5a26d726892544d6468843cfd4b5693f50daf131295857235d0f68844a4494ab49490ed786d3ca79366893a1569144cc65a50d470ab9fa533113e6b87f2261e48ae425a694c4d741b444a56e286a3d664aad8a9b4a0a7a585599290514687cf467c3672122428cf44e969f10f39a1c488fe3d9124394f42a8e5ac526e3f8449967f1dc4d98e3b9ee8e112a34f827e6e9ec557a22747122498f73725a9ccbd9f1d)
(k 9 14 0x19f2d0cf1263f91641c555b050cf569ae41ad41dd1657a62c91178aa630f045d1683968910d6c724ab512986a7a1ac7b96b26961dc8720e8b4b4324f74b55c4c4592f28496a4ab525296b269622c456966b1429b22acb9b84b63a892543fae428d075c93665c3441d0e435154b4ae4f9924552d8ea844dd3e4b592c555c0c19ead928839886094a98ca59219e89a62a1324ac89b52d0e8310d4c67e49531a3aae5a435254749e9298683f8ba22caeab8ece40d6915088b6ba620fe2baaca18ec54a1a8e8e88733c839226baaeb32d9b8f52962f68725041a1e8650dae2ad8b3d16a4694b4185332d5652d3d94cc61f0b0f54692264851a859e244c91a29f828b51ea8d146a15e8f527c94a0a832445cad49ea52829eac9a593d4c4c9106a12caae835eea3faca34cf142574d73d51abd858ad96f0508d5698a29d42bd3d84a95ac91726894356a345687b57a8438992324ee2751244d5a485eb170ad3d696adc145a91d50b3d1620d1f4c48297ab519e4e8bd33d022f50719d3e4a4f6a14d8b52441de622bb1da49ea4927f2543c9094796c1c224d60d6c53f89f35ceea318e4764a7a8c74a8929eaaf508b4ac32115e830fec9629ed5723))
(br 96
(k 9 15 0x14628672ab0a1224b95ad2c5584e9227d0b68916e951129a9ea86a8696c9089a849f1ec5a89127d42649ae9616b4b09f35d6a56543374d8b91493da0e4f90d64a85570313e29c8297a9fa18a71a2835b87aa7a68c145a91a2929f50af44f53e6797a33cbda385e922a19c89ec15934b358d14f456d6f05142bd3d92933c2f54227b052f6c69119e2257a9f1ea9889f27a8ba0ab7468bd50ce467850d257ad74d8879928920e51cf69b08d4fa1eb92422c89f5ea8557231724d9065151505e929869ac5e99c8350ce450b5e6e11a14e44c9556494bd50a4455a0c2f536d7918a5a9c4891220cc750aad92284890f24688d5e9567f156495314f4acd0cb64c45729a1c5393a558d194a0e1f0b2523689ca75292e45397a284a739a2427d1a234a7a744d912bd50c56921394da7439a2444c14204fb150b1d154b455376d0894f85594e896488935e2b5d9889f1465e8a14ec545091a4e8a387906292bd4fd15a229c6b9dc25347a5a0620ca39376b9f62a9b0a7a2a065245ed662a2069faea264a082d2d5d44cc429d926bca414e51cbd12297131474f94ce61a4a48796a890b74ab242dd2a244b54d95c5183ca7da21129f16ad706744915928895ba453613e48994c953d24529561934543d4e14e6892a5b5ba0e7afb)
(br 100
(k 9 15 0x62a528d28462a44499424690b40ca124e81b15223150a2b4a110a48b165b07129344c526f0d10b3d908ad34445d22c596a940c244ab4f2044cb662ab12d68a9435a3a2265aa14292d25496a3aa112a53907508a72ac5290355cb5130d48b1c18473a292d0da3ed07459f8458f745486462fc40d229ca250711d9f91d8385b2ac8b20a7b91ab69241c1ee461ce0e950bf0ab8592f7d859919cc91906b89868a22c4faacb729e72899e9492473d27a9188720ab713e3faad133915350c44d2e2645caba794f9e8951b51d2074fb0881d3ca797748e9713bccb48b87f558bf0ad8fe6a89528ab9fa474562852cf43d9230e681c1eda14b899ad4b2d0f63eeee45eb61ecfb9f9171ee4745688953146292b3d0a12f94abf1162dc3daad0a1570b48cfb39a245294ed114244841d8eab2dd2a68cb44aa9e196730fe63aac39a9d1268ce6629d0a53e8ab44849916a50fb312259627a8b2ac9ea7d7248c55c1caba255ab5)
(br 92
(k 8 13 0x4f41b6532d528949fe461b5127928a5398a2acda1f7052ac1b4e681d1481cb5129117a25a7f55855a252225a98c2c96abafb87905036a1e5afb24643aadae8508b91858d595b4ff0b0fecb878bd23a6526d4248d0b43c3cc757e0a28795a7f2469f18a36a1d5647443b5c359129117a27cbda4a3a790871122250e40ce45ba44ca1ac7f3c9b5f715246839454b46bc349a22e55c8c8b90f35d56a541c4b5238190a11691a5b3e7a244569ae8b21e2adae48a14568a36b88b48c0d1215c98c7443d1d35e7b2122e67a046b845aae3a1ae8b56d2467a1e2adae1176123e7da6d3e22c9b569b62ab5)
(br 104
(k 8 11 0x2b444afc4398aa115a14f0f469b4225f6216575f729879ae284fb9ca148a8bd1159ba46ada4915369e406942c8d2a52842c3d7e2b53925a85508254ad2f4c32308b27d5a1f4ad50c54f2af0a7879ae528448f32d50820df650c543eca1679e55ac706753835af53e1ec9b87b91ce433c873c8cf1ee6e91ab54221652d96a51169f5f80b6891e62a5157a9f1453cab428acf50ce5f61ec8b22acb08d949154c50f0b07f8a94a4e49eca68a0f68998bee1e9d)
(br 90
(k 7 10 0x22a872430543490a1a52d06cf13a35c40ab62b4922a67883a7441d7b1592815a8724c8367a7435c9f5e95a33e3b15a49e4818bd10e5ecd62a4c6ba204318cebd1230dac8ad10a81a4435cad3cd746b8633c8bd17a6348c56924d4bd15a41c343599645c9c4391d3186735d7b1521a5e9ae56c0ed289)
(k 9 14 0x14919f1d156678f54c61e07b44a627a8ab62ce5ae852521f62fcd72913986a5a8e98434891ab672c53d8ad21e7d9571d26e29c777dc342474956a3b450ee9aa1b2d44885cdd2323a1ec8762cb59e91102244c633c81569595e885cc63a0632f69e56ce44dd392c8879aa258a35c19e3a6b8cf569e43189b98cfa18e3a10e3dcdd2322d5a26e7da1c48cf6bf5ea4693150f22b50f948244f6ab294969e44895b29918308f294c843c9032b6532d8394914955c74694a413e7d359e427c94a2cc2ad8aabc136cf56844c965a4a52d2462ad1267ce50a41c33e72612469c97a19f4556a1a20f0d96ca48e8fb86925116ad2f68a4d439a070d2f65a894889106b26c8942e620d691a4a344dd233ee931d06b48af419d063988b20cc2ad8ab1c639075789b24707057818a71f6632f62a89137112fb48e8a19e791f691ca4a4a4abd8a9251e52996d1d222d7153ec55c8c5e87b558fb3d59e790bd9195b33d6906398a6f157d89a98c812f65a898e927206829f73f07940b3d070b240c8c3488b1e5299a9032d10e18e89459023ec8127e24652731e4b3150ab9191533d231ecd248d1510e41936cf1ecf3215687b41c91a2a839ea7920e29e5952e2a2fd0798ca44d4e6428f5296aecc485296859967d9ce8a5a42bb695c68a50eb325094d749ada5f7318aa261e1eccf52442e7f31045a4445a476da482450f5ea1cb762a247d84f918fb48cab98a6cb6845c550515723a4ab487a260f695164bd91bd6729d)))))))
(br 122
(k 9 14 0x4e4a11355086b214cb314a1a0840943239c8a0aaca52b42173120f294e5428563b2491a1e27cd72170f1123254ac72724e50f3c8294d6629428564abe5a4a52d252bf17e5793e6b80cea12d9471314e51c2e73231239cc3d3ad11ae14acb48e1e10f4e5163dc8d5e43d05638bf14e3dc8d0f4e90f12945d7e4f54155a945594f235cc849192350841eae2b4cb3db2481a1683a46a19490f19682a528bccc22e1f2311d4b70653c2e620a1c8e1f312164f891c2dae31c6d31485cc4b4835c2cfe6385b9ac35c2cdb296492332d0b87cb464a46147238992d252c914653c8e161172387ce5a241d0308b26e0e2271d3d9572d11655a2f0f079284834996b37a06a1c14469364e4ad2850f2870527a9c889b14a1a3a1eab3dc8e42a904e97b3985828e262f617394c44ec86462730b20e41e420f651c4e7323559394c49ca627b13191aac688f210665286630b8790f2b220d6e28ad191cc46b84d868d74ec84859334345ae669d9094335ca11ae50a6c2257a7991ce60a4bc4be1b390a9534a5918a785cc592c1)
(br 130
(br 100
(k 8 14 0x54cb46383455f2d4883ee92a14e891855d260ea11f648d0796b455225429d2240d124a94f50c3583290c59185bc0d1215263cfc244c7a4c8d42094a452750c3583392461ed235689119650d23308919ee4e9d6289390b4315ac72b2a6aa5a218b0b1ed071422a54e4895b3dc8e92216a910350d527b0b5292acaa42be9e9185c1c48b061b21036a9d2220eab42889284508895246d628ab2dd2b2d1964b55732d2a32d8a508854b55716ecb44ce465a4f214e91f13aa160849916558914fae44c93acb5a90b4a4254c52852d8591f7dcfc4f4c596b455331)
(k 9 16 0x4ea6c4893f98a54b1a3a48c476173f9890f20e8d2764aa113f858a721633e52a1a790b21ecb838a120c5199e6f0b1a4483978ab9fc2d034dc34488ab5243b9be3a1e4474f25d0cb8389fc2cee6faca46c5094d3d494889fa9b0d247498e8cf05091c286d66f20cf647ca14d9070de4db3d973309ba4c8c4367ea1c2eb2ad0b74884aa925ea46460ad47523492f62a2843ed152d0b71ae5f968652267285042cfa91a4c56624fd2317e918ad8a97e420de5bc750f23a10b37a4d234591f8790b3ed6e9123a87a8415b632471da4837c2c8eb3e1b2116e4e465c3cde476520de9b27287a3a96c2cfb9fcc5521424f454a1a448ad6422b0b3ee7e931232326640d0b8a86f216938386f26632e875924d9e292a1c5647215aae426c4ea86b25c86bae61a4344497229ca13793d91b5e524844e8b786a847d89b2c6fb5b94b516471f9893d24b031ae92af45b899af4afa28bd92a629509d92a840d66bc0e7ab90bd11303378af40d6f0d9cb0448e8a27a5ed262a9092d48441aa421662acb04484d64dc8c247498a91554982fb4f91f4a4679225489110baca46a96290733d23246a994cb42448b9194349c2ddf74f94c548a862a4515858612871565c855a4549495798b0460ad6919ec9694391a2c948c1aca630b0a1c55465055908b5bcc552cb87828526fb1498aa432322a247212931556b1c4a4a72e4de14703ac85ea9ca34c52191b05aed1))
(k 9 15 0x13635d96b514f5666e26ccba3913558a322c7b87ca45591340d6a87c742ad226bc2c55942217319686144c43cde9112287a844d9565f943318a8a540d0b1038ea16bf22aa19080e62729fd3d466fa08891124d9966f98bec22b6b1aea541e8228d070fe41d2287b2e6240d0b90aac26e2a12f9bc859e4cc96c2c85a3b212668eca4659170f83a85521228920f154b46b91d35d4acb26641e06283331964dc0e5e85c856ab90ab94a1650c42e87210a3c0e5242e43071078190b20f03908a71ec40d56899cb1d2242c7b1f6968b0a9465c1d22245034cca7ab30750ca427f1d3d8af47ca1a5f2d21e99a5acb52a0f4118e10f39bed0b4989fa535d5090b9688d2167513445e5aa50ff2965cc46587b89a062067b226ab11a4a94a4ce0ecb94852a0ecb978832ae17215490335c3ba0ecb25a4f5973125e85c856ac90a59ac9b20e52107398589cc2c0f7474e450a8e27415590b2162251598a6c4fae448616d75a823e50c4cf62855729878a109b29ca32de2e2265e45d2f50a07390a114650d1ca514281add22106a1878a728ca56bca5f640c4fb5c2872942d5e43d4b8fa9c858c21338b9cd1225e5b9ac44ad67b2ac358e641c2c5396e2dd8efb94a8592c1))))))
(br 101
(br 90
(br 124
(k 8 12 0x24452da32b12f0119225ca949824e5b2b43cc21f422e7d87d744acc218c9320cab26cb51208730db50d80880d1444d741564d4492b9288318c8724da32d43676a51222568726695add424ad3308aa0e5699adda24ac8bcce0220212e751850e831426886186a02639dabc23c9722e479366f15a47b3c879990d257450ab64cb423e57151174551f433190121e80cc5462425762287d142bb0190c1440461a090f98c344ad0f1d4ba21f6d19287cc49a5693b86cb49ba5646c56cbd2d0fb2ba7c5526b9)
(br 128
(k 8 13 0x8b90b3d27a9ab5c28d0e55c9c42855a8cc31d16e2dca64bc4857317519214444850d5ccbc5cc5c5596f1db4a5c1571d449174451d5c9172ac15e638b9575b64a4243492c442673d9d86125e8a21a9e98e4f1712655a060ce931269740d722569daad931db4a945f93635ca5a6eae2244498d222969b1365c84bc5d1db4917aea251e2228bae4c927a8e9174757264da52152cc44b9055b93124b3b475061215ca3a9711db48b982c9d260c955c76070705cc76064be3609395921a1ae60a40c6ba0e96cf136498af33c93508ab33d17488b71471714633ca549c9c97b5cf222ea50c63ed2652c9c52a068285b98c93295f71d35d120c6a51362972f52cc48ba0a18c93295f71d4c90d41431d2c1f68751c5c4c5413695331aac318458c72f81b3c4ae0a4863a97a4d7315)
(k 9 14 0x4747523a45e1e4cdae48cf4879af15050527634895a6b8a3cec6794ad785849cec9dae4498935299e2ac932dccf295533d1038399e19ea952ac63b210b14b54a839ae4cd035763a2666f42c83ac6420a558d842c54b070714b95229493ab88f18c9348cf662c9093879ae42ccf23a63102a310f95a2a6786144a4d1e112d71564992eb964892a1aaf2622069b86c7467b5c5590d58926a904babcd756b240de499352e2664ae1693838970ad95a4d9e15643d1c6f07995a16938aae64212149aa515266454a949cac22aad4396e25d92af08aab4c9438972b59e28298c7c56c845255b1549ae5a30506bd264a5655d86867c95314344546bb3cc7495090f15ead6890315a68c5450a9414949a850d4895b2710b2ae2a292a167b5cf213b87a944ba2a8191540d4b1d04963a56da66a22a81c769224d030ab31927275ea446795d456929ea62d74486788920d56225271d0ab8ea6c25b3b418225064b55d49cc61e0ab419c4898ea941c49ea255640c9ba8d9ed7549270d756a1a68a5c24e4e206ab24e3b070612c43193b49cf61a04ba0e768712d9da4da2a5044a164f528896b8750c67d24e4ba2523316490b09b2944da24c651a0687091988894c54681aac112c92bb1d2466225b0b83a4c475272973d15a6b9232d8189125a8da4ead2367dc7526cf06d24445ab485b5d0e23c876787f23c819b454e3a6b98d562a49143c5489b9d5a2ad1563ed9f1d49c557311)))
(br 84
(br 122
(k 7 10 0x88c944892f2529daad179092f45da32d0518b741cc51768852cec4f55da1c5e42093aececa1c9410639a356ed127a98c5e230f12545e2226c629bd3114799c1e422628325298a432b24298c3da30506d11799a1e36a3cd19890753c5293383a4462a0a11f3385837a3e2f3126242d0794b465a12288a5c47cc41ee2285b4672c9)
(k 9 14 0x12f37d044b6173306f87c5cfb156263338786f41d421bcaba09f64555d504454cf6bbec83c3d632909d9372949856a6d9e126d79690b25b3b28f2511b8ea774155845cee1f2109945d298e9278392923e624ec55c744cc2c9da3b17578b12660c2ab20f2d9dd040459758b3daecc485926206858779da65572152893242a09f6ab6bb24378a11620df3367c36421bd293466210620d5621b4d2b51d5bc8431462c869a4860ec921e5bb455e45486c1c37aac87adc28cde5b9264ce0e0cf3367a849484d86f95ccc8b837a26670f47cc45b84ae0e4ba2d26455071298e95a973794340c459369b92e4acad37ccd9f2119e0e72b2b50f5b899a432b0cf25697909498aab526d15cc1496a1e5595e23a87aad4a22a87a4ccf2adae1ae90922ab25a87c2ca6192879567320c4159ea38b88d8b935ca59da4c2e60a64898d0e1eb71424bb3d1620c25c831b52d5babc16e8d28c8387992a5067ab60a0e6b787ae5a224c5b99e37051a255667a3c2ae1e4b5632ba96c3d06648638c587cb6764ec5b98eab33e3aa511e3f96e4c45e90b4de3b154983991d499fc1cc938aa5a9167ae49c8bd968a1c2e2a0eea52729e94731e5a8925d155590324d9ed77dc44878f624b1118ac9558ab21b0f21a62b254a33c4860a87a4cab0d621e972ad8a4552d50d3d7212d95847cb5224b45b9275d87ae42ae5a27a2ad8a44d74499172ad132d878c564a96622670d0a197a56679571510d2b5324ed570f1259981be63331572596898a64536626f87c2daef9))
(br 78
(k 9 13 0x87c8445d0b5f89cc2e1ed11ae2b69219ed7928166729b35e6226499c1c3cb3dea41c3e95b152627aade52045ec3215693345d2162abc126ad2acb19c84bd3e42d707daadaf3164c1421e7d558f54c57e475f64953120e67bd60a45487c1cad17e8287d87bd4f249449ab4ab15649526bf2729b0fa4585b91f4de931516e56ce5f71d0c60c681c1e4a0c7158babd421453dabcfb12667afc57ce410e3dabd427dab42fd4a57c3da2156838319f5173ee629120e8b9071eda2af0ab448fb45d8a07b57cb44393b498f74568a95931108a94b1755852cec6ba229daac576764ce52b7031d0e2a13b31da54a5a5eb178789135c448228b3295a4f2a50ab2de3a18d1d0d1b4a962f157d883a4cb70af4395641c974984cd0f39a256f2b13345d2ebd06bac5265588eccd6e7b1265b9164c8b78b9f715828344f6af0fa4ed0f999f614b9598e2e10f3b4bd1768a942fcd749857c165657d6927655a94d7474a1a67053dc859301)
(br 87
(k 9 16 0x20f290c2648ab45d2e54c55c0e0f110da5f8ab21455a2e9787c04324c61851a43cc99ebe4809a21a26d0b7809a30f21622ec98691788a0268a452e204d121aa1324495014f50d5583e95b014f50d8790d34592917cce4838c52b4a1107296824cd1748c3445d2245e82f56494d41c82a2e29616f568830a950715ac92e4d122e91888b92842952a56875509e42961a2952a509726110a4ccd628cea10f42d175ccf45f9432508327b339dc34c29111b43c4acc317a286498c7b06150a1e76d17ccb440d6264933157034c91120231593050c981aac1013098b053c82b5928b94adc3e9330b20a88992414c980c5c3260a88a2e15b110c3055bb452e17f0d1623d50d9485698486ac4f31122f0127a689034ed0b8684caad1780b254a40c40e8eb713382c2e0e29f0b0792158b3b12b5b90149420cfb3d28264a0a879d90524a8385d8c8ba16a325a4060a20b014f593337cc842e48ea66062e45086d5cc44f9a9888a8482ac495be445ae48784bae60ad15b8f943d0509b96428e6ef95092943d632510f909f29917ed185887d0ca315a808da9092251c9ca08a6a6a4d623438784695aa10d1404fab128651ae60b454762f15)
(k 9 14 0x43c4b99ea087325e1e2e5f7111560977ac5e1e172870daab7dc0445d0b5f855ae61ef91625e90f43445e1e4bd177dc042f52e98c15723e4868ab33e227ccdc8b8f985c3c0ad4350f2f45e0225d3188bed233912e4354a1230b089a3c166221eb93d5a235c4492e4959e91087ad9173ee62b98888791722e68c2d22b935df32d105589055c858973056889934481a2231496a0a939790543e162ac613162eb94b86ba168bae43162e85c3c42d1750572ab101999564062e85afd4a122bf28624662b918a49956d77c8489a3111f32d1a21ae6d215630567c8442c68a957e26d624049b9565f880c5df691938bd1568288f7dac42369155a0a7dc063a1f69333cab10597905679562ac6d7dac5ae20a68afd0f1313448a21b2947531878d79bbec688a7a1c489ae49cdd42314486029382cbc53e8e27280a3b418d8bd2226d7daac4757e25c8f5591d13187d0ca2a621169efb3792d20256c149c931809274c68efb43c5c53cfb49a221568797f170bf1be0a87d3c88a62fb2c92d43cfb3690f68c2d73151a2142d77c8f9434589015293b18aad7cb5cf590814ad7869057ac8443dead1133828d73d67301055c3d4a25a90aadaef94285f93b87c845f90f909a2f529681a42968bf4588187340e5aa57dc445f9f65151d55c046895a868bf25aab988ad2adaef94885596e85a8486a5687a02a505ba45f63eca55885bbee031d09342cab509052acfb58b5e2ac7)))))
(br 85
(br 124
(k 9 15 0x4c50d1224c58ea518aaf25ab912ba0a4a988a54849aa4a98a748ba762461ac15f99e26286afc3057ea514160ae45c98a86abea67317226c4b56ab96789a9369d14e508a7ce536c716a8092296b3e764b450d24529730116b0d16a96cc6a693142629494dd720e6bf98858e829bafe4ea305bc16c643cc918f3b5287d2550d146a109ba8e1e41992c55784ad318b90fa7adc8a9525aa4c4c62ea35c8969ec495528f6bc2c5e850d25314f62e40427a44b512250afc9ca02c74d92546c0fb250e6c59d942c128c83a4a20f0f40662c723e96add4a09150c544692b4f4fac110f122c1a2add724f55d4852d2725098ac71018bc9c478c13e9254a888a0e7d1928f5c87d1394ae9317063985224ac95afe2a2567d608c72dd3b255089ba0f4127a95c5c4e89593e8d60c958b455795d25b414942728ac95222429d62992575410ad48c958e7b22a4ca4a2652554a3c1153eb16821dcc592a8daf23256285228a850cad824c56a2425a85098b4b609532b0a15b8915e89131e1a0a6c71f45babd8b3924222d52638c551b5e822968acac5683e95e832b48ba4a915bce418a9d2d98e5052551b5e4635c9d2bc15e7d9ea1a9121ac71113145ba85314ed14a687b2bc6ba2e7b211354e87d2461ac12d5920af1f5824e450cd5418a93590b14456824ee42315833d2725053d277398f85ba44a7c542e68250aa453b06530d13b6394513b449435d4e85b98f5d54842a24b95acc61f13)
(br 128
(br 129
(k 7 11 0xc733c92a827dd149bc84929f6c1060ced5e1f7295c9412d64f110294db253ed82908b95a86b3eca096a7dcf64e2dc36851d74bd1b64ac11323cc85eb230a57d83590750afc35a0ec72e41fc95a9e6b6399efb488991235f98f4116e518b5cd52b63bee2a4ed2390857e0e1234ecc62ca256e9b2ba7dae56b1d)
(k 9 15 0x2d44a5ea8eb1c4756ad714a11222542bf13b3168ac94e9171175fb25827307aa158e3253a13b3133c1728b9bc5426d125cad6220cf9bc8413657d7e6f1514a5697245536b58ea4ca985ad4e224c62e9b85c9af392d42e6a654e3a224bf8bc5682a3115528b55c9ae18ea10b7888c750a94b935e3611d63d8d062dc67ad5262a652c6cd72728ab1c5c8f61425ec5d118db04e62745f96e2de2b1d0bf4896a2fe2a60a9498a4e2734f5bae4938b98ab5d46fb0d73d61e282315f6d73d5461461b5322f51250b5d8e4f4cf1eab71ea6baf42f5aec748892af421e82a4a7b6bb1c4898e578a1225eab74e88ed2431d32649721927b4e8c92e43da646d1ea9d318508faaf2e44eb5e522849dae4f515e18a4da7a7b6b850afcc57aa64f35d13b27af58d84f5233b3d56e244a4bd5471790852522b704d5497da457e2228f97b415ca8c23e50a64e647cfb2249928536c71722e6822fd32af05eae47d942915f87927aa0ae49957c9c2858a274a113a911f6a0a258e26ca11254d91e9114163a257a1f6a35cb5e2a16e47c5c5a6ba9cc9445e42a5042d36421b45bc86bab90a6cee4229b215757224b4b4e4928fe214da63d745767650c85373117a524af2f67a7d88aa7ab9aec9c2dd4e08f88d2423ebb314d451a6247cf43e9313697b4d8b87914bb49cc3c8a11e47b3992bd582484bd49ca52bc448859887910a8aa256e9b1314f6ba2375d9dae493921428bd3b92e4452523a9282da24b9326235d1722f51144c551e4444863aaea7ab9519374eca089ba269315494528773c9494855d54cc73d8db5d6b23))
(br 136
(br 125
(k 8 15 0x28f230832458246d8e0c6915bd8c96a2a1b448c3439a625960863c3c833155230486b1d92a5192315520a9458ad226073b0a55088353c41a073b246734495ac707391a5a8aafc358c6418a4c0e7640e9e39b3d2246ccf2dcb5031d7e46246635bb1c14d8ea94dc744889cb3cfe16a54922cf122c1818b72a4b54589ca44a516f0309cb3e9f1b63843a84968b79ca44a90a940e8e9cb05471305348a1e2459e4542c8db4513e3f8db5d1230d6084594c8f11b23e3a855a89ca8f130d74f21c96a2a60afd46b9044a86721b4a18a8891b5234b42c89ca933721cdb155c80f69558942434ad4894925b311230d44ce4518a350c558e12e2e52287898a258e5309736a1e8f0429cea691c6c21a894389194d7248d8aa35484489e48d2e4594c48d15b19168f031a5ea71b25a8aa8d6ad7)
(br 137
(k 8 13 0x1e4c9103908b93265b0722e9289ca3ab93251723117908b912350973211ea2258a2b68948d7339a08d722c1ae6d23a6ba1516b996a8c1aea5458a51aea7429215893148c3d673414b5224e52d29d92c717e678ad3c82bb25a395d4863a28cb73d6732324a45cb5422947d16f1724e908c79ca9d929d0d751941638a619ea38b91d1225063ab935d16a9125a38b70b651c5c26ebb259194b494610833c9f431e1a7ace68217e7d0b663a9d92c123a0b627c75725690d2e463ab5921720b92d8a346d0f5d44d04478b92a547230714f5525688533d724c42a676afc3457d0b3d44cb5aeb5)
(k 9 17 0x29c989ea23b313d522c72d42e44ba256ad70c1a08c93054e1ea50d250d17264cc62e295152624f53164a74a9091a083ebd50d64b06a67321a284b98a8b70a52be9153936c70a94d972b5988b91f42bf1d2b572b567a4caf86094e1e43c9c91557e3ab735e8229f5f33d1625ab95a9394b50f8ba8c9ca422e62a284c94e8836082c8db150a70f5189328c588cf35d5264d751620c60a7a24e630f5390721ea5a45211ae35cc32d1af150f2908d78aac49b88387b04162a5a0c6b94e1ea99289b2b4b935d6b0b2723d53d908b98a8bd2c49c93d9082fcb78ed246bcf62ab95191521e64cf49097a0b2c9aebd58214259cb108f3a9628ad6d72324a962abc4894ac707923dea2724563aa32a5722e67a3d4b998d75163d4c911d4c54a4d939455aec7172193492f5ea2dc5bce536c15393d2c6a30c99e87da4abca285bc16922e4a93267b3b22b27048a6e365b95d608b726d5249c5cd8d47311464e81e6bab94f6420c9aecc40fa7923ebb4921e64cf58254bd62e0fa3995e4d9629d1632bcc22f4e696a4423ca32845ea45af150b22449f4d89b5783697b4b13f5d7ab048e9ea31d3618a4794daea99288932498a3a9b2b49288f568aecc40d68f1dc8315d533d44b5c35854a45154784bcf49ecb447c5425c771126322a8fa4a6212e4298ca99ed75aeb95ac8c5289f57850a44a98e91d1278ea9eb91454892341e42284b98aabc9284ac954264a74a3a7264b04fa41c49646b7172cf17e17e918e973732765291541d5e83458ad2924b61a474a4c9d2d47896c34a7a773d35ae56b03)))
(br 122
(k 8 11 0xad246bd20a91a745190725a9cc8ccf4889122d52b914244d03286829c8819169ca158e26248e2e18f1320f03a0cb463ce52221691a651754b241e64644d0323a4ec8d7e6394744c51c8d9e11d89a07071328bc8c5054a50646a35c84b56e4cc750545c8bc8d532110f20a648a387c2ca39079595d64a1f23988c943c8194687c9428e4a81c141b4bd5384e9123eda4a320a50b3e4b239c84cc143a98a45c2144f5fa64a79e89929d3a41d393ec8e42c1)
(k 9 15 0x33c40d136399f390d77da0633cc789c54276fb5491b11baec4d6a294b528c2fd46fb147138b8d724496a8cb585907227152167d93f9685b9aefb139a7a8f138aa8c1228794ca322e26818a312250ce5f6a994ae41725095f5f5186d25ca533d260b9a0c54282b951a94cf14116aa533d724ec52d05531d898a0c4d3b20e5b97e41d731d8185cb5e172111340d8ea089314b1313b4cc0d0b10352b1e4241c44c7d86189a267241e06c7488a113240df650b1c4edf648447a373185b5d5235d1340c4b4938d89335e164b6273122681a17215ab249c850a450f3266227651cc4324e649d47297d890a628315ec9858529222fd9293ca60622a90863d2c7da4653470a1488a7147175b8a3b1c2068948addf73915355d46284abad6bf16ea7a5c3c225420fa48ca52740d7ec989b04868af262c74a94f2bcc733d4262903207470af5f98e9315e6bc8c379462bcc735d262fccf818509af493144d9af3191c856241c81c552321625d157da46a310d4594953ca37d99ea912d15315518b516e09135d0b2d47d12a37d84b5f6912a4a48cf4794683ad64731097498975185ab3e0625c57adc35e924ba8d0791c857221a50a06bf0a9486469b1038690d5098aaf1461cca37d9394864621b214e606b960813aa12427d8bf226070d8e9631cc9348c9cbee62912e460a0e3060631646af2620da1ed8f397d83dc841ed3aa73ec47a42b591b5d9305)))))
(br 125
(br 128
(k 9 15 0x88c5c498bd27c44572638b82f6c62f69b1d91c5448c9f5191549840c938aa8d4a11551c5c934da742e546206b9172a310a81a6d3e2369b294989474ee3ab949ad48b93d9194a27d722632323651c5d36c113a18d6a4a44ea1a63608a29129d112b50594193331b050a45e2a12e42a76c1129428834b88551a07454554a25ca50a35292e910794d94948852936812f547151064b89322d121e49705e98d2e27abd8a84b13ba498e06894d89b2068952ad63a474a68445234f86ce491c5499a061a34553d0d53546c15cadc436764468a0b68303e96c9107faea931b98c8d362369314b5151540d0646d152371d49a949191d81895a63152ba4de8b1d49ae56acf1460c182a14cf2ba264a12de73234d8a48bf2b4f62654a51d37151034d881a968a28451936898aadc515224db3e3ac70a6c8c21546c72756221b2f48d7208ea4d72a331ccf09b63868b14b951c8e2a1114bcbd150c9988a39192713d91c0c97b484d947238aa7c173118a91d8194b24a8ec0c50cf31541b3d6a29c8aa1acf246889238aa7c8899e9789ea4b3f46d0324a53943390ce2f51e8d87f31cf75d2b29ca931591a6c27ea3d762251e0614315a48a6c0c25e91ce60b114fa8d82d7)
(br 136
(br 107
(k 8 12 0x2150e91ce41b4a49649f346471510a4f88949a4618a8710f4748e5a0bf3727d238aae428d6256a5a3450b8ab1c4d94622a91a8c4192f2732351b14c9246bd4f91d14685c54c922a4baf5260bd91a6c2457a9367aa44393e1a25751297678872068aa7c4552da191b81b3d1640d234d8b91155ca7d46b514e2d4b1678b4ce5154f8d10b33d21a9e9629f51849457d473d919ec9793d414a4af6469f1065252514b3d91b3d36c1)
(br 99
(k 7 11 0x28c5896a28d533133c314892b56e2b59e2dd46192569845b8ad85a47394585195a7b11629e9da24ad3dadc45b3e3a910509921cd1256c7646474ad3262621c47512b751a940bd5494a871399184a61b3960adc2a55a434a92b4919cb3e262dc4556e2256a435822472d54d1c44d3a4884151a0c6a14ea1ab760819d068733d53399889894a40d128aadc5e83cc8d6ecf09d2925ea264648d1367aa63a9b)
(k 9 14 0x5a8c960c4c1533b8ea444f58234489549291a2a94ba945096a2e468c6d522e62a4ba4c22531a28c914564a256a4382a50344cec225925a88954c4d2234487a3a20da2a95290f5ca2c3c8526462273998d15424e416331d2543314552223ab12448ab448a9e4488526bea7a76632f63a895a8a29b440cb69f21612f31b18b6830c62933906398d8e4681833d2c9ea1b3989a45829b0969438aa0da24548ad1c0c691b1ce53611291085a2d1c48e8ea7887adce62645443cfa4557b450a7db4fa1234f86ce4a7a1e21e8e53d8b2d5c84d82fa449ca2a9b509155cd7c509154d9155ca267515225d155caf63aa314a23a855c8c54743d89785d15224744c68e4c63ab98a849a845b93e51a244f926c92265b94649a44649a251a942456e0f218d12b78ea6d3a474a324c519268922625c89a252691146a505bc4ca3a387909d98cbd5ba263a9b1314553e4b442e2b3149ae56a43c989643d9135b93e9b60afc15a9ca4e260b6b72f536295a24748993144d37395888311324d7a089d249e9b5b84754927a4d7ea1488b931424d7245489ac5371d09c91396ae49683cc36721e6931d4d9b44d8e62b4a149a455229e9e9a2a505ed164616e261cd134887b0b6b741a6d8213eb91722844be9e9dae6071d1125689f295a2831a24d481d1e264dd1b4ec4ed3581c4ca98e896ab49ba2b1d5ca4d6acf)))
(k 9 13 0xc733c2956e35d9ea91135b99e08350c4d8e33daf151265b99e21e50c5449a44d712253e2ab751849adca316a0ded72d5262dd46891222859e9b10b8a8b4a049b28c935aafe62b90b731d521073b24d6ac9045e26b727697b5e7225e2de2e9b05ba6d158ba846b87b45d2f2dd373b9886389cc4c89c0c89a9ea35ba4410a50a07135ba0cc914e40d3651b5e52c112914649b44c90bf05f1ec899cadd931d48891b3c8aadc868c72662850d9cade7610a8aade3ec10c14557e638609229725a60a15155bb453621691a5a9121627da224d2d476631504d9469f23a8aa4e62b50ce51b044552640d825252922a96cc44569f3922a4b51598c7546b722a48e6212396cc4a7ce51d5493130536263150b598c7526cf5c8cf31ca311d1271548d46b914e6396ac9098c8d6a27c4f937234c4c7246a38ab4468892a1aa727e7648e0627e98a732340d36092ce6072351b05af05)))
(br 129
(br 77
(k 8 16 0x1ead113d3e860922a1928a3305a21f4a14760212301484c10a34292260b45eb2308aa431d3d5625c8495133960848c95a5e4247d2b8aabcc168c145093b4761a68850c8c524b895b254f458c34f244cec41c4c868496466350c76220634ecf244c745748992831a249d964bd8ec8e02b5123608c140532246569eaa10795b9eb05688d1122568a122492c8e3b111238ec056ac7090a2b0548da20a11431591c05111234eb457a4441eda217ad10a32764a8d28602242d11bca17ac8c246b192892c8c86ca486c85321eca31468968c158221691b444752528cacc6e47010978d860ced3e23646d0f378589f91c456ad70b74889d5898216eb927647646f527685c364216f056885b892c8cfa16e83cec0c64fd2543235ac762216a4f96f3b0f52931d50c8e02bf)
(k 9 16 0x52b1c7a8995c8b788820d2eb716e5798e6bc45a32d222678832bc90bd56e454cf6388aabccf5c8cf1aec7106484b74b835e8f2b42e2aaf68c14080c84fa20a88cb482c85a27b5787d222829ead15b858952d71ae7aa0ad121a7ac1c688d6a563b2489a0e52852c4505688c9216d120241c75135b82d95a6897250e37111a30567ad4829054043ec4482a22d1041d230d64a22445a32d1431ad4a67c84828509125cc762216c6b80ad67605ad04d70125a80ca45aa2a3459f118d814ad17acb48a9a2456430585afc3d59e5b8d1305ae1aed10f53456e67a8433daeb51012a6afc756e4459ebf1a2509ae35cd7238d848d431117eb924682c7491925828992c6524b467c8da2f585a8c888d185a0a4549722b055c8a92168d89112f213dabd92192808a5456229f42d6a434f521a90a22b90839d9ead105698a68abd060839093b3b80921243010a946906d17ac8c808ad1239dc05a2b5057ac63a2a5ea28e1e657452424892154bd5a227a95c8ca1a568ec544b5454552156a3a95a5d730503ea86ad15ed1a293b8ea260c3450fad124248b1462c74b9829452e45ac76022b48986923244a97ab256e444b71214bae42c5ea5cc8c5b91d3d56212f4f2431d5cc14257055c8b935da22451d13d4fa3ab924e29f1b1a25cd0e5ad788888ae4d724e5291d4f5732380ad59e3d5151266796eb911d435224355e282a4c8ccf7a90b2dd2320acf5cc84d121a7ab245c85aae55a2bd9248c4e8a1224b95acec5cb3e3b111074f96e245150b74886b5cad646172b567c057e8b))
(br 133
(br 81
(k 8 13 0x273313e42d68a9cc44948c1222cf9cbd45c8455255096acf88c74216265c8b72e513508b7578b9273135e9292f45ec7444d7a2d63ab71252d63acf888a9262c105eb451a2f5420a15eb4450b059f397ac8c25c7aa2abf5c8bf1532515e54972b5888b9048a6d6e5c97f317c89c8bf48be428467a0e73130c5252a15bbd5a32d16e438bf2f63a494c5284d15791507314e9e4c5a2b75c85ccf45292d6898e22ea55fcc5f22dc50b04152875b93d535833118e5b868ce4a95e86095d54c950f117ac3c455a23465a16e911826396f395087ca855e4a44292f2126ea79a3151632b62a6f1154b66248e720fb494f4999a331115484fa4e61a5ed3d2253c68cc61eb75c84dadc1369748e9253c67a6d53211314850a8a848c97a4c85315bae63a2e425ca9878a1a47259cb0487b45eb05)
(k 9 14 0x183311137c8f944444df298a530d60a2a9116e265ae2270d0b789c95317c9312631388ad45f96a2845496b311aec11726893960bd4679ae5abe667370d15b93135c2fda2f515e2de626bbe6662dc68b1c88ad44454286afe272d0b9304d167898be49886f92b048aa42d15b894a42b1b04bf182cf1a24c4f560add061f2608f5235a25f93143b1c5897214331475524c4f560b3c609f2689218e92134486b057213a60a84418b5489a25c8b94e52960a1662b799c142863a33cb75c8c16b84e9825496aa11732d989214b4485825ab5da22bc5a8689ed22a12f4899474e662c728a14331829135eadc4c4d1469422bca1608a13457ad77c8c72dcd71af2923a51dae44c5ac756ebd060952a1928d768b3e2225ad10b733d6268a74a905bc144cdaecf98a2228450a0ab79cb05eb232728a8f94e46bc54a91ae5790d47552c91317ca2268ad58e17b1117af90bd8894546df2b528a98a3b155f9250b964a2c57b4426e227c9134c4f968ad45c87cb4592d717a34552264529f2153297ab4592444889f2a13456ac716a6484d972b5888296ba98a645ca62b57c8c93e42bd92f568afe5a15e2a5af3d1af250b95b85aa258e5fcc4579ae4f5722dc5aafcc798be418e6baa66224422d429d14e92aa622f5878af0f23d4af94ac45095e7ab2457be41ac7d908979990f54ae490a2a4c56a54b4428b0726264a745cc5652262b5455f21f25aa6c4ba2ab90fa86a86af908854851517298ad5a2bf057c75313d56241c83bd47acc592435317c9214c42a65af568b1c3e429c8b8aae4c922ad15793114268be51563b5e0a93))
(br 81
(k 9 17 0x1371d35c8b8cf7a8b7041b45365ab3e232d09f9388ec450a8a88ec465abf05098245ade52112b59a2b71262bc68a156e8b7cc3c4e56e14268ad59e29cd13d8b74591d19ea94e5361a22fd324e42fda3155e9ec4e8c28a98e214af5ba2c2f6729b7c8adce4142d19c936cf1a2345164dafdeb2307aadcd78889cbd4d7808b90b91eac1808a7346232309b1aed1888d10d188b165acf26226c4fb462280a3a40425f4931602d17a89ca3ab92227ab465ab74b87aa1cd71f28886095b116b8b1405118eb3c3e4d13d51d5b89126c88a264dab51d678cf6bcb4122b78a898adc49e9222e9b989a27ace4ad19f1d19ed788915115a4c745bbd603235080634da86231d15e26e3a91c046895acf0b9344608b988a028797a4623a91c04476d215b498a8d19691550d3d91c459ed75a8a52bc444f560b5c609f247452d3d132bd2a23b4f5083ccf480995721113c916b944d1217257c444c494c4e8af96889518280a24b922ed122ea17a8449a2f9474b90892a66254d1d48e72f553ade1e45cc11239084d5318bc3da245d82f507ab4496ae53e22f311725ea2ef58785aa7c5eadc4596acf8ec4492a1a2f4938a90d344a525a98a1ab944d3e4dd2519e8bd25135693722f3144e1ef923a22b415b91d67816d6a122d124e792962b418b85ad6d3d22a14279aecdc9e93760bd45066e9ec9c9494b3191c057f1b)
(k 7 12 0x345111a2b71a24e868c4552cf15e0d19cc451533d82344f9638a91eac10fa48a42688f94453a60adc5bb1d432311d51d269188e889429254c6971112ba58a6cc50d429238abe56eb51a26084a525a5b062252d2b28a91455f213a4756a608c142c46620bda5935496bb470b542c7448be44a44ec868e8ebd4a3c5542111a5a140f74b60a428ad1c42c761abf))))))))
(br 99
(br 138
(br 124
(br 137
(br 80
(k 9 16 0x415231664d9474b10e479664d8c151bec0fab6c643e93ad1a5830cce5bd2d3623ca309b92d2c5bccdf68309d94899c15233ee9217ab6d2c4d91651bee4a48cbf26c45bee1a910ff2dd36275866787d2f421d230da08d116e9b060a8cfa99146ab2f64682846c6722d0e4d9228d14f07f60a6c60b46da7d12228e572db494d8a32ada29d2e70d7dce428d8620c274a78cb0df6232c34588fa8d570f08db088b2aca4bed12146fb22cab2167d95645a2493186459338588330ca37d9569d8c8559467d14655a75a2d72967d8fb8d88d2967da470d092a1e968d916ab8b32ac8b246c1a4d3c46cc15195629cc545dccca21a3e957411572343c2f64aa491b22e1afb448528fa7d9fc2929137a8c4894a3e90e2749137aac8da4d7e1822250e5295e8d10a309494595e106cf609f4bd14d97a6a9d8cbcc1865b4488f20d9e26cfe45819d0efb15eb31f6a326c1d50e4186744b0d5226cab21689296495f6cf488fb106b310e6887d0870b378877da8c8b0fb6787fd2cfb4396e9b0ea4885ba1c1d4ce2f90f3ecc637a8cfa42cfb2669b34b0c4d451ce4de5b8a391aad3aad)
(k 8 15 0x282ab1aec53442743ea9de66bc64389024892313653bec10ef355b151960905146fb136b568d24878d18290511256ad5662d58608730cb6a589991ad42755b054d81f5325493a26d825b106c514a4d946d1067276c26886790e5193b6134868b0cb6ad7d84c98248c34c51229b03e96e822370d275228914a4e4fa48d3a48b449088768922ad55c7c869a25f8488993ebcd5607d5a9aed18290d878274faf313a54956d78ca4c30883548fb2ac2a4e29c95a9b1e71ba089b1f6bf2370d09b2acfe678ab8dab52235c53c34106a73ec6428f0d41a6d82bd13626d561829b5a8799f57e234ab09b608a3a6d22b502ade67d608499f522bf86855b5c22d2653bcc6b89d798f34c8c33cd827d8c82ac8b468f340afd8a505212a422d065f86196c8b5aa0426d6a5f90691568a326cbf126b50519f6726baada2af))
(br 107
(k 8 14 0x9087fa6d46a11fecb0c326ccb2ae422ac6892250b0e0a32c539ec4db0cab51c8c306324652e2f54246642284a1c9432eb333142c3156d143850d2519292d182c2c12f2b64aa1969210f655a8e460ae2f4d7270aca425190ea1459973324251c8c284509be8e1436d226970b8c893c045065f1982bcc27491568619e6a11ff2d5494a14b96c2c79cceb212249d42c30a193bcca4a5a284f39fa732382821d42f32ac968b6428892743e93aa750b0c99bfd46fb)
(k 9 15 0x80c6c658a1314d19ca1f2324a8cc2c8098a40448c957e0bf539c45293a609f632f315a808ad2fd5e0d151c055613767a8c28497afd461425687d68a8cbf55c06362020f680a8d23237d8a78fb2ae4a1565aa1e92a10ab50ab4429194992150a946294224445a8445ad55a2d4ab28632af79c9c7d89b2247db448591987a868a0a12b45a9429d7da3c5795a1ad42f3939192d48c9164da1ea115a578a59572750bcc87a324b51943d430b088a5a815693f549222dc48a3c4799f3f19d42fbac82b4d14ec9c22552569825ed643e88912dac97a9156aac55ab67d95b525222249d33c525e66ba5826d827d2f4a3a1e80a768a4fd2d0fac113f8693f3e93a891f691a6c4ce0249d3379c642a5124b59e4cd234eab6b2a1518599369d14d14ef38c9f4247014da32a123255848abd6a122cf21687a46a78ab22e4e9d50ab6423cc2b2a199c64269322468fa6d2249c8c9373348d43011522a433952cf14d3ea75424dd1f2468fd2522ad1421a4a7a455ad182b0c908c3236cba5865c344965e4e486a4a9151a8414a48b2e5e11661a8546ad968b3142a3059d365e504a0a4aa151c042cd0e285470b8c880c849995a9289709b5ea8602a391818d4268ce432c99a6d6b011334d91f65ab48309fa84ea435224344da8486a26722648f9a4a693a8532c3061a4e933a6a844fd368caf6022a41a4a14394e9104f18d429d56a8df61a248c2c8d8a385851a84bd7d848a2596ad0a6cbe3628c9b22caf0574cb2cbd91c057eff)))
(br 128
(br 140
(k 8 12 0x7d58bcc5685894255bcc285e655c8d5f270a3a69322427d5088b2bd5a15aa12bd6a14679a5e7d097d64fabd6081a47d55a8c565422b2a199a4ef32b217b594184ad4b798695ed65432f07d24d32126ac88f919a543054eb0c2744eaf4cb46e5e28c5186d21556b10a7518519b5634d1122ad62bd10528d862f5053d8b128d569d918a32c51b15943ccd2f06d589834d14223d62bd2b25b672156a33ee6a4be9a9d79b5c33d36459056189b52d46272a6a759632c22d4b4b49c2bcf62bc588baa14588b65c8de62a6a08689426ba6cbc59ac43695a5e85d50a8ca0afe360b19cc8c28e731b49c58853a8d425ecfdf6ff)
(br 76
(k 8 12 0x65a4e22d86b50cb285f6f304eb2e962848b7dbfc11ecb91865c8c5ebede6197233ee3a142f3068c8e4eab578a5b2c285163d966345972316634516fb7fac430468aae46878f329f2323eff7d8529ff1b43c68a4e7998632dfefb23657aae8212360b0c7dbfd1d086b0586891867f99e9b50a8c8d996798528ab32d23239392123681a467da6c79850c8646af15649996819e6316467da463a3cca4a62a0c6c91b2c525425e88b65bedfebf17a17af314179abe4e32cfb136146ab57c8ca49334ad5ef38e939272cb0af3d8ad4592f49d96f326248d3f0bfa6cce929cbedfe47d2b4cc1a2a3a6a7297c8c305364591f7dbfc68830a3cd195a4d8705)
(br 68
(k 8 14 0x2f465936599865a4c39b881a6cc335a844989d13abd6184eb0ca579ad44bd86344c3236f355a1e40c56c6cf30b38d9867f835a36d73fc4ec9de74b061a74d64cd034d8b38d8aca75972f5a82853ac30ad2749fa375950bcc2d53aff7da1c1e68b244559e622df65f8e92312348aacf3938a5b2c59997232366087519650bcd16fb7f8b33cccb0f67985a94e68c8e36ab0cb79879c6d56fb6bac446cc14b85b90e79a5c5696c3fd5a4e9441e67fc6d6260995f609d506932730c4eb5c459378d93b1d558ff2467f9e73304ebfdf635cff30e474926e18645aae462acb716f1b275f71d50a8c5e8cb979e608765cbc5594b23938b527449956919f69b07b919567984ebcdf6918e8f314259c6c998cb28cf34e9454c5335263660bedfebf)
(k 9 14 0x5fa0a9320a8b1f61fecb82a7432d1648c4991ef3578f32adaeb5053ac6462c5f614afb5f8f348d6a16af327e4ebecc38285fbcccb1235785fc8d3aab053a8e7e4e89d4fd7efbb38ab20a5fa4c5fabccb45a441aeb12fe46c109188779c349bc769e156af16282c7448d1d9089d82b0e5648cb51565190efb11e3393748d46c34d91d2c47f92b4cd87058387da0a3ed1b8eaac8da4f230918ebcc93a4628c9b22ca6bee66ff5fa844e9ae27ead0fb9fa6dfe1054da744bd370d988ad35d620ab3eb5c5a9f6ff6890517a285160c6a13453ac321a26d3a5e9a2d70f332e96136bd91a0a196ad275f6ff4887d96a55a7420a9b2ad0a2acb54153ac11f63e9a23fd5e1467d1567d8fb2ada29d6bac41f6f33fe1a3ec79ad4ab4153a20cb512346daeab06b5a9569b5ea4430cff8684e97ac3958b6a750d2f536a12cce46797a30546166a722cd1588d1474688d1518246b222ed34f3456323558c31395195958c8e1e15a9113a68982a311d3fc569a31b0fa56a76d21231b304cab17d897c6d0325ec308761c3c61a723cc45b3e425888b26661ab44e91661a6d472307fab6722b49b519624fd1b136c1acbed421feb114659845ac430916a1798910d7589422f523494e5f73f091b2c99a72f3588ab48895a726150abc1567d2b456bed6248c95bcc2be561ac8b26e66c32564ad867d91191d243ed362bcc395ce5429d0f330d3a5e8bd9cb060a69))))
(br 136
(k 9 14 0x16a5fc6c2fc49ac4498d743d66875ac2c14b43ad4ab85b0c5e88daf52d2684b5664da5846cfc8ec6c858872ae8f2d061b5d1ac1518ff5f82ae371d182bd58bec10e4dad44d9aeab1aefb5490b2b25e9862fdfefb1872b0872fcab529870f44c942ad4e3fd05458d77d88d146a71964d88dacd0eb50874696a82b0c30d46106c33fd0efb54ab42bcd75591b48d0b458ab21f0b5385fa4454bfc2ad623fc87152ab51b5df6c50ff35e0635c54abe161ff0b1269188ed252581a6c918cf8d89333c8785acc2a4ea24e0a26cff35d7a2931b0d2939fe9d2bd0ecb5a91b073599262fd470b53849caca4c6d2321e5692b43c9b989fe292876b8ab8ec2d161ccb317e82939598a3c2d469b039a245f559622ad7f1d08b46ca355a16d7135a591bb493f35d1da489fa8d5228cb1415492b672ff7d8a91a443906cf14b439468926ea5887d654b19e2253afb4384e97a8ebed4611a5e93b2b82cc435843d3a60a1c5ecbc5ed2d121064399c949cc959ad532529617a67275f64dc85c8c4e51d4ebed464741a53aad909231266793a33d172b82d2586a115e3ecab6b96a52898cac6195f0f35d52112fb10595a1e9ca852721643d4a224a5a0aa961cc44492697a0ad796848d3649a843fcc37da0c19d427da4e26c7db0e632b15e3edfe2acfb61ce41c4895595e10ea12ad870f4e86b98705061d14a55581fe61a754255db6725908f20cc24146bad6926907dbfd061ed365198642cc31867fbed0ea95687dac52125e18655a75462bd63390c3519625f8c335cb12fd568908326c933a9233ed9e1ae8920cb12925793b2155aa63ad1)
(br 130
(br 104
(k 8 16 0x47d13489522471318689cac48b5e9244cc318aaf35e522267dc648ccac8cb5e9a6d1424c9310ab2dc50b0cd7b6ca42c493959af191fe19e9b24ca389849c4cc395885db522126ab6bd267e126b5126b111335c899866bdb6524acd78ca85164ac49b5c28eab2dd43290935594224d6a6921e48a655e7d24e43c316929189851d269928ea9988c524daf2d0459267d5a8ab1562ad5f0b48851861499f442e7e4595ea1045a4c85adcfa24c2bcfab762a46520fe49aacb129c55abc24d565395e914c9294c54111398a3e28e933f0f630c4d974fe1b4654998b2d0c528652a087f9864985d55a1753a4abd531d0819966d3e9414a63a48891aacc310b3ecc394a3233cab24685a8cc3a4a867e184a4a44cb4581ed469128e7f09b899861b45ba4652cf968cb30c585498e8a389c2d5ead)
(k 9 15 0x9d1859fc744ecc43fc50b0e7e30d3a29d5ead27e4e95ec5099568d70cb56bfc918af959239fc76922bcd722648d3f275aead23a898499b5ae2bab69b55ec5948bd093489165eb146594932e3a29f1d15649af4cb949f662b11869c87f8cf61aa51a4e5292a53a06f61cac20d87071f66199e3fa6d7a0878988d5789d235af292273908129ea996cc58ac117a4e9134fcaf328599f64d9873f29c90a755a22630e5630e173f16a8b033b0c959e6af35d1a3fd1330c6735cf33e97aa71863ec7d3fc9b15a33906c39f916cf1366184d9271310a458fac329e29cfb39338fb10f132bc659f6ff15933a72c325ea3a727d41899a9e872bc4c5fe4cc8720eb2c329e49d13a69f5e62d498ab2378d2c30d2338df4f28e98bec28e9a7d6b8478c33ed0e6929244e9a7d56a75422f49d2b4559464994f3ed3a13940a8479a4d167d1f62727d2b51644c56bee7eff196194559f50608b539f4a693aa179abc2acfb9f8559267d5793ad758826c79906c350a345087b285ae9d15e2632b4d8a76b8619e66ba34872266b9868350af58319))
(k 9 14 0x246c31f6ff0a36188b7f8a367ab461c3c2433314e35d2c359172f6188b117237fbcc21dae2b2ad3cd42564acb5cffa0885a36d7266a58a58dbce62314a726d1f22635de685a4c3fe1644d564d8b72321d536a34e50f3cd86a10c324679a16b332ca7468cb3149b5588729c41cf353b0d42af90aa448d661ede648c4c9aef3559133fe167d8f30a34490e4bb5e36142f31232703ea16825a8ad50c4c32d6a918f38cbfd1612332aacbf21629cbf3fd5979ad47f9e6a117e1ae7d5586150ca42adae4cde71957ac414b91a82284bd40df7298984d957213fc4dcfb98c2c61a06142ab8991330df72948897a9ec318620d0b5a89142d5651d0b7dc4c4d9f6ff9c8fb11622557132265194ec311349e9a050a8e9b4f94c8e1e43ca10874494ea329645cbc538358dea319e875084397ea152cc432855a2cfb6288b1954e21d2907f9c995422f52d1220ba831ad861750ea1448559fc835fc4c284bf359192fcf648ca72728ca85161425fcc5397dbfde62d451bec28e46819862d5e60fa41a8df74f10b1f6ff1f6f39c9944a6467da6c1bc874b8972a43e986a3468919fea30f3a0ac5f644c872c56a890a926d0e1ec87518bd2954e25cb30faa30f341946fb58c65aec1)))))
(br 144
(br 128
(br 78
(k 9 17 0x3fca6b0c48dae7fb2c618cb799fef507a9ec85a9523558559ec91a95963d45594acb799dc8f9eaa7a463fd96a320a32e462ac4d9564991959c2c5093165bcc50997236b895aaea123e50a8d8629a79c642d597230b34992b48d97057f91943c79aac30e56305e7057ace42ae462d52b47c95a85862d483a3aa11663794b50956f57992f3fc5a956f31562735d7f853d32ab3dc8d9727068bcdae32499afc79997057f8829fecb133aebcdea42cf348c65cce3a216132d729646ab0a5688ff29532cb19232d32688a553bccee29cb325e7f8559ee46cb0a132e666887cc14c948ebaf39392f3fc98a3a7fc2c464f59cbcccb1fe1ed4f2351a1432de61e691a0ad71e63ce9aff2168da463ceae65c7411665ccca5a9cd179bd6d23d51d48c35d270b32c574d17f9aef33b8cb2ae574d17a8d165bce4e97123559ae7f92b05d45c1d861ec55bcc559e67fc6c9c8b324d6b0b0b655905324599e4f7230ab9185aa4a50bcc3db0e564a4f348cff8d8a3a4c7b85dcd5e1feb31ae519670b08cabe721fe8ea4d6af31925a8b50d6c957885ab52b1170750b0eae3fcab2cc3fcd7498ff519192d5670b06b21e1653656c38f8ff2cc50a0a95b0c8c9059cbcdea10eff2b22fe529115e439264755652b44939056ba3a2d498afdfe9965984a78ab26d6a24eb51ed66142c31572725ef560861d144d9872f127798ab61cd60e464c934485919345e6d7146c3a689109b1872b16e7bafb263a28c4d8d153cf6d70aba7c9ca7a923d85ad254f18b4795c764703)
(br 142
(k 9 16 0x25d2229eb12929942c6c166b72ac4cb3e3624485798ab9229598586a10d2508f3216294af79a062bd97554c81327fa5d2655c6c4fd4632e670b13303236f34884b9564cdff1b42c4353268bcca79a299c0cf2bf196818a10cb3cd7e2c4a71a269558a72fc61a8d4291a485fabc57a3703162cb022ef2ab2fc83aa9491368350a153211661a84839365fa64ab045a8450850a8d626299e994295d3452e2ae4f491562644c9fd365254f1434795c0cf3232562644595695a85e60934c9427325e1625caf91891b0cac8afa2873a4bcc3992f0b48829e9323116cb14e94a8485949799499188b266af65a650b050ab4d86f24c49bcd7e1ac428e641d164d974bf509035890b48c67850b0cb326c6796693b4d5c558f34992b48c93398a126d0b49055a449b91c0cf209749c6d0b3cd03256256a1798ab17e599369333e37370c326d4226cee26cad5789b4ad1b818b165c8c5f9365988b6589b5095b054cad4618b321661a95262b4730ad61957275785592f0b30c559366196693256918c230cab93abd6a48c932360ff4991aac91acd0a186a521653d565ba14b5095aacc3358ab2dc30a14b549d7c4ccf695c8e06c9)
(k 9 15 0x3fc64c2c35e16244792d5e62d5fe9714b85a3620a7920aa17aacc43c57c153232cf31370b46d4249cc33fc65d3c51d3352e168da6d6af9051deaa1798859fe7914e4dbe56a53c53cac3fe3681a169b64b0481996798afa18ff2bc6ba4e3fd3695ce60b2329e42eae09381a96563454f21679d5c58956656b90342c509330532452cad8626464a9430e3291a85fe4151912b5590f46616a120679b24648a13253731246999a240c3dc8e9ed7082a46a34c93329d4264bfd0a206c30d6ff050c2d033cdae28473137036192c29cd17992b48c284d703619dc3fe36284af85a0642d0387830d4ea12bd0391a8d834d21679848e6735494414aec8de6af9391921645936c941459a0620b278f9ec938a2a859f2b61845a723994d91abc42e6a42c9b22cc3a68c3a2a845987b26d871f12b8293553646cb7f8ab33c65bfc4595d50bcc08395b3d42c37a8f32c6c31e68da06ab15662afc5598685c3c65855d3c3cb0d4323216285e628467c7d8705488265e62ad23271324da56156cf48b0c21d164d9668f885cd545508f926596ff5aab42657e648cb5a90a32499a7ea5c2c2650a2fca350997234d8bf1570333d050a565cbc254a514e9150d560af4c9ec9165c8e4e2372f2b24c8ab2cc93829314cd930b060837d1d330b8284cd1ca55656a13357a06651dd92f315632c9b998771664dc0c64956af32d321924dabd4e0ee57aac3aa6ccb5ac8dae264a126c458a5254f6254a153b04284af9183ba84b5528ab2d44da52a160a45862d4c9196a58ad0f6bf99bcc4cc51d2d7e265930b099a694d29b3f57897116992844c91679136910a7265333d916284994da169265c8dff0d)))
(br 134
(br 88
(k 9 16 0x24c49916a51161eaf399a5c2be3a7a8b33edd4438932b28ea65ae1463cd2e41c79a5d273319e79a2dea28c49d27071464c91349d0349a3e85accfa3d15e6b86b9fe652b4d20ad3152ed72be3a2cccf7a88b1fea324e44cf55094f3d485afd262dd46b33e850acc5fb2c266f35f88da16bf6491b87a4c498c551a5c569e64ba1e64a2d4b5d0f39da1655865bd411f24cca99598f32ad0b4bb5c59996a53c8a712e2cd92a518a44cf54aa1c438a34b89955b5e3620e659569509555a6449a9d5ea90996b8690eed798879a2c957a8a31928b528b32ac7aa4e8b1063d54e246836ba8cfac112645996558f52227aa8c56a227aaac1f5830311b236c54b90b2fcc583a4c5060e91b2c7a42c859e6c9098a933379c1479c3c28cab5799723ba88ec6c64a948590b64cc445842e36a322cee28c1f57e7b07b5f92aab578ab14a94afd9723077799463d432afd56c1aea444fe2681a362ac9328c6bc7c3cdfe7a9af191965592651ca45193b2ae0628e534f3e85098257a0c3cd7e930f546542a31ea828af2954220c915fb2e6628cab1560f73b79b041ede6af2725487a94af335e331b5390f48cff1668db5c28e4642ccb7f90b4fd1b6b87b57c745597e46d0b2accb3298a914c90548c629d444e8e44e530f0ff659233fcb789a0c8e9fe528ff838ff8c88cd1c41d13aaca5eaf345a14608c104892d834733e76214af33c67a85160a12fd4af3142414f32457f0b49832a0e9112ed75582bd32458652fc859dd23232670715b4388c9fef343c54c6d2645a9596b5)
(br 98
(k 7 12 0x12655a9c8e8a548a2c7a8a587844d6e0d7037fa462fe16a3488529234ca8daec111b4c86ba5d058587f9eccf44d2319e91c6c56850a464682c2d460af91a170511b49c3d661ec9310f529ea6b9fe6f049c3d4a24dae7fa659644ca3a172521e46d0b197236ba6556a9)
(k 9 15 0x2a46b99697055b5d5250881a372f64a945a9323d50f276d71367a9d5520eac32d49798592b31862ac44c4da77033eacc4ee064ede6a510757956186a550a4592284cb0f6559966f07b4a9664d89dcb596990f64db0d5329226414a11421ed5ec920a508a164b0586294c315e24c7b8daa43fd423fd5e1ae971eca59db24116ff14331116f50f73b26b05e61ea932ac7fc4c24592414a1324ab60b0e3e122ab30c559e661b2448d86276b311a7b57aa41472361855b0e4e324f314a3e922ab89852aac5297ef39db0652a70614e5165a8509135fbcc5ab5d820af6598455c941ae976593626d5699156c31664d95ab55487f9ae6f1227d22c3b936296766ba644a84a94a3ea6d8248b0c2ac8b5689722d3b59942612662cd338e94b4ed336b9872964848a844a46bc65053795624499b5d2ea91323d922284b32fcc22775d0a548b0c244615fcce52c9498294c3798ab4a522a107314a83d2c971075098445ca522c92464b8949748ea8e7e26cd78d8598c93dd2d2357aa421662325225293b4c4898a59dbcc91a0a12ea58cb5c9a94b054e246a72d45989716a3fd86b341c51d373196828d371d1079fb0c59a0eaf82857acc5aa6c2bd4e48b0e46a90d74a88b15f5956861a8446caf53986690a7579ae61d65525a85fcfc44d5644d3661c8c7fc1d221cc970ee132774daa662c93ac2c30c792d542166ff12a50b0c82a469b1052ad2a30d420eb23414a14dc744b98649443ad4c35994e21c378ee43b0d42f307b7f98628536ad54913262c33d425d4a294c3508c3294f553bcd82cf)))
(br 122
(k 9 14 0x11b7c8c261a84d10619d65aa917e206a527f0750a0a07b619a259c15521868da8425c8394b0348b4461881a5c7b236659e70768aa65b291822a51a186a9569191f20f6af5498215a46aa4c161c1666236ab2a47995654c7652a722644c55a9c83a06c350881a5a1432b82b0d5225b1340c559862fde707688a93e47f91355a9c81956d121e41511958a926e97a6a2ae72c181b0e3e206798c141cf9619033fd2f2d1477c8a379c644ee2681851b05fe2326b79996bf029cd6a917e24e6b53b04304d645a85e61ec3da0c8d20e7ca8451b058624d970599a7483a2651e0620679d1e1e1065592ead8c881b0479956ad2261e747928f3688a310641c82a32975086b5fbce669db2845a528dacc9d8b3a3c0c40e8eaba78a90933cd7ea52324bd0349e0a1f48b1be1eb3141839075fa0b291075f879c1e0b3365ac4252b73fe364ec458f92a6770f17e4ee1f1b59825aa93da0e60ccc2950749b46063e4a96582b626f90ad2821f48ba7c74f2b10593e53a96b04a92222a652152a53062613b2981b4556c5059516f383861ab41065b106f9898c3818b31165390361a85e69d8c8c1136a10ab6094b0674ece48550cac1669d53d6230d8268c0c29c6192b45a8430e96b34e89114eb1186a156bce0a186ad1162069d61a8422c45a85e62543aa8586c125679a0e4a48eaae262dc24652ab81b465acf)
(br 124
(k 9 16 0x325052d5371f0bf488915ac2c4ee168fa7409b5597f0b9685fc2ca74690b186799af0512279afd3a26c82a9c9332c6489b136c9136ab89a0b1f026d5f4b648990914dad416d366ba760a15e6107b57d2d7f0b3ec948d82d465aa49b2d2345a9f61610b3ed354e3cd9e30c42d870f0a761bcc99b5c5794b928a79994d8f9f53b1915543e2626d19658aaa1f133fe3630e5a12254c4e520af17e7d898f32bc79c4e375d11b46533227293ed354e10a5a90f9894b929658c9130613b9365fc945fcc6ba7d0af53a664c6ba184a5a0a7592a3420e4d9884d9285a9524d4a5262d44d89183b0c10b076196b310b324ca330c9e26d075490726ce7253acb61613648a3442cf361cb59e42c89a162372d416669b2fc3ce663ce17070f35a8cf42d86a78899866bcd4799ae61cb667192267988da6e3e3ccc341c619529b998619373315651d7e0a38cd5c91a5abc26e970785c953aa107fd556a549139492525c234977fad47f8d730eb2a93a87520434aa49153811ba5acd6b1316aff0ff5a8a91e542c32459e12385a2647cc3829a426caf35cc3ac825d36b523ea719e33e9693b0c4dcccd25f44bcd54d3ec645089b1e685abcd7142c3ac89b28450c2c1ecab93c7cfa2bc79a166190b55a8523254eab47f94a578a560859956790a3afe26c13e8ff28aaf0794c9827da682fe268343c42d2355b5d3a47c24aa555a84af1056b9fecb0fa9d14665aa55ac5)
(br 130
(br 133
(k 8 13 0x68952608eb4d0ea3249a68cb44e582495524cd929d0fa6291f11a79a84c560919495662aaa12b45ac668aaf24a2b433eaf2ba4855d42cf30437c1e669c9190b354ab41ce3e3eb44949493a93a41cc229ce6a19f826cc94ae9283a848394b48e9264ab42b4c99fc668a1a2549834d0754a89a135a32d037a5552649494cc91c1d429d98b0c1dd3a12ef348c4eacc93589494b498a74ad64875275194c4c5609310f72315ec168b5c4ad8a0c5186a154caeaa2c4a912254b1408b3ceae9733e561876391897156c39fa869216ad70934ccc34eb246289d4d986a998867a0e731634fe9323126b526227f29246c5a4a4451d3faa83d99eab48e9226c9198aa5a31d)
(k 9 17 0xc114245982ff232838f660abc9f992688d1429075087b57982c309b919822fc5495e952b420eff3591945a85e64643ea6c3da626092764a543d9071ed92ad0a9959364649b918c922c9b838a928c5651935c9d82a16181ed5ea965a74107939ae11195b052341d869d1663ce0f1d057c8d4e35c91a0e95b0d3a3cd038ed25420d7246474f24f33192888649ee46c319230d52a75688e9ae9712779c1c568f38ea9da32902bda27b0993da74b3306062cc992a4d112e599322bcff54a75961929b344ad13a5998303068aa454a9ca6a629d3d81ac835092a9d60cad871f23e1ee8e1a25a8f3476b8a48d72bda32314f3caceba2544a94241c508fb2365abc254a1799033cd6665bfc50a621f6323cd1f92b5d3a1a46593a7d0fa1667d4eb5c6ba3e915692b0af284579ed562bcd165c8c2b69248da3031e681ca468a63338eac41a30315a68895c9d4234662f3488959a3031662a52a1ed5a16a9316c6b2928ca2d422564fcf6a90f6ad2c5a2f37f868c8d361369d1563c931968ab4ea540d33325a8f9674b3da564cd234dab4262a94ab048c8a913d362b48322c27a6cab918ab81856a334b7984ed544ed244ece47915a106f319d3b190f29f91f137333a95509333cfeca26d3aa914f4e95a8eca656a112253895245562462ed54488f2428cf2b3cd1d50879a568d12d4ac75522568d284508a194a44a28c247cea7956b4586cf1476887b6b9661f42ac7b24da2af0f61627b49b5c33d26132772b45b95a57b44f691818574fab10419ecab57aa596c5))
(k 8 14 0x1250c952b4448da31d206ad0a725a539074eb0d422c483b0ca756841d236190f3254a9d0ab899036190749cb5a3291931f07f90761d552516a41c54cad872d0c381c754248c899872d0ab81c75a20a5a469b61a846187968aac55986b556b3c9c81af0368cb6520a192ab51d1a32d12d475a2ab54b143242ad4e2ad1661c748e8ff1fe57a745493b1d53854cb467c756a19f2d47448d362ae0e9d61d55424a49d246b1166c90a354992a719e5486baad9247692b5116438876792908750b3d520feab64b0d5a1531d62852cb15994b8392d609e42d4ab96855a961ea928a9d89113aa555b264a30c64a94ac855b254a9d29687a46ad1420c595a96762b4a5b26263049d956a56bcb40e73f5581ce0eab33e5a8787b156790e650e728b91c75a30b))))))
(br 129
(br 128
(k 9 14 0x1627d11249483b0cf2ad0bf7dc7455844c94d15f81fe3aab33df71b1565f82fe3aab3ce0eaf12987894a8df6344fb5f85fc94c323afb3c92530cfb196d18c83db4492a6d9215e4d9e452e5319136893ec2847944b0d663ec95c64344f2156d18c83db4592af0895090f3c8a1224224d6798c84da56890d64a9ed92c3a682acc394c3c92848aada2bf0a9c94d1558af799871983a742cd235790b3cc0a13edb5622c57b236b82ccb72accf3ea85ea43435e82689f71b33c5ea4e2c4bd6bc8d221f61463ca261e8cb0c7da1e3ce32d72164c9f652d2f61acc28d5628d42938912f4518d1589edaf234ece426e5e0f3230f2cf10e2765eb3ac8f31560fe47c8d96b12fc8dcbe4e14a21d670b2328dbcc435e606f47b2d63236b91b1229d0b341d3a11e79d2c41d3a33d0756cbcf2c30bf4e90b3cd6683abe8a0d626cf36920e24d4a6b8559072357ac44da46858a524699a56af0f24cd2b5287320c9357da5e6bf8ead48c9254ae222547d936a39185a9929b9789bd7428e4685ce4479369c91f14667c8eba2d44ab245595343a84244ab50a8d3a2ac4d91e4650ea15ecd423c9b1366d3c8a126c50a3c5ba4689518a146444c3cc94392b43c95a46fb1665b93ac94ad36b225e2ae6abd22291d74918f67d8fb618bf55c364e284c9146fb4441ed2a588fb1ed47232468ca36f3186225664949521d370b6b84ad8699c642570f187199c844da5190875097e1b55759324acce64b0b4bc0799b9930baecd5eac1)
(br 136
(k 9 13 0x13921ac111d8c9233061ab507b2ae46d10a55b8c15589d14a48d572d06b9ecab96b05a2c5064a944e926afa29824b4c10c15596e27486956c1a3c4c91982d77d8a90f6558a541d272d055d143dc8d5e1570f0ab1ee5a48e8ac952a74294d7968872953ac16892b1a22b566284d1192896092d5160e28e338ae9b23c7b12a569fe469d61ca4608a920c588b12b4ab89a44569224a966a57d82d9663fd06a116655ab56a20cfb16aff16a518ad55a95a22d4a78b31ec8fa3bec6892a56922ab09da48fb2ae3a3ec56d2d2b94a8586cf0ab0c952a7459a46afa28d76092543460966284ada2abc4e5421132d868bf92a32ff18244962d714224d121664d926a12257f1d5a852ad4c110f1263db254a24daf2d12d4e64667c75a221f452ac5666e3265e284c9a5acc5152a519562257b230a197a96cf1194368e496962750da4b05870b)
(br 122
(k 8 14 0x4154108544879b0d9e494c32724ccde4e4fa2970b2ad86cf4e82cd42294b337c2c50ccc598b34e894a8512c354820c92ab4f367a7563190a19c8c3968599843d9661e512c38f8a5152b312d59b0e1658b2458837987051fe156c9275871f31461a0acf043a84c92ac559934b09d37c164a28c3a8a3449e48784e9be0a8f61c2e720c30f651bce669d0f399ac421cbd2acc94493a06b79a8e6623ca313951a75870b15641841ccca179842d1ea12ad86cf8cb0485a3a314cf13a2ad8a244c944c2e5a304b1a0808d3165aa13243caae3e2572d25a23f593caae174d10f08996aae16c116e55b3e722bd1b2745591b2bd93392264dcaad0e168d913b4850bccc91e6648f6a9a691b32c4a91d3cd3a276bf44d22ab83848adc2869552d0544d22ab67cb652d1)
(k 9 14 0x489af392bc2265aa088589cc2d6a42e5a890c35496acf508ff14742cf2d72bd6319048a64c3968a6ce52d8f8a928430e5a226729185859ce562c909b7fa26588a5bfc99a3eb1314cf0c97f9af0b9c8a5bfc6bc2c30de6cf1351ff393e94ab18c84da9455986244c37dc9c5187da8d8a50519324fb58b5c32586325562fcc93ecab5898a67c4e52c102566f4eb3e266b925578a9094a8552cf0b31872333c59a663fcc367ce5429d04b99eb5a292313ab34cc579af0b10e3eb3e72b18c92921a0f635cea9b1363fb0e4620454a85670b1422445b95661a86469d12e2dc7d9ecab9193959ac59221635d8b2d23e96a5c35caf58824451b5e932d62c8c46529548a2c656a30cc515247d1348ca65acf688938186a126e4a9d998c3136d743616091899fe61a859e35c16efba3a6685a458b391866784e94238b0c4e99f130bd5893ad7928bf35ccf868fb44caf0a34c9f6d7628d70ab579aec518689b3da329099d653a272c367c658305))))
(br 135
(br 128
(k 9 13 0x10b30c58aac4156e8587ac2d29146f955883a85867d0f230d0b448c394ab40a788c6d56445f614a3455e48aacb7658cb1562250ef5196af858a52ccf911147df623e8985a562bcf547c1068994c4696612232761a742ad420b1658a0a24a755c8c58a0b0b6b8b72aca29eb0b24f23578fb1462dd2358b2c2b4f9a187ac6ea649c68b5e46ab0b12ad052f5ae2f45ec15eb0b17a2b4f22851648d5ec3488ab1662dd962ce1648d56af0cb2ae461674b16655d650585b5c558a9aadf282868aac285468724b0585bd41ed5e5995642c88cc447e96f94391f2b30b2631148d2a1572323e5e9eb0b222fb519113d450cae0ac34ece432d5610f0b52923196558932ce174557844af505196196b11e53955c8c9aa62416730b6b8a12bd11044c2e6242c19c735097afb7ca1c4ae8a166af2f493286730561ad49ca46599f614691a9451a46af053c4636f55583e90aaf166d71662de6125ca68a75ece546f58593107b4a9471bd46a717a889ea2f51124af5b4a749597a0f6950dea3538bd47d110b234bd53b3921a1ec3da54871567da8d7b2710e4a53551895ce4a2a731f10e82c4495a0af54e885c652b2bc9892b2268a21ca3256731f3d69a868a5a728312b50a1ca3106955e98586c1)
(br 124
(k 9 14 0xaf30c46cc179bd461c4c2bcf5799870528a28e5a14287414a3988c34ed2d688989a2f330dea9d07d60861af45598621ca32febaa198889ce41edf6558c350850aad5f450f35fcb5a215ef30a17db0c2bde6bf1560c186abde661c144ec41bec52a2de651d862448b274c155c4d4e0f344d230d0cb48953311ae6191b4e50d2744ea36a989a852729105559391f6c161844e7232d6a96a84618ef0d18719050ce62661bd5261f661a1c46e6255c4c18689d051b869317aaa48d9a216e4ec9155c4cc38688daacc37ace4152c37d8fb30d472d448fb10e30d2d51a2496c6444d2d5587dcb586d10d155986f54ec7c2bcd73b97e1d55a3cc7327296b0c96a0ad768868a1cbf17e29e8aaf0a996911a2b0c43b5e320a14ec646b8612a5862d5668913ad108d44896b449693aa161a8d0516a24d3a12e9d96afe6213a23e9d60cd4275831910e5e851d755230d5d4ecc4296c34ccd14393334468c7d4682ce44e90528e661467511e28d429d2258613951a75a32d7ac2c559ae2855e12355b5c2ae3679a16f551931284d114255bd6261e64a556d11eb111ea2957e42cf34396589cc46b8a1899a214268c4d059888114ea1156d17ace53a3ccab11b5994179a1c6b9eaa308dacd0e10ea30af94a0de649886d053155c4ca0931266f59cc15522bcf53ec295e68b10e8f95e29d417aacc938b7899ae2730b7aa8c9aa1a3448fd055e2772947e26505350a344e3f397aaad82c5)
(br 136
(k 8 16 0x13b48d62cb18a2963a61bec262628d7929a2294d753c8d5629d660a991c94d1658a32c4c515ca735df6095284a782cac1b54652cae152609eca353bed87291661af23558d76586089d82cad86224b11469d166314e73b0a352c74519821524a9473f28a79305124fd314eb0df71f28a12a689b49dae8225465f25a519cd560d1549135d13a628acaa5132d439454b4733442266268d7676232b53445f98a5682ccc95f95a611cc56aa64a4963345578a1c8cb30d11124aaa556a51563992628d5a24ca35fa463a0d196d0c96868aac93549822cc9343d6459926b16b84ecc52b1925987324c36a8cb354983250a94995d1d4ab2c56651a9c398c1296a9ce49ca1d46d17a847a24a2873a58c15e81e52d44d0c17d3a8b55a540bea14e86d3054e0e6ab44a8c59850cc41a542c14e8c12f55d1cc3c95952caea944a1d870b)
(k 9 15 0x49cb4b51263cd4ea911355855a458613b79a272949861a2489aa4b553b24a08891e6af94859a273b0d77d8b389ca44a6261ed5ef39cac427698bcd4e1479cbcd622acf313357ce58a15713296c30b72ae262ddf679ac45981a4a545c4d562ac53d5e52a2de622ca32dca535df6c5113558419163dcede628c3da5586a794b044895e2b531a28559668e9236bc94368fa8eb143bc349196ead9c896c342bd625994229c44de6b186ce410d50a444ad0b61aa4b5498b52a54e244a92d562226ab0fa50bcc47d2a50b0d3b316484eca49494729d3342e73252721560f73b799872953c34434bd58853aac5894ef342d226b8a10a199a162563e9d06f5ea3ea761cc4439ae54879c34a7cb65211651a44d714f7995685abe72c5608f323ec3152b11822ad5279b1460843956a996cc46195630c658c555abd523ce5a4b5832968c140ab79b165a648f3608254a396a2461a0a14b3351de61b455a744e95944cb616a908985849c2c53962f34889311b79a0aa72c552c902a53b336183d927539633314628c8754b15e613a29c8f5ea5aa9324799666192d51a2616c1988c329c166a14c60b0b1865581527b51a9c4c556c579821cda3d912a913155a754b1127988955a8e16d107b27586628a34149d28e99853a2d0225b4755b15e630c448a14ea1ca68bd92d2c495661d49d61c142f64a56d5396a8e16c19c861cccb108dcc5522a53a0dea31465fa758251ca908b21a8399b0562f3044a1428e6692a754224ca3143251394e88728d12c3166619e651a9d5217b33588a314b51c943d88751ccc43946c360c2e32f5))))
(br 128
(br 156
(k 8 13 0x5197aff1965eb5c1a447d825e9f4ad7f85e9f5ae10e7996e5eb05eb191468899e2f61628cb39785ebd5e6166ff3cc798a6bcdff4b0c12ccfa1f5ae29d337acbe3213651b5c4a946ff1af2591a848887cabcd72468235e461a3111aef307addd733d8d148c2c79d046bc8eb22bc8585d1bde691b5caca22f5a5aac43622918f39392329a53542f36b89fa9f4d244992c4588a69226328d5b4b7fbec2bdf2859e635cff1f2859e63cdfe87a58cb246af12665bfcd75888726c24d362ccf36bc365eb5)
(k 9 14 0x4bc57c2c8ea227caac52dfe29e8549d562ad0b3fc7abcd2f19136438a78592b29d561a217c877cbd4af7985924a79224f9465febf1e652c3a9e643afdfefb13618d56498af79b2423a56b3d4656511474589261b4af4754679d055610e633cc15a877f9e6a37d89b32c24e6b26f0b55a8c1fe7ca53274e88921729142ab8ea4c4292e7cbcd7e9110b3ce9626c872fc3c88943b5c97c9e1a2c55525f49192970ab112f3142935897f278e842c91926bf4dcc40f265ac646d710b48eb22630b48e97250d71131155889499961164dc8cb33cc3c95e48a4d7f1dae885a5e893242450e5fbe4859e6af05fd750a1f2bf4bd2e18cf3a5bfc2a711558ff4bd2617eff599e7271e655996978b3112933cd7f1da2ad434529a6931868528f63790f0b17b239294d1ae42d0f253087fc942fe4697c364e4c43e97a2f5ae4ddeb4d1ae52c64cbe630d4b96d21679a465fa5e98c342ce5e4bdfe7ad350a3ed233d491923939fe4c5117aafc9189b988d749e4a21679cddeb5922213af533c2fcab325eb0b48e4a3cd27948c94443d56651c2c51bfca7a1a64bcc28d372398d2eba12a116f316a64acc5faad0a6d0af49c97ac8cf0b328d572916651c2c51bfc7ca6294bce96979f41474b7f8872fdea16679afcfb4647f936c9428ab1feb33cd2e146ff2acf393a768ac1))
(br 124
(k 9 15 0x508a186a14b5142a921a6288715685a8d4268abc4bd6a2d5121372f23e4be66a35092f68bfc2cca35089bc2d4b55bd426c938f99e10d3447d8f888a1c7d62d0556314cf19e8fbfdf7131133fdf62262a53731136d15a89ba470b2bc6593649946ff04dbfdf7132161a30b96bd542670b526afb1ff2d8f89b146a13459e1121e53628d425f88552da32d8584b5267fc7c4d92d509a2cf04bd262fd46a1a284b96a9b1325aafca196c2c2d63e678ab284b50935097a2ba935aafe166105fcc45fa84d1858fb126bf17ea18992d7aca6aa0ff8f99e85d2c919261a25ac2d972f07da6e62868ab44867cc52723e99bfd42688a12adeaa3068ca4a0c7d5647c4db3df7139ca4425dfe12297858ff1469167822d423ecd23ed22ff094a8516f54e89d33c4d91f59a5c67c9d6a1eb0b1fecf0ab3ee221f5a244c4d9164cd46ff50a747f855c7c55b3e26b507fc7d0b33e96112cb978fb07f21e3eab898439568914242d1f55a743fd42cf51a46720a197a4619efb89a6c7aa5e33e2642c50b3cc543acc4498a3fd4e3fd9ea354ab4898b33ec559674b1ff2f09d4d97349957138f89797e2bd663d4d12fd26750897a95d5faae16c91352fcfb8988c9f71367897bd666182304488911f52741558913057e53df713948a13045fb44315521528996cc45fabc929a213350cdd0e14268cdd46284c92aa8cccca73465e1a32d26ec15fbd616f3)
(k 9 14 0xb11525895ef314e8590b58b5c5a95258889ace3e0af35d633925a509262c56a0ea9b54cc616c92162668fa8d0b9c825e9b98c2d921671f3152306f1928ca634b59c2dae2c4559425f9339cb1498a26cf12f116a5963196b8284855fa96630b79b04555227987f9e626ef385a84ab051ccd0b79afc037a8e6f0b5090b55ce5821522a55624ca33ccacaae730b266858f394afc4982768948ca5562845f92955b15e609155ca60e18244a8c932964e448a72af51aaca49e694afe172d6884e61af3098acdff1f055a265a15679a5a9116655858d75e6c112a58aa6623045990d79d2c79cbe730b059c4e7222c2ad122444aa26a949b465b2964860bfc58ca44e4b13065e2c5e73309d9433954857bcd822c4a93064a0974ea7254a84b119279b06670b8cbd45396a3fc2a55b137d9390c949898a453955a9cd119248ca3488b715a2ad22cf899aefb94859a842baff59854c3526c9182305eaab1ead12aa6596624c52acc5752667c9cd71365accf55c4e1ab5166518ad2dccf8982cd93454e5fefb8f88ec8cbf0b12fe622cd23a48b12fe86c91824be46284c18c835caf86952b31529364a9c6b86baac5f8f29b9185299f2f2fc6b9fe87598b146452a3aa11fe489928ea2526b51316495a6b939325ea26f398e82a63aa52869babcd796b461711)))))))
(br 96
(br 129
(br 128
(br 107
(k 9 15 0x4cc4d85b4f9668d04d95f0b9984693a9f2dc642d9222454afb0c39ba362769b46e461664dc6c164bd8ca468f8594b2cc9b27691a7c8ca3659e469779ad4a682bced4d929154950d536464351908b99c55e60af36d750d948b72bc7da7c6793e5ba2c5a9129b0f35aacc3ed3e246b71ad36590f3246b74d90b57b467a791223cd0b998bd1366d1064d88d4f4ca8a97b338c92949432ccd921358cc2d1b22c9aa7a47d2546ca5c56b25b0b6445173f23623f3579a5d6a0b645b0d3b08b619670b87a1c18769186911064dcce4623686ca53506bae93b25648b310e4a50b45b0e1e4f45b9372927b117da542329922a15f239ead45b92efb4182de662f46d92c645a64a0ce5a4b67d99b248d93d7991948e764348ca473d5b93b0df0b15d5b85ed651f2392ad451d3b5b9334bbed361e43eb2487a6566b10b730d9208352a9a2953b19035d2e6a166295064dcf452c3676b51860d64eced36c97990d0f222d4b3d21ac90589f4d129ea5a68296ae8325c4592e41937630a54dd3e7b190c31874fa688b20d3b53e7b0f8583dabc35a7cc316a8a8f6b30fa4c8b75a85acecd62d4774ea6e472121e7d89a9a31943cfb6186d6787dd1c9eb3e224d4a588ad2e6ab5137a689bcf54da384ecce6b197989f0b53693e68b3c8f9ec08d3392ecfb3846a64c32d4ea1329f33e4a6b09d688891ad3213aa179899618c3345295ba6c1cc5b29e6b67c6c9b93e9987b27c534b6b7a3bee46a3)
(br 97
(k 9 19 0x5c8f32ba0e9f14220e6b4aabc5195e234fb5c8c93ed3614d2f53f2f29b2119ea35099c2accf888b532488bee5e91a4277111485425aa324cd21649354f52b42e1e872321474792c3cadc50907599be1e2559228df62d495a6719325e62d4c93ee5e1425986d479e43ba8c959f695918b51f42dd2a59a342cd1a50d342d5673d858c928455c67ae89fa689b3ecb39e9e45b9669514211a5ecce326486d25ebd5a90b16e1e871362329b99a162475d16f4d8f94d29b1f7da8d1211a55acc8f031a6d464aadc44495c8542286325a9921433929695c4450c2e1e874e95709099e571920f2325e27ccefb6783bd5c8f95722b479594721d0799c644be42929079ab244853d11e5704ae434d2f54267a3a0f230ee136b49474733bec2457aa690b9e850a54bd9c81dd47293cc438a12d51f0bae89b52d2b90cdcd7591233693751a42147390a385c94254bd999352f547231352d8bd9990b48d3551c644ec854228cab1e41e51e2847943c2e1e21d2f0772de9a9564bd4889928789ec64869079ac3d1695891a6b212d6798791ae473d19e4dcd6a355833947294bdf727)
(k 9 13 0x4344461a4bd233cd0b35cf43ccab2844f90e8b35cd43ec27a86c8e429726abf45885cf45acd52155b3c4969a1acfb9e84d99c97908a68fb9eac48693a5358b215b8d14942ac976896b3d1a216f231431945957216795d16a464b590b3c0d721aeafc358ab116b56784db456e2475d2d5673d2ae9090e4b8fb67879ca5215f82feba8b272fb5bc3572464c943c0d6993dc842f4d6b515646d0e79a0ebf10e43c9b4a84ad0fa6a1ac59087d4342d61a2d4fa9b58add5f3b048c44d64f8b4a7cb99785753e919186b1f6244d69f518519ad562529aa225ca2c48aac4a67b190b5484a505fad67a914593d242b91219ea455723678bd246879ec43435cf56a3cc3dc8eba7dae5672712191826d2a51c8c2c97a43d193252b0b9289ec3c9094723688bd3240f32191d748c851ade46575932559850a2c488da90aac4fda24869e5ba4ea30a33e8a35ec659e137919239286b33d0b9a9254669a6d12f48d1622cd610a5ca2cd1266aa4949959cf42428589191a2cd1a4890a47554c83ce666f22c998ca757ef5)))
(br 122
(k 9 15 0x79a8c3ccd751b0c25d3651adc829e6ab25e2de5ac90da51a1e13e7f9e6a36b8ab1232ada2a35b90f14255a8d87391395987fce5460da87accb70faa3a0a6625a5b21a96a8d87190a32ccb730d4248d562ac1ff2d41566991fed115650b0e422cc87a4251b0e324e44dc6421e3221e879ca8428642246a38cb5c137233fc28d32f390851936f38cafe669d11f4ce1a21f4151c799af338c882a6c12e799187d13e998f87d22e8eb31054d83cc349d4c9231e4fad71161ad32265e621a3ea6e66bf90ac43ccb32dcab06b96e8ba3a67059c8d11ae990971e51f51d32b30bf276b79185bd1e0a8b28e0d15bd1e46ab90b145f8bf969252852343c86b244594616e6bd664a1425598ab7688559b4acc3ca5a8d872d24a15747c956e2cc8b2af256b8670de8711223ceab70da4eb5d87059c825c8751ce49cd3c87c9421e1e0de43ccde6bf13a20b39369464e61eb704ca249d12d4493b59439250db398284dccd62d7047a565a21e8f2dc8725a5e99d121853a1d50f3cd46c38cc2c42e5a2449723e85a8c1ad0b51c8c24ea391aac4cd4628cde28c9109d48b14559b53345899a8448d46d761c16720b5aca8b97d549dbcc619165197e4bd3b4b9572d097285a235d46618c52e4488b7aaafc8693aa145820da2b71224ad170755c8c2554655861ae65a2728b8688b2fc558d7314a145987394ec16420b64ca7c9d81f6ae8399a5c4caac3ea1a4e9572d92d1426ba76422fcab3685091e6ba5cbf99a2c2669099c4396c8b50956c31422dc9712399a16a19c92712e5f93556543337988b2674b6ba8e32cf)
(br 136
(k 9 16 0x7d89b68aacb3044a2ca3bee26b708f689565649394b26eb267292915084dadd92c324a6882ba0e146b721e92a1142d161843a1e4facc414ce5190f4390f51ca395c87a1ca4a567dadc55a1f07acb0ca4bfc0d646a8e920d696a8da21f6afadcc313e518b74dc8e7ad744c543261a44cd77d8c944c3ed23aeb5e4a136d78a90f21efb2d4bf2428787d5aabd1305b9e4fa27cb728df628c3e9129b5ab5e7a1f659851becb56bcf41f5664f5af190fa2d4fb16a7dc4d6e3242333b48d36b516e2dd46fb6bc368eb11561056ba7cab4582928d45adc45afc106bf5288b1f55eab92852946b70bf5295eab688b48955c89cd1e26b708b28ea34f88b2720ea5996a8d6ed77db1434441ad56e5a45ad1c92883315a2b75790f2fc5f9f44388f2fc96a7a873aad42acead15c88cc94d12d4575254db2496a322dc9764acc4588b64afdfe0abaca3c4887987adc33829f37a4a8489488aca84aca261e876190f0f6750893c90e4aadc284973e92d43d1921e8945850a1d6ab31a221d6a55cc9036c650eb558a6c5e90ec36bc2c4ba261424f9625b6b8973eca1344245f6c512b4b97f270754b8915fbfc5f8a113e972fe422fca14885565a8688f9ea7d6ab90a7c852e1a25cc853d5a85acf6322845ca7e0a27f054f5f6d74583696a90a0c91123270b713036c85162428b3a8fb2d53e0fa36a2c25d079ead4fb48ae5562fc92a4427a5ad2caba3c4c1f4915096a5fbfc4a5a21f632458d114244ad636d75193d14b4f8a36bad45193f51cb628e9f91848a1ca399e96a10ce47bec2427741d1607945912b94f90720ea148aad86cf)
(br 130
(k 9 16 0x509671916ed105aacd0e3456eb90ce1b45d438950d14653946a84b327268a328f5b8509a22ea1e9ec317212b3d15ed19493d8cb5c43d6621c7d916464d14185ca2e66b789939465fe23c5e9ac4e5ff3721c99add860b522e8f3d252d10b55ec65ae244b93fc2b287798872de1ec30c32dd464db5c3ec87b456e1e759324b7618990b751936d1146c36bca45350d16f156194117b156bc663e25c5aa1c43afcb70368bb59438164a14dccc689b56ec31326184dadda24f50d9c8c3272b58cb5e16891476b81bc872dd2a50b0e6611f2515953d1292b5e1617e61ccc5b97e8f8d785c964208b5bc4c155ac992a14394b5553d143595bb0c4e5861867da567a1bc36ade4ad794843b0cd716e4d89ec552110e5bccd86485af598ca7494956192bf09d4f50d48ade2626cbf23ea3acdfe2555e4a49ca2442e7294c9424f4729e06fa9a6e4b0b9c8993ee530d0db196bac45b851916b75c848972b716ed15787d9e6a31f62961edf6a36883ee1b4742d16b76b84b90f459f6b909189913117333ed72b708b4f9235184f96e8b14628d6efba382456e8b85b5e722dcd116e9103ba456e22c1e56ed151b5c25d662dc95a9f2d43516b990b144e529508bf4e64a1232fe428b628a3252ab688d116e2ada29ca462625719048a2d43397f8a3133ac8b50f3accce329484693a86904aba4f339ca841dc8754893bcd4624556d16181a28ca5d6a2d4914a42d67f197da0c226728c844a456e8b1394f9294e542c31862532514319a5929096d66534b6891952d16a36b84389e93d9cd653ec32869ea1a24529086a5e9f2162927434a192da7a1b211e71927a86ce6668b272434d130e4229f2162aad72cf)
(k 9 14 0x2fcc3087ca50e12228c8b87ca56f132665192279bfc998a5ad5e659cb73fc26d6a99bcc87043ccde652c6b7fa8e32186b5a26a394b5c19287a1e267f9293fd6e10e5b1fe4664ea3618c32ccb72465b9fea30a35ba6daf1f1e6325fe618648b75ad2c64ca45a92e3c89926c97136b59ec65af0b1f63eca3a72b516a3eb25363247d89b64ca6262d44db25fe1f6879931307d64bfd6613342d223fd0b14a7fbce9264c843fcfa52c641f59226d4a2dcc989a4f295f816aaf79a0c8789f6492eb307996e7d8c9332421dd2242cf31dcb67d6490b23c21e171b27646539859feb727af35a899c6412a36ccd6f297da6c8783cd067d8c84e6daf309b2dbfd6a0b794c8df6a36bac43cd725b9ae3fcd727635d4a4ecab5ca2c5f81ae46a36ba664210f245f6b70655b9e648a1eaf123270a3a8c489475361e8b5bc4c1ed464584594751addf6d794b1496a32908fb898c31278ca942fd167da46b94f812e99909218ca0c4652e5fae445bfc5a942c3798a348451a524ee42971460a35a9328390c8c0b541ced2e294b517321458b56188920c45a367d51c64116b794bedaecf)))))
(br 135
(br 97
(br 83
(k 9 16 0x48c6494328d128cc342dca391bd423e94c05251115ecc50d449334953128a98ca5a240451ccdea444afcc488a63159ec1417b5928df27a88ac7cd123ef58291f1ea1eb398f84a946a19482e946a18abe428485948d14c62a4563f058992115ef305b4a947294042e92a5192179bd511059deb311677ace6660debd436523d5238087acc491ce5119e85ecc4d116e91a233d8ac16967b2224f5ea5e854bd4989119e9337aa14a588aa248537af60a4a4a6c552107b4e898c557b05508c92b28993d2ea0c26592509ec2862a9e82ea84f68757cac2988299c4f5927f259192848727ea7aae1a254abcf52f6662dc8fa5c15064f4535293d4de950b74187aa148937c14688a65353d5ba1cb60b6a151c2c829054f49eb463e88844c157a274992c63ce7a85a15ea11158d0a2662b3d3444290e5310522a9eaf468c7cf5899ecb6ab11f7c91113d5b90d10a8fbe5113d96d2a0fb194344046f9ea32bd14d3d8b64f420c64df1f17a36c4546fb)
(br 78
(k 8 14 0x12917a94a4a4b43fa6685af51f98a242f6664f5318589896e3e95107949214e64a454968a316d7b3347c22e5644c2e62a107dd150a2d85b3ed7a226b323c21ca38f9f416e4fd150a8f97a951474ce264a91f4ccacc2d0e4cd46a18c92d47c5591541af44d50e51a85a2f910e5190bab90b0a195a168713e4396c5589e889acc162a7f142a35e8559f71508730a2a5b12a49d15448ab1bda2a38fc049e9a22dcf64151655a561fc8f8fea37d855b4451a3cb712b15933c654220ca11f441cc45594254d65a28785c440b74b8f8a999a161eca596c99a2c548d78290f0b4193952ca594b2dc7c1af3951ccc479594394b2673951c2d421667f0a968a1d56f5)
(k 9 14 0x4e4b929f311722732d2bd2b3d344968bd2b32d0af408df4d8c9a205b4aaa4a312a68abe7af904795359968a34b632264852a447a8e620af2ba3c672dca6aca2e6b28710e5ba8e72f51294c69a9ea42284a5a3ea7abcf512a51af6722473d146bd938578a125695a28f52bc6f2de734d15f3d0a325672bd308a31f2266a3a6a84829f234646af146bd8ac044c5663e8869ec8b2ac88bed720ab3ec4d050a3968fafb68868a227aa2c3ea1a5e8f516c7b12abd30a2b4b166ab117a58d18fbee02415254044055e2dab9256225ed3c469526b92d47c2acaf115c90117af944428e225e94557ce48512d47d577ca22a94acf49691a2a50e28d7a20d562f53d8093d139accb5f24b43c9f4bd8a8549bc9695e54d660ad126a888c99889ac05114c52d30855cf531157114293d2f52d54899254a30fa2557a799cbd6167f1567d87da7c43aac3cd3e6b8f31ed0ea92d90544482a1a436d67b222ab3ed462ac95156a325a9e8ab2857a54a1c509464f4bd1472d5485ba550af51ea8fa5a5e847b5cb742868cb4bd5488525aa9948accb436bd4bd9cc16160febd13d4f883cf5562ac5596e3e27dea5350d509332af0b3ed4610e4f99c5993e559fd7a618082ae225ea7ca90ab27e225ed2c286162a50b2acfe2ac8885d20d1150d2d592da1c9892d2865313088cf4b21168985b46cc488cf55227a9f2aca7a822ae7a5d6885091f3342c42d0e6b96c6b9663da16559fd7b051f68584396e48dae7b2acfb8fa220fa3d956858fb6b96e4784a4f6872de1b6f50a8e2a89)))
(br 89
(br 122
(k 8 13 0x13909f2acb76293d47d4ef913b5389ea9e221314858a4854f3d2629ec062f1b0de8ba824c86f35c7d3f8b4cc5210fe7da384baac5ba2c988790fb5590c5c25eb616e8b1fc9755d058a2f49cc96020de1e556970fab735c6bc963e19ca593e3784190ad75b96c29a67324d28b0df1b14b4e63e0a9a5a0e7a2634b15582ce525809ec5c9398984c9733d90962ab53c8c49df221e6212e9913b32ae642486c60c98b8c93f8ab3254f314842ae62264a790d1d62505350ab53ce421eb622caba388753cc58a2735544c9d88725d57418fbcc9c8a5b5e6210f19479394c4272b721e2221c979886f2dc878ccfc8c9e69e079abc64226332d29aa791f318b8892642f8a3438c957a3c20287b79521bcd72b2879c9e64b0b)
(k 9 15 0x4c52d47c45ca45389498b3b45c14434bd5388547d8af90892c50e2c56e1924ccf42acb5285e664a254e27483a1a2af158c857de6fb2ae7aa70879d8fb8fb15f27d07b919e645c4f8f7238091b1178da1c46df29f043a2df2f36282dcf51b10da78c99e9ec4a5178da1c9e8319f6321ec5092a43cee1af3539010cf19232a745c29d2a25c792358a809012228ac957e2d43d8a9284b543a9e334522292888a1d8a21c7b29e334f85abc15f3d8b8b77d8b714f36a1c2d54f43abe163ed010af9e8f9115b6a7b11a7c2d073f885cb43ce831f22644e5a5063f0d0abcee2e7dc048fa367d8b716a8785c451227689c351113e5b85b55a363e511918af79cf48695e88c1c4351249c8dcb51124eaf1f288cee7b172160f28b3e5059d83796e8b2ac55c165a22d5e22c45aac4b843a35170b88d3c8fa5a28e22fb6294f2228aa1c2be3221e0282d34899059da3e1ec875781750aab13e1750eb588cf43ce2657a3e224948d21fcba2dc145a9428716aa7a33219dc354eb914e494142a33da9c8b5b880c5e360831be3e3f89eadd4e5b2031b22aa0a3e3f8434c329404938f942cf44488950c554e7b91880911454a5c154f98a4a20c539013e5327b0952a5064c9be7a4d2329ea2e92939415111315ea2257c569f290accb63215f5953e4a116832bc25602999e9e616d7))
(br 85
(k 8 14 0x9ec452d5c862a1deb0b15e631ea57a0c2033b9084494f86a027914e41da222e9f055c825c5d5cc15ea4048285061b3b47cf2c557c8c1f28ab155e314225a30b7a90b07d45b14895ca8c0eeb98f93a12529a3c8318cd123e47d06a308594a0a2bdf24e5ea8b62929414869053e6ae853d54f131f24d53d4b5114054a4052d5c8b912986c4c8598a8085ae531386cec309a251973110d1858c57c9238090186862be5114047aaf06d85891588996288b2328344d3a22e9294e8724444d4e29d6262a2c4f5f29d1ebd69608ba7c2cfb10b5cc145898a15f233cc52cfe55d4f1394c345c8a7c8d5f010919f44668f0d5898a48e02175232228ca634f85bd50a1053d68f13037458f6202a33b894a82c5404fe4f4f54354f2393886c4c5ccb4919e614b5789a84529731122649d1791886be51979abe2abf)
(k 9 13 0x8ba0c5cafc9d9115c8956b8adcecf989843676b12664f616267011f30b4a962d744d06b728e628f55381f6428cbd44892eaf2d8af2621f632f5858af2628c9a2f521a14786a648ca427d7aac425df213b8ca4294abe1a2428ca144ee7a59e66977aa9c2e50a14f132e5424650d57c54f6f32022e42850d8aabcf553a2e454c518a7dc444cd3a62bd53e14eaf07d2652ef58586294e14ea18ac4c29e1a0a1434f6a78aabc6284ccc43dc6616f5798fb14f21e230b10d5398a0f33925e021a31f26668cb6167dae4628a7b1418b3d464c28385abc48caf80843c5d8a273014f54e8f91920b3d1128c953250c245d2e54cc48b9a32d0a729ac522ce616f50b19091f7a850a9c58a5a8b162fb9487aa84b91425ca9c8f94ed115e7aa2e0a4a51522a7dc7c579427ab147a93350a75f3135b888c0496911484f2f5222fb0a0a3e7d16280a3e99344456bea73dc8c22e52275f21435b14e68c7e0a4f49ea9b394348bbd6365352d14f117daddaea3))))
(br 141
(br 89
(br 128
(k 8 14 0x22226546a110a1754288afc2dce6518fe4bc8c25cb78f8fefb2b22f51742cde91843a2622b508516e731e697abb244452fa2894a4688d2c36a6eba46429e7723232b7a68b51fc888b597a261a4ed119eae4193455366217e7dd1425df74d9793910a4bd144ed7f5d2461cc8525e3222e8525d7f4d90bfc4487f28c9714628d36a1918456b27926452d238aa245262226e91d24995ecf56a434aea429b2222650b3d64828d424ba9c9ead45ec9632d716a8b9379e93d8c9175f8972fdfe465072ba5ad6486c8422d2545d1a27d6b3d0f6bf9194b11b2111a4cafc42eae53cf592af1163ca42484793f8af12a7f0bd4ca8caec854227b170fe51d7453c852e1219ca5e4bd212aed6a724255c963248c3fd3aa6a7b1713a1e52b2513a36a657e5a4131abd2cfa0a7a5cc4db5d24eab89553cf592f5)
(k 9 14 0x5aa1cb716a55a9c5aa9e29cb58cabc5b8a72dd72fb25a7da32ff10b7f90b578af62be462853bfcb71214b5fe972ae3e14e5ba8cab1194b5469785bd47d822622b92be1a2e4852bdf24844ca5cbf4b5ea15ec529d1125a264a791bd67a2e45a8b97dc444da32f91fe25ca78cbd63e1313fa6c92a626292f8cbfc8f9422d53d16a8d88ae4284fe3e56aaf8aa7c28c7f8a8ab2fc978587da9e26232a75791f31421caf45a7645542a75c83150f1310d4661612f19538bf62abc6294f0af3ea1b1953ae5f248c90a9c5fb1412ea78cc7c263179689729e330b7abcc8f9139e8ff2329eabe1612557c2df2574a495ea72271f15f0b86855d2e2af173fc4415f5d12a3ed1622a70ff2bca59fd4f1f1165792d4f52e29cda41c9fa9d173fc2deac904f65a8ca2ca714225d0eb585813e6b21d6a12325cfb112bd92a70b59d8c92d44ca5e5e0892c52f190be25e76c979c7c91851bce3245c1be96505354be32f348d6b150fe14fa49214c9bd2e1fd1944531485921bc871e56b0b86853c8d1111153b2429e323fd1164c7c1fd2e0f27f12a6d64c2dead7))
(br 81
(k 9 14 0x62cb5f6b911985bfc628a185bd422ca785818e2aa70f71f7d8fb1429d7c8c50c588cc457c5ecbdf7138688593962a844496262a5dea9112a47d722bc7aa5c88bed8a9f0b525d36285724541a29ec2eb26157897285ea12e9b2e45ebfca7abc2455e1f4d14b8af50bd6464cca4bfcf522a30abe3212e9b23eb925eff7dc0412ea144de622ad10a18cc4cff7c85a92d50a32ff14a9f15622d1729d42918888b9322925ea5e469b24652c9c538bd918bd0fa4ca8632ff80b3c11725e630b7a91725c2ad4257c5450b3df21fe223295ba9c7f9117ab14cfaa8c533cf919f1109aa658af54f822ea5968c5455433115e89be44353d538a70f6978584ccc4f962bd5e612e93a94ff1365c8952754d7fa84a2845cb29b49cffa48a53fd8b111e6515278b9337fabc2e8ab3cd1725499131464c239d34da1a41a51755285194ebd602bf18a8f897438b53ed6e0d32d67867cb4fb8b896a5c57a3eb525afb798c51216299f2d2be4607b919fe9716e8ba46b51591a34d8cc7c2644a9368d91abc7f895919591662a1f6b71497dbfcaea42264ee2c92b23a6a86022932311a8c89ba47495acf496bfc0facf4b91f404464fa25b5744b3d6b0d13d80a5212345e7b498a84556f2913d3fc5d8afb889334b42bb013ac8c5894e2ba68c8e02f325aff1324866688813323ae9f49d80a85ead7)
(br 85
(k 9 15 0x4050b2e4c51727aa9c489927c8c9869eb4b05c94e91326162461a4e453b24917a826cb931a5c8c86b919cc344d6af80cf43d53a434f51f2869ea7353888cad8a23273136296765c86b5786b0d73d275eb2380c849c888a52a745c4c27b23809f254c8685752eb148603234d89104ba9cd19e93b90c054a0ef0111186a033d0f94365a3e501436864350191c85723e50789b3c5c90b7a90d3255e4350144433eaa1b602b9091278c54064ef508ac362e838f94364e7a92764853a16027f21a628359b435a4602af91862a5267c4494a2af98989da443ee9311192f51f3293145c922cf1f241ca758d222227c9a2912e53f150a5324da1eb5314a64cedf20594ea9c4eb46220daa733c4ed313d4da7f27632663638b85c9373b2bcf50fb9395d4562e7f10d57662939ea911318bc86470139842c051544c263158694945e0273080d162eaf052e2e9bc2c9e42d014284c62f0139bd5e6bf)
(br 77
(k 9 15 0x9b9927d95e32431c052f332c65393a588b14f90b648f527a90a15152bc2897a31a5e03230ba3c8bd29a5ea7a536431980911404f543592731425a89ec450d3d4af64894c45f71312942c43572989fe89c55224f4b122639c553e4a53321a266470b6491925cfb03727d0a8a8fe579174bc8c53a2e738093b2aa4850a53d5f3d12eb1050ac69798c2c4661a9e93a45c86a5d620c94bcc51985bd44b857a9e52f9053c8ca5326765095e2844695c4295e7aa9ce63452f01089c355e21c9f50c55e6bf098c8d1317239a26fb0c63ece689be5222468b9f21cc7f88bed3e2442b2529ff537d9ccae93d1b52142a2a14efb3989bbeca13f93d2c47f484914bc8e021cc8c93729e433b44c48d167d97e22a7f50cc49b9f621d42284fe034ced7ea739c0453be414323ae9492f5f611ab9295a229d3314f2114e7d8b14f66731869f29779b3c4f65a1eb3d5666e3d5011eb2d0df194b8f5202b507986864c5c997acb44ba5e224cf3ca43193985797a88d3c44929264fe679e42be0288a545792eb116a266cf4bcbc578cf86a2250c8646131679632313367cbc9e9621ce5e5081ae93234cc4cd2a1ac5d979cd7b01048b3c679fe461fc27d179ea9cb1b3ce7117d898a32a4a5c595f64cd2ecf0c94593316a64d252e89232988b529caf45864d74979dcf423e9ea5d4e266a4a959f210af649f6464fb0c6b54bac499a42485195884be32a72c49e962c98684bcb44f65ac92b258c6616f50aca7a5b8c852992859b87a94273162af918bd22ca17d8536661930da4cbc3261a464c9a6c843d4bd2bd3b9194a575933d1a22e86f1ec873e93a2328a924999757b594bc05e6d7)
(k 8 13 0x4fa9d7323088c55015cc5c48d3380bfc4a94e45488b15014cd724544bcb1a4c05fe091326531189adc24622292a7286024344b96f2d0f24a97f115c83a923111625fc05fecf19e8b8ff45d2f8093d4bc2d67acf27a62c4e22d709ec05a25082452e3fc05f6242a109dc3486a7af5649f67f119ab90d90a5d4e25cc914e85bd5015790b31427aaf649f6a70c95398a27a3cb2616f5142142b51424f5eac93ed4e3249557c051629c464fb5c87dd649dc35ae7fa5c2d5193ed7214a5c8b56ba5c14a7d4b93d5aa9c97a9aa18091912e50cc45393d2433b4bae44b93d4846916d6a4bdf6d786a2d9e4dc50a1a3e852c3486cc4f53fd327d9a2970f5ab886cecafbd4ff4b8a52aef53f94f1157ca03571213d513afa9f0d57a9d7ef3)))))
(br 87
(k 9 15 0x1470151527051a7c6b93e45c9928cb580c9eb627a8ca4b4520b390f29f0a727d46d714628cb593c0696b30d79184f96f237c868ade0a2fdfe414496969c9ae16b4b4fc8cff5989f3fcb74d85bc145bbe557131a2123559f452d6ab32464ac7fc6523434d6a18092b1230522682886c8eb64369695a854ec310648d463458620b2126e0fa59344bd91a5b1112d5089b3456a8287b0a73da8d7ef910d538a30b547b0c2651a5a94b51acceb19a38418e620c62c4eae18ab7b1aac2a459509194154ec39590d284b93442451668b144164210ea1173053f94f55c53d054650f4b5184399c929728c9d56ab3086a9d42285a2c39c85bac49096aabacdaf0b0d72c45ea9e3235ca75c8a74cd296292d1fca714ebf1666b8bd0839096a5f9274cd23519f54f1920a35e322465f9f54eb9035d1b3d28e462668d8287d22e8d5fb15f21f2b526c296795ab5ca12aebf17ec511910b41936b56bac44cc294a3a5a0e325091948c26b49465174b5a9194a4a126ca5c2d7ea78682b27945b5c83a4eb306399a56bf26a9585997b47938bd17b4799c6423e93accbda39212f5ff0509b7fa4e1e4a59ec9b6bc8e02f3)
(br 81
(br 94
(k 7 11 0x1a67248c2c7d94e4dbfc26d4268c4c5080faf968d2e261f4a1344ff8588c9f4d12444150d41c4c53bcd36cf2027d8977989b2462ddf68c8a7799f62642cfb7facc3e93316b4b11f233ee0253823d3afb6889d202752023aa1c1ec8f11924f23339ae9619c8785936cf0479d47d8ca9d42c3)
(br 80
(k 9 14 0x1316797e68c2c3456efb10b3eeb226cd17c90b14efb14f0da4b0c2dc3aae4ff858ff122bf2ddf62328d2743d90e5f89b52d9e20d6ef913648c362652410e9d68be443a5253c342a6327561d1c45d6e264cf2de1621ab75c93342ca5b3cb37f83fcf6a721c4654b4391952d4ecf156418548c6fb998abab8539a29120c345f267a5ade26087679748d0cf689f43ee9e9d16e53c3587390aea9b059b88baae6313a4394e59a59273fc47916c39192345cb7127a49335f96eff14e938a72cb0df70114e52d0e10e4bcc53625ca712e877f8132a78c9f572032a32871f69713116a594b8cbfc4ba6d9e4cd172e41f6ae1ed4f131010c7310c74999863a5bfd7e4c499c654749c52cab2e8de8706f8c84ea1b19a58a4c9df6a761bcc10e59a594b26df2053accd1a59ec8093a3f99e9b918d1116a5c6444a32175a3058988d25c54a1c29c59a59ec44d3182a5a2347b21e9649d338ca2c8fa469987b21d3a678fe9b7987cbfc4cc7f31bcca3a4e7f87f29d27919ec51d124e87d2254ec309e99addf6d7)
(k 8 13 0x42cf344c449a2c314727ca5bce6231522ff11291905296ff8990d0b586a24c579848b14897db5c2698a2dcd73aae46887cc8c98c2c6196efba391742cb9166ff16f13172c39c8cf1fe44accc57987cc8c57ccf5a95d3460b131064d845c351262bcc3fd27358ff3ce6648d1718a44bcc989f2ff3fbedae69035b5c9b5a868a7c68c060a202c33fc4cd361e4809f269134d1a5b5e462726bad4ab0cf2de96558ab16e46f90b9a39ae35da22e4d17cc162618648d0520a896bd6c96a465056b4ce3235c4392e5f8292319e5b7ca6cab7989b2e4ff22e3464e1031927a2069a6553b0c619f227d397f923202ff99addf71f272b1a4e619ae30cd749e020d130e73370fa224b934587231726288368cb61642cab3fc53b0cd713e123315b8bf7f833cdd1709f22e6744adca761d2df711)))
(br 147
(k 9 13 0x45c45d233fd42bf0c5285f63ec3fa84975385aa142ea0aa14585c88cccd429720a96834972a925a8c89782cad428b67bcc14291a18829fe260525727f3ad1c914064614288c047cc4d9e79aac8282350d50ae53e2d6020fe7b6b8558a15ca7c91b5e261727f2d4285729f149515ff017d8b510aab16afb1f2508a13d9561f5f67f1494843594eb54292d535492a5428b79acc0bd2853e284b5479ae462cc5994f0516653a844688717a68a45421429f0a12f6668f5a9ae9623c7c96b2d05391e43a85f31903b1ad424f89d266a1222b5478565226f53c16560f941d0e53cac13e6b509194154ef35594913e2853a414a153a4447ad5f64049e972688bd80c14929f2b505ec060a7b21a449a28088979aac5c91268905202f33e63e1ae5c9a2f942becfe4145991eab112b520a5586bae4895aa1491c448285d1f50d4482c922809e68720ad74e90506ba5bcc80c8c3e51190a0b2b67a8516c3)
(br 153
(k 9 13 0x82a5a8b09cc15060bd98c1522cf0a38b7319689150afc5ea6e2f6462f6324c4acbe65ad720a9699e55caba5b0d2857f1310142c4fd1d724d8a725dfe096c14bf5c85fa9dfe8b1727fa5d9e2629b202ff2267f90520ab944cff96a2d6e25c33c7f3c9629b16e67831c4dfe1bc4a54d96adcacb3e168b6bbec285160a145a9dfe3fc2328750a2d7208798cb443a8441531509fc2ae204bdacc16627fa5d361195289b136815c9fe851fe3fd314da857e3ec285f69f152409315e85ec66167da5ca4a027d8294ba43a9e32508a11f29f96a2c4342357b01918f99685a96c2a4b12d8f9429595ea5e324b4bd2c5f61e48750a6daef310d8c8b95a8d12e60a4649b16a82a2482b443e56a2632b82ae65a11b5720a8910e9d21a97886a0e6f439193c9194ad3745cacc1e0acf5086b35c2f602449012949f5c8f914b809f31f1f32d22698a027caf536b50a929cbd9882244d4daf60240454a357268c14fec3)
(k 9 15 0x3ed1948c798a791c8479a162dc89a9e46b511918705859e62ad1914e465312e56e6bc16275722679847966c38587f972b30ce34506c307f9a4a39367f90f3159bccd73f8b72ac5596d22216bf1fe5cacc3f9121fc875cb0c7f98679b5c5f9a25cb3d6b2d20221de63ed2310ef367891ae4a3c4d7e3ecf36b8d720a9d29690a1a21cd782b3d86a10bf9181cd72ab2fc5fc8c2ad72b3858b92fccf3fc67b5df625a4f66f0b19f234158711202404ff12927e96d7599312fc33d7a9116e33cb7b1a0cab1feb324633d065245aa1d66d7858bf1534d880afd72cf20aff0830bd1e4b141c8d9ed72161069b6791f1229b5b839b3cb7202b35c8809226317e737f885a0daf4b7d86797efb0a15fa9414287a58a15f8fb1434b67ae44d97e59bfc435012e5495a9f62332f4ac3a9167cd24549125996b2d0a9418cf42c5259f2b45966a11422d4fb448f916b191e4fabda5b5de697))))))))
(br 129
(br 90
(br 128
(br 142
(k 9 14 0x35df62ce9735e4715035d4b1b12652a2d1246c49956af5cda483966679f609b5b9af2316efb8a831907559e6c310b46f0e7db3c2b49b2ad1267aded279050b3ed246d7264879a5c4d90752acc2d2a54493225cb4a2d72cf20e17b27919f6c335907107afa467db0c7db3c7d9161d493325365a67622d9eb73ccbc10d3ed128b25d36116a567893a3cb716e64a943b96e83a6d960c68b26c8a8f3838ab18d1511e649335d91b2d5e13afb11557b2c2368911279918891e62a0f3330f33d4ec5bcfed29b6bac4599f61af4f16f330c235cb73c967411ae59cfe462dcb34fccfa2879b5cb709b5b89d4fc9fc6daf230c36b96efb8a8bd232cf15e4d8f333daeb10977994755926b90c335de642d5635d9e5ba26d2a31967da4e3ce56244b94ed0b3cc448b2b79f848d24b927719838c30fb95ae45c8b77da459e2167996f3f13b2652249d3f1173b5c93b7db3c27ef31e7674b867c6e4e1e426e7e895bc8eba1425996f232364ad335bbee2a12667a2c24e767985ba2d3f67a444d95e52ac4578a52c88515e8150c644ee4e30c9f07e26de69383883a4d6e30c508b7aa9f691679e44b90225d4a3f88b2959e33c9799e79a5c2cc1d26b90c630d022449b3789d8739fc1c5ea76679f659c9c48a5d2652886a6c4dceccf2f56e89b4afc41c8db3e5e33e4e9986ba944dacc9a8cb26cabaac1d9215f5cd54344959e6c22c2b92667a26c329228b1329d19683abeab470cb938ee15ea132c67ae4c94b855b3c4cb2e0e6bd3c8d93a33d163f95e33cb71966b13a5b99ebf488af1ae5b99e632956235c359622459e3749c30d227f2be3ccb79da56af3c89730e790f341ec68b12e6bc6c659866ba74858fe2b8cb46d0735abd322cc9b1952b64d264721)
(br 107
(k 8 15 0x8dacc59a2a9f14a8aadc9ba4ec31354f632cf0cf3293626e3e0d74b2d33d12e4f567418d93d26acf011240a2c97358f33b9eda63209b4ee1a9ea944ed369eacc86841cee7acf9085c913352661128b9ac644353d0af25d62bdac88d9ad73418abcc3791b4650e24221e4a10625cd6224def39eda54a17a871574dc8446d124c8993ccf5660999ec852526a2641174f8da5e7b1967c2c8d93a14acb1225c9128f17a79996991a230d124c99679a74599371b196af0af2759653e37213591b19ecb15d8a8af27e1af309927c9b86c844c96e4f8cb59818de6cb5795f1cc7f0d631966af4dcf4f22dc57bcc1bd7a4c8bd4785eda457abb3d79831abd6e9b0bd57d361e49d478cf0de9b3f825bcc6357b2d621ac44adc9907f274d64da36f313d3c9962434f8db3d4723)
(br 97
(k 8 14 0x10ecf06b47847a64a1439cc5990e48d3633cf3529234c9fc59a0e9a86d41e8a47cb38a88acbc6791543a0f35b685b8ef2326acf24eb322a2ae4649d2b679f426d9626de623c4d932cb3ccfe48d466dae8891fc3fc542ccfe284fb49d9f35222369664ae0e4bc7dcd51167d155a20e8a8cb26e476319e2b50242cab2cd9c49cb79190b32d9e83d548885749cb791bec8593788a5e4deb2282cb93ace7a7925e79890d1c485e73710f2f10e506d727598571e697a1cb78a8abcac4c90f2f25e8cc9d9e21c6b28f2127b1114193cbe0e04ca46427741c3c996265473b96f5907f1dc571222bb3d972791a2c5b85749d662de464f53526a8ca2345839110893e9f650d3c4790f439235bd662a9d059a1e8e939478391926e41cb393a56a59e44ad96c9888a3a6eb38584792c3aa2cab1163bb2cbf28c4f47749d96839ae46af)
(k 9 17 0x4667e444894660ebf232b70f28cb3c2fcb792879058add171946e7b69059cf50d6793d4356f2107dcbca35f85f15c5fd5d41598ab06b4bbcc8ca46cf6581ac9f9dc1d2320e17b692d2fb97a4c2651627a8b91b3c838274793fc8d5648de622d111161328b9ec8d9ecb48c9c0f32546d6e192970a13c956a52ce1620eb12fc59b25e6041d0e58d0596f302ba8e5049135aad9723938c909e93a9b919e441831c8d36b10938d9e6169aaa4e0ebf079d753221d216486b5eace76af10e25f458388fa160d74b9a90797d16da23e91a429bae89b86891cec9188d9ade7279e841cfe4b89ec8ca35788aa467f1dc4f6472713d3fc1cf2ab24e578459ad2ef325e0f342d2fa285f9a88f41cb39ea2479c9c839667f3c91541cf3458acbcd0b57a1d964ec454d60fe790fe9b0fe35a2d0e4452115b1522b0d49cbc45c8c21e7a908508d687a2c2c8390e44883c85154352606d346369735bcd7e0d6972cc9317e3ecb343cfc10f0b09356cbd11a289712393a65079ec6c24d0e23cb32ac9393849d5c65a768749c49d56570cb4ee6a9ec1ce615659d2c4365e9abec93a0f233f9e421a9ec8e4e435211333d4b87715c11b4b9a8b39ec1cf21dc359454d4da9741d7e1e69aa7b1925efb107a29079a9072667b4b43a2d9eb9))))
(br 136
(br 103
(k 9 15 0x7d8ea2c10ea37f845a0d4a48b2c6591b51b5c27a8cb5d1e47446516d75984f61acb1aeb338825c749104ba1ca3969392b32d868b14b67ad7448b310743b0c21d2e21cb67da4ca5a8d5aa91061559693b2b1135bbed263ec35d66cb3f849a3c49adc102d7478bd43b2cb626b1325a4e90e6bb2d461867721d0713a58c74d74584594b1d14b8c851c64459464850679aabfc43b0c8ca5ad7858a915a2b5ae48e3b49043b0c43946d754c962aa104ea4ca303ecad2651a1e2627b1b10e47b2c4e4fa8b1129c8cb23e32837f89714645ac48ea7a96824cf495cb6324752d44a0d4a14a4553d4ba2c8da8daed126a829394d61a0d647c8c32d2e83d2e7a23cb304796e5621df69305d1d51eab9f824c8f8ea1a750ab24e3a868fb1572352eba8908f56c5459926658ab9dd07558a1aacb332c95a3c59c1e973d3c84857e9349c599268735c55aca8a849cee7a978d8ad0ea6ba3c4f8489cd1ec30d74391e4553eb31074889124e5b47aac46c77afa3a2ae0e931f6476864563623d562948710e6d20596979683a86bcae2b491154f9b44f919555ae838d711e9f36cb47da2a12f159089727d7f1d0d7448ab51ceb0d0559d45594b573b89f43838a7d2e2c69da572d48c3ed2e0e4d482a3c856bcf516b9)
(k 9 15 0x435362368949adc5bb5c1173b26c4d996af5b8b76bc8c9093b10e8b26d7e65c1c86849cee3a295134f414a8b9dc75a21a35d0fa7dcf491a327d8eb1d24690a262bb3b8ec353649caf15eb70ab57c1c9ea1aa56585b8da9b28c28c8316d6f231364f50d43a95af4716e32dfe61865bfcc308b54addae186a90bd58b5e4a11665bfc3ed0ec31463f90ed7568a91232b5ae2b456a75861235b9d45b98e3b4916e21d867f9ae10ead54883b0cd75ec9542272569e415f475585fa5e9ea6c18d36b11f6935bc744d91b4997e21c4195b3765bfc0da9b1464ad2d4753d4d90545a256ed7688d71aec30ae4baac2d88651d2b3c836b2cff30cd7968d78da1c9b8c32be0a1662b5972f23665bfc58e6e87b0c8db5d0e4dd0724656823cf25741caf9ea5b4728e83c75567f13d25b4743a0e4153e878ab8e83ed5a87618fb46c97cad7e935cc54599864545cab2b35784dae4c930c509564db2c659868f1962cd3d9babc3a97abf2b8c30c355c8c55a94ee0b949acc2fdfe3255e75152435122be32bd19615d72ab4b850a5c68c545e8ad64a740db1d918a123ad18a9d45288b7f98623a4f4d89b20c8b5f91d51a247f9494650d25ca59dac56e2b4d12e45f986891422fdfe5ca5c2de56113697fa1e32d22a515a187495093968822d5b374b50f5cc54454bda283ad55fe43eb25495953ca595986a5b471ff5527a196aa4b53d456b30f5cacd0e0ea9b1866b09b2cceb2114a2b2a125ab95985ccf496d662a4649bc6c434d126eb32d44a1c2950e1d4bd12e874dac5af0b))
(br 130
(k 9 15 0x5ba2422563330b186c2c16e579af23588d74762a35d9e1871507961b3c85b255a0ad54b3e4a42c56b3c2fc5ba6cd7918ff35d9eb186849897d3d670b10e6b856a1c9715ad74591d2b55f152928e86b9365a4b55a15b475254315645d3e1acf5cc8416f235093f27e5793ac911259ae425d3a32c5ba3a32d5ac344966a1167218f859ae4d70b935d2e1d49d59c842bcea474d74e91d4482250ea359a86163fcc30937f88715ab76189f916896b95e05ba055b4515a2dcfb4d4ea843ce7a1028924d5a102896bae62a16656c8440a420712d8e63aa3e7e21a9ea0516b914d5d67251490ce53a216a39f927106ff4748aa7e9cb5d16a1678af08b0b26d3e86d1668a1649f90bb48b26d8ea6c08ac4d167d26d6e1fe9779afc10f157f91557b2c4388b32dfecf0af7996e3cc8f11d18d3f36add360f29b274af658a393f8eadc3e8d665b3d46d758c6444d1d9f84dd047fa3aa4b2c50536d74483ea4c9b10f33246cb0da22cfa1f53d7f893224a486d3ca429b8eadca3a3e2de462dd2eaf091a434716f1f4d8b72432351b5d621495bc75230b78ea2425a894db5e161fe971fe5ca5e8712e2e50e10656a1dfecb0f2224a91264cd2ba3d2519899fe1e49eaa521036a6caf5883e9e526122630fa5f44d263ab70abc2cff4d9461461e536b1282895bb5e2a24c9712655916b71265594628cab5bc4c499564590e48d151271d4bae41e52d5192547516d72664cd2ba2a7a115479f693172ab1aea39f8f31e695bfd1d146d745c641428b7f8ab23a972b57222ca36bc859ed1)
(k 9 12 0x9b12244cb725e4396ec3136d7a0a250b045a26721e68da729b6b8a54e596b11420ff46d0230d42a3448f31e6c32362e5e6d71864d8bf45926ff8a89710e5f94689454456b24557e2b2b312dacc54ea146b723abf30d12a18582fc42ccb22dff3d5ca04117331e7155f893b0d46a16789f3cc3c95e658af46d460633cadd36d709d90b9fa6e3a26dfe6583ec542dd3651a24976b846d46d767ce563190ff598569845296691ae4659666b8972cd235ccf41dc9735cb79188725c5cb5d667585865bfcd71965f9aeb9056b0c85b5d525647fa46ac9fc5fa4d728b0acc2cf35cabe2a0a53288b6b84592ed76588b508a6996ff4755aa9216117475653b8c90b3fe5a22c6ba1441d164bbce46b96784394acf226325fe41c9ec8e3a9b15e42d261f483a448399f1d4588e9e73d4dafc4d92341d5e12323938f32832328ecf7fb2c46d4614aaf19ea36589d90b5b90b8da9457c544f56e2dd47234db5d6321))))
(br 84
(br 136
(br 97
(k 8 14 0x95cdc95c3c4b53f36bec2dd5a3254a21e7dd167e2dc4495a7f91896b24aaab30f83a741129f28d420d796a8c1470d2b4ee1ed5ea125a1dd2ac994834926774f60a1ec2b9dc7f27c4492a246af2423592ac93d89f518730ba8b83d1d56c51421dc9e94286966b735d1a122b755e8a48caf35d7a112a11670f438cb1927721d570b0896b8ad1128735d1a1265bab4c58288713ec55587f13ea399cd7126b71a2274929b51256a1df635c4faac1e53ebd26e5bc145e95a23483af47dab51228a672b4b6c3d3a8750c54688ada48a310b9f93f8293f51e5a5b13e27c2e99d1651c8c51cce3b90f4b5085b04752d35a84509e68e6735c16e5e284ce877d91d51c2b8cb4fc9ca3a7a96c1d56cf)
(k 9 14 0x2ccc51962956e1970f324ad57ca4162b7579ae32c5baad4a324a5474d710eaf59c2c568b732dfe42c50b2daf151ae498d721d662b4d74754647496a4556cf059c663a19321868b320acb9e84e95ab79484153ecb13ed70975ca8eab628c92bc6725c87a1cd708948d6e2bc87992a525ad747567258584694f878ab8eae4a793e7fb2c2351d11d5991f3d5c95a92adc126a3968b787b5e2a22a2e69691a846282563b4521a96c8572970b35294528a48a5486c1496c8572ab23a18b2d6b84aa95572567a2c24d6e6b91d27ad7588b9156a504b4cab9a392eb313d4fb5d8a1564990eb90ab26e9f5cb2c28cb18eadc16251d1c7f4f8a34983ca8e935bb5e2a2cc4bb1419d66528a116cab48c4c5b92e1ad1312e5ba54b148c748e8c516e4b90e6d968878a85ea3b192b68ab905b58a7a0f33922b3f4b5264f516d767bec26e164393d18b2d45526162af3fc93883abd622e42be8f1d8aaac578a3c75570b65890a8aaf2e4d71239eac44155a7f8fb6b8b12ae3b1513d7f9ae1128a92a51aae3b0b5b8ad12643896a4ca36ba842e5264389322c5c96d6e25a936bbec9e94a5c849ae55a464fb1f7158e87da5a93146c52c5ae970519663a4b44b6c24f4b31d5caad9ed1))
(br 130
(k 9 16 0xb159b145894218acb4ba47331665b8c52855e2ddea166a161c2c7d8b90eec522523455863ecc311a8b678b712e43916cf494126b95996e67bec499125156691a2a1dc6767b0d4208b59d1c4fe3eb722a4551622d663ed0d2cd1561a4e8233c8726c4a98aaf3d563290b38587dae59e2de2a4fc9f88fcfd86515669316e6188f9f6ad5cc56820c2459870b11d8588b1869d99b3c4fd862cc94b0d26858b73ec91b0d3a1eccb22c43bec938cec367d146796e7f8bda0824ccfab99c519e68715ab761c55421668706765a6c4546d65abd631907fa84ad126b999a4a1264ea2aad22ab945837b1413292abcff4e9621ecff62d34858b93d58a0f68eabc62ae45889762bd6672311d5698a2b48d5cc55963fcf51ea948b9858b98a8b93d58a8b18a995991d12b928a12cd16ff21a56a5a475191558ea1b4f45ae59e2844ec7c3bb1449cb799a1649c7762c8c9393749a3e858a7c9d8ab317221d37093a4add5a4ad3762c54314a19595a2671953d2b939190f6ad4ad0e23a56d5ceecf61c842be160da9b246af588972e4a3956af23a56bfe2a0879f843cfc3b8f343cb5131f24610f5944c2c90b1419c3fab66e12f49ab50f156194d4548e848d25419688ed2616244ff1b405d45d2652176831d8aa240af90c7e9a2b52b0b31d42d1f9f85d2868fab4a1a7a1f7418fc762a9315e24e3ab15b8ad1164b96e3695b1d0b930d5a1264fd2e7122e3b15226244ad5c88761cb45692b3cc588da22ceb1d1864acfb9fab68b1923a12279a342dcdb1d186438b930e7eada2861a4e89ab4a4c7461bce5b2903786795b0e9a30c4692ecb18679568c396833a4c3396e8b25c4b92343067489294b917498ec859ed1)
(br 122
(k 8 13 0x12f0b33592b0b1864351d3ca26c51621662b68b2513625cc565cccb16480d6c52483db25232d92351a8587291966184bccc2dd2324d86a19493312a43946c38f8b732cc310e32cb730d46811255994621ca361a86162f56319061956c50a321d561acc564c2e5a12f8f8872dc5bd36172d23e6485bc2e1f1d16e2ac758586bb0d3a30ca362c8e722ad0b1424493a32cc33588d31546254a32c68b230c316e19d86579b69a8eb246490b65879aac44cce3da0e48d46a11263f8f6c9618d721c20e16a305b4a89751a4d6f2d94b445898a27468996b121e30d1d55b154a2648fc9452cab8fa1ec359899cbc1a32d558cb30e7b1d0af21aa161851d333db0e5b29838284f6c31873326607b55abcb735da2b1079558ab4584a4f637b2e66688a10af1fcf6ab61b164721)
(k 9 15 0x30cfb09199e772b30761a842de2a22c50b0d274103cb5caf878cf7d8fb43c1124d9e5f6d78aac46b92f2b4acc1c48d85861ae89ca6821ae6130c5995a488c350ca448c2c5093f48b1445a7e35c9b59ac672c928243ca36189930c30d4329498994ccc3044a8d86a18587db5c51b0ca10a3619232b251bcdae28dff418a86b986a310e51843a8d86a1678af216d73fc4d9ae57c74a086f27e16e6796e46fb6bc5563191668598a282a6bfd96678a325acf32c474f365abe660f33fe3e94a1662acc505fe1e69f2cc976bb2c58adc96b3cde24c57a5285accc515e46d273fcd762855abd62cb0c51aecb4b956cf4c8879e66b8ff6596f151ae25c53d66d7648ad2e4d72cc935bc2c3fcc965ac49792791864abd6642daec51fe6b8ff2e6461564f9e6b935e32cf4581ad3e55b149333c85a1c2943b8ff23858772843daad07628a12ad9f2d0ab2862a2951516f238592d0eea13258a49d2328e4fa3291a84ab67a2c5692a2b483b1592508838f6c555abd8721))))
(br 138
(k 9 14 0x484a3618c34e84e8f2cb2fc4397e414ab62a2c51a420c2cb2c8658fa569fc7f97e5ba74f325095d2d299293728e9ba8c35a469220eab4152962b0e22a10bf8689d435424158a2dc45b150d9487922c558ab41516c507d5597e50879285af258886d1e40c6793e8419f5ae18542b72fccb8cac4629236597e0d791b2cb72fd4248c58aac5585ba8c61509a45bc641e7236589198d6e793e8b72fcf31e6d70972de465fc75160a125d97232fd322ac919325998a569e447532bf095a97114386596f23909375f8b72468cd1ca7cdd46a161c04284bf518972fd261424b9ec871e682a7c828dab7658519270b1424b97e6b12e1465998491509ec3cd29918f38789595b21828875fb2c328611b6321fc938390f244f31e6935f843e6a91c04488f25fc469eab3e94944c878da0aba0c34c31911a25e3a1855a3fe1b211e648cbf8ec053244d2b0b73c8d70cab748d250d141499631916e9194f859fe7992b18a8d2862dcd795c74488d730ab60b21055c76921ae879e465a46919e85bc8c5fd0c6bcf46bcaeba2d7211aea343c559b45f956910ab3f8872ae162fc59c3d2679a7c445597e87a3a15c972de462671948de70145ae430c5f851adcf31d35e4608750815e6e2850e9d5582754345949642c52e55942690b15597eb90d64987513a96a1d424757e2e490c742c4fa5e9234ed155632c65d1c559fca189d2869e6bc2e1e79888ad2448f1fecb11124d867f83da868e67099a198651c56bfd968725ca29423152214224d5a618c824692c523a65ac4933c82acc23c8972164748a4d72b70a1246161e441c2d26464b91164d926795bb5e0ad1)
(br 144
(br 128
(k 9 14 0x344c30a161c3c09d284d63cb0e8e4756e51cf34edaec908ececf342d1642cf3999a243c959e69db244ed922fe174f0f364ccc8ea76d1a6a5c42e4a1e6bf4c91d689293cd8630c35e7a86c2c61bcc30d931db48cb30c5b90b6592b61c3c9da56bf2760f3474ad86116d730de6c9a6a9464830cf30f13292986a12ba92986c93dacc5b93721e4accb64d1d868e83d666bf186c979c1c358f616e1ad3e651e691142564f27b6586b11d5ba6c9393d8e9eacb04f60eab0f264d35974f3e82c4aecb23ab70ab3cc7b5c8650f27b4ad922e44ecf2c50f2b15bd741ec6365d3d16284c907f1ad56bf2ce6ba4e4a4939ea794ae8e22c324a11ea794f9ac4b8978ea4e7b9987929ab10c69d08b329923c9426ba7b2d320f22745995a796489d509ec32d7e2b4c51acf218a569e4a19c87b2ac3c9426b83a45864e42e5561ad326d0f20f27baaa743d9963583da76aa6bcf4aa95955448d24ca41c619563d96f613c93b64c741b49d558f61923c9ed862156e2dc4293a7b6bd35a323)
(k 9 15 0x3d4192d1a6c14187111664ed7e4d93b5689b48c35921ad2b1eb4321b0712e6488b3cacd7214ac917ef50ada1c15a32907d284368c2ad6494f29f2329eb35c8b714d5bc8da203aacd23a7ae448a522cc97126d73098651ca7c8ceac98687507591ae42acc29494f29eb33ab24648a191b46230b085c941ec7d91ccc99a1648d0788b0d421f4c307b50ccc4ccc35093356c8c20ea161a4b1164883ca4ff1964b4a194c8c08365aac7b918a3a872d83c45a29d10b4a51651c41ca52467b48ca5861561675d829f47aa0a43d0b59a0e10d12f053d9e494a66b791a2d721ecab0f68b23b0b09d55a52c34942752325cb33e8b9284914589d0f69161c142e4a5172529e458646914583da0ea520e9161c3592284274ad2965a50ca4559425906bcb54a4292341d3ac904eaaca19487b1432913aab91bd423e9748cf20f72348c15a2c50c9464fa324b7508c91e58a23ab735da21ae93b2c3eadc3eb261a18b051fe35de73d27aa4a9f1d18a68879afcc92de1b4d4b8bf1a2c91197fa5279bd45f9e645894b2d1932479afe9b0d5288321a7ab2c32cab26cf2948f32ae8e32c86a6cf5998a5196559e69e7d09b5f87d35c318d66b8f6f5434a165a6413f3749c238f7471426495d961ea7d11d829eac51921dc9b3cc356e8b03d9d4ab42e3a1ae799e8d71f41b68f1d05bd1e574d8291d2751b7ab4646192559a34728e2fde60f255919232853a504a7c8d478ebd4998cb2ae8e51d3379c360eb1))
(br 150
(k 8 12 0x30c2cd869d07aa1a9741d2641e321232942d323d50d21e3ca1a7110d83a448cc2c16f2341d22c545ae44cd419498a42c30d7ec548844e8248ca44a57f0b1162847961b15ea0f511661b15230b0a131516286662444e922a161ca60ac90b3326162e42fd925cc2c6494f48b151615a83ca4a3856a4652c515a85885a0ebf62b25871118a272c59185ba44648ab2fd2293107559862ac519ee469d948bf324a6ce44199235d3a48ca548ca6161ec25d4d8f842e873f94a4c30cb756835c8d2248e52c5828c921e658c90f6a161a749194a17e64a95234ec2c949921863d927291a4c942b1622d1)
(br 156
(k 9 13 0xc3129a08c550ae43162609a50c2e0ac90558eab9324c3858ab284c924664b0d8b1118a226c97ab44254c5459a21338ca548ca844cd2eb9085c653d9f933919f60a29a7b2669786ac40fad7589a22dd42156a31af0f1e66d9f9114ecf32970b4b8499e74128487a65662c48b0d76593d5c8cb7aa6432c9b6b84cb2deb3327a589273d546d191c04558b14061e2c4c542e0a42c3eac441b15921a3291a264a0b0b11341592c50c58290f2acc986ac5013684996264c3424e5285c1485c441acfa4cc0480b452e0a368b145ca7a62a1661c4464895266b95888b192c362c146b8b70da4697ad7928cb17b4b7a835bd4c30d6d79ec064691082c2c5bccc51a1641666c30fa4ca66b18c923464ad28e85a66a126624586c56486290b50b0e2216ea11429f92e599f465a6428d4259b0c32cbd1edae0f29128d6e2dc48b2e6616235946cb4c8ab0f6359e44a946a161c8e02085942c38795664cfc97156858a3146a123a797a86b9ec58a5c619e449d46ab80c8da29d)
(k 8 13 0x1eb052668596e308b31664ac15861966158c6407b87ca5422fc4661694a84fa42c8ca0e56ca587111961073c946b75083dc44b7308b32b23dc1d870114230e3221642e4a7d0bf9f86b91b0e2221c315e6bf0f2589f4c380b241432394855c64c90938c84917e6164ca6024a5190f665b241ed573f03c9ee0219655c6465c3e53070c9a38c320e7b94c8e22d1083afc4956323116c917e64a46d19480da7d22d6e6187d4ba4729252d1828a10b732d43293243258a24664add0794923859f4324950c936ae56216f23858c962a2c2865212356ca4c962b0e2230c9f8c332cd15283eb2cd130e0eab24a19641eb325888d130c83b2e530f1564992e32c8eb44338ee35b0d4a04717c6b459a29312935b0cf383afe0291)))))))
(br 128
(br 97
(k 9 14 0x59a46cb0f93c93aa315665abc23df259a0e1fe468b0fe3eccb3387d9967f28d3a3e4ab17e51b2d5e2cc95be507197234585099c8b1457cabc1b622415962959217b234c848abc4093248b2cbd7c9fc5296614335143457ca769619650a2c9d15e45acc2f60a51c8c2644595e9156942f99c8f46591124c7cb2cf2266a12f4931264c5395ec2c44662284932f5f2fb0f25f86f1674b9e88f24e0acb3388593b3115619d97231425e86765be5462cd072429cc8c4cd9610647c64bf858508fb4595be55e6113a3c8fb42c4d888a3107a2ab50d2222dc8b958b328af9859f69d508515f241e0b2b0877cbec11e87273057cc2d261314397e893e4858894ece57a2ac83850d15f32b0ad7c9670b5791720a42cf2b309d518898297f31267072624ae8a414a39ca42f9659cc2fc8750926445f62fc90a8d0565856a8433a4c1fe22ab1468f82b9353fd8e22fb16624cce3f84999ca30ae6b86d4c9fec6cb3c8a10872dd425f9cc5ea22ab1465ea3e3e45fa2622fb139564f20ab9186735cb782d65122467f4cb2d3a2e495a96891110f3052fe56931465f9264453aa1222919575762e2e4a1828bf1fd32cb458ab1224c9593c8a2ab2875097f2b0794887f4cb2d5f15)
(k 9 14 0x25d5649b2c345565190b13b49bed7e4f449c847d88785afd6645c93a768689912ec99ec84232649f2932de761e4a355858b24f98bd1596a5146222fb12f0b4988fa2283aac9da2e55a1a4467b1b11943bec3790e4467b0b23685a4d660e64152e42d6642d17519bc518519667f3caac2664cbe68e2fe761dc9785897276672768b22a839e60a9365ae414a7ca4e161f55610e3e5269194518e2f1b2421933d2feba41453a1e8b0b599450c99e8f9a2d6d0b097275925c93249c8ad0c838ee93c8cf212747ab218d23235887751aac4e8839f345829072951558add96af1118b844c5c8dc8d662bb1120a3c91f27458c6d2e11e39873ada3e7911eb15791111268c7d472355851adc58946ab15651c5df64ec82adc9da962b921ad8b128e67171314f539828b70c6af0eeab5888f0eeaf1fcf22ad47236588b15b4585e94d2e4e43cc8c5ecc4e6ab0a541882a24e64152ecb09ccf60a4386595f3d3cace16d7))
(br 124
(k 8 15 0x14268c4c2f626fb0969468b98b0ccb08934626112b9599272dcb961898c4cb92dc21ce6284ad22546c37d859986890c3245130d4642228761ab41472d44ae4d15589dae42b96ec3096ae60a8965c7c5f841926bf8c9a217e90a84515422b643193455e4445fa422fc33947213aa8454851af44397b11a289d1f4ad90c65864445788f618d1829460fb49a5d7f2d03b90e4bcb6f3215c8cb13a275a244a8c59a1c5999626526bf0935f91b17e28cbf44cb596b90a9438fe21c671fcc214287296bf3a88728cbf0bfae9f45fcb45faf512222bf224479465fa853ac398c2c0932be2679a0465a16798f352c27c9322d7e5190f59618619e68b89a840fa932dc42cfa2dd42af0933eb0cb9a6c86321e65658687061a864ea31354b5f665afc3c95e122af10ea145c4e1a28cab32da315)
(k 9 14 0x1e7190af43b248da76324af918af08759cecc979c844f51379889aaccba0a3244cb92accb90c7c8c8bf1562ad972311390bcd73151197d849a32f35f8a32268da468aa3eab6b893c8445cc40ef2146516a512351b5c3b94a83a7227a8ac8cf3909158cabd96b116645491a571f5589347d860a9449ae6197f2d85845cc337c5423e5b0b0671dd1e93658b332c5c912910cb44ac4216d75588fa9d0b59896c2d1f6193d11e75224932c43ea759731648cb05cab55665c7d1509a3e91d5ca4b0b908b5c553142c85bcc5791547c98c2daeab11542d72cb68c1435d562e4ab46d6635df60b78e8a36bbec419564c4a549883abc5594a44b5e7acb5882bd255153191aac5c85ba2586cb12621c44ae56625ca35b839a1c4393a44a8d86fb8f81aed191aac2249395b0c6b8a998972688c3958d12e646cb0b722ed730d1211359162d7928a32fc9cac4619465f962891121ae61a254658aa66207f51b5da2187591e44766296a8c8bafd72fb8a893126bf32c65966b91462e52659abc2c59659b5c1cc58a0d9632c22d1252afd26484bf59cec6597e579ae28cbf2a586bd0c34795e3b8af5b9152cc39a25ae2b43a86ba94b325e7ab91aed190857b44b9518d758aac2cd1268841b45521a32d8c8d157883112588449cda2ab2cdae564b32a4338e62b2a595d528961889113450b33a86d44cb5150655987324cc32b832acd5f3d5ca1e1711))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [106] [120] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15

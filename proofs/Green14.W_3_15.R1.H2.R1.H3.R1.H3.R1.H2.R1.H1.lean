import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
has fourteen blue cells `217 - 14d, ..., 217 - d` with `d < 16`.  We add a blue cell `217` and refute the resulting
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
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
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR118 : Nat := 0x401800000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003fe000000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 108 ∨ x.val = 118 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 < x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 121
(br 104
(br 105
(br 91
(k 7 11 0x1331d3fc23cabb2c444c9630502e93e792455a52ca32227fac51a46c8dc4427e6f0b236ff4289291e53a64a12c4db310f590851c6dfa48616484870ca4ad314f50aa38889fcac49cf14cc7e0a8911612d90cad1e4844fac44f889ad906a38d8872355612747a3f210469fc9f8dac61646c8ea1cb10a59ac3b3f9161ad3d41c85fe47c4edff2124a1fc9fa0e9629aaccad2542c6c23c834fc9c8fbc60aa5)
(br 94
(k 8 13 0x88a0a7f9192430b444859130547a947e87b2c47f9eea58c852c8452bdcb188896a429392542a960a9b1fa14b21292f77f847c847fa8ab18284c8f3450f761a94418e640ac62297131225fa0f6fd242fb8b92147c90a3696c9490a2490a944a962909253ccc6164c420d3a8d9ec7fa5ca58c875294792149283dbdcb112e3d9e68a7307b3ca3e222572327e2964e8f24647e42ff0492151224a8552c6e0a9f23e14b218c9252621ee2e957e8909624acc490a961648427c8925e8a791254bac490a962248d2729e0be719fcac4892e255171f13f4888fa7e7b52c960aab)
(k 9 14 0x14e7fc8c8b9218582aa7e228907588a5c519214451242d2a24b112429b87ba4287929214ac2d1ea5085a3cf64452e10b111174690a565173ccc452c4aa4b1b3f9117b931859ec4ce22974f84852e45bfc0d685519ef111197b892a32f7478954fc2d4aad044bbd3f8da2e3bc750eaa91164f51a494754bab49f887485dea58884b5214acad2512b311314a8f544a7e162469524652d3c27d2a95cfe0a0a98dbd44483cc855a4acc42455b197faac12e8529632254a5065295df1d11b428ad52c65fe0f652c94929fc256622b54a9f8593105f1ed1b77d14928a297d1a515254bab41ec99a365f4f9de2629e97d259fa1427d0a3f88553a962213e7d14ea509f93bec3692e27c7f5293f2fcac4288552c960ab11fe858ff1130b4e8fd09f9b4978fc143d65a176630b4a84a89536c6c47d2f054454e1218588588a247fa229754882cbd1f0a3888a30fe42a560b3f2224ea4a222a329d0a4acc44748fa16223fc8fd160a975883fa8f4920c3c6420d658ce63a29b2109b9b906f78cbfc8d92b47e4225c8f224832568d8978fd849248425dfe225571f1fe8fa367ba4f19a68939ef194291b23e970aca7e368525e9fa36f11063c50b2792c145588ca0a9f42892a5a93a729524f0527293c851f0b11e28cf74f9374945f29e3e0be8926e27e4a8f11e839fc454ac3)))
(br 99
(br 85
(k 8 12 0x4642262efd256939238ec44296424dd3166896a95314ac2c9e99a8c92712d4a99aa988852c9e0b4f0e24693725692c9e222345891b278292b46c46c5c92a571d7ecfc3d92144a32113177e8ad15b250a99099a7507349caa25c7b66a56222468d9fa93a560a2967911a49d173cab42632d4a9ec3a9ea2972d49d2a8985a7c15b313d495bc4a93f63a1f698bc62e0959c99a8d3f4a98d88da43354145694ea58cbfc9a94a141449531b7e9190b128a7254c6dfe07ba2954236464bab4909d4a686d9f88248caa46d2d98a549090e4692d46cf6a58889892b92a542564b4b04a9be6f1b12a2644ca566226295448a91848952c8616ef)
(k 9 15 0x49c745184aaa4b149c1c3da3695895a8ddf110f61510d72758925334950b127e4a6b54cb60e1533f07949bbc2a4958f6b14a8a93bd4b2d88a5c2cca59620f74b9abfc1729f2c697074e84faa44f9fe276768dac50a2e4ad10ab111b3deaa0e2429063dbddff23083588ad42c1d1a058c1d3b250ff25efd5c95a2232d495626513a4c49d58a152e17253ce53d15b4b21c10b9ba3d862752d49ac417e0ea30851ee9654d474dd4f116ff8d8b92633785a56f706b4b48b8389d22dfe9752c645684f95a7b2ce2e4c4568ad29c52ae6571d15256845d2c45c841ee962e656f752c65fe0f71ad4a4aaa43dd5a05b49aa52a16c7bc8d4b2915a2e4ad9386194a6b1464a96d532515252d5a0ce4bd16a308b1ee96f752c660ef112e23483a4b2724e29e364ddef1911f0b528c3246a7066c6d3f3d895bf495c9d2e4650b49e0e9f23285a4ea55c8b925e7e88585a648c9211332d85a956646c95a468da350b14a09597d2542d2dee27c1f506858dc649fa464b60e12535c1cf225b2b126969ad2e4fc96a7f3b46d072758c144e8aa3a88da16fd4a89fcad2746e0a28c21d1225c35a25469f5489548488a428b1114652e26a4a9fd0b3da7d5a4851b2e48c90b3be4227311465055ca2c2349f9384fae63223435a7d52535472371177a8d4a12a25e0a9f236a31124b84fa8e0ea924210a9f82890a368f4a92724ea3c6546a56183bd2f2127239883d459a4f92f2d07b0caa541d1e4652ec32365493148490c164e13b52a3c49d1e216beb797e3248c2fa148da951177a8c38a221314ec652146d0a2428da5b114a92d46d217a891c6c8d9419fc9d2d82a0d62fb))
(br 123
(br 130
(k 8 12 0x4ba544189bc449fc94ca097a693742c65fe10a3f8a1c85372578a945294616d3720d0a1ccff4b87f42c5263e46e4a9b66ac42374b2365b1ff2319f374f94e136c314a1ce4683a7c91a9cde2c447d21465fe9f0f6459193f656a70f64091e10b217fa6d2ebd125419073982d9742d9548d252929c4a74890b0a5a0cea71234a710b47a951625727222fd08b1f697194b825e771f4944bcac52c649593b4ad2efd51ae413c8b14a7fa584fc6d0a27d9a282b18cf32cdc9ea825bc7da8ab31b1539b87f9489f8db35422646197a58933370265fb1fa2a0447d2b7eae52e48426d3f23067cdd361594fa166b1b13252c7de2b3)
(k 9 13 0x539074fa22b928a9a9662a642172a992a0e26ca924e54ae622294bd2ccb11cc16c7e9ec8b619669d0bd398bd47c442758659c1e5a972164d822d3b1342c9894b1b054a2e2685cdd86263355043f63e26e852a59e1ecb1294528b15690b373fc4d07030ad3259bc2d66a107fcac29cd28b113a99ec9b8692c5fe9b5e8215633113b0708d54b3c9ba524e8651d4857fa5c9b937888afa9d0a22c7b1fe9b4b8971fe855094f33cff1ec51c89d4d3a52d1b7fa1506a56183f9173719e4fc6c4593a33c4e8b132ab4ff4b0913aaa44e8c321c9f9b8b130c9f8da1413e1c47b67a76960cb3709fa5a761653c276de9f8da0c2f4b19b902163314ea5d6617d2341c4ad261c516cf0ad45a9433d3a5189f33e4a33ca92969f3a854a2c6728d4a831fe4cd163f65615b4b4ae4a266a5a2d2b52a5d731909f09f45aa60e20e9f0934e93ecf12f536564192f25e8f2b4368d34d45946a58c8a09fc54a643fa943294a514a5948a52a64a19e8b13f4b8cc1d6610a33d525c91b1ec9ba154b1911613ab929445aa64b07054c853142854a2c7f09754cfe4a4b44b496a53753f92490a143fa7f2552c4d86f1))
(br 141
(br 89
(k 7 11 0xb127c588853f5474f12f25e6710a52d373fac433b36164d4929379ac4ca3335faa115225aa0b352221689896c2d4166c7d16ab10a4962633c2b4852da7d46122ab27d9af111209f9fa0d461625293e83284fe19e8b19e670cf1ec9f209fc0fe41508674c9bc4f8a12949f3f89932a0d0a156910a12ae3e8b09f41a8d9a33ca52642de7e2ae3e67a44132fd2de3e47d3767a2ca7a3ea313e2dd51529fde305)
(k 9 15 0x2467da0a9b13e4fc85cc47fc8cceab0f57d95149e0aa30e61e2a5459170798288fbf5e27b0753c83a9e5f614aff3f5e2112679d47d216a52360a8b4f81149598bc420e6a4abec4fd070520ab10837d90578a95462a454c7cef27c1ad1f46866a3446a555250436a344649fbc5fa7b4899c0ca82a459a1ed2a2a4ef52a8c4a905334ea3f4ef42c7f8ce8d988750f17e9ec3aa7c9c93e8d9f89ca350b52a2d56b906d1eca55393e29e7fa0c731fc67a2c4584666ecf2168c9ecf2295069f0e6669069b828cf14a67a2c254e6669069b7d84da3e778ef26d3e7b09577a243fd624a852c152226cfd42d9a671312963252ccd7e91f85a2d56bd0a36788b28c4f832a8e9e2c616215397fa0d4a1d4f50f598a328508ca1562a526c2166273065215faa3508a5a268b0859891352a0c4f91f518cd27f25369554d51226ca367bf5e22349aa8285a446690b929ea22d259f9b41e513458ef444f551a24112a31fe8b8e866bfc51c451a33616a55584440af371bd1641d653e8583369b2b15651cfe828913d4294f4fe2220d624861626e46a2ca324af129e9ba7e834fa944d94614685508a346b3e0ab7133528fd6787b07fa78a79fdfea54182c66252c2c6794a2950aff232fd5088cbfc8fbf485a228907ea2ca32890b49e5a3fccf311527ecfc4aa2651a95564d4a504e9766b310a73d99e52c651327e22651a76622e4a928d9efd788a12ac1cd2a4287e91aab9f9ec518e6a585b9bc834288310711938b978a249290a47c9bc2d16518379b442a0c53e4a9bbc4fea508ccdc45ae53e5088b2154a538f151b3e0a152ff1628f27c4f952cf0ab2a4862b99e6714a11b35214a5788aea3095988cf54841ac4a315295529fdf6c3))
(br 147
(k 9 15 0x9b11e4e89326e0abd2524fc3ca0acf9b90b2971913f9ba53054188396c27e0a4fd5327e0e41e768378adc33c5b91ea58284e90547a95f644d0578b0c48616888b78284da0c85986a13c4514b94f986fb033a5616898c34eaae623bc7da7e462c49541482962c31e282ade0e44d070bd2e53f050bd82a6d9e731360e292c45055591941c2c6571114e9b9070513afb22219e0a9b226102b188a0aab5e88ca224fc83829ac82bec8989292a7904097d625292a9299b3f8888d82aad7244c2543cc95561571396c443c657072321fe26fb26e398fb478a57897247cf155c1586970838288990705a28fb4e9114155641ca114a4ba531912b83c1467a0a4ae0ef111252aac8c8f18387f89bed8608382ca49899e8285b1073b83bc40bf3f4484b4ee8952aad6e12e52c649892583bc49da5627ec64a67f0523227e65254a5888a582aac4c62645d139485f25ca58c93f82bed72a3)
(br 153
(k 8 12 0x839fe9f1114648c9e53efb1f619e8394b1920e41e32f14fae45c8cf5488352867aa542152cf3fd0778b0c2e4835299e83852bfca599b0778adc0958fcc4254c25499b3f11f46a32a58889f8585ccc44399aa57faac788cf8c87793f2309f9ca95f646432a3e48e4a48d2a4654aab0a55cbee221f678aa41f641a95731923219e8323233c9f92d2de2b783a8c1e4b16187eaac5692b4e99b3515a549dea55c85e8655cb3c3bd7a079679942765ea55cbee320c392aa413f255cc660e23e95ae48f99e9b1860cfa0a5572a925a2e5f6fd17a146a55c827ea72558c662297)
(k 9 14 0x10726e7fc4c549fac326e3f5410612a52a0e32d5059b2b888a923afd1fb410a944cb626ab1218984fbf4b988bec4697a335662f4cd2355627ca52ad6e142b312a5e99aab13252ade4216613ccd55c4c4f9571f7ec145c85d9b855846aac9f5c89f5bc7e0a2dc549053356f258380f6a53f95223a992adfab31725088d5594a2249297552c30ea329525694a52cab279217fade26f10a93bc22d4b197f858bfc710b39ba567f828a544c399570541e5a4dc27427cf24eae65e2cc794166e1e4752145cc15ff190fe2f4c37f9de13abd13ab967c4dfa1730517a294b1619053c5667f09508989a22ab2c5862953523f055ca347a8954948f24af18384a92392aae223fcab4b45992561bc626a93bc52559558653c4c38e86692a2ae0b1f19a82cae22172ab10a5e93255acc26487599568989bf67e97222246b12de0a7d88993659a5e5244c61bed3a4452316f1f44d564445bc14fb1058faae421474bd4a5cc64a8a5a19f3b8cc1c5c855c7d6f05788b7227290b3839f69d2ac30df64be0b2122627ca55c92b44e0a0f64f9fc295258cb3c27e32b91179683f953679a49f92ade0ef10b30b325d732f8c8cf1565cbbe26112b9092a7de2b38bbf696255231ea61bec5bc145888f2ad5244e6a7782254aab5bcb445c44c4d561315cc4c9ac5df6214cd2dc66aac2ac978f8974ae22b982bf67ea3)))))))
(br 99
(br 140
(br 82
(br 86
(k 7 11 0x5954d21c309233d26693a2a4bac43f6965450af710e266ef5191b34d62244b79849ba56f12569ba15ee45058a1451a45a6185161a445985ee4cca1a66f71113c9ee6107921e66911333cac4b35d01ac8b9782aeca8d27e967978899a4e7934d6349042bde224dc8b9acf748af43fcf250c658f64dccb4fdc4c234c9734825e9a6909722dff2f15e17cef4591e4392f0b288f11e4d325d6321)
(k 9 15 0x81216af2c4588b1485f646c32d5f2782a3c20642589271bcab34c82a4258bec82a7156b312145e727b882a3641617393de6e1b4bd2727ba0521929de2042052178c9478cdcef5981b52240ce458c5446926459f6f10d346d3b359f645a3c889274553925d023dd21789211b497589ed4e25e7ba729127299a0a4e499d75ef1127a9791193a7225739575ee4148ba4e57cf4f77ea04469662354e1dd2643899bed1eb122a22d5f216599422c9f21c6996624f2529cf705097928fd77a8c9b8d395bdd0220442a92a69e4526562932b4edfe28f250c3493be169725e579497f82fdde1652e2ad30a230c9f268c32f91792879539defb90854cbc928318b635a042d8d6a92ce92a313e7fc84f77885f0f147cec9d0539df21524f21b54912653ceda68510778832a8c7b7d851e171569c95627d0a33dca20a34b051a59ef712c8ef1e57a2a4558bd2a5a7392152221c8a9dea33dc439467bd85022668da1435ce446d2777a8c2ac8b9b93922d96f78893712b7ba9c7d9fe2f881a588b2065f49788a49961ed5629de2ff1a62f99677c2c34caf9c89a2154e6594b27685d254d77bee42891113c8a5a4e7940809f42d033945c143da1c888ef23c9f40a8c4391eb17d86d1ee36953111963d9168112647ac51a49cfd2743d89365888b2e6632dfa7925697a2a222cb99a2d2e28c589544acfb5199c52cf61147d98d46792569da6627c43bfe960d23cd749c9b65e8b29695bdde2b9))
(br 86
(k 8 15 0x58a74a1d744baf41629d46c51962d326ef72f89f1aca30e278a1c98bdc7b8e2bd263214587ea1c77952a313e5e9e498a4659a0ef71f72104b91ebd485f683ac6a2134791fe54c6c918b183ccc23e9a91858d260ef7097589232cd9255c86ea8524652c59aa63623471246120ff55a45317b88542432cab25e132304f21e873190cd48da4e1f642789333de4648499da4a92165e93e7d4b8c9122ab59854a7cb12f60f251464c6662a6364be1246d0905faecc4b325d621434f9633190bd41e25d4f8d35e90912297a2d0e2342aca3350d34faa5461674491ed305e95651448e23ea2e423bc46d548da3d6315)
(br 94
(k 8 13 0x9d222793dc418ff4452341d264792eb113148ce212e89274cb351723de460fb939fab94b92f0d6244f34b27296ac4f783c942fa468389720e4ba3cab0fb1fe793f662a7329312447f9f7212364c6427bcd5121ee3ca7c7da9c83ac4fa8517224c2749338a9c27c9d418b11ed26b90579ec42ac5264b858a153e7d918499174b07d4f93a24d5f2783c1429cb94b87d1c5a609a8913e5789f699f64229c48ae45053e1c54e7d8284fa0c971723ed549da364ba3d6315)
(k 9 15 0x892cc1ed5e1de81599f44492e8a8a70caf70a70f6833288a9ea8144a8d5e8d20a25cf141515a4877a5d0212e8aa9c83a2aa3619230f307296959f6859fa9708325d0305051a0693154f93520f054548ac2c9a92382a2aa72462a9070711ad269782822ce30521e2a9f46ae42e64628cb98a9ea2cc9720e216359152e9f12e43b2451966f5242485a646d4648587153e9072cc83967511e22ce4267246449671b08f8a855a8d12d304f8fd55a247d2490792bdd0aa9020d4e1cd2671368539b484d764683895c252e21217d732324f078293923c46caf9c91eb9236849c62a25c23cba524e3157a84fbec9789320d5e20d3e47c14a5906f509327c4ad3b4993e71828fb92c8c24eaab320a24c9f48c3cd2c4f93b4cd1efb0af4b6768392c1c2729128dde9d869a4c959069f02fa76a338a36aa4ecf115f51cbe28e76fb236486768347c54fa1f49f12eef11b3ddfe46ca32463da9c97778f74f9344c54e4b8e2242419ec977a85f41cfa7911b8a8fb8392e8f42ac47e952494653f5721ecaf2e4929eaab3c83da5c92996af0979aae47eacc3d50234ce2a997885574426623d4654888d186fb2ace3350a73bcf5448b338a0546144712aa9c9522ace24e47123ccb3549455a6238902857b823e7249e4a910832ccfa8107f93f23558c32ad6671828891c43ec8c77acc579313d556790e22be628f908f520f251ea5ca5c388fa850ca9284f49c5ca5c3d5065992e8110669aa4e355093bd485988a983896b0c7b4ba3d629d))))
(br 122
(br 130
(k 7 11 0xb31562cd023fc9fa0eaf1358da16b348b249292e8390b59a748582c9033912585d464e12a34d0b40ce42c9274e48540d463649c4bec25d67292b4e42a50858d9379089512f4946e165349fc944944993ecb20c25c839290a9583d042569b0909f92c864eb1)
(k 9 15 0x20e85acca5028d3e619c60e85aa48485911b492a43da543d9c60e2569512b4985ac419b174694d19a712b64e2b51546c5356327779334544891758853c6dde1126b19d521631538cb5fe07196a829509198b34588cda08b1125214712b662799ba7c589122c5414aabc0e32d5052a14b2d4569645562ef85aac2a65a0a953956ef8d8ad262b1157432a62a22a9507b46abc504af8aab445e5a1ee4e10a4a9174ed1b498aac42c471968c312a42ac62a2564bcd75115135ac64aa98387b2ccab11b2367b57a3424eef558ef59a544091a3e8813889397c7794d939244b9c52ab112a3089528d2f388a0a5562ad84896a5c1e52a77aac66abc1de916696b4aacc505319788a95d84cc52aad12f59893a5e4a2544aa5cb39689508f4a9ce6218d2f2bca48e68f8aac616c91215295256898a42a52c290aa428c95a089598a42ad8a84aaac25662ad07196aa6361274aaac46abc28e4e5065e50642485562629512e3dcbd92ad8492515b3115287125456c22b4afa08afaaca58a5af91b456b2ad2be629511e5249557852c9515549314555b2f85b4c588ab2b66a2b5a65485293e2df4152563272a60e214cd19b352a45287ba8a523342f8f6b198c9c0e2cd5594a54898c9c4688323e0e11a593dd45632d15a5484f9c4892a5561ed6249ca952c862e27c98aac3ca94b112a6694958855b348bac6632714a6689f0f6af0f665a3d632d8588d1c49110b4a94e10266a355ec90914c52a102a4a3452502d351a42a5069a1646cc5414aa42ad1674eccd9c8712668b92d2367ea3336c290aa44a89538a822547d236928d87f12e5187f27d072709728e9249e828d08d2150690aa67e29449d067d11e2ea544b62e988afcfe828d57ac62afb))
(br 86
(br 120
(k 8 12 0x484296ba90cc49884a8955283fd2d67257e84dd4b2112734e43310951a6a1c84f7257dc5ca1921255a627f274bc13f4b8ba5f2513e51a5f2b7e92125424a7f4fb2c4aa42ab13e4a946af095c5dfa48495a1a2c2b8953d9215291a4853e4844ac9562d37dc541a7159993d9193d9088aa2d5114ad322a9e82f8fe4fa56ab3f958f72c493a544c9564fe4e27c99699271323cb4d4b212a64b11149554ea4a94349d4a4aca1a5693d544a89546cf62225459ac493a5eaf12f50d1a8b8a8649634903d962970fa9fa496f4ac9c4faa64b07)
(br 100
(k 7 11 0x1172561edf6989318b893a560f291663f62e2cc93cc6161513dc9e0f250d344898b4c9ebbdfe23c77a4a9714977a4ab31f625c4292b71afcc6172107b9384acf6421463dc8c4c92ab30e23ea5e5624f55838859ccaea8a9aa4f4324f1798c2492834d1e23d3f7dc96422569549469d256222442c7f34d2a254a728d1241146979a6859443fd3f4a8ff5195557e5e712128d88d14e951fe9769ac66315)
(k 9 14 0x41cff222ef24e1edde7d2a477a5641d111492bddf15163092929aa86f73d90709593c451565a3446dfe4c525263099392524b2711d7fa7f2b7e9254c498a7e162122c4a1c44ff98a4a712127b9092127bbfe628d9188d9ee8d2432726a25d1a93c248e8899f88d9ef314fbf493a127b92547509224aa9412f4f3314fc2e6e4450914984c9c456b31b23690a2b0b0978490985cdc909212434388c8ddeab24e1eca58b849d2a7b296360b14c64f0b2a254858d445893f4193c1c4d5273dc6e4a4a541135accc4a8c5c52cacc9e630b7e90b0959ea34a913f95a62fd13d7e9de54c6e222833f22c1948d888ab23662122aba0a54505564f88d95f115853146a8c235419fac62a42c85c942253e4b84a912ef55d0426497319314551e15e4c9ec974567e24f1742d4a650a53f8a57791742e6245d0b49cef0ef85a5c85a964a7990bec56e423dd3348662242fb2b63f90b31112528a31fe622b33142bf63614a4c4a59287f224a590becfd8b91d097296572114148962524954bcb11450d67dafa5f214b83cc854b25162909ee4864e484b1296be3dc8f2bca212fa5bf497c6c528f32112192c9eb24bd218bcc6162c493a2439c8c97a4e1f6569713e49d4f3d96211b351233dd7527a19352562f31848b10bf3d26e48e7a1941ed634345e63452ba2c4f75e9535516208b2b4dd1b26f339e8a1d75ee1e642a51621e4b15e9520975eac64e7b89fa5ca590c962224b4117b3111a42e822161cce28d98a54309f692a2216e622628d27ce2a314b50d4a49683210aa9cc7f4a83da54a4a14aa9c52e505554c438a174946ac62ad3)))
(br 92
(k 9 13 0x41c4ad5214a9377c4465a6b0923627b398e8b18a8b09ec2e8e229cf72b8487bca424cf70983883abc9f27e77a56930cd578b1779eca39634993d99b2e228d13530c95a54b0a96362949583895c2c8584fd443cac485d064f07928a50a594841d2ccd98c6c9aa4a49e630b7e8a51528d9317ea541fac34a8ef52a8c46a36b1162cd88846a7c3d916a5222a0911469312bcca950a9a0865618779954aa33341c64e7791a3be360f68d57ac62afb0af93a460659ac6ec23f44f95f27a78c327c8dc2c42d02fd097a0a23279284ba449d22212f3f38c9c25c5293e8b8ac2c4e93f4249d4b84bd850213e9508b15a9622fd26a2233f48c38c56be14e4fc8c5393f152b923045a7ce24fd6315a4a36560b0cae2b0b12585895c95272783c142a452bf6563ec2cc9f2965627ca592bf62e49d358288d11a7112f4abf48ba5f250e24684acfc27e7e8b7ecac9fa665488b5289f4a84fa2caf5188d58bee2a0da4ac9ca90b12964692bec8a8a512a529bebe29c52a3e9e22d514f846a5c54a3c828f2668f62345b4aa7e7f2b88823c97255624cd3e5297114b4924a9549c9c9e89520a4ad0499d144fa573d88888a54b18aa344a8a38a8c32949392aa60ef1)
(br 146
(br 74
(k 9 15 0x3c452869bc647051e232c52a7eab9392777c44789931527e3f8aa24705699de335177e8af1de8aaac58a5c12e64cc4cdaa9fab30af3bd568292154da6a58591528291c1414acb0e2ab9392d2471577c469e652823c454898cfd62fb8a89f94b1b25a78c8c4869a9f94b2782854ccc6593f55c9e224c426252c86be34d5f4714915658b4ebe2c55f2720a64cbc2c4797d9564c592ef859dca0852c841eda6b13f62e49c2952278923272a54fd62d33f60a25aef88cf4162fb1faf18b8f10c99092d2426511ec9589e2fb8a91b3f45597a48c97588b14854ad31219fc9e0a5255920a96d844152d478f24b54b2112e59d0441432a0b39589b452852c8556ef858f148478ccd2702da96de14b6f858ab53d6f5496f93849d5654a95df2d1e225c38aae4e2adde25cab54cfe232b09f5e8fb3244b4f69725a4ea0d6232cf109f3fbed5e292b125a2946f9cc1425d62264b157bec3d966c98583796252cb461bec488b315c935889fa4682c91624c94a2956d49bc55307)
(k 9 14 0x4c9ec69a944faf44faa4524aa3f95269a5627e52b4ec2b114a505523242cd52f18bbf428d2f13ea9788a52f4485864faa447906484ef32851a1c95a7da6b17dc54216369192116ba8a422c4b33f938817e8af242a51214f94abd095c854a584599f93f13db1a9f4991ac5a7052822cca913252abe423ecc934d623ecc977830a428ab4c414fb2bed390a9434d2ea912e48592b307b27df66489f69ac656102a514a294cafb26e4b65e97097a5caf5e94a29497548a51271558b4c978912649759b26c30b1e2598659f65952562192789f6af07dabe82bd032ebe47789924e55108af13250609fa0aa259193497dac64e1625e8b1a4c14414cd5793923c7958bec24d62c98592d162fb08358b2420d6227d4620deef154c1c8a877aae224fd27828589675f3be1641477aac4550b4baa427e7f3bd06b120a4ea9c5593f829e2236a5c2d92b313316323af92346d0b77858c54559f7114167e42e5e7709930c9faad3a262a75e92114e1cd2647af4859decd58996c22cc69c6d150589eea913e7baf4cd55c4455893ac44fcfcf64d6461bc7f59c169e2ac69a0a559234554ebd2461a6932ac9f8a8859f4cd4baa43c90a22ad3324fa0f6fb22ac90f69747ac4264b19695513a5899b2d55855a429d242992c60a2a5e24142c65b0b64ace56264c920abd04bc2c54507278283ea4c976489f0f26690a1f5025ea3df6b10a32c4cd9684fa8ccd7d92d2c43e99b516482d87d35cbcf778aa60e71))
(br 152
(k 9 15 0x28d0a2be172110b15155133213291d42cfd2429710baca2f279a8559932142a741f6485e29920e266168ab255ecd156455f6445a622a85a22ab19afb0f788b4cb24543c62afda4869bfc938c3699defb0ef7d9a70b90a947d915295a64b6163bc4f4be77b4c7da7cab358712151110ba5bf4f23ed9abd12d4e485698af33496aac538c242b4dfa34cf124e335e23243d94a650e23f9a68990962fb8b94345d27838c92468baacd3123559a66108d34d620ff699deab2c5927303dac5a629cb1649551d44c9625f55c9c970b364846a64a08c28dbf49f9c556cd8484c8f2ab162d30b34cb244bda6294af0e24c8894f95eab93bf44794a264f2294797d8d31df4b156cd077586be97968b164c861632c1967faf95e77ac42f4b196a5c9693726eaaa5a71938af0be57ac44f9414de7e2bc2aa829bcfecacd468772251b4adfa25acd095c9e5a9ba7ca1abe1614193d0c49d6285a4c9ecb5deab1fa468c23bcfd4b8fd5e885cb56211a7ea16ab0fe85abd9afb889111c4b119a4fd620ef42e229127eb12d69f9c65aab0655048d9f871a790b1de85c4433bf54a217113f4715e87f1de389948d08d47abc77a2f1b4b562fb18685842d1a42cca619c8657e8579a4611c57a0ca7111a3ec3dbfccb390ee10e671ecca4692f85d8562d312f7ebc442d56599622acb31a6b142855bfc8d42c558ff4fd62d39cb262a95)
(k 9 15 0x3f521334908ef88af47e834e2efb908ab051ce51a7e88577bec9b8c327c6f9588577b4e22a50a52c62e3c493ac62a055335565295e234c3548a7ccca6c9d631542cee19a52a172101750e5ed04c9ac99a3c54b154492d0a578bf41852d1554a162d391c1415255a24698f296a5cb325a82a96430b20a1a70519ac9408d30a99fb26424b49691a64a0b3f27e24c8d3f93ed3588a52349f12734cbe9dac5e315040a34469c4fd5591525cd31faab5e89faacd325a9758c2656216bd20a649c493a123262a82a0484896a5c2be168d0aac98aac4938529fd6619315588588b316d4b2d0c9469631554bc60e13f789922ce0a7f0a582a124fe228d212d308dbfd3f5591152bf42c64e122a0963270a582a42d33f6360f23f832a95a7218b93f19a46d3352a345591b4fd4afd88bec4b5567e84dd62ab09758b4c24e7b5586d25d6259b26122ad1b09752bec46d6252c8e22ef1922c5e22bc88a5a84ac51a2bd0993c1e7a95)))))))
(br 94
(br 92
(br 130
(k 8 13 0x12b3ca7cab2745b94e5995615647d66911fa8ca750616ea712b3ca7cab20ce71b048cad262321c4fd95a16933c956f70b795a6a1fa5056f2b19f35209061568f1194959e839c5ee139446867104fa0c408e2abb0a22fd0aba089bc7d2b494834fade7e8b0fb4ac3d8b70793927256f78c883c9ca491ef785885d248ca448ca57117ea5c4b8b74493a24b272dc8aa0f0b3091b2732716624c972ea4a07a6311e4995673192a697bf4498b320e634b8973d822e6b1525d1f0b4091f11fa0a729ad849ccf42765d9ca6b1912746cba3f6a65067f2548883ce43ea4a2ac5b27673190f6a4c2d6241c93cfe22af)
(k 9 13 0x4f52715229c8f27ce633a6b1b085c96961267b0bab31273da748ac2e264951558abc257099a91513f1154893c45de1ec6b2169386b42e672f1fa42e2a93c4c11cf6244d61fa5bdde7b3c8859fb252ed2c49e4a0ce6d2b62ab10811fb2b9288152bde32971163c9ee23692d4485cc5fa1ee42d164bd1535848b1112730a99fbdc66a367b8c327e7e8b216549de978882a6229f0aac4515939deb19184b95e8d9ef0b262aa8974ae1615e895b8919d525548aaabc2555f1b77c449a9134ae16226895b88da4eaf25ddf091525b88b2bc89cd6160f2971624aabddf15a088b12585abc77a5c7fa233d0ff45885bbc29c9377c9d2e48c85c555f13115579250db154bac425c919d6aa102589b47ecae4a52bde32ab24a1e62a44c4953b2f8c89523c4ea9ca08cf3c92f8ca7c538955599e36444505564fc543355622a88a32794fccc5055233c9f7e92f8cc6d1625f0b44458c6427e0e29495c96332725e4949f8ad28cc626888ef44ca8cbe32fd11942cfd2172b3c8a0d2d1614d93a667977866963551fa779e43355277d067f154b8652360ca5189cc47e893c2cfd56a0f2527e8da67111de0459fa0c9366877a7f130efa0b3477ac51e3bc29a0e553d888a627956c54aa8ad8aa4a4943f5265d97867c6d27056d05df15899274941eddf1558c655efb))
(br 86
(k 9 15 0x111257090b11ce2226e133724258936ff1ee9987ec9535398588f72725e90963331334dd36f74788b162f77fc641eea229cf212167a6e360f2a70a53ca7d1613233cef999cc9fa3c46642ff4b8792628aa4f132263cc8444d0b4665e49cca1ecf222a732a49b90a3c15ca74589f8aa77c4d211fa535de793dc6d5efb1ee19e731171b3dea22128a9cc4dc6e821159f8af25e662263cabe4e8f057c4d2f8aa1273097c5516ff038a1453d2c4d94f15458fe1e51357c6e622570924b0b3ec42d5e67c4c458cf3f90919f1339cdc25e1622caf7d9ee8f0af1fe96113494f644abccf3989b429531b1155b91b4dbfe42c9113a8877a9c9f3c8b18489554477c252226c9527c9296e918d891c8511494a6a4652c644d632917b91f24247e837507ea547ea165f9894a3fc38c8485a562b332262544c51150513137e84f17c9f38cfc445fa858b3244a58cbdd164550948447e824f8ef4656249cf785d7c1e5fa7b8f785889bf47bc2ca0c24c22147910a3cc2563490953ddfa4dccd2eab14a5047ba5ca523625e4f318591b14a4bc949785593f4b8dcc5fa1f698bfc8f91fa48a2a5ca5928653247998c2e420579ee36909ef4d48c4cd0b310f748a96322ac9728b2312258bbd1912e45cbe4847f97e6a49d1b45c32993354acc6123dc328589949b9de799e82fac6634512725d621571f4ddef550ab0ab99a5d6228a972964225ca51573f7bc96224bc648f32112eb10b0cc65e3ed6190a3c3bc7126caf979622bd2b1b262505314aa4221562ab097b24979c6624c4a4c664226c9758bfe2ad3)
(br 140
(br 56
(k 8 14 0xcf22a67c842d60e3ed9f2f11e4d867c166e41c48c153a20b371f682a748a9134152221662ab39c9c61936415662cc9b3682c5367754c2c54eef27c4f93ab34185aa6c559f62cea77fc840deb34d8b3558cf2cd4f0513655966b13392f44d052264e60b531052788f27d0a54c8445485988fa1fe691129f41a9d164845a9ec588833ec89aad0a16f4b9acc482a5e4145868f139a84fd2ddf1512f2c5365393f230a72a59227cf25ab3ce71b25e2d642274b5588859885886d5260a9b1fe24e0a9f91858a6c97a364bdfe9f262ab8ab4c2d4d24884eb4cb52acf616a1ddfe9b2ac8d9562ac777fa7e4654e0e1364f93ab513eab598c90f64591e0b68f4fad59ef7)
(k 9 16 0xa2146629d057a3c9790847bec970fd89cc4529394c4cf47c853a2cc9726290a6c46e62a7429a45294b29453a16621374ba96227908b538f722c4e4f73dabc53a153622c998b59386b3dc4bd5e8b93e728f5293334caf3dca514e7e8ef29cce49c252e810af4d91e175394953a09b479073ddbd2d4c5094b9312cc3dd4e59a4c8f0b334ede3fe6216aef15d9597e129742ac42149d34882bf43bd364ac8b46d4e3bd5685848aad4cef03be12ab3fc539df1b42cf4579a62bca32f115579274288b2a6af2aa517ec4e621a44bc4d390d63cd348a915a688d91b278f33108b539564dc250a2751527a851574d529444e94d268b50678d8ab7ba167a419088a86782877a5c8d9ee3da9d6a691138a91525cfd8291511f4d5ac24459ee578ef698d33dd173d921083578fd53c14f733a950244cf72d50511b42829d37a9ce60a46e264dcd310aab7ba96225349b89734ddf2f3dc216ca11ba0bbe2a9ac4c34d1b3dd0b3d09bce6a62166b0548a244585d1274e60a9294a7b579053dd2e25c4564258ccc8aa0a5351597b4c378a5699334bd2b4bbdc1bc831363da5e4e15efb2428324297999ee4bcf71eea569d4d1e166f72167bc944b911699217ba9433e4e48ccf7bc166e24315122852465292f4844fac62ad309f26e46679054b89cc854a484b142bddfe4948322640a9429d9229f3921506b31256482054e732a5f6cf20a3dd0592a263ec44516793254f2b24a91905215664e469906a92154b21113888af4091548842c8cb31415350627da71558bbe367d))
(br 146
(k 9 16 0x185114f95e58c2d233244ba4648e220794f936b18ab4c4b94e25c90b4c794f95efb077a7e9719e9fa2c4d89b32abdf615f2782882a169727e8b09b6691342e8aaf64a044890764927216f70fe5bcfe0a25c54cfd27152455074dabdf612290c2c7b8f79fc451569a3c266939ee970a5618f71e53e58b4e222969734cf78590b49cf71613f96f3f82cdc245662c52169890a8264aa41ed5e4fa82ef34c9b7d84db3c49d9f2b282282b716220abc9fa8cfc59a7f2182c6c19477c2c58a744890720f2b42d628f9688b0fd4450b41ea642e6e971de4dabc7e9317787b33d371b7d93f27f27242f71671b2429f92747a372d166244fe3dc3d99f1b49d214da7415e4bd85025055958522fd8292746c9f90b8dacd9246c8aa3646dfa0ee9f85cc45788f46d4a4ea2b2112e3d90b4793a910ca4b90b4153a1ee36b16988512e8f033d84c240922fd1118f82963e679388f99e36214919edee57a6c988a5309174150b488772147b58b4c1ee628d90b49d3f0c248cb52e4b48f57861245a6ef55a544f8cf41e4e27467967377b89f48c1bea62446f3bacc53b3e3626c5393e3bccf4dc6c5389fc153e8b7d9311fc67a7e8b08b5389526566216cd2a3054dc6d9225aa793e44ddf31137152a690895779214147b4f94f16282a431f1f682cfccf1b13e8f91f456661ec82b0c9f9fa2c25b110db059f84d9224f27d6627e46f75584861682adc45656242589ef2d1e491c14da42c5310b4153a773da7c42dee8290b1ed154aaac2c62282921254b18aa6da671)
(br 152
(k 9 15 0x1cc84a74ff24e48616455de14532c4dfb2d0f23363626c418fd3ca7ca74590b3bcfd4b84559a9b22666bbc455272ae77aa6738988f42c47c4c8990615ddf1b66bf55efb0b2addfe2be163fe2ac911f3fc3cbbd6e17ca0a16a792d8fadc898f2ef938b73f45b84f85c8447dfa2dca9a82fd9fc4d1615342e26fd0fd445153c852ebf4142e26ef4b817617212164556e8888ad05fb1357aac2ac9f7e8ab3fe2a515099e857c6c57c245295f15978994d40c21449f397fa16a5156135ff1590b4c3fc88c9c7fa22ef13a072b147c2c1ee26fd9684ce22972227eabc26d164bcdc8abfc4f9363a99a4589b57c6df60f6750ce38a6e5f0f68b92726cfd29f0b1fa85b34cf1b11f4551b11347ea661915a0cfdfa47e168b22212230bf50b3388fc2cef0c2fd96a5c588fda0889bbd0b3f65a1e51e3f4a7c2cceaf5589bc9d1b10b8dacc3fe2a3be1246cb0a5e16ab6482f94a4bbfc96c2c52e36fd11e458ff1faab2fc2427caf8d857c6c588e230d85564b40be9f389e4c97fc55a695)
(k 9 14 0x29c9147dee8dd848da5b4116a829222bc972ac4ad0a5a9572726a07f49d4eb52acd39585b99ab577c6e830916e698ab34c34ea6a0ad61245df626a970852656a7f08b2b6735a852e7e8b2bd56b789c842bcf75a8972d482abd1b3dd360de41c6c9995e44ca720d378dad44fd1644d5eab5b816a52aae5aaf10a215390f2735ac6dde13f2b11e5597c8ba3e2bc9f8da0c5aa822ac42a958623c854fcdc4294a2ad6aef69c4444e5a938b38d91b9c812eef34d6a82859c6e828115e5055642a444b9a6b184825cb364c2448d3f5a88b25d922ae4e2d4ff1313f45e4e4d9a6fb9088499ab50f79b8af559058da6c5595e2bcab2d636ef88889a0a8a88aa7f1384aac22d563dd92455a63dd155a9c4335613fe2a2acb0a0e58553958c342e6eb58491f3dd092171582a041f6728fa5a2acff8a857aac96a5c41ea69bad42fb4e12b11925aa0a3ec9f9ee9392e69cad1e425059b889a128ac9c9b20a84b4c4147952c2d563dc52a2a25df6d37fc869295))))))
(br 119
(br 105
(k 9 13 0x1254549d2944454b212129513e4252e465151418a89f25693aae13490a58ca12157418a89f97964f24fd2325c506529fa4c7f93a3d5153ca7c24d2e27cf2ab04fbfcf2a5909212422ae831511749cf64b9418ac252aad052a76324c53f254a57f86524ea5889274bc4acc6122328525e0f2779fa4c9b12a3c89542aae2ab1262242ad2c458cc6324644d92f212c412a2567a7b2c63627a9590aadfe464af2b5fa24e952bc4aac42565e93ab43d90a5788558cc42555627a95a55625351928b2156a5e12c905350253636a58c8295eb1d1127a836a54a52267b211365589f26e464f52d276a3a9b2152c65fe2b2a2aaca511b49d4b191462ac9f90ab62252488cf4a0a2229b419094193aae123d4a144446c52e32ff5092a23c88c6c10e8290bfd5a46d2f28290bfdea9f0a0a8441936ff8cac428c9523b2156858c263220440d05217aaae2ab5)
(br 100
(k 9 14 0x3f4b326a2154b24257b28952b489a0aac2ad2a5095a085b2a82ab89c2414585a256e232b567ccc8496221295212b149867c25361ec84913465f6735380f69598c242749598c4d572725e10afd4b5fe2d4588894656a33d3f56c848c87356856d0556fd8988c9eaab0774c557214ce16053cf62693a16952cc50833cf52a7aac4589027aa32b52429fa4e1c4909f49399ab612972422ac93a628f24698ac632335fa2321634d7a8a9956f598c9e1226292ac498a4acd15a59823d4244d854598c86162cc919238c9f4174ea1d53f9287ed5490c94ca1353acc632a103d93185d8485a6642465fa891fa4d61224cb313a3ed4b48e8a7b90ab626af0f54651248c4aa4212527c849539b3d5a2463f9ed622a4418b13d9fc1256a7319e8b53810a669651236952830da4dc36a0d124859e73262464f54c434a833d4491942444bf59e8b5b8256624506d25662570b2369094b52a7b09598c2c52d573d9392174b14b85a16620a247eb25495e7e8b5580e666a86625f07d06541ac63246542335ea6d0fd9e90b989138c9ea891ea15e2614256d2d0b296aba7efb908650fb253d5623d45742d9a7b5782546692b4f26e55a6cad928aa98632465317ac2c9aa7a53cb5a591925e98bd44c87f4acf50a1ea42a841033d33a559b09296495524650a2a4a166bf5671b)
(br 92
(br 125
(k 8 13 0x9d22ca312aaf29456c4c3d875254af2aa6d558a35288b67c6c9ca6a528cf0a32bcca5151331898296c3290ab3695f318dbf4548679b52e5793f518b519e950da4a93e679cc51aa6371115e95a5e25e51d2d4a22c29421d164edb52f2f12eb109f91a624c54aa3998931629729a989d4b50f2588b120546a59385aa7c36952ab146a5116cf8dc643c8ab8d9332565264e999e45246d5582359a931ed9f3f4b92b09fa5aaf1b11355866cad9f3f14a1c498d9541678712b4874fccd162053127e93095ba881a49ec998652b67e5255741127283333ca369f0790f2959f6920cacd40ac54625451856d05314a865272206c3414c59a9305f51a7c4991e49c88cc5393dac55f15)
(k 9 13 0x10b23a8dbf412a97958b3135499629732c24518519aca58f7154b865abc32e4e9788c8c8d93313f4b266a5b3c99a96a522607938a7ca7a5c551624f1352d2316315578b31cc3f54a0e265d2e2a8b11558abc52d232ccca48cea093a09627d8aa8d424cc9991481071a5865bf666cf266b109384cd442e825055a50513468a09f41c47d45b3e961ecad58c541eccba584c5174b8a9111eccb938a332d0b99a952f190752548c9b44aaa63627b57113256af41216272a742cdb4b166528f24acdc1e63a1e48aa543d91313a0cfd1644c98a564c52b45c5489a570912b44e122264a95b418acfc26e1e6aa8c9b62284c9d2e11b4ac4444d273a92b090ca5251247d2a47d4956c542933f8a91b88c8c46e6a2c5358a92724ea59493d8a94fc54ea4448da4e8152c654605d32a2b131110f63bce62ab121649d115188aa251948e267511b8891b49e1232c891de2a456469557aac33d16157418d91b85854a2ca32370b8c919097c65176114611340d8519458ab85d062a22c8725c27e969b89f99a5f6113ea119e25cab28d044b91525c46e6e28c9795d2ca6c9d5619aa5a2c9767a0612246af035aaccf21d2e48d2b5192b45cfc28c959ca2a1cc8b28d531b04ba555627cab51c9e22b5))
(k 9 15 0x54a2c54906a302daa546a11020f7134e88992f10b378dc2542b31fe99a4e0f54652eff09f9392d4bc2696267197d93d4642567a295098c9fd6613240c248dc440d31b88a548a897a972b84a844ce3a26ea5cbe12f51fe3887112ea13ee662ae734542e8e34b25ea98dc651611627428a06962742869681958409334b8dc242b5198dc447a8818c91f465161431d23b33212206334b9591d2b4909025692b3d46636ff51ad43ed264555633d6a13efb19eb509ba86127dac4fe2cc8c9157dab433e1223e2a4f433d0b09445159fad5161949d2328491108b5148749c266e4248719e79254e642485c853a27e8722a88a129522224e1285c8556ad232242a5859214f52788843cdc7acb49090e4b47521c8197b3c4aa4e85aae12b54b888a9488a12b52668ba2a16a50c5e134b12956899c650b10b5593efb4e847adc4fc7944aad6a48cfb1f64cd3b8cc2d4b212165aa467d89d4f88f48cfb528a3c552347c91a97172430b55a542548abd56a2ae4648ca54563245d1113352c6425557157dac55ecb1ea578f548c4e93eb32c52e09728e2aff0fe4bcdc9b8f52c458d2d2e518859626728ccf8dacc8d94a46c529ed3291abd4214aa10ff46d43150a144c9d0ca50c6d47251252a7317e8494ca931265095e4214b25858294cb254c62e4cc5895e3611ea513f46d42b18aabdf6045a64971f61a5163ed02a37fc8411e99909030909f7f859a06129513346dfe8a84b99e992c4328a333e56818491509b4aea649ccf9bc2692a10a327e91c6e4246e1623650d1665bfe2a24e95a3c9f99e4bcdc9ea6f1b84bd56acd))))
(br 89
(br 123
(br 92
(k 7 12 0x2d483aa447e0afd08b25e97416961534b196a12acea224711d426e979c696815ac648c8af22d42558954b92f5ac2c22e0a7889f5a878c95070f14583bc9557115482ba3a4faac19aab8fc15fb3f2325480b64167e712fa4c4991654b3c9f50854b3c9f5a885a3242cfd82cbcb11057e9451c6169f4b91d1fb1f27d572b)
(br 100
(k 7 12 0x1fb2b4b484cd4549619aca44d5079488fb360a224b6cad0b0cf95c4c50e53074ad2446e0a848429e31f425073f8282858da85fb3d0cf48e12226839c4fd22644e36a9226f19491342e42ad094c24fe1c42b65255c266a85cc4b192b4be12296cf8985a90b091f452d425a90a4d52233d16659b8cb4ac568fa989234b94867cdc4189167c4ca78d95719)
(k 9 14 0x2c50b1f0b14ec644653a4ca5c4ba3223a85885589fe6e464fd25e4ca5e5225cb14ea849e90944e6a85840a431952ad44ac89a233f3f91347d354c8ad23aa1222286a241d21526bf2513a42c6562f11fa415191194e95a21542fd8faac1954a4e8a5236a903a9fc9fa9a76322c47e90b26d0792a329d4b89f1054d9fa296324944d4e31954c7d5627f070775489d294ff137887f24250d024a481a4a548f8fe32888c7d2f2869f38c656a2971b2744ea5c4295232d2f1f09a994773891f46dfa8589aa932f8c97c488631e28d96d0a4ba7d42c3113559e23c44456a3f556445e2959e8505fa3f63e4faac89bc6621c44fcca4f92b58a5c388589fc9f958b1a4a6af12228594910527cfce2ab9291d4a42f95e2c494a94ff1342c4d4fe42ec22ad0a26eb12ace30926aa4c14474ab27ca59b9492931f82bf43b8f12169f2aea20ee215369f8d841d133dbc4aba487f2a32f2a28da7e560b13fbc4ab1563bc15079fc9542cd044e969d8c8839611c4a9898a98ca74a1a6a8c8959fc9b669532919a5453546612061214fecb0cd214fe5b89cdc0b7cd4f74b8c8429fe6e26b251379ab360b1b508cd08146e7a852b41fc7b89d0c8284190e3f94b3da84439513dab6273520e89a36a911b3082b4fea11424e9c69646c5b6368722d53195a84a89ac6d215081c66a9d256a51358da56a192c1426e462db2595c1de2cf)))
(br 141
(k 9 14 0x4e9526f1425acbc55cfc42d4242d6a2dca99f85291954aad050a92ea8485a321ea889bd52b58fa2c4dd4f274255624653a838284fe4aa920a9d232a578854c6490bd56a7f13f47d56255e213582bc53a25e8fc656a4fc89c7d2f54861854d1d565bcfc55a325aa0a294b778c7d164d51916ea12d44d63e25416e3f354fbc54626b1f23282c2d5eb91623885bac5ea26a4eadc47d5e9f5c8fd0ce57c2c85ac485a7d4227d6a092c7e0a9b1055cadc4494a47d3efd7885c9424acfc5b9529a9fa56d212835385c7c3c68e3f4be3f54115790aa70b8fa2d56cd14a1c427c653a2bd7224221c8b214cd9acdc8ac642be6a4d6324ac9b0db3d428851c416caf92a6d9b0550895a6e3367a4f60b35172a9071458674096d4266a44e4254c656a4644d96e12b2509f30eda47d37aca8445ae66b050549fe6e2949d13ab90f69527a5b9fbf5e2cf0a110aad3d4454855095a7aadc6695a214952b67a33467a1497a54ad9884725f237acd451922242a1244fa5a88b2bd5a1fd0b1984850bd41ea912c4a19fa42b70f11e244942859e8aca1478a44cd9289fa3e97a441fd0aa17acd428d02389625087d1b5354895328d0b198284aa0a66a431f0cd4863e8b1424aa2e909fc7aa6228506484cd92abe1626acd1e23348f8fe8550cf44899a2644fe82a93e8a8a8257b3543250fe4bd47192264f48b4385495cf151ab5fac9)
(br 87
(k 8 13 0x1964c90567a844a932b51969f8a9a5b2466848c144cad484a4266a2aa16784d926ad2449092f1ee2a66a844da967ea42996499425d425a9052848a9ea0bb4b8cad59e212a10cf89a0e8590b7aad426cfd2268fa4292d4d4305668a912f42d2e2862b0525e859132332f7e90b909748a8f55aa8c24305455422428aa864a4a523455eacd64a04a592e2a4b546449519a5c159e24b051133da859a9d1158c9fa52e164644be6a9fc15264148ac64fd67ae44fe0a19a12a9b2a6431106f1edfa2553613efd9fc163e19afd8b87b040912fd52b34cb13f224ad7eb26260a1a49ec13ecb4954256d445692a9b12aa919e89c660ef1)
(k 9 15 0xc314acf16eb90b930e0a4159e1265287b82a6ecd3f952126cd32d1f19a7f7ea846199e1ecc321288a2acf3f8c333cb954ad495a12285417e9094165219aa12a502c907184a222e4fd1c60a22456912578992b02bb3656fd2f8b71865bc149ca5a6499a3360afd8faac958a5ae4953362e0ab389523356e132558ab4acf5fb1f196929726692b2b88895494b9186711925c986fd0559ece233c871564c95c2acae897e96f1f8284393c5caa455adc1325290e55c7c9e126cb2fbf4274ad28596528ad5b8a9295867f8985485b5b93c528a52b56e7f83bc49b866a4cc38485b408c34e92b44c559730b0df07af88cc248ebf48cc2d074f898c24a92531908b425024e9730b1099588493ab98cbf65e16c898ad888a12b4f584b2c246f50fe2e4e31f8284f61281274ab0e2b989cd419b251e2b9888b9172f183aa44bc4f986951e26491d55b34285866689f5cc165619b1d20ac3159335e296a0a9f8f8f12ac47556b9089559e2c923a6494147556cb1e25c9561fd96c389bf67e97094b3cb9918b94b8524f546646cf212b95a923212816485c99f2b2461fc9f33e57077885096a7f16a9f11744c92c1cfef110914f8292984cac78c1c15ea658c5cfe1fa244a92b4b5206332997b249792f2132b41d174fae489a2a465fa4d4fd466124252b213132332f9490716b091ea4864b053f484a6a90c653a4ac4b62a92a330778b3e960e27ac144ea8494ad4449ea424275299a96f055092b27a4ec4cf55ab3c7a8fe549257e8a921283d453514256bf652c916a106b713efd82ae67ea3))))
(br 84
(br 92
(k 9 14 0x3c4458f148d4619e44bc636ff12e8ac2c112ab93a371324e85845b3e363c45199a56d862afb045845d2cea56a8caf8a92f0cf97bee663c478bfc51ec225f6344e831548c97a26cf8dc64859f655827d4278c96363c5074651b4589f29452c64a120e41d1952ad4928a58caac2d53efb518f105d3349545526fb19a2252aab57c5c8388999b51113255869d4b82d4e250c5447a3e7f99e2dcab25c5a9f6cf66ccd163c48c9f73322246488ad4a685b27e96f152888ad4f183888ad4a113ef18aa2c3e96a3c54a91892bc44f91eb583d4546186f12d45192aab08d8c89f7d8c305b51a7de3150b53c516255562d4a68b6f151a9433516cf8d89741ca50a58cb3c25d4aa31192952e24acf509074651d78a4c7e81134d5a94b1914b1d7f94146616ab7bcac88a26445419584bbfd154451a22d1b24b2b48d4209faa866a276146c4429494a35fa2344aa575588cdc496261d423512954962249444c4e2b41559070e2569fe83c7441c83a5c38a2e9611707a0c544f845cae6e20c4aebe81a08a32b44495b134aeab115a827d2b8a834a552f92bf42b516157254ac442964aa2e2a22e4b070af22e8a2252baa8b509e57a263a1568b25c49956af8a8b712ec30ee95aae4b1318683892c4e3a5544191614a4a9dd572588bdde24e45b6372922e2454119ead898c31469f83c941469f30d6a2451a27cc3509132274913e61d65e23344793ea31125192a33c8d6699c9a94f41e7292a1c4f90eada0c545aa82899415188d5059a15e459471b12b2baa8a344ccd92c45f73f)
(br 122
(k 8 11 0x8e850a7e2b3f041a94ab26e9f7fc844fe3685a2a4553f26f5b90adc8d8ff12b0b4b8951fe8aa0ea32668d84a8e32d4bac6561631d12e509627dc1cb089550963159f834c4ac6d4a46499b4e2a4b4a126eb59fbfe42c322e46c8cbfe4612a95c2d2e15e9fa3c292a37fcb42be5e49d47298392b0c3235464adc410affa4ac62ac91255792d48491c6dfe15e95a5e1613f64c944f95e5b84ad1e7fd25632d8392912550c5c9c851916b53eec33f02a9c48d1f563494862acd)
(k 9 16 0x85a0ec916a17587411564fcd32ac25cab89cb58630c9f9a666aad6a454cf64c8425d922b2ab3fe2ab104bc4c8996d7dc550764bc422683ca4648956196a30d9f210c34a844d86f142c56b22521ff1390b0c1133ee7eff10e518ff89bc587153e8a334c3aa2a4fcf74dcd342b0cb58e8951292ad5f151464fad59a23b0b45411ba0bf67e22b3fb08b730ccf95c4c8e861bc62b07aaa844556e236838f74fd1b8988f3fd1b95ad59e236cf19e8b89733e261ef5583ca40d285c4d2e44d9f2125608b34e82ff0a324c9b23e8b4acae46bc6931564ab425c96aac33df63eca0aad2a27c2062aab50abd9a2acf10ee2953f9595a1ccab23ca585b4d6e13a971e2cf1e30713a49d1b12f3f7d8a54fc8dc55a6226a51a7150865299e69921222a344d2f2b0b653d0644c770bb2b4bcfc4b88b25e7f07789f48893a12e83a751b7d84bc2da62951f1413bcfd569504ec2d2e0de4bd3f2b1224a4fb3f8a8fb679271f73f83a85861e221455b35424ad2a0e7213c55b1515a078a825d9f9dd2b2b6260953b88f4d95b211a72b85a5c4862a89b3c28d3309b2de734e8a333de327958b0a3c61a75293c67f0764c948a96d44911528a34843fe4288962485112430b44a94a79ff155b82bdf634d1b056cad4655bddff230ffb692b48c5507648485a70b12b51a42ff3dc1f64a2667ba847ea167bd34ea5aa5c2272b48842a2695a451212f2908b28c864bbc5213ec5507089a6e8b4691f4bda61e2a34b8fb20c9d204979eef10de699134b8a3c6d4b41bfe420ff131fe3fe2a1fe83a6c8512a56191b07151d2c56a5efb2371323661861c6e26f712746e262d41f65a52e36ff51889916b57bcac928ea125649a55a053cadfe1a626a31f6186349c5fe8b5a91352c859f19)))
(br 79
(br 139
(k 9 13 0xff58a15421628556cc422dfe22de24ea2410ab1508b14855b151463c62215a8b7f89d85a9416f2fc56561f7214267a22b2b1f73d508918ff52a86324244465715242426327d9ed5ab50a1568a111a508a5a96328110646a743d642589424552aab578454f2a12744653a2ad422752aaf1254a9151567fa154212750a147fa9632b1098a42797f890a167b4542c4f685559312c5214eab5a6cb12a65889255e20f6919e2af5084552557a842852357bd556485115248383f9ee7aa111a9b9214a942f55ab348ca461e49d7d9233c4fb8d88394b190fd4454a4ae2a8399af12631b0cd469425a813e5e8d22a797d8839f72f564cd78cfd160f2fb03a94b4b418a59d557191164c6364e8ad1d4955593149492a2b49254f2f111548e567d92b93883ccc9194b278cad5460c632d1b2313f9283dc95fa2de0ef1115469157e858c5616fb10b92841a8e6a28c7b5ac655eb9)
(br 144
(k 9 14 0x25a132f582925415e224b0542d4226c25e0af50fe1fcaf4d92585a8562cd0957894224a4a9fc8ca75a6284f11f678a2c8c95678a5c1ea8a9e5564548a9fc47e2a797f9194e8ff24b110feac8fa1e5631578b4d5a0f2ad28450893c94f582a328106d508771e43cc7d3f4aaac4c6164960a1ea79296329d24e2b63249c56c7e2219f2582bc55ecb0892960a27a892b5e2454af5091522a454eaa1262415ea3d5129d0ff49cf1448f13fe2aad1e2224f582841c6ccb7f84ec9e16a569adc1a685cb52a1f438a172b92867c14d37a8f529a8925ccf8c91b454f724a7a8b78ab4c8b25d424f5253d451bec518953d489185a64bcb40d34e92a699285bcfc9cc6c9cb4deb051a64d912f125e7fa363c47b9a7434484e4d30505f6992e41bfc7fc548d9fe789034d3ec6446636858f1455051fe7bc650b4592e69a854ac3123455a6668cd4d8cd1a6ff27f099e8fb22a7da6c22e7e4264e415ee455a72b14a669a633e133d5087d9ec7dc5428e567db3d5a24e9199f0910242a9450d23455a6679c433e86ad8c84e636a512f3f45448e121372311b41cfe0a8ab348289b2127fa369529c46d2a5f2864618440ce54a515414fd5950e2ad32329392b49e0a0fe45c55197db3deab5)
(br 154
(k 9 13 0x9da0b4c4b9c422d0ea11e2494a126250c25153c52a2548912993a2a78a860a41478a24559e2951e242d051fa8dc563e0db0542e4a1570542d1b7aa859aaf13125ce24c52a4c5194483fc6cf7112d35382166d4552ad313f82a2c44bdc1c50a939ee236424da8aa15a6a750b0c5188911557a860a224f166adc425613c6562132bb3895a04f16688aa0b6126c8abec998cd939a633dee42c67c26ab2b23a828cf84cf5421427b45484b3d5a0f74259e710873dda64259ea18cad4276168489d829052322972b4662a67dbc335425a84abc5fa7d88fc54cf82d6636232cf2320e3192b50e66c5447c95a3f1520acfb78a10eaf119e8aad43ac16b31b1425a8ff455e2455f64951f82cfd161d4951197fa0a7ea7447e0a275e28ca0c408ea38905456de2448920a71acaac4ac82c7d193d8f1204718aad5460b597c6433e36fd16a8cc2c85a2a23633e672f8cbec8aa3622a9324f0b236cf7d92310650b3e4a4548927e67a2a44d648ad0e3f0557882a168acac27efb8a92b13b1f82848d048aa84b524f0585d6446885a3284cbcba5189f974494e29d8284265642e4a5d66a4d2eb9)
(br 92
(k 9 14 0x10720f514244a962828f1988f14160e9d1f6255fa104f1828751fa959886d204958ac6c4687e96c8d7896a3c430a2a3f5e33f13139a2a78c6c2b51a253150d62d49e453896e4547da3278a95fb4b3c85096b153c457e2a8d2dc8aa22445e2fd1fa2956e78c6e0a3f48d11af11157ea84ab2d59a8b1059fa4e415338587d24c9112a82bc51a4fc52e2a792c484909938f15267f053889fc45092130554422a7d2d61299c6458c2c494f22352a14a635889306b9f9c4cb41c5667e4ebc60b271882e89388a3482a670b08b4243dcfe0afd66a5c5bdfa46c9d9391522ab73f441cb72722a23731445157ea4efb1492564e38915295faf13c8f10e3050fb1920a788e266bf52e12afd09722c8c9155a715584a87140c9d6aa323a849090b616c2da2ce305a18f14242b9e283c164e19eb51023696a28d4aff13a46871ae8714088925c575165ab3e93058c828d4b19102103494b94b057e91905b83c14b5105acade145b3c1526972b2b7aae16f7)
(k 9 14 0x9734c4451578883a2a455119fbc5163c52e09784a229eaac9d3c5a6791e2424f169a540fa4ac945b78841d15789f54227485212829b478c54a5698f112ef504de16852d8e64b92532cfea166ac424f07119589b4a52260a5088b1cc84a233d13aa3119494da46e2a52ac4274da465122748f52c15a6b712f28c67c1632102414da7192851a05317a834d0b98aad2a22278c1495111829e28b12a1f4a4a2488a551aa3078c14a33e92a971123e840a227d2228951834bc60a1228f4ab4d4a455070da5362b1b25c468cb0c70552a2c8a8fd45442c250b3c9312630b2630914d4a4e7154ab4d42c30b18a8f750d9e14669a04b120e67915699c4939a6389629b0829c5a6a77a888c547b84e9c546cf568414f78ca2c1ed373fa16525374db349392e2145d1c516c32168492f2c62ad35096728412f273d878a232751b3c4f493a8612285618a94388b344264614329213618ab4d2ab5)))))
(br 74
(br 139
(k 8 13 0x49c78d244a64ef512742e562367a485eaab0f11f68d51846df678a2d323c52654cfd1ea98c2c9e8b6a2b11989ea8d55abc46885c6ce61ec889e29fa350b458559e214278a4c989e2a57dc9c8894227292a95e2fd5190b08d7d87dc55e2931fa4c46d224989f647c551a85aad5eb90b12d51e1f6b92d51642c42df6a516a4546350ac44c4ae589fa26237a2b2d85aac7da46968f548cfb1eb4b8aa355ecb11649d4e22a93cc5213c4909e2408813c51ab5518449632712746e620de792368f8ac2d56c90a553884a9cab21296a2aff58820e52a510b9290b98aad5e0be3fe2b3113a7f94b42cbf213c43ed1553ac4262ff5887929f1585aad9210940957491f684cf56ad3)
(br 144
(k 9 13 0x14226d56495e20f19f9fc9b7d84b54aab1429985b344c8a0a6c84b4c4b6630b558fb4144be0ad3077478811bc929dd570b528678ca294f2fb14142d2eab1562ae162ae2ad307f34d260fe699ed32f1569314547893f4c53af710622aa1cfde24acf722b3f509fc788da20d4aaf13f3f9152955ed358b2c698d35195e4bcff1fea313631abe463fcaf0f657b2c7fb4e7e26c9395e84cf4f527ad3589274fc2a9eb670e24da16cd11fa4a7a3fc7fc8d157ab4d5650c82a2693d24888810aa669fd2789cf48a95e32c7b93bd59eb50d326e0a89a1644c4fcf64bc267a455314943fd2e9b1258287b4c5fe4c612d324a9889789a3e34d1f0b5584953195a7b271564bc2c4b89747cc625e7ed312e9b5889f898b4dff151265184fd472731c4c6991326b313d92f092628a8ab54d2f0b56b248584fd2eb112f2d093a8d4a797d8971fe24e9747a941fd367a92eb182826d0b3ccc438cfc4fdee4b52eb1216a55589e9eb350a31ce572712e13a9795c2d421f68da567f2628ac9c5192e9b11f23e164daac49ce64c53f3f83bc2c9b4bac5922048590993cac9b2221fd27898938ff3f84cf433c7fa1bd56a4ad1f0ab4b89d2ae7e52c948f8b59fbd44793197c245594a47c2c47d571514a7d9091f4a59e8a14b66222ab5272a57abfda6c3)
(br 92
(k 7 11 0x1f67e88da12a193b0c10b9ba84b561a2c33dee33d16931ee398733dc788728b7e847a2cf78586d19c731317f88899c3c6725f9fa2d1aab24e3dc47cce162ac82b0dfa3dd0919c2db37999054dd2757e7f1110545511559274559ef10ceb146a5c3ed861e2a51f6c315655938a146caac44528575592f49c1452bc5faa3)
(k 9 14 0x2369fc4c4bc244c4f71527f4308dcc612525313c47b8ac9c4252e9b24698a828a94184b4c7ba4e2c248cb52e988a4c9cd38ac2c3dc8fa7e97559314242355715698fd07f49c1c1fe7f1112646c55e24248592784d748dc544a51b0733d8ab2f92f0927e69a3715989c4a1a4a56498a352f8abc592ad085aadee46c9b3f9054243c4ff156982ae13591372d20a84b4d2e23c829312aca1848f12ae4af726e455e24c4789ec78c1dee7f0a582a123c62ad365ac441d0946c8dc4466bc5361c4f534d4622a7ba9c8aa3c4db4d624e5294241cc8ab4d4e4b91520e8adbd468107334d4e4d92eb12864fc4dcf60a8abc59250c8ac9c9b42c7fa16252f7b3b2c9fa4685a123d50b2c62ad3212859618aa22cd558a70445e3273da5c3c62a88a2c8a9e2415159a905505112227bbc64ea367ad49ba3620f275a850bf42133145543275387fbf437a628ac9d5622ac911a4551b64ac44c5058da94b53f823e2aa111542d4288ad442d11a691f46e6247e2a42511234fd9faad16222a524e8aa848da128ab24456be42515a5ad488a2a29c7f15e36fb262109af97d1a9385f25aa57eaad46217253f494c551129626e4ec2e6693a7e2d47fac4ab84d644454a4e9f44ce22399353f41c96a58c2c7ecfd27478b50ba2fa8493ac53a06f0e25f84a175f11a7ecfc85c7d562927ec4dff2d4b9312945265a9386d8dc1425d5652a630b42409cd651ea5988772368fa7e5f16f97863aca3d4258c55a6c3))))
(br 139
(k 9 16 0x3c47aa4aa1093c552550923455eaab0f14484c91afb7a8788f5495f67b11aab50abc508a56988d0264b193bd4aa7e91afb13a588a7163330de418f74b52c6450858a9632d357b2c1fcd3538a11496691af5233075183d52538a32455a6b142d5619a8aa85190fa335432507f46562456164a519109a2a925d20f6146bd55ec915e51a4e14afb14653c4509698a4a8c57b2c7d8b128e563ed099eb4d422ac55abca593d24f4d44a8c294892855ecb0a7918a32ad12146939539ea24a752b4e322bc58aac8a912a30909c54655b34534632350b29b1957b2deab51f6335562ace648c4964e4bca57ebec3a96a4cc47c9d4b1951846c8c65a17190654991546bec19a7b2c4aa0bb4b859234d4b519b1546aad5eb91f6789250fe5251afb14952a4af1509193ec3fd3f25e7fc552652b4c4654a3351aaf659212945787f9ea8455bd4284ad3d67e2671952b2c4454a4851155942242ab568892722051250a9632d35a84e93352c6432dfe4fe224fd4b56866a2b217a9338cad4f10da2d53f13b312626942d124e5152acf10a38f9259f88978bf50b0fa4c4694492156bfd4ad35b857bd4335ea19b0b558f519aa1578f156cc45a83ee9a16ad39ec845b9a7311215ac64fd2628cbd6a63f65e09e89aac66abe168908d2ad422bcb715f0b7a878a628d2622ae930b56c559215f0b1c44c4b50f2a53351b0792367aa5a2611f3d66cfd57370afa5830865a049ea599c647e95e4d48d0cd558cd2bd26fd9f8fd23636fb0ff518a3334792355e2960f35d525faa352866cd4a5a2666cfca5c645686d52bf48999a8d5588fa7ea515e9fc944e9394943fe969fd954a690de44a2a4fd4b1d20e8999a8d5bbc5728b)
(k 9 15 0xaa8590b29da68921669a8452878a24a5052c4cfe4d8a526616a16684150b44c4d91385c959aa164abc3d5123d5152154213b05136f111e78b4c2391b26f059c9137b82491c41ce489bddff191a64e455a15153c48a841bc69a1f67220d0aff8ca2420e3213720e33614e5a61fc8fb4d3f296cf82bd4215fe3fc25a49215fef78c91b23e161eeff69a854ac310b1e2cd19a7acfd12678c91fed33c53f085b24f134e6234d3f7aa248c9923d60acf4e8859fed30a778a7a8923634c41b0c4eccb699a5fe85c64146965591f69a0af552adc8f91fa68b767823d9655d0e7e2dcd314ecf848991fc6194a9b196b734dfe2dca18ab3c56f3f898d31a685a9442cd34fe568fb0c9592b3fb3c6689b8ea124fe273d5090b13a7891f3b3fc4b88f44db452c973265f09052d46ff34c5442cff9c90a3c4ff4e62a0d2ff286813c4a1a6a9425e12529092e8296964b8ff78d347fa8739448a5175425b47f89db69a43992f0938b3e3225e8f9a7051365ba3269bfc30e86698894149bbfd6f3f13b8c8ff7dc5441686296ff5b86911e41a04509025d14340ce4a5881999c632cf7aad4296894fc8fc555623e7fc5485a956e27efb4648aa32f125e9f89dcc53f27f157fb4c444ff698ff788ff34cf18aadc698557894b25c0f711a1bc67e9903ee2ad37fa959607d8cbfd091964be127f89a954b78992f2bc850d392a5e17311378489eade273f0f615f458583a8aad344c32da731263197fc5592ad))))))))))
(br 101
(br 119
(br 105
(br 88
(k 9 16 0x2ac56cec4c64212152ab6221273f18e1c53b3127656942a58c84c637178abec255338b848d1792a1cc712aab8abe4598216928ca042550f1b12ac79784ad428ca0498c6e2e12242ab495a368ba55570926226a5110a6d296320931fe46ad1464d942b525456a9426d6a276935292abb90850a1436a54f984824d5b490774acc44a8655087128632870792155a4c52aab8abfc3d9660f23ea7c9883e9b4851e69a932961f25993665256b226cfa3ed268797852e5e877f91f0a31b5582ee6f1b16a4aa2a54566195f33309f16a952362a32442c65662148d2542ed2a51995f34b8b8585192fa4cb0a32870e24d91b4849b4acc4274ca429270cb214a9ec1ee9332865495364abe44e88b9952ab39d843ccc244a28b9253ed2c4f91714526585194384fddd3146636851564f8a2c4442d35272704dd24fa214499367d1f28da2c56470d)
(br 85
(k 8 14 0x24a425427aa1b1b10d9189f2346d15e3613e2e4c450c54f90a58c94223e8bd255afd1252631b4e88d5a89156c3449d425056a1eca4d055b093cd2c2d4205faa58c835c6c2056b0d425ea1177e8f988a942235350612b5449091230d56cf44484c5417ea227ca254a46450513093d48e91b0d5a9421c444a7c91a5c919267756a8c4c5417e84f56652bf44c65af98b857c95311c4a18a92746c8fc5c93868a11433115aa894341236218a18fa7c2863e7b13d52e2ef984a5447d1784849c8e1a1ec8aa7ca0cec47527232b68fc6dfe1fe8ba95f32101d52e37d4e3e324b52b5119d8a51122d6627cc2656f7)
(k 9 15 0x4450d1424a9920819ea427b52c5c4e8f52842ba9490a74f20fa44a754620486a752a9f095849fa3d438c64fd4e873215111319791f15e2f094c88727c991fa849eea108da532f45e122468bd853d23691bd61a95648112a32162a115929962ef93dc9d8890652267a87112a327a958bbf54ab322e7f9154843fe2a954992f1fa3e8795089ebf4f94ac5c7a8f2132f51327d09ea19091546d2aff52aec1661cc5798a64fb4362e3dc88a2a29632fb1ee8bc244e9370d43844a6c0bb8da42f53684be630948512990bb98a3a4c62a26ca321e325349990a95feb50c784837ace2e4243d4f7217f825e530909790c34256432345c91bfd921f67ba463dd8e7b14628df7170de4a915459415183d9e44ecde3d8ae8b28e42ff529274548491186a5c868f54365e7f8bba692f3fe7e25e464bd173fe2b2108a9093a45c17e4e8a91d3bc8e1a0671de871522a454ef237fa8c84a2225e1a4fc5a52f292c9371645545f1fe7f0d9dbdc9087b84a1a5548d4847fd062a954989722a46d17455fa46e1246d09455fe88a1a791fe274ff2464b87f59c34e288a8c849fe4242ce730d454e2950fe3ca364e8790f32386899534a50ff230fe534f3157fc853ead)))
(br 145
(k 9 17 0x21a6327cab0952e6232d0a6ae53e0b93d52b2d55c54204ab578494f557aae2a19f210b9968589fcf3157f8b52ac97a5caf12e57c561b4b0b92ae2a2b4ab2e62216b61156568cf5ac861a1f3112728cbfc2ad5a5896b0d15a234b50b52347943ac61a2c24aa342559eb52c5fe0d24b942932c572234f92c4a49f31d55c554643486aad5f3f2162e6222b485a1a287454755aab21a568cd8c92ab1216888fb8ca9642156af097528fb10e8d588a32b495126b155cfe2ac715e2b4b115a57ca456b1e2a25c4fa8caf4945199c274b12e546931465a962578a32c5722c58f157d88110e9d09d1e50eb909f2659aaf12e4d8b92c4b3438b10f2b949b1e1610eb108758bec8d16267ad410619d1a3ca1d6249b1c185154fabc13e9d5996a5c9218a89f1724bd5a9348a5e1b330a3066962b9a4c5424d722c458a8d5663c65f645412e3cc855a25d724855e7b03ca7c932ae2a1fcaf3dac433d2e518fa2e4b149cbc48448a8c95568ab255625ac461b27027c8759956850ab4a8b898c59cce63a1cab58c54295666394f57b36162e4b124e2c62aaf2ac58863a943fac50e11a589ad56245272145c963154fa8df62bc7f0a3439566507f438c94f91755a44649564f13e56c515599f271562ad5a10ea34648d2ad6228d6a8512255563158684aae4b10fe338675a9629b08685aac558ab588b91eab52c4fe12ab567a8dff1b)
(br 125
(br 86
(k 7 11 0xbb1163fcab638cf5dd0c22497216f94c8a1c852715344c6c46ea6f75589548454e36f725cbb679cc45858c54a892f45a7f215d88aa54b19389733c22e5f1912e22c7325e5f1114b0b7ba4c7f88da4e9f21a93978bb24e2ea327625d154f93b3e49fc65154988c93b86a5c9f24213a48bde328aa4d9e043b1e4af913e498c743c561733)
(k 9 18 0x1112168bc854a1ec9ea7d5e42d172373d589f4588f264841a9441992b12bc8da22ab19e43956b514a57846d0b639e4c9559154456a4451545d623fd112670b45ca98cf55c6e9e779882edfea516acf16a588b126290a9576242a53e55f1712d46cc75d96a14b1b58c467a9508db1c63c8485a22f798864c6e7a2228aaac13252c86630b01ee42a59e91b98c5d5e3fc2acff98c2c161accc5571522a9ec456a891214b54b49e2e1cc5d95e7d8a87e9b44d25a8ba3645d1ba69fa959887ba670b147171265796315328af07b93c5c55c547b9174555e265155acc512a10f76497627cab131369f23db255e235250fa8508d324ee95057a343e9e4ef15159558772ec7f498f67c9594e5618a9956222a4bc2c5d946ff1ee455464ba1c988a38a92eab0254e71ba9a66cf5ac348a867c6c6794b170a33a96a52c4433d0b9992651c5433e368b84f956519d4a52d6221d44991643a94669628d8ad84a63f42c673151ee8da2b110b18a83de172d46c67a369fcbe235522e25e222ac934cc49956a333443a2eb18ad84ca45c19a65b08c746d3352c4fa8c9533663150e61b65a9795d1b47ba368aa56631144ae454e3663848b2442a84a57b8a5518518ff6699ea12c6858839094b1272f0837fb3542a55d88ba7c909277b946ab5788721646d0e2eca37fa94142bb25ea62944790ea125e9799b3c909ee51aad6a46c5587fa849d122ab2167fa94a28ba0c43ccc7f91555a2ea319a429273f9274cd464553f5da4d621564f99b1b2ec7314a4393e12ef767ccc459764b9622ec99a2d9a19e75295ee9312f4cd262c5561d53e2c422cf2452668152a8d7319))
(br 100
(k 9 14 0x4351754ccf1224e92a42d122249567c6c4265685a5c20c9e4b81f273a9c26561135309539b3e3610a216c225673313e4254e69785bdc8693a3f509436662744499e8b090a84f5368f5484fd2430b44848bf498a32ff4359e738dadc09b2ad9f1b39833e369f24cfe07ac5d0d99be51642c256cf84867cce1a85a4dee0cf49849cbccf99c2490c347bc2d2ead1fe558ab26c4cbd439936559c455a56620c63c9214b52b1b2362adef0b44846ce69d21215339c6c39cce1a8f0958d9eeab6782b666cf19e4bccf99c347bc2d2eb50859317fc6cfe1ec254857cc2c24f3b8689dbe6169307ad35313e50649aadeeb111b7b8ab236b7849270db1b16f338687aa1b31266f98b93912599be42d6627cc840509cceb614e6627c92ef785abc25f338484bd324a95e4bcce1a3f44abe4a5abe2e0856794b25e5f090911229749c35ee03aa552f33119408990c7199b8912649786956f7858cf18cab122245621cd2b530af2965554b9da2d3219e3f93ca99cd2a4ec5b93e55d4d230d122fd0b13dd063f87a92a919c855a44318adaaa54e612a6f27c7baac909ee6342c2e36b3)
(br 140
(br 153
(k 8 13 0x1177e9152cd093dd628722a5296654d2e2ccaf25e5a29457ace2e9f10eaf842944b3a9a5e8b845d4b3d12222e6552b35fa16b31454b386adc8b858cc4b34549786859972cd7e81230d4a55a5ca5dee931ee668cd5a8b5215623344394c63976930f74299a5da0d4a18e878a84990e398dea10bb588bb2bd9a24c42a95ee83598219447502e5ee9099b5f2887b99ab32b4ea9327c568b5454a55ca1d2f0b1665d9722ccb74e92f25e9725ea10ea584338e75340a8d6a2449721c4ba4d5a242b32e44bab44e92e1a43291738a0546b5868569e408a915694b3d0b35295aa37e8a52843a94ab91534b8488fd2ca5d26ad2a65868296ad5eecf)
(k 9 14 0x7b2aca692e9333e4f0d10629452a4c4bccd5089320d4b2d5d8931628363bfc2b42aec62ed66438af126c73ca967a2cca1185328ff2bcb350a959afd1ee2c57618e4ba42142a6d4deeab399091ff210a51fea15d8a125d72cd0ab63976b119e1cc4bb3d56f749852bfc5895a455424252e9327c3fd5a1219fa96ff2127fa056acf0a694b217f93f29240d2dfa4549722a9309356b3e1225ccf7baad472b052ace7611252967534f8226a6730a5335fa86866a247ea96a68306752942b35b866a947328c2856e3346699c518ceb508a4094d90aed4a26252ced62837f858b1c4e962b30e62dea7a7e8351bfc398739e9092cd624d4115faa551889222a513ab37bd4d562ed2f3dc4f4f7559cc245563dd42b31414bd535aa8d9f1b1636682aca530d8e4212f6315a5092620d4b21084a428aa8526106ff52b3459a120c7638aac57619a4e92152a4c8aa3429642ab6381434d36aa6559cca794f5285da94a7c5562534a7d8d5366a0c3345ca1d422a6cd4192155ace3620c1d51210a510b530a721450a284e753989534baac1848555898d3d474dd06a51625c897568559646d4854a9308750830a8497a5d264dc42ad49ba368352852a1c9755acdef0b))
(br 90
(k 9 14 0x20c979d88313193c6d560952e6834367c4426f437ba3652c9bcc4a5acc98ac62e08957c7cbb4aca0a622a6735091556ccc41b062c52f318a5a26a71b5b851c7d272a64b9ee1ee4792f5351cac399664c69652e2f1b55855902a304cd2ea6598a1204ab1334b51c6c20440a8c3a902a1a085091f40d06d620c4bce68f25c284f540a8ea73367c24938cf19e55ace361631799828cb3978a358a1ca9a66b71538da2eaba5c3433515a19214ad764251521221290a3acf2ae5b2b1564559f4b5184c5763fa0c6784acc6a6559cc67a8c50a42254a312b5398cb450962172bb4854a2b4872542da3aa367867a5467a8d57418dbfc22af5112568b14c5eb43156554a543ace362548a84f45662cd08323c878aac6664753112f117b8a12dc57aac242af3dd56890f54c5ee224f557976a51569710e55ace82444a11762cd325297349242669417b8f73b9634cd3612abb3de573128223759334f798bd65b0b)
(k 9 16 0x9333caf2cc8492b88ae418ea55d891274995985294452a1d730b0b0a949985895c5cfd095c5d2667c24485f22349547841a96370b09b988256a67324ca395bfd761fa859cc14b0b90abc7f92597841a9642bb5b91b23689161858fd2770b929956612b610ff4550b19f1fb09944a99a5190b7bcad721335788bcccaf8abe42ccb78d85dd2c296a2cd8bbf456976ff17659899a4e7bab44ccca95ae48ba5ebb4983f92ead2e48aaa6af4f92f3fc5dc5d621cc8aabcbb5b87bae4498c6ad25ebb10e7bacd9f0925a8a90945576254495155dac422a929bd7657b366626c89106a519a18c8358c545d8892b4c210e655cace361668dc747c866ac4b3b4c95ef0b9ba842344a8f246a3acf09d4a8f30b8d849cad0b4b90b237631fa85d4c20d4a8a88593c7344858c2deb435791f27a2b4a590c7488a1a8d15af92128aac44e5094552a1671b455630b6389392f112a72b1624494a67c6c476a6294432627c9cc974985694a8725d670b7b87bc44454af15e63c263e15efd4264f4302b5faa388822546b912e1e4891127551ab4638f95192e9507c99ea3569628584cac3c8488f2ad84858c55215783992e2850b1d484b1967257bc2c1cca3678a3528b1146a10b93a95a914845299e95ac87ecf41cd5e518451642ce172542a845191557ae439946ad288ad10b41abc7f99ea3121859723fd0b1fecf569ce871ba087ea169512285c9485bd45790b15e48c44b37b8fd3e54615e63c467a22285a2ac722e49e228aa16af25d2a46d174547bc2deaa5216939ee4250b0831cea6f757946a12164ad0942d2e4f484a169557909444224e6598954ad2f0b7b91522a84cd4a50974553e9551ae65aab)))))))
(br 139
(br 105
(br 127
(k 8 13 0x7ccf52152a241332d2366295050a148aa553e7cb244f9214344490b314e84f9317ca254a27d42b714652a1a4842129ca8d0319133314494221a23662ab4aad40db15b08774a90927cf9246529f2959e846d0a9f22a24e7a2ac933ba56624e61a2d48529632b12621265849fa623d9f33d43a5562262204b11f258a1e7a955288c91b9e890d8516a5131b0a7a8ca4cb750aec21a8d24c895192a4a50943519488a4a7d4208db08c94de9315588a1c544ac6e6228c528bb3da54454f29f04f4f74b54e9a4e4bb9fa2a1436152a2e42ad)
(k 9 15 0x254204892555f2723e232812555e22c2c61a55a143249945ad49799258956959894352c214ad589332f037cbc569ed32af59c2457852cf71f2bd6621c2dd0a9d07b57a04285194092aab9fbf4255624a54a2669555850d149ea1b3397886aec86adc52899a149eab9f8469327d11a2967aa114a891569557be415a2ad2b25092aad2b314645990212b2b4c5255589cac61a49495ac498ab58f5f37804f5886552a557622452c65662958e8710d204955895a4658e93978448ad224a5638a507b9894a4f25a90a726f4aaac908952c67254c5092a4c962731132c5224e97c4c92a6fb7ace3e0ee992445893a48c3448c64484815289d2d4a598a244c41cd67214c922ad15629439a6566242892431940a84568ee18f311f2b1294de4c4529948924a44e627755a555e234850929e49155a5486a32448891c457a5662255669d053909314488131d2aa5040a156622519578aca552155a849092a484528852f8f731454f2ad052cad2a2563ba566249cc72563ba54a1928794161a142851e55a2729d214a58cac53f0b1763e46d2328149d4e29c56976990c63d8f90da0da955dcfd0eb127840a9c21d4e0859fc3526b12f88698eb1090a958e498a54bd16ad3788518e495314653a7b10d9390d4648cc967e494950a18da16626d3e4868929f49563c542992a2368550a9488849cfd1590837b1c9d1e66231c9d3d89095c8896290b1d4aad4f84c512991dc2448a9f295588f94c835a32812929ea6295529bc5082267a224a18ca045687944b1d4a12150a0456b1d327b0fa44883139a9a9e7b85a7d5efb))
(br 99
(k 9 12 0x46c5890a5d89f66abf0713a494f51fe8558883ac441d62ad4d458bd4a1a462227933447ac52651a951b1908d4a879588f56684acc4a9c94235621c59af596852c8438b36324c446bd44c50d3891b46c8ca5a424855a4fd6211a716692152c65feab091aacb34e859c2c939fa85a5490c648da4e90bd54a2748d09cc1d3e46d4a81445721732323648d0d9ca3519031a8c96a4d1b070854f91e3989f22a8f06f52a0f534988d9bd670b58c142350b578950ca24e859ecf3215688311a20c3ca8e960f68122b1182ae490a864864623546ad4f8894148c9193d4e285c8448686918e606b44a7d46ad0911313e522f5388399ec653d52acd55893c8c9388d2ec2ee7a909e4cda191b176792370548444b36a66313e2046927e3227dfa464911121ad5b3115a44c451aa35284fc6d3f042c56e691879a19c4558f64c4652b44f8f6f53883d4f29f23cc72708f96a870b09d0be859f865528652944893a52d4e5a14aa350c2953f2393c643d88f3188f2bce606da88bf1b274af419192b498a4e8aa5af551a3562fb)
(br 93
(k 9 13 0x14657c1c1629596a7e3d636ff08599485ae490902ff52841d16ad20e7aac454d137f8ff42cfd40a951b1923685a4a23c4a946ff9585b99f332ce0e294859fab3161858a57e8fd42e0e9589852bf433cfd89bfc2bd2a2bd670b9b8f923646d1aff918ff33c485137fa945899e42cfd52a0466837b354a678849bd62b38ca8424671464f612a7b5896e23c1c5029967843c64b724622c8d8c96ecf8385288725a99599bc4aa3e1644c4ac8c38902544afa47314aa349092198a26b719a908a5898cf29428d9f0940c65feb50f52556a254f54c91b3fc20cb0a928d4a90b49cfd8ca054a236a514a2bd1b115c823c8323526464b952a0410a930f585a64deb308f5a88f236a8bfcaf46a556225a7ea37250fd33d2389cf4a5a2a3fc679676f968b333e132b1fe8a9fa8dc1c3fe963fe422cc408eacf84a4f1950c14255724fc8c91aff1f26f5688d3e47c9bc7ca3d4241c23d6a235426d21696be5324548115e83a5409e7fa550e1bcff4995e6d21646be5621267721c4b6de8d9bc121a9a2e32ff08d37abd4a3d4a12b5350a9a2d4b1912a2a68b2554a56bf4254a9a868b5295a20a8b2554217291204a10e69557a359efb)
(br 87
(k 9 13 0x41467a5a99d2c9c99b2320a20e964b4c999adcfd29619e5891a5bad4194834ea9667191426499a13b4b4cd0515a5ac26322accd1167cccc245167cd2d6e232325f33346840ad49524a4a9119189567c164e12aab0f99ba8450992559cc469562ad42cd0cf464c940c9dfb1314b4f820d3a9f039a759e819083294a58a043d962ab2461ad462e5069f938cf0a9a459e951273354a27a4a9cd9e8110617255a4452a05469f7e87307b989f28a95c19a939ee2651a9c46d4b454ba14c733c8831cd2acf46bec24a2c6632d24b05a983ed5b31898ab26f43089408b1112ab4a9cc4494a1eab0c55622c4989eaa9a565a1eaa50812c44a94b619cc1d1582a0c9686f2956a648812860ab38d8f52265a9eb312264569241d4d1154ad86632d13146861161989ce264547cbd56215646bd59b3720e204835289f106a55988d66c66670b)
(k 9 15 0x569151f65f588fb539155bcbc5c96a588b504ebecf6b14aa3c5696a2249555b3c558b120a7da9431962a71f63ed055299e2c47aa3646ab408b10c6a71332188f3fccf48c67d4cc6244a529f153fd06ab4a8859bccf59833d2ab512ab1040ad59e58a9cb7095859fe11a810fda991a9567aac27305859379799eb339c6c5a9921674b20e322d498b2449a7a24d9b19a18a52e4ad03dbf54a17ccd49a84428632dd9ab50c22cc7fadd0ac98982798ca1a7c4fa4c3d99e19a9929466a9cc6b519e20d3e142fd45417d42cd49ae5f605094b434fbec22a9fa1b24106fb107054fae40637dbfc18df6cfa1ad47f8f564a0ab719eb38d88d15a4dd72fd0335faa55089d2956e09e44dfaa55c8a52355b190f95b87e9bd66c9052c648d3799e2965293b075bad6668b0cf7f93f094ab5fe7ad2d9213184a2aff0b18abd646272b93d51b829150b1538a724e2b3f0ae5893f1b7d848d4252d6aff2268dc148a8ab27e362ac58a4c9f9fbec648cd455f62ac4f96250cae11298ad4b14cbee36639a8838cf7a867bd4894087fa248394b7ab3d2ab50f929502b10a4c8e7e99867a544d6467da7e36ad46812655883a053f4b5cc143e4b3508a89434b56b242e48d9f888ab42250652cf2b94fbedfa33c294b1278b31532a6675aa059e4fc1c1fe9315a5c9217fa951614a5593c2d512838fd52bfd02598b31561fe7aa124f5aa059e2cc42ac4869fe84ab43a88152875294f21d556b94fd2c14a8724c4991aff10e67ad49a88752ae5164745588752ae43fc849feab448f53fd4a67ad418cff52ac50233d663fc2f8b944892ac54afb4fcfe3224cab2468aac413c8f4482c5f68f52a047d89e47a545a92acf1355c95a2747d236a558a7e4ea3)))))
(br 99
(br 127
(br 85
(k 9 14 0x11da5a73351948523a3f4d3a590b34dee42cd390a7aa510a8a915328853351522a4559a42cfc2773f42846927231464549a9b5273f669c5622470521442a2490a72554cd2167e654e89120521276524819e91b4adee4e48590a254b192469d921a583dc850a1c6722150b13b3e50a711318ca2a8d2464fd3b38b4d630d22a12146d0a1a6519ccc53a2348525af912d46d1b15589154849ccaca32168aa37431219da36d352bd469a9a50cd39890b9192148d3142869cc44150d4c50936c8c3d6864c5a71558915668fd0c28d23e8ab4c98a2a90c2d4a9514d95818e83353f4958711ac4699e771951847e2a47d1584a374127a5753552546455631923a3e63ef1a188a90b3510b0b09ea44b19a91f8c8b18599c2c4792190951d0e464648aa4331051963318a87b908858ccec2266a90c6c58a4286a17230e61d53b3d83a9ed3e0919d9ec48a9290a94ce4f521262789628d1e2912fc7da6ad)
(k 9 15 0x2643d60a7d83ca6c244819c8817e99632a50c62774b5189528c4aa6b1b9192328c8ca6b1b0f21450b52933217d83ca8d232468ea65e22427b4c48b0c233a421ef194548ac8516524a48799895c3c8fb2151a9497a521eb29a083cca499989292664247c3ec8de29f69ab49191506538c8de226b194153a4546688d8ac648d92320c9528e2afb22a26b23438eaf122a838f146647054f843c8c206327ec14858a38cbed4ab921aaf90d4393228c931460da71455273b07151a1c4991a4e53a027a8c93389eb3b4290e838c828e77191238ca172104fd0ea39dc544d54641935919331b7d8a1c550722a8d14649856c8d0e11a32a4c51ab6771978886c8c4344acd6467f22a4b4272935ccd486d46468d22a5282e51b39214539c64610a38c8d27198291f4f44ee2b310a5cbcb0c8d0e828b0996770d0e2262792773f4294b192764fab5a6b1))
(br 133
(k 9 15 0x52466d4d4a11ea545562630cd14af75c92f20e23d4b5f58a4c1bc22a634fae48d9273cab449c5d31abe5e13eb96687f10d2e47d31abc1bebe9358c8c6692a9788724221c3c9f65f235684394c14d0ea509d97a4d723345c93b2f2656697099598b1a3f210c22cd022ce43251022cc9390c642055e49966f55282752e9f14a49a043dd271672b2128ac644f8fe27d2f4b8df0749d057213f5314a27d2f83a4c4f89f4bd272320e454e60f6af91893a475f22a8f4bd268d11e83895398991633ea7c84a56462369559852a468acdc9dc1c3dd09b9a46b196348ea32f499bd6305133528ad0ad4c92ab13f80f69539842a94c6b147849cf72303c8cb33222256632d485274c9cd5e1273cac44b562534fbec4f8929ed664644788182bd44664289254908f54665e414954863e232272617acbd0eb352890abc29290cbcde970e6131494f3214b83cc855e992829090949c84d750d14b213c83a9327b4aa7d5a07b56a443e95a9923e97a74438aacbcde950454fa4552b373f852cad1997a4c13a4cc94fa4aabc8c882c344564b2b3e85b4a8456ba632655a9f58b4c8c9ea24695d552a1f24cac4aa8f2849fa950f3213dd5a1fa9ca5a951a721266255253d5194988915b2569bdd4a24325123190918cbd59a22449d5a669e4334794a830a4e7956c8c58890a253a484b15694c588795698c485123d52a254b116290ab27956b4d3e13a528998699440893a356248bd4232a590a2469a462c62a4492334d4a95578166cd2963265162122cd8c9c42964289155589054854a2cc84c8d9a950f2a09414c5a61224392b0949d621e452d051990ab63eab)
(br 125
(k 8 13 0x2325f51ac421c950953fc855a14f8c9bd4a0bb43cfc439fc529324151929ebe6f5888d0a79391a2b432ac4fe7b57c8c0e23c95c5b18d460f3190f14ac55116988da6687254308aa1d5153887931a8c8ac157224e8a8e2a3086a0b273c98c88a36829058a9157aa328307d254ad8aa32d3588528ad69a6711464465625c831ab4b94486334d4b1b05c962838da6707a98951f441d2a50d273eac48393549d195196282ae446d1546a6a4864e22aa31e6862a21ee4f0d484faad91a7c589125689fc551b15a4fe2b433883c6470d13f4ce471127e57c542629fce4cda98ad434cd91c6d1a15a9f2bc929eb0515e5653f0d9391527ea9c6dfa27d3f0f557a34a69213de622a6afc84f79f8914c6469d0913793ead0af468791c53a53c32cfd22cd0a34494f378909ee8957a9632ab)
(k 9 14 0x162f146478d4cb30954157246421506388ca10d2d829e35f58882ae4afa32b137852962828b178d2c46572970a4ac6326f97a4c3c5199980fb25465624a4635681f69b255cbc43e8939f56223efd49c379071b5cc16a69f03cbc55a0fa9f1725893a93031a7c388b14ea4d732d468af1261e2ad1e2b94f84f9264abc5627f0fe3784a972cd5783eab44a99ab94f81f4feb11e2588f14aae5268da88bb2bc868792757220ab908d24465afac4fe930b92b4950993cc35e21f431ae4ad46858c34b982a7e4e2748d0dea527c09f939e54a1c4af9093799562938cc8c43519416962944cab42649eb1698f14144942547db0c351958b4c43562829a73b43869c350515f3f9e30720ab919a5c883a344654a6f82841d1b0d10732c64b9789252570d465a72f4982963269888a1ad3466be6f095a994a44898c450d46666af11143486be6661fa3a8fd66a54445a6ad20a528912959b19a989b4d4fd0ce224568fcf6d39dc7d56f7))))
(br 124
(br 123
(k 9 14 0x1131134ab247ea163f47fc2d42a503192d4ca84c98591308d89b259eaf1a634c4ba4c8fb0c2c2429fe26cf1a60cb259bc2d424341619ac4cea30c87102cf42a8420ec38fa264be1a8583990b1367a5592b31130fd898fd34e222be163f4d39ea95128687ec7c7e9a7130af9c92f0b057c2e222ce3e1fb3d89b341c626042d86767fc4da65853985b252a23e1fa69a16570904dd0b619a825546610afa99cc37d2c9e9614c66e19e82857e88f10aff69c4c10b61898a0a165692c2d42ab085898951351fed38ea14474e35550869a149b8ff648ff6991110b96abc85a1556959884d92d2bc8585aac1267f1667385885a5556d30278c73b4d9a62669b4a855b4e2657e0ef19288d11a85139328959fd2ac912b3f895d153546821e76979941fe76954dbc41372f3e888d15390da85a5f25139a2a34ca24a6513f559dc18d2655cad0a0ef2525f2b4ab4e1ab11fe4981d4fecf42d662144299d1324c8f8ff959cc245fa67acd561261cd9f1342c8991d47dfa85aac45946ff1312c66a85c35920554aa3424e5e24e767fa6c7f88725e9388d0de2ad)
(br 125
(k 8 16 0x11322a21b159fa8c86aec27ea35590d22af5588434ab9f894c55357f886cd53ea310d3c65e485157f93e8b56883a84979fead11113556c4d0d9787aa1b3f919fe9921a4b5feb108ad0d5acf5d9c41ea990ff4999ea15d889b3d5e4fd2512589c852d26e7f9ea9ac556227f1327f230933fc7fb3e2721246868baa7f2927eff27ef1a1c555a7f1621e27f0c6ff5d95e2444b976578a32ecaf78c8e1a4bc2c4ad97a4c5795acf27eab12a2be8af18992d2ed3f0ab5295a58cce2211295434b0ab433d760637f93ea31fe8b56d0e2a8d1154869e9793e18c96a647fab425a877fa94486a24ccf23fe5ab15d8992ac1ea6f1cd62668f5968ad90d4cab87511a992ae667708129eab99a7d5f0b14a265531de164f890c2c4be169325e859137fa957610e4993f372764ee2a89bc490a2aff09524a7d9789327e668ac3562d3)
(br 133
(k 8 12 0x8f4dd0d11e4f84ab269eab25a21b2f255923d59ab31371563b95159d7cde9790d4fab44364623d231253991399a2b375085093958c94f511331a34ad0ee245662b499a8a8aa86267564890a26a1224669122263e4cd23a7a5466bd556af11e7f8a2a12a11630d0c62565a19d5750bfe46bb040a1a95598f52355e26696a428a871486729555890cac13d762de564548acbc4ac84e62cc43adcca22a95485572515e15e995996e22aff55c4d4212b2b1fa4a8889fa9c90aab44cc4286c215e8f2acb32524a4be5a8abd54a115399572b115486c227c8a9fe56a112b4cd0a272ab4acc43f8509264c9f48aa54e629e9555c94126659792f0fb378ac3562d3)
(k 9 15 0x569fc28d5a2b57657a340ff3f2bc9ac25021fa9712624d5a61a2c2059e1cd6eaf9ba8427e950911c67ead7e8631438f935498fd0cf7eab6833f5181dd15469377ea54b09377ea848957aac3f5665b8af96f0d569612c2ad22a8d15656bf52e4542bf619a93584a2a712342855656bf5462dc50bf4679fa8aa3486ab55ec91565d851976872649fa4cab568af2b412b5191ac4246ad9fa4cc33f81961a4aa2ab10554a88b8aab44aa2aaf468ad24c50b0c2555e2249512aad2be7eab7e84cc348928457caf89f3f4595f5d89957ab56ef10733c49e5d95e2668acbc284f6af6488acbc22b2f94aec448f6af5281254abc67ab30f1b0cfc3c4de1dd5e21e7f230af3d90d2668aa7f614f50f2f5884551aa7122b12642be7f3292f4dcf123c4795f3f98d0aa125e5751547a52a55b96f112af05b478b13ba7612b593588a9e4972154f3f55b4c2dd2f508a1948bb10d568bb2bd1b51918b112567abc5ba670d6489525691ac494a5652e46ad10d2556256a3427e665883fc8ccf5d84ab3d2357a6c4959230d4224c9f56bf44c5259f81272556a2e66b778c1c5b889b248a89310a8aade26f156878942b1097a3e84d0c8ebf69613e4991a21c9f3cd2de213ca19fc426862866b5714364cfe46ad1214fd41568a14b4f10f58ea2a3c62625484ab63f433888ac4d1f52d3f4684c67f1313f1f7eaad46163073d51525627e33a133591a842c6264ad0728a5b9fb135085b9fa4ac4c45c555af15d92d21419c6b91a26950858e852c55ea868a50fea189adc7a91d07b22ec22428b9ec4d42bb05dc8d2a8e8040a16c27f9fa841fe7a951de2648c26e5f1586ac5a6ff))))
(br 134
(br 123
(br 89
(k 7 14 0xb578a36c312b78b3c2044be96715a8959c4b182830ccf38a2c40895a5ce2489d59207167c6c67cade33503da459215a5c8274912e6665f38a5d262d4948713aa369d618244973ac7d56126ad0e24093578a759f190ad9b827ad43249a97978b5122c957c2c3d88758821e5eb185812e75a9c7d56d3)
(k 9 16 0x3fd0b2bcc30f1324d356a4c2b497ad50e3c446b24978f19db4c46ae5262d5868b04ab25563255e21495588ab5c87fa5e4f186046d2dfe7755c4c3893254d568f5a84c89943ad41fe7f0fe10ab0994be3bb4d26b104399432b243fbc5623c4329eac95396ac311f788589864f23e4e4ad1a2e49a90ab115333ad63223aacad43bac5a6ab9f9b43ed3a3255e22c1bd26f10459bc7f49bec8988b1fd26c95694d29a8c895a5b241fe96a6bc485a570526254e5e187274647f9fbed6214d85a0c7d8fb98c4c4db0d6a226af226ff25649d19a9c7c52cf19a95330d4793a333f5584bc3b8ff3f49ab4a6a7e4dac47fa3e0eeff9faada67b02c5f69da8d0e2d43989ca4f0532506414c931abe1608d3f897a2cdefb3241166f97bc47d93f2f92f378c923a31cec649e33f3fac411a8b255f6256b18292f78ae5263c4a310e244853b8c94152ab11164a83b97d460c2789bd36b561c1c6988b23a46a5eb52e50e2b444ceeb50ea4a96a20a3a9dd5ec9858d31a66f05f8c85f69cbc0ea712365e772e52632438ad495ae42274757abe2e67e7711f698f646a16955584aa9c1ea8ca054e9d0772c961444ca17c690de4ea6a32a2c9f8f681388349024393c9d9bd2ab512a1dc83a56da25522b961a5c232464e2674089d0e293a559207778a344664278859136951f5029d5793526a4c51afb12b04b9c53b3349c642343f91a937d893cc52164a555a3ed0508d4a93af1093274eb195c851a1428e3695bc4971e2256f111b4ace256a16a28d0714b84a871458c630cef1b26f2b78cd4998c22342048b38a7440a8de2223334bc643d897135424e2a39587b20c41956674ac9d6acf))
(br 131
(k 9 16 0x97c2c4a937090569732f499862b4b9172794fc9c2bcee4f8af85833d77518d84aae44fab44f99eaf0fe18d5eb193a340a34b5b8975997222c9f13345a4ca327a1d4b32228b9793e9756848a3421d1b150ee18d068558c644ce5e1dc7fa04458849c502cf51846d33439dd622ec57ccc5dc6c33d2a4bcef27919230e2ff15f49e623fea2510a37f8a343ac43883b9e53328839d4d3358ade96b507d4f99e0974394b3ca7c4fa8c378fe42d274f99e46a557242c85abc9522c0ff513291a5453f3b95122b1945a4c4992acf15922cc65188b4984b94671a8a229f5687fa352742c4ab3c20546c35a89f93e7f0c31fc93cbcff3b88a9e53ea325e7faec4f8954ec9985abd62fb0955a84e8f546abc4a9094b8c35184fd091954719b0ad5021ec3ea7d0b216b315eb74889d122af10b4cacc4b95e24d4628c7f216939e4519c53e1d4519c566ad15e4b88730d4625c9959ad44bc9f246cf93a1630d0b2468599d6a59a566226c939cc4f96e09d1b6be932dc9f939fc4393a5a91aa327648cc6af58b24274b19d867adc09937abc9f85a040fa832dd5e4fac67219eaf2d427231c2cb75793eb1a8828d9eb51394fae4578775ad444f923578a6cad6b1109d9785449d1e6be932dcfe25e7b2dd5e1465793a831e53eb193c1433ea633c51a7c9dac6562a6cf079a9a7e3652d1b9193b13e67cac276a29f55e2ecaf67c8c15a58a4cc39f94b51d7d1a15e67cec5799f512975f4d83aae49da7e9793ead040a8d9eb52da03fa44cab39dac63225e97246af07f4a83fa557217c9fa467f58a4c97b0c5a89d10691a555ecf1233f83dc8c970c61f4f2a35683ca8c25505919fd7228b2357a7e4e0939fa2c4e559a38c31224eace771b08b2888b49ccd6ef1)
(br 127
(k 8 12 0x3ec44d6ec910689986b51927d92b52e3216b5115a5a90b1907fa5aae4653e16a7716a8528c2646243231928ccfd9e0b191871244b17dcd42c67e48d4b4f8fb45c662aa3067bed5a41482a556244ccf0a9d2cfb90a640e2cf518849c532812168493f24667425620f75167a556abb0da0eeb74e90507364a0a95588a326c28a9a9ca745596220c732ecf6955a8930f29f13e324511e4f68b0c920a555a4c426c955a877588932541e50a9f56c8e12146558ab4aad4236969f83ab248d0a3649052a0a2932628d4592f4c43cc853ead156106761573f3b8ab4fac62ad3)
(br 125
(k 9 14 0x2c4699764bc2c93b0c2acb199a3612e2c62af59b8559865898c7793a3c49dea15661c9cd33b9160ad2c5272791d7c3d877859152344a858d7cef2755abc15ead12ab1698ad3d48d95e772363d9a649a2e6249c4393249aec1ee4eaf9185692649d869d2bcd34bcbc1a72f5788b116ad2bd3234d621168d1fcad11abb0f1468f634e5e28d5ac9071145462544aceda6b1438b907b3fab45d849cf1afc8cfe17c3f865214bf3b69ac5262bc579ec2f95eb11134b94622b3357a35560955582190e712556a5ca5c4b8b53b92aa313a4a972274a32556a0a34712b3b12a870db5f589fd873f09d58898a757245885a748d1f55e2c5a612393abc2b64e0fab11e2ad97b4cf6236b12e48b058d364e42cfaaf13a3e92a262935649fa5e7d58b4cda2bc8aa0ab921626533389277890b4bda6ad4ba7c5d854cc35ac867e15a9f30e3613957ccc44e6651e37514691b2368127e4be662e62a29527d5b598d9c49e8b99793d4abc66a10546ae40b238a2d4e25e814bad4164f5908b52e440abe5e9d12f4cd2e499334fab632cf)
(k 9 14 0x2e4b12b53549cab1616199e94a5e4bd3549e46b50569868b28c9738898a645896a712b64e25eaf2968aa2d6ec90915b8ad3244292ab1918a2b244a93d43ac65ed32a226f51679110afa8a2323222cf93c149f93f9189fc8d62172569633f499314dc9746c5a9254e9633f618af12f4595f3115e5153199a5c10aab30d2e5789330d173f0b0d1e620eeaf91891a1c2b6769316a58b0c4b95eab9fd451a2bc57cbc1113bac4ad3f89797a4c2c4eec312a47d5a28eaf3baae4e48c4aacc25d2f3dab42567e21d159789faccaf1224a9bc1f67e8791ac45893a5652a09da45671f56aada627a2749913a7b3295b3f13b4bd5b150d34e932558ab3d9251763f95f472bf2f988ab4be2a771a613fb09953a1328b26e4febe9113b48b4d5ab35bbc4226338b93c9bebe4853e464b916690a765e25ec94141b5235a92126291ac59248e0a7f09ca55921868f0814aa756a5c92f1569527d5a979387a93f3748c11eb12ad2a4fc544e9221932f398b512ac913b053face362cc90c644b967050b18291525d6a8f049c8c973c9232ce372f5d9191224e89d264829629b3ec8c2e60a2d6429712e8287a9f64695089c9c4ba2b33648978286483dc9d327d919dc319194150620b27456469f232828b54c898a429924592b35784b848ce52159a542ac3e8774aa7d5e1dd315b92141497adcab59a74478b34e83facc4c5ea24e8f9c461acaad2ab5055a5c9159921262909e53e4e49124f5109f9babe27e5f312b3214aab497a4e15a42a7c9598843ccc85099a4e5ebb0428f2ad4fc9e4615e2be5e950791f66e9f8a92f12242a7caaa0a9d15a4e551564ca9559ac5a70b)))))
(br 89
(br 133
(k 9 14 0x264b525e2662666a842648189b24969928984cb264a8cc8490866a435112a66c269e142cd16f8489596aacb92429d4f94926ab925a8c9254666a90a765e0ea9712f3aa8441a42a51421cc486926f5aa641424cd262690b255f330b54153220b2526690a12a14650221c56895414cd509627f162528ad4c88299afd0cb2d13309509bc4cabe6e082c24fea120a4d59a9712a424254ff2d50ac496a9572bb20a415ea8c96913e57ae66e46559232cd1538cc163e4dc6f0f54c532af2ee5e14f55a5a1de0b250a7a86473115a54cbb5093a10ebb14f41abd4b1990c6c10e4f1499b9ccc90874dc9eb5050b0ce64093a5ca5e5e284c918649a0c6192b49a5c9ca6228541968972864a4c51390d7cfe20c5a92e9907b5092252439cc4f54cb255ef70b13f8c91224aac4993985293f1920a7ba8af54089f13e589dd3a3dc1dd0ab127218c73a9a55562549d25e7ba36991324c53a511ea811ee4a8b71ef394e95a9107b4e88acc52a0fe950fe9d0fe3ba449956ac445487ac8870da9f53d1f588af47e267b8971ec8729a439327397a866a16e4388558a8443a542be121547b9d4711f68a991fa44e124252a1eea129632295ea8129e4f896a25052c484a5a9ca563eab2322c64a255051323bc4c1fe568c8eeb196913415fa0beb17ba769247d1903e96aa11253e95a9939d14569324a94a264e6495315dc6c2969e224958f92eab15e27cb1a7925465058f91f57e262253952a7642d3)
(br 123
(k 9 15 0x26e5a992889215260a0a131c166a15a4294aa123694b24972527b0be648771d45c9c44e92b5c97d2e938c8a527494a0a88a1da72f0fd8987ea429ac4c398738c8736988c9fa9d2324151934cfd50a14828cd7e9a6951fa9aa44ce15a82a22d3071224952b4ea2459afd4bd4e3eab22688a0a23f050e3139a812e279c66616a4ebc44f89cfc2748550821d424ed0d6a2e5294bcbc25ce28d8c92d441612a1a1c7e3224a13a9721632838c913a5ca5cab89cfc27556648a4ca55325a82cd542119bbabf330eb534bc7dfa20a9d3244ead49ac6c5c92524ab124a9d789192e48ca74afa556b133fb0c426561424aad62648511252a09414dd4b5a99313a1855cac8dc14296715a8428e29510aad648494ff4b0632ae829ba1543139a8274918d8504e69d21626ab1294755ac97e9352e4b512648ab41c4ea3d9020fd3a92733418449224f1cd5678a7430a964189d24556a507584852cac4dcff13ae88309e7b1224588b439c4a99263d9fe9678a8632cf)
(k 9 15 0x2bc1fcc92d4976195323297559611763fd0d350ea43956ab8872aec31991cfc61956116c92ad6e15aab69c7c2bc1fd42bb9b8569326494255cd52308ac6647614467ecf0af132b519e91a5a719a8c95b861a5c5a92e8733e3213d4650a569314ccd41cc9e95b374cd25a72f2464559e142cf4657615e1421fd5f6167cdd1fa591507889e9eec289a4c7c96a2b2f698cf1a72f15e2dca9aacc38f89d0e2952a6a1678c333c6f34e5f358dc145d8a134c56942b73f95e2acc9678952844a942412a69da3a890ab156d38eab42acb730d42284d398cd63e102d310278b24649e20a2f13f87f4ba4c08a915693b4e94264850bc44ee961ede29d69adc42aa64eda615b1d34c4e95b5f54d2eab11664821d16a10fe9da75e2558ab12b5f27a8ca1d2ec30a0a4592cf9fbf49f84467ef1498a9c6d3e24a5a99278cad1b678cf0b5678b92c65a1f50512b2d55de34991846cb9528b93c5622e65e8709d4b85ca1cb13fa4c2e4ea336528da7c4585d44d2ec316a296660cd99a865226633d6a4b9c4499862134b4cd9ea14e8b54b49dc541b45aa04509d48e186b538ccd7213a5895430d6ab9335e3498c827bc53320a2a67f648a1276a9b24274b2253533fbc67f1b5b8678f15782e4f1499927f47c78992cfa5cec5b825e53534f84abc4c9678f11724aa5d8733094a44ca4093a5c89f6689f30d2e27cb71134bb0d424a44393f1b64843a4c2747b3fadc9f1725090a4eb0de33f27612ac34b840ae46193ea18284ba7cc3788a364cadfb07)))
(br 79
(br 144
(k 8 11 0x4555a710ad6793f9192333e367f15a578af55891bd60b2713756a0a2b65ed3162156266af67bd53a34c8f18658a74a792d97c6d4a25ea5274f12ac4ea36cf56c6424a794e93148e362b44a95aab4b89d2ac4e852a0492a760a2849555a0c5295663578262929e5569509598a324c49792a745b8894655ea50794e8972b27955ab5a70b1862b4b7448b12b64646429636b71f649ab5161ea56cd45894a324ab56c65460791b662951ea3d53a1f54ab713d4c52a52ac478a6a4a91b48dea1e54a1e3615347dca4ab8aab5a6ff)
(k 9 14 0x172a1324234a116c6f48d73052ad3305330d561596199aab187055ca5c8295a455312628ad650555852a748aaad62d30b1409050ad51b24974e851b2461c163625d23116518276a7274bc157228c91897498939fa750be208fa6351ab4928954151a33c54cf3059385198ca9927afc15fab978c1c7885697279336321193c55a3c5725598c14b4b3c4f2142a5829053fb0e360a582c648d15ac90f15c96c2e6a23c633230f22b4ea3888ebf478c6512ab51bfc336320cd1130541ae482b0c3c50544931163198a8ad20ab1919fe3623691ae48d11b0eb235ca0c7881c672429e31b4483c6628cc6e2a4b496c7e46ab5190511f4650aa127e4aac450962ad698b956491ac450b342756220d730512a45436c8d6248d1582c6c12ac3558969569521c55a66cd415729725a50863978a12ad621eaab46437923464da464c6a166858875174631b5434d45450c8e0aaf0771b52a4156e41450a555e12ea12555a18c9291b1572798a2a9510aad58b4e161ea5cc9c24a97999a64bcb10af5cc164f0b0939f8509732f2c65a10a78cfc5ca5c5c91657b3e671912a2bd4215e3c5a6955888b414519d457912955c85191671284b156c542bcb17a8af508a3c65723fc21515a39159f8b97fd0c57961504f15ccb5122ac34d42af1128cae4b0a7a8cac4da18c8a9e2569fcaf67c6df735))
(br 74
(br 144
(k 9 14 0x44943586635f15f9fb0c0ff619f95f231056985a98cd32268895a445633b438c93c4649e2829a6b1498a53d49da4b1127e34ea7092761ed6215f64cd6a64d43d962d39fc4d562d44492e326870915625cab9fc4c2964a46deb05618f123695842ad52b7ac1454c6930e6e968a5a0c4d9ef70f7af9159fa5e3dd1b2ed9e454cf15a8acc49199e8abd4e20af8acecafb0c57c8c7acbe4e2263c62a9322ab11262b4f61f5313d56323089649154f5313d56a58b0c3d9314f4f5619762655e4443da831346d5acf3f8ad0fe57ac4929eb2f69bec678f620a89a467b2625ab3d762d5860fb8dcc45dc8d624dc3c67e9199e0fb40ad455bc4a131cf40d27161877588732ed32508992ede33120af59a864b0c9dbdc828cf959092635155e46bb055b3d239e9ea1624cad4c9132f198c6d361ec9892f0e67b4c956b50f64c94a2947b559153c526ad0899ed3218489a366752aec89923454a5a49232967a1b4ad043ad5769b2267798ac5a6ff246648d32bc559a62acd32ee567dd34425569713a559ff2312734caf559ff1508faad2e3fd7648d0523c448eeab57a96922ec55a5c2bd1e414d38d8970d3a78eeaf55a9434caf55c564a2aca116255ad48d91b34c3babd56126d32edff230b5a78874e847a9ef71123babd56176d37fbec5d95e132b52ac47ac4af7b91b8f8b534d1b236bb7fcb44c8975688f5891b272f71393bb4c9755b26630b)
(k 9 13 0x1271867f2475f4fd2f2668d91193b3cafa7e34e5f0927e23d3f5590527e51aad86fd1263f43f6623f47ed1e7f134244ee0b1f55819de2ab28c2acb59aa4b1367bdc3dd36918284c93c6be919fc6f4988d9bc4ccfd949295a9053f572976181267f0fea364ab41fd26b9067102469fd46b51235ca361468d26de2bb67c1c12ec934d5a1534dcff2706f4991ef70fed35883fcdc4dd869712e12e69d4e622c62a8f5a8a50933fcdc98a2a5a9628f5d85aa0a8f1267f3dc142b13f8b147aec82986975c80e24325a0e4e6444b9219be669712644c9347bdca9915a78a54551e1bc978fb4d570b0cf2b8f142455bf4ee33c4c99e49987233f83c4ab7ec4e7e09892d83a35e22845060aa57ec4c0cf398287f1ec50a4e121ec54541469626714d5090b1ed3220a7b588991ea8d679fe5b235d8589cca32ad0b0ab7ec4dee41c31a94cf06f4b53267ad441ccfa8b243f60f050999891226ca38399ef12826793223451b3de219c732c4c336aae36ff))
(k 9 16 0xd33c67eb70a15a94ac31a627a7acec44676ad438f110969cbd261ea3c632b56789d1424da14972268cbc482a32a561bdc2323fcfc454fe93568569c4d327e9892621c24edb4d2373152c665e2a71914abb1057a93b10231a5a999613c6872f8cad59efb08da6d427a8a6a0a3c59f1b8c83d89aa32cd4999ea114212d2c92689a84504c6534b7b3d3fa9a0e3216189a85191614e4999dbd5a6a55d8f511964882c649ca62adbd5a69d236829192c226696f569a956e28ca526461a6cb734c33cfe2953669a841e34d6199e4cabe2666a30d135b8a5265a6294236514db0c34e3a9950cc45393a27e699a51214e51a2592284a34158618c65204334b218cc342a854a29ca11769ca94408d2a30f18db0d9f1919e236c34d89fcdc61d2c296971b5b831902a530c28e76cf8c84c63a9969bd56a29452c6489932b522a4c91546c8dc4d6ef116e4c53f227158cb244549fa4c57c5728a9632fb0515b894cbc948a33f22b3b4992f2967da267b4c86f14437a6465282289f47952b4d5aff)))))))))
(br 141
(br 89
(br 133
(br 119
(k 8 12 0x9919b6116266bd414a4fd4d9a2c44e93ecd5ec6412596c847aa5a954c86f0de5d5887b294870e69f66972a110e464f54f89521c98a7d7a568f50579ba540e643d2d2f98af532b50ad232857b8aa91652add7214a58887a18871bd52852aa329125552d4aa648a93a48837a2cc21bd0aad63aac86a4a7a96119a58bd50a3d50d16355568b12623d5ee4aa6426ab17aa16d2434acc953107b2dc6f2ac9f42ac4465314f89f5690d4c532f70734887b2dc6f0e69f42b36a624a9122c2c52192939143617aa147ba42991217b88558ab4c2c9)
(br 134
(k 8 13 0x122a91629d13a1d5725ea7c4a93a2bc7f1cc5ece4589a2854f932136b115342972951729d0af22c732ec8568a64df0509d688ce4dd17172f74f82162268d6490c65058faac0fe9b27c378fe9542890a6490a22950953f8a89cd3e7129697cc57a27c7b5c8951114c65e995dad4585025889990845a645ba4452d3331b48b116a56a7c90a64a9099418e292a444fa421fe6295a99391364fab490a64c2c902fab5622227b21e5e2acb10b1a991f3badd3a1224153a27562b70b59787d588d182a1458ab53e3d4a5a0b615441fc9f4bd6b312421626f2bc9fa986f2ac9f30ab52ad3)
(br 144
(k 8 11 0x32425a9929556698565335b82b442744e556a512f4cceea114f4bcae999c45289daa70f47c5094b4f42a0edb191a21071934d4a28465324a7a5f234650a2d45296ad33242d5a64bd76a125ad14c8bb48ca7a32ab2d4c90fe44b4d5a48cd31a65dcb52b3119227d4f8c8379566d0ee68a0e0a0ca3b9a283878698b1184ca50a942154a5488550b456e43cc921ed10ab34e3e52cacaa6d187b1d32282ab262c912ad30bd578c94cc3d5b25)
(br 139
(k 8 11 0x4b42dc409be730516282a5a09587cd612f520a192ad15669a0a64d3d62162ab06558b4cc929e254b94894f408e305b084cb4ccd6885899a2c4cd96a844892a66b24a787327d4f5892ad30ee5c942194c92852a286730a9acd3d630f2862649519aa11a8d13d6a62bc9cd4ca7b4d433bc16a325058b444bd3258aeccd508ab2f49f264ad5a8952c457b365a122b1254cd648a51a2568569a33754d3e4969eb115a42856d654f30a544294f30cbda731)
(k 9 14 0x12d0fe5d952428a17b99a13f4753d370fe1fd3f4382c951112525f05a88a7ccc5ccbc1bc7fa7ceeaa4ec9dd3c509a72fa6c644e93e1fccd13e4cbdca69332f5095653d2f69cc4529322628ca4ab1255a6262711332525592464669521ea6f4ac944c4e29292d4c52b1f5592d41c2aacd415062dc4faad73192965885a992af53c2dd0612a6755c7d9b311566481fb4cab27d628285793ec921e4faad9b255e8378a134e9aa517241d5420e62f50fe2850a2ad532513e4c92d50bdc57873274854f88ca961e2952550841c6498a5b1f3d421e915bc9556cd13b92a5a0a51d4f72509f92a16830568d4c2be0a325ee0d14c96e830c2958785892ad31a27aa6f050f5829599b89bc14fe2b482b44f5565a6344389ea56aac68855a159aa17ba7c56932af2a62c4b4b4686142f715ab11ee54e0af5172388632ed422ad0568d66a22ae2b2aba9d849b0bd4296ed110eada0c3e4a27455ab45690aa113e2846f97933879c44f95e7b85093acd87a0c829624f95e2bdee2c410ea142b361f2505da85622c5a23456e3445593e852b4c33709d829054fa1e97ae632284952c4564cd17a7f2b2d3308b75ca7c66abc324ab04ca84b52acc3375bd3e1929957bdc2e69a13e4e92ad35e8c90c2d34ccbe622db19136569ea7e87a95a3f572ab2d4a1438569a2ab284c91a2d33d563590995096a2d4c9378bd2647aa55a72f0a1346821076d8c868aacc95b9facd2daacb022db194294166c163f35)))))
(br 119
(br 85
(k 8 14 0x4652127a909ec9ea431d0c742ac410b2144d9e52c2dc992b626264ad4a9cc3246b9e9354c62669a16a64dd3115a5a8d343d0b3d8bc244893a56a72264ad276919ed53a58cf1a71321d0a274855880a748cd61e2b5a7532a63d89d58cec45b3eb221e951539c90f34d0b3d09a1ac6f4b1a6b18b88b2449913231ccf42c74b154c34428a9224a127719444b91124295b3d4394133c698b9214a945cec5091f15d224e94154d4e2609145ce72d131969a62a52d63d4c4f65a69a7c3995a42953414abf442812afd969cd3e13242a0c1b5fa24672429ed8e52c43a144ccb463aa64615a912968b15a7e891a9a9e7b16a4452242a7d9ef7)
(k 9 14 0xc70bd869eb2314a58858c353d5ec5c29512869eab719a638853dccd2f64654c38af53e2a48b28c7ecec488e65352951d4c48af56f1923221e992c62e22efd0f53dcf643946b10f742a7d9a25e43d193d93efd2dd7252c4399a1d52f15b358cc259ea10434ca6f4c8435326f5e8b9086cbc734caf50e2468ba0442b34869114c87bc34e2bd4f84f53142c4446440d2d462634b4c8a321d5b0912f54d462549f10ead116999b8a991c359eb51fa5d9624d498a5419d77093d532214bb1768c9197ea1a675e80d63f95e7b5ec364609598c244aa941acf64f53112d9e9ed2abd1311470d32942b18b89dbf451ac44be127aa644bdfa868652667a10a9b26622bd4393d2b5192aa8cc344c52afd09e95b1712b53848a30c2ad1467186ad53ed315a1ea0f54753256cf50f2345c66962b7878ad162853342167a1cd3e56ccd21442b4d4b3dcbc9e9ea19454c4898d2b3d2a631bd50a5853d56c5c4881aea67342adc215421fc8556b3e124bc9f13f53152cf2462559f2112ab12724bc4f95952e5f39b089793f4b9892f48e4299032cf439d4d224848b24552b786819b6138c94428102cfa09f5524a52f0f73b0731956e4fd4c16cfa0e3553a8cacf48c643dd3e33ea2a0ab49d854d4d3b899ee9791713f5366a85fac9))
(br 123
(br 85
(k 8 13 0x10d272549054650b351e24150a414e2214a72e49aa62718c94121a7aa6552254830a11f9dc82a326709138912569355092a577ed4ca088719d139a93d143257e8f52847aa5463a645685699e1a710715687129c9ac4d0b192327a9923b919638f54caa44192a464b93b856c4d2b0cd508cd4a9733d0e25cc64cefda985687899b6333941265532591c3c90a1a4942466342bd41c6a70d9aa324c4465313892a5cd4dfa9f15227492aa5199089d46442aa61a2c72515992c142a5e30d0a13bc4c09af186a26990a0a447192a62fd0399c4a14e8514285748ab66acf)
(k 9 16 0x1312a51906387cd42a5930d1199a8c94661a325fa0c97ecad0d4661e7b1369a8c92f632978264bd9ac94f58791943c7a8f587cd50f230d19187eb3410a631ee0a2144e9ee3202a9ed4a5c50b190e66693d42c16a64d44e87d42c6646d14182160a20b537eb342a64d92f54d2331a160a7eb454226aa88858c9c47890d38ae44650acd5a854e0b430639e9ea86cd45690b192a6fd64a7c19c872529cd4e1e21a5b4f88689cc66a70f1e25ac44f64145292b0f27c4a4a2c166aa1325fa1925acd43f89aad4c926e41c663e3c4c921ab52853e1ec7f48c9addc5a89ecd5428787dc449682274a527e320c652c3ca79fc52a7c52a6a869a25b78931464f50f70d5a8fd64d342963227c9586af49ea424dd2f86883284509dc6894278cf66a48c538ff0f1fa4d63e254fe5045093d3e83a9c150ac312a2144c6a671a190d4d8494f69d296322666a2e48c8811ee6a9d0d142a94b621e4a60a2b4a89ecf12828ea0a853f83d90a38c15361d5522b6332b1e22474320a9b428851d5532128e1ee9621e6e0f652d23928ac98e6e858288118689a1caca3a632b4992323364a52c3f95e4890a66d4e267b87cd54221af1105958f190d0c2154b336264dd0f26e43ce2f186cd41ed1243a962da712e5e266c644666a264a31fc8b9585466b0f08545cde1aa95a91928622d528ccac54a332121e10e3f4f73d10e3dab62698a33350b5255521e3371330f9ac3592cf))
(br 131
(k 9 16 0xb5334bd324b91465c8a5284a358c64508a3649062e61efd1923268246451b2562a92a23255220cb98cc34578fe37882c646f6883f8deb1173191921bd62a986c8c20a78bf55e091aecf6952d4345462e45c9ed2af10d2544f7052f42ee461a351829252a2b978ac45894218d4627aa8ac52ac93fc5c969e28292d414969ee96a193627f251422d8deb915e8687d9fa0e322e43a9a25e99a83232a599ab529a4ca52f110650d2a264bd92b244d83ec9632334418cd3793c8c9faaf8f85ca84c90e221471ac8713e9bca08715ea0cff05a98828b541448b242e4f6f1a89fc8299278bf62e1a2929335cc64a8a1a435725e9fe469f0fd2a443ccd47418fd12aa926cde4f8b532458c643890b058f8830b19999c256662c5058f9bc548a986a1e1ec3162389a20d13fa949d5c851b451310e2a4feb95084363e14ad13f89fa2e7b50d2c829179287f5c96ca7a3e458fe6f7884f8a951854a841c47d19696913fc95921166f10d20ad151a7c8983a869295e264d4c7899250ced4651c3450d3193fb5885a9d353b1e31758852943411725ea7c3450d3e94ab1829fd064ac1fcc221cb14157286ceca693294916253131224eac4ff5387adc42885408e2494956496a12589a8450c15a244c3d952950953f92950552b512a2b298a54fec919a5c8a5db64a0f74b252a09bd2af10d13893608550973415bc144a9133343d96aa8a565226c284f6b782c3e56152952dc54c8c4a94b3893d54ad4544fd929155452ac926207f689534b929256687b03dd2ea3254c52af112d4e5722a27ea567a1427b48c50adc48a7afd92c162e28c54a549292ac913a5a84ea16b29e8564df5106f9eaa52af114f51d539cc161acf)
(br 135
(br 91
(k 9 14 0xf129452c14488899cd1242905334ea44e3aab044c9eab3c5224145cbc53a44c4950b0526af1509eca08a926aa1438a92852110a7a94ab1a689d242a5948284e71f1a24493a7f82b0c7e8d1828aac76265d48996266d5632344ad2273d594a5416424155530cb113d509126895b130912759a27573199a93527b2127aa77a88b244a914e82a1456bc4415e2b910acf86cec7885e99a8924478a743d4ba43a8424af14e94a33d43653d8f1285214f4cd8e82b5e3250b94893b0d1064f54ef558c5c1ac50a9e562866a55489cd5a221414e892e444d0aa19e891274858ccd61227aa12e4505514f50ad182935215058690d34468d4419522509a2a77acbc528d1429529787f282264a19a9cc20d224d54268a14a0aa626224928399955647d069166850a7489ab444b344a5358999a7502ae26890cf89a867a484bd0a789cd6321ad132c61a858481a5528510d26ad14289d26469929190ca50c954b21232194858691792ac49fa7a10aaba08529fe7629653130a54488ca253a2e41166b1926b2509a94aab33b4522cd7882665e66ce49089958855a459b250a52a4d65899a830a13465e2a42ea849990891142855889166a9deb53)
(br 103
(k 8 14 0x226a125686a6c0413daa631c4d4286838c34a14c83da5e082a124499a9c4d5b350879ac64344a121a4112a494d1a18950639ea866a4d9b50b0516a4a8a713582a3aa10d24d4f695095a1861a866a27f3d0d321549372513a4748ec8461d65530d07b1a4a5909592960ad14289b0e22a73d4ad2a4f5a2a924a9a9367b0a99e93d92c7532f122e4f4d1a988b12a852324ab343baa46682467a734a9120f6915c8a0a455b35095a8c5c2745066a9189a0ad15591915a549321c42bc99a999523256484acf42567a9a9ec30e6a2867b8b84e94b050a532a544892acda9c9466c65e2fd)
(br 97
(k 8 13 0x3c51f46422620d626713b4597c388a58c895549bc9293f8ca1a285ea879985487b22e765f232549bc4da329aa1e3e4bc889c44ecde43aa54e2a7194349516a588588fc634a89543bd426cda255070503454b3b898655884ec34d18290ef13fa148c852bc4528eaa917a3aa4a3466a710c2279e27b0fe850fa688a7488f14e9255053550976262443c53a48ae41be3e4bd4ea108550b460a2f4a92e44f50a2166aa1438a9a6b1f1423990b3d2822666f1fea72505d1cd560df774bc8b50cad2afd)
(br 85
(k 8 15 0x5563a9abf44d9fa69905a0935415631f1e31923e53a3a588a921642f51e234d0a214b154c344195b13a335224a9064c93d78c7cce264ee1ea8ca0c388d62b438942852649e7715a2c4d14c8851c63214a853353632499548851c4956985c99a1152a731724a975fa67bb8852642c50ad30951a2f12a4cd7e854b45320e24f52abd11922b350a671ea0912c5ea85929253887b4ab1c7e0952850a6315a42c644948fa54e69b125344b982a262e4c74a84f4e69566bf463868bd5321a25c8f14a915faa91253d532449052c50a1cc7ea14a94ab4cdf5313550c5c9a2a9788ada6cd310a58aa61a334928b14aa6c484b14caa49ca42d37ac8c2c250a156234453c9458c3492d0ce21624cbd55219a9e9ecac8789749e94e733da3b257e8b149442c35a717)
(k 9 13 0x1fca74746695a3350aa51ea0ca20dea7f4a8d3508911224a9fd5ab116a698d3978699ae3a2ecd358a643252a434f5588952c55a2f47aac4632b45d9511634d31a666a254b116256932f55489929c9512b0d495a614a9527aa8cbc8ec95fa20a3454a5ea14549a282a64215622ec5da6ca94cc345884e5a2d34cbd6466f1761fb19132f50bb5a9a70d31878ab434d769923a588a8ab4a8a661a2b4997a98e2e414a146458c3458bd49e89b2a61a34c34e42bb7aa64325e2ad2828ebf676132b10b92ed52f11a65e8f156847552bb4cc344e59213590a64b15d827abb90a65a6f591a1c9a9fa26b3d2e6262949a94af18c890985ea2ecf1184b98689fd45352a2d129ea19a29abc427a9512abb698f19ac34324fe2ec5da64c99a9210d1adce425532bb69bd6463d50d17a68bf47aa1ad30af648f50996890586a15a66b1428c8a17e84ac35a6bb1118c86484c94b2b4d5433d4644cb45faa7979253d4d12e4bd1255092578ac4254bd24a50ac4ff431e25097a286bb4ccd4509e20655d9a28319aa119af192bf414f82ac52a1627f14a4c962bb92b4e2e7b)))))
(k 9 14 0x30cab19210f3f61956a9156d324a8a93a1a33b4282b6aaaccee3eb7031cd59e30c2b54b4de6acf5a838842b3d5b356484c95a264ad67cd5560b9284ada0aac0e2918694222d5ac95b8bd30cab26a9b8aaa6a7122a9a96aada3b3c5ecbe320bd2666a86cbda70907f34e1a112d34667e2253d3450d0e33534c4d4e28c89da15a73f5588ca3e47c2d8a52549d41cfcfe856191913f9ea1a545554d53d43452932d13db4e5e2544d49fc64d1a5a8c4f4d1a18d1284411221fd426d9aa159e26a7b2823fcdc1ece63462a224d1668a3ab68527af186c7c338de113354341ed0ad169cbc559773d986466762ac88a2432a83254643db444e932688d358c350a245412c2b9232a1282d18a8326c268a82896687f51d3b78cfd6f050bd324d39f85f21c5729c8954c1bc5719c82a6a73a9c7d560d356d94ad94e8917c82942789a67f041bc4ff530f1a9c7d6e1199da0cab1563c5722ad3b415436513a4cc5f458fe5d47d8626a5051d9ba7eab0ad9b8ad2267ec9678a115a1426f9ea32c90f6958ad9a83dab5195e851a14215327b68b4e5efd))))))
(br 97
(br 104
(br 81
(k 7 10 0x34c9faaccf25ef119e34e7e78c1482a46f713b8282360a9f08582b3e470714a4a895295720ca50a543fa9652295562a30520aa11569d226a52528294f4fd56952b84ecd48545434cbea57884a68e8f25282a7e0efb)
(br 91
(k 8 12 0x8ca6a8aaa49aa763fcf5a6a84448850ea1074d42bfc3aa4b0b508d343d4b2108920cd3235523c4d32254a106ff0837fb4c7f93b2eaed431314e454859fe13e7631a1444ee224353a0925ac9d5427909b2961e14b0f468734dd0f13f107079da9abb5088d69ac441c893a91a5388d26d621123d99c8a937959cc20e7e1064fcf65d0f52ea24ce4550739a148aa0e9faed4219c4f912d30a720cce5350b69a444185cc3c9e13641c3cde1bc834f8f144a2c78a562262613f4b419fd4b05)
(k 9 14 0x788f154a2c929525e92a234bd82a7c19e8d55867a354e1367520e4d59e8d548754149faad4213f33d571319ef74e8ab1524153f071053c64a0f3558c8ab27e7e3ecf19ab3ce2fd08d539361fc8b52833e1e1fdf7434a87b91aa528450aee0e0754883c60acf2ed1aab29c4694e1744d5ff055da8433d563992f27f1378a744c55621e7faace629ca0aae2a1fe87a84879feab5da55fa7b02fb4d054184aa0d520c6ff4fd420878de5d3191aa10837b9058589d99ef74151aa50f77f8a58791a0de5133d4213c3b9125d1fef71252e886a4a6f7bb3de2a9458bb0ea67aa4508ff4188599f23828f10ff3721e33d43250fe465057fa0deea54d83c4d344817dfe83d35425d2465060e3c69af70a17db3c2349ba4af123292a84318f1505193aa0dee34d0711a6997c28483370d34d943250fe52dee8382a9433c89112839bc83828679e4837d8951e492c15a6bd4f8f102894a838c8f778bfc48dee21b234fe1f3b1232961ebd1e23c4fd87b3c7f99e234d3288711fe7f14248bf49aa3452b4ede33c4fbdc9199f0f2464d4b6ffa188908d3dcfc3893646b3c234d363a96b30553a140deb94e8d3538a75082f5a6878bb7dcbcf210f53a740ff3eda685aecea42a84698d3858834e61ea59088934cab112a708b3e8cf42cea4694e1165d9d48d55ae44588d5388d1cd76a11a629d8e104771a64193cfe0de41a2c85922d34f912a58293720e9b87b2349f29507052725daac50d762ae721ea85ce54a294bb83c3c5c8b96798e18ea53f87ea6aab5dbec2acda1febb3da2a454488c33952b4d2a2ad2f14255c54a507f1ce0aff1435d8854e54b0f0fe1fc733d88512a7f8a89c9fd4afb17613a52a0e3217683828829cc82aedf64ed0550d1987c1d628f)))
(br 134
(k 9 15 0x3c4b52550510521c955aa6c78a0a5e96a9f16a4e89d2ed36b114e11b052ad7231cab26c4891b055881cc7fa8bed2a47c9b2556a1768d23293a744a93a5aa6e0e7b1056392a13c82a7c953890233c9f7889b2542559e712255620a419a69f0379c5f641a9c564f626ca21a75944aad7a1ee9f07f27dee20e7143a6c6989f1fd0f4d8d326c891763f9a6611c6b2955a88d0fa9d06d69821eabacb1d1aa71567d93145559698879a68721e93a163f88769d656a4fd0b14ed31a6419f60a9558a144a8954884aa455641439922fb34c879f6a7069a250a44d0548aad7a3c448c1463bec225197d9e2244f182a9c255764149545aad7224282b1c95083829f669af48792f7d90b4660a415e2b94e8d3274448e2112ab27469a7c83051023b9364e8d34fa1c389165d8fe4c5a619e369c461aca556a0c71fdf61fc4d8ff4d879ec46616233477dc5431e3219cc737939177477da1f0758a3c04d289123888982ad4b14d878c851321c4491a3c573054e92112213cf12460f054fadc1c49564a0a4bde24bda617c9f33c465124f99eab7b84f99f2383878c9d4f1a65d8fe224a7254af3f0712343e9fe7f23119b0a22a88892b2952b91916a46d460e20e44a3c5a9dc5ca7de3470b5a68ea10a5ad344c56a5c9d5e32f7da8c3ecc9276f12c2a8ad5ee21e6496a9b588c94a888becab2a233d2343d56445517d89b225a65114e8d12119f517b90e5889199f214443191541d0e55ac52ab51f62c62a3dd123dcb183c643e94e14f0f919138a88783855975121744da1c4dbdd9ef1428773d51522643a2487963075b878bec7d94753d2f78c5455c8c27e877d89f91c1c5a95678b3d46a9)
(br 144
(k 9 15 0x1567d9e2850fb2ac7942af44d9135187f9f62ac8189a8d52b5136156a35482a5574143c87adcd37f851aa451b4df6a50a32dc8ea125d5a94a424879f620dfe9b2dc44dee7d8289568948c8994ecf7faa50aa108f1368587826ca942c3ca51522a59f137b8b53252325aab152d31a68f0fe18cab33d521e4b532536857f8294fe295a68f14d7f923294aea303ca6cf644a462d4a92859e857da547889f31d0a2157a34c69becf1528a5935145e2ff42cbd5a829536ff42c2dd4a23d6a1365bbfc91c2d0a9f50891a5a69bfc2eda65187f26d0afb24647c2d2b311e21e34d29450b3e1e04a9424d9ee9a2854b0f0ab4a87126ca950b3df6274a10fb208ee4da542c49d3e86d4a9433f1a65b90f4d8a34a8b750a9414a9b50b3e0a1a682a944a9422ac42c154a7785c942850a27d6a1fe9b8fb142ff1525f53a16462d463a745e8c74e9f45aa84f628cbd152754142ad8e1f53e27d422aca75e96554a142ad0a5197a54ad5122747daf4508ab3ed1347ad59e11345952b70c753965899131f67fcf4f2851fe3fe26a310a1fe7b94382a1516a11a6419e222641bfd055b9135193b1e220e163c4a713e837f83fa7df74d2f43ee4a9b94e0fe9f41c150a7d52c649182869f4da154a2632d12a2565ad31564c53f41c6456ca350a522a557230d320e7e9189fd84854e54b057f8929069b0fe8f2dc106854e883528bb5085096a854a8b1254a110eb514e41add533f1434f52b2387853bfc9fa46255fe571762566220b3952a3c5292343923558c72469582a15f6f5)
(br 149
(k 9 15 0x3eccf0851d6965588f215f63ee0e790a7698fe0fe892b65c8fea57f8b922e0f050cf388fa448fb16aab5ca8c4494e2243da5e518929b60aa74e8449ec44a14699f6a30ff8c9eb055283ebecf51462154e47c14ab58853c3c58946fb22a528fd2360f055cb1c43cfda699e33c50912ab16a7899e7f1724bcf18a89ebc51243e0e8b898a726cab588ab13f5096a7894a678464f12fa2417d6a52ae556ff41c9f817e8ef18a892d1c5cca60efb51aa44e9365399e1e54a14e4f88f58bec48963050a77d8854560b193e87da0b3708c9e61ea71521e4fe13a8f69c4d120fb2acf73f20acf1f6829056790583c947dcc4e229c3f61e838a5454cf41cdf050b10e67947bec44d0545aad72bd0bd5a9925592f6992734e0a25ed37e92d4143a8b59499e829054283d8db057ed2c42452bf6829685190a7ed043f6632d999052632d36aadfe3f48f10a3f84a5769c9b51e50cfd3dcfc4e469aed1e44488a250a05caaca139bf4f51923f5422ac7928696324b54450a9c9b49aa86285fabb3dd3407ba18fe4dc150acf8783fd34891faa50aca865288c54cf087942a721e7f9fcf61ee7e0fe8f222a0a8d4a4a5118a8889fd9f7521e7fa7e4488f0fe30a8d4a494f58a87f67a62571621a67e8fd34d428f1ea719492f3fc94cfccfa8a22252fd44442bfc538fd5dcbe626d7d92d16a64d049c885a0c1427ce615d461293891a8f5d89b67bec50854a850a33ce209e379c45aa15360e6fd47c3e0e95)
(br 154
(k 8 14 0x891469511233ca1a26322ac369130520438cc5ea9d0428e3314aad42548b1f61b5a6b5479055b8871ea954144a8f582bfc69bec50e4618cfd9899ef742a844f51919e8cbec464ea8b47844c156e2d41c475a1aac44bed46b91120e2854a836a2a955385655626e0a7112b310ab38c6498bd421556894e90f41411e5397d0a274e31907b42bd498a7a1edea95589191630f13a469070520a58946fb5cb1c44cf7559f65892333e0a204b10fb679c6321f65ab3c4d858c1442bee7a989ed2a20b6119e7d90622d568f5c87da1c2ae2b130e305212156918c87dc4c9598a1512bd1f63c5fa43dea043a849b87c95190f72c632f51197fa8e4614761085488a35cc662a0418994d7bc6442d0e89adc0f13a957197f82325f55bfe262acf17da8d12020bec45bdd43250f15cbf43fd420e2ff8ca8d9ea9)
(br 159
(k 9 13 0xa346a9c416324651210a7928c7ac154e9d069a1512464f582892a0546a50711fe17e0a7d2863ecff3ea063250c4191540c65eab11071624ea0e322961e20c41c1e0a13a8711e43ac44f8b30528df6b911a3ed057e9a61b4bb1fc83c9c41e1e2e5f6fd1fa3fcfd989ead3ac9050ee3ee0f27058cf4f582b4c699417dbf4fa3ec2ec7f7dc452322a42bfe869521e0e3258290f0835cc14495f64e525829c6861130524a9893d4c525478e2fb038a0e0a2edf7079390521e4c5f655a5441a0e8784790ec713a677dae5fa0854ac147f9fb310b13e84fc14e325698a713a2249d539ec27506416725d94d55489963618aa3c5388344ca74489f29cfa852263c847a756244c4eac64a5a83d99f514e60a718caf48c93d4485081b4b6875399f2542887162b77a815725b08859ebc5192325064a4ac3dfa10b3d050a8e52f5042a9c5aae54689907197f8671fc5d22a92a1c951514e52314221cef41929ea2ac16d4e878ca145a9255589594a8df632489c64254b65d913255170f147438a3ca546fb0bbb0a3e216264a87a92abb58a0e0ea9)
(k 8 13 0xf5107190838cc148ca62fd0c934e62146d37a829d0b4d0a942a0e323d49c9071982bfc3d5625c92a214a72e4952a5129187b037c64f553a147aa3d4b0f1ee589252e48c9ea5cdc4a9139214f695ba82053a5c96213c854a9ec2a50a89419293d45452b3d4943f69e7fcc4dafb1f68ca0a4164a4a89558882a34295031949d721c4a326c5892a8354c1c5c844972a529c9b21e7da544e97244cfb177254c52afd137073d89b1629d20a26df648ca5163078c9f484913888a744e321e51398a2441e0a698cf41e4a2d4fb34e629542887c1cfb0fb97907588fb41d2b4d23292a26414fb12b2522719488fb34e6241d3120f1958a751e25a41e52fb20f0520a7d90583c943ecf73d8ff919052d59e27c852a4829633983c642d45892ad37f8b58384a9d5257dcc4e2bd)))))))
(br 105
(br 91
(k 9 13 0x1c5132268f28c8ba0a51ac485a4a89ab4388711135b4c61689a74284899aa4248448513310a590c64f541858cc4f51eb21ad8284ad58cc4ad889829192b563351114c4f22460a4c43ec55630d052a0e3286a4a988ad226b72185a7c465fe4f52f10e4cc8494a42ff7a89ea32ff42c22290d6e170d0419ff3f90bd51221b0b02c5413ecfe322c3197abfe2a464242ff42e32890832b641bfe42f552aa4227314e88f52848a2a8f86820b3f48c644ea2b0d25e7fcc4e24944f9ec4653f1524285a32a53e889a3c4951324a899e51e44d227b1fe8592189a955a4353113da0a5e3995622e6b85cdc98a3246435ab70d0e6ad91735cc616829c427c90a963227c4294a4fbfe6286a0c436b68a8ff4be624c4512c288a830512f98a42ff9fc4d12bd0ad2c50a47842c94f5509223d4ad7f8899dc509327f20a414ba86a3c4745d509054696283122508853d5fe1e2a1246267b9f93f4bc11f25569353d51a13f2f24a4c93eb142c2c4690a24485ad8992c5065148589bfe62414f520a20d21989057abfc9b9ea485052730d3d6b6216630b13f4bcffa28fd9a89982c4d1216241441ac50a9f079568ff1ad5282a3c20d3e44d528925e1cc9f0fa83588adcbc41ac5fe89a862a12f485057ac3c3f8f54288f1ac4150a7bad85490b3d414b141a26ff22e1532590847c960a27c8b93e8358c2d4ad1)
(br 94
(k 9 15 0x1523dcbc92a6286c2c20cf60f691c9442d2b313453221c990ff42e2a8f54885a3c4c9133bd0b479ed5a10e7d0874c83f994f695216ad52aec1843dc35de4653107144c344451222b338ca622261aef0fd4250d779ee5e0b13dbbe464bcb11625725e588894acd498858cc53256c842963e20e3215b210e2b10a537a56635326268a7a224a54a9194c50e45562ef7fa6c133258b89887d2564a99121928a54c4c68f14a4492aad8584893aef091077689f69992856912792c5df17044cd44893b0d0c94793b3f89cbc98a1a29e44cc519435064849d20a912426895a9992c2cf6af07b2143d9c5364c421a8ca730f3887743c21dfb3f2be262324ee62fd779ec3893d7787b2629ed0626854494142c1bd12851099e9a2214827b4a81e4de890ee338b13788f94a7f99c589bc821be669507b2961e7f8ae2829544ca6ac4de9156889112529654344fe8e89899de570951c5762ec8aa7f4789838aedde7b068c950d828a990c2d1eab07b4a8b123315569414648a90a79448b112a10b113ca24588b188a2e1f47f91911979ee1a21c98a2e951a298cbdfa2146d2243e8da44cbc3e94a2627941512570954494a10a8915a42a965f3307556a3212475275a210a7d1634d4564a1c42c6a21c6b325368950f2ad3454a1d4248eb110e31944d1df624289242ad1124154ad10a5689624186d38c645686d388990e2831b6cea8cc5fe29452b4429e7b2951541c641f44465e9c9c49aa72951519aa72833d93944c3456912389062b4994a8d12b47114a95a8cc46895a4a96210aa7a4e690e2484b156d1449d2a911f48f96748517a7cc4f61f4da2b4d152c96169f)
(br 99
(k 9 16 0x518f5468988fa7b4e8a344b2490851cc5124a8fb1253dc2da29911e3d9de12a255a3177d890a2490a3c9585a9407b82b45321323d946d121686868a6b317e9ea890ff51ce482c9c43512854e84c90aef29c3c90e9087fbbd4689528989b51504c62b337fa8c42cee3384e5a31f21725217313da641128abd53164a152aab12a4d8ae1fea3318a712a8f3792123c28a429b28c20a54f62249087f4a9ed3248c28c4aa42a77dc5c9092a2551f0b12a1fe4225546ff5284d4d1519154ad1c908853c927454994ac2c3c9212f8d1484e24cc750f6994abfc318b623488a4279528be1e4f7174f811d7fa16d11df0da59e49a9dea30f242c52ce5132110a1bd2210a6f272429ec82456664ca5556ad07d0f6950ab3690524b0b0af3292b393db453208346c344c515469c4455fe9292310f15869f445df6d1518a724a7114a13f19369f427d4e28c466169f3ec344c62a868436a24d22f3f82a547d94e1f48bbecff0a5a89513ec153ed1428244c71722e0bf3b7fa8c51df61e62e495329f077216461c55b3bd2521442a54f62162aab56ac448d3b4395610a10aa5979570f7a82c4c73f2327a88c9ea87448a352d1c4f858c554f177d8a514a8913ead13247d3e55b443462a5696122494a5a90a9546f51564189f568589f4448b12fa14a551c65fe12aab1624c9122255a9f09f8a890c951952a3e16a9)
(br 93
(k 9 13 0xa913653b443e9213bdea3c4f50872167f23dff314a90b24a3fd0b98c5c3d5feef5087ac8c4d91eff42da26d13d3d4989eab50cead15a3fe63174a8653d4ad778790ff42e623fdea9544c77a2623d2aad24a77a26af689ec090bd4daef4790d227155489911e8d6883da6490a3c1cc7b1ddde68a3477a154223c90a2aef0f221a794787b4687b48b455a15a8597c3f468bfe624c6166d109879fe3b9598690f3fda28b8a1344689b499779ed2aab03fcab7790b22aff68a843188b9044353185a0cf61de775581964a3ee63170ee8293f0db1732c350e954286d2a44867a9290b3fe621177fcc484bbcf69507fa566291913494ef3db453226ca689b8abbc469323fd36d10f64c47717d569556ac47d9fa2470f4bc4b67a19d2d98bfd0b0c6558fe3dab4438f642c85cc43fcf73d4c82c4c67f0fe7b56c5c3f9572b4a84a8254b0a0dff217aa65521420ca7b4a95b1715a1ed2aab121508994a84acc521215ea2552156bfddea5)
(br 100
(k 8 14 0x51a245584bd6a872ad1751c343d9fe5887b3fd5a45c8bbfc7fad54606f56c5d4e4352b4fc3d6a68b9329c90b0f27a98a2eff08f869318bc2d56950874a890bfd23569621131748d4e45d5e10b2310a479b4434fda98fda0a244c92121d424e90a2155a4241cc859ebfd2a7b55bbc8b932579561eb0f15f0b14627aef4dbfe46495191e30d11ead14650bd62aa90414ff5aa3c4aa8c4a92b1424acf51958a14be23215361545ea25e71988f522a9555a3c2ad2a508a17aa645084ad42b1988b18c93f2adea85368a11f69510b9282adfe85cc52b214342150d3fd2a5789558bbcf60de3d8be9d214519373bd32af448950ef485fe4843caac98c5e165f12a23c209e2953183c90aef5584aa4b214c9ec90879216b24c87950d564849aa2a3c52b318ba255a9f)
(k 9 14 0x8b8af1eb39908fb3fd0b98a5426dea1ea8112f90909136ff98a551210e255fe9b36bbc485eaa913213f43a554e262951ed361fea908aa1cff77a84246ef438718bc3546b107fa8c3fd46f554919143171122a536ff085438a37fbd5dea505f0a7a3e167144c42d1e818690d242f55484863eff42c42eb30d22e95a1b0910295a42f512115f17859177fcc52a22a9528210b3da9a244abfc3c92a46a3a255625195347c344ed1a2332321b31a99514c5218ebd446a2a2827928d12504994aab5deab0a990909778989e4b120a8f11e45cda42cf6718681854610e559050a4ccc443497bbec228c85a8a04416c298aa2564f64353f3bcbe711592f8a326553217a90542485aa28488ac2eb258438d462f0d0be22aefb0aa290bd48a83fd565f3087fa16711397fa16614787b1b44fdfe5f14f4fd629589f9b49f97c8317428fb049398853dbfca79eb0b4ccc52a22e8522e6d45408798cd421e627abbc98c5d0a184989ea6d4cbfc4c50a252429333110a4cbd4da0ff313d4f62628552bec2652129f1798a327ac2d421e4950f591850a82ef4d53f26b3126295485fe5f21a0e339908994a9ed5a9f))))))
(br 81
(br 103
(k 9 14 0x86ad486a7c5d9423dd6a2b592435e2a9095c1e0a2ede214198a2f074356a41d051e254c35929514a508a52360a7893f41d76d11424250d5abbc43450bbc78942a910750b456e434b72b441d5aa964853c34434e28123256a7c448b29c63283a1aa907550884a0431cc440a84ada088727c8125f338cbbd6a5b090adc1c542b5458ad4f845e0e2860a45c1fdff2b78aec98a4283b242627f7f93d282a8a632b83ad52a1fa5a84ab24b53c67a2d4568711d54257256f18cbfc6491d5a9e21e3258bc1d5241450c8d3d8a12362e20a448e28d1534acf6a15bc1da20b7265fea10be204b62849f20612b577d2c4349f086c1d2aad20ea9648a1142a93440228e36146c5e0e955d89f21aad94ea921a4347fc5e62955a8b0a7a988a98cbfc4a94e8ac35df230e24091954890cc4a08e2548f146cad2a464495193895a9f23292aa4928f1324e254c3449ca986931152c995a55ee141319058692719a8d95a5421446cad2a3dd4221ab744aa42560ad18989523ca0942b7095a090d4fad42f8f64fa64045d04a99ea1ab5449422248f27d5a68c75deab)
(br 85
(k 9 16 0x112a94348695314a2c5418ad1da2af052c15a24561b1f12a14553868d17e844c34d182cfc1726b4fa9e1198a99b330d1254bebb1765888d2c4be4faa67e0c92e61a2c5a211b0d25427682588b146b44be1c4772243a91a5897d533f14a4d438cfd522c48d868b168a3c4a95a448952b420d52896388a9c4ad255a23c43a97c1d66a895ca7e8e1ec8d2c42b91a2a4d15897c4681c5a254c55628f2ca588577e91aaf05f2258e1fa38a259215a239ad729f8bbec23caf4592a548951fa894f852aa454a7c54c357227c9aa33390869d53ea963bdc4d5722de4245cb940838b24489128b902204244f1319d44662a7896a569c66ab94f88909d2c49aa34898c88d7aa0c13a4d59a838c915225ea26b33569c58e324c718e4f82faec91a82506664c5e2b931cd43c53e2624c4a5a0cad765053163bf4294f54c58e8d4a852a548ea2478915225211133f41c648a91252bd44662a4667e1023aa9656233154f92b8eae552ff0897e94a1a2233671d5120c29552bf48cc242a61a7bc8c4a9522c450d07418fbfd8e504434ea4a9ec948a9a0a9454c8c408fb9aa1a282895a84fa82894aabc528ffa090d3de471d5c91d2a6535fe284ad29a953f45c95a4abfe822349922e4c5fe95969ec3892a50854bfe32688ff45dea2b4d13d63b151724a8953d5063ba9576ef)
(br 91
(k 8 14 0x1062c60f050755cbc4b51ea5ca6a14e0999eb348ca9506ff908f11e2c986a2c325123d5354850d4188690d41c1420e6a86bc5729f22a176214c6a114a54c4854aff66a0e32454a12245083aa0e32ff0ff90bd441c356aef1925a8f51ea8cbfd42789251e2b91e30d094a82a6cfdfe4a54177c648ca2e77bd506077aa71941bd478ae54a052c844854a3ad05fe83284505feb53c5121ea64894bfd53282469633b8c8c93c62e324f186a0c434ea78ae47f88d8b9419fa860ea91fa1ea5f20d132360e0ca428838abf4468294853f95e5141c1e32283152943291a1dca5a249daa625a92d2e2e83528419fca9a831f22e9f42c1de215e9fd2c1c67e8309fa3e8d9d94113e588b1429e44acf6a12768da58b627e7f2bc1ee8e9f41c1e0ad1)
(br 79
(k 9 16 0x951de8312a8d0ef41ac420c9583871115548a943a0e3220c4191a9507d41ac60a1fa46c5c18cfa1f431a14e21ed06b129651e4e2547146ab4449a222491b44be45d2317c3aa2506a97db1c4a875549a20ea631c4a9868a39d4ff9a850523939438cc1c588e6087309fc3d94aefa58af41d23938d11a34b1a2b18abec4a8a8a562e4f43acc43ac644a8eb518694d22b1712b0568bc4f21ee19b357fca49a94a8722a7f915868a99a9d44d4ea1fb078bbc49a852b45359489d2950e1128ccd4ea7f858c34464eb359180fd12254a5689ac7f8bbec8c861112d104392907669274d4ea812a89d3f87b27486a6a7538c1506b9077bfd060618abbd074a8950a1c1e9641df6810a59c68693c5c3c64648e320f1348e240d35051d51793c3491a6266931789318a8f11e25f7dcd47da46434a6a54818a888a054aef10d4188f8758cbfcfb3c62a0c2318be2dbfc1d6c2fb5287527f2945e0ea95cad43ed52102a92c50605f7aa4ab11170bea97a85f1ee1ab53885f234cd4492326a874a444c5c43438aa60e21a717d85f2262f5b0855493f51df72556891cf4545ff3113193aa2f5071a1a1a4c5518bc1c246713c4c6484449c4f18bab52ac9)
(k 9 14 0x29507414f11524ab24469df2312f5d92f5a8c72e4ef4bd4a648bb0bec931d1a1525f14b2f192689727f0d12b9e2204d12a60e8f132ef58bec34562254c76484a98ec9239dea58ef2e44d61a435024ab245cb45f61fc344fe7e9df2d1722f8bb2e4fe57c142ecb93f8d157bc46382fa556a15ec72d43fae4ef52850972ef10d2f853a355ec711a3f9ded158bee2e2e42bd930d1765c90d64a549fa5e08d53becf757b1c172fb9791926d5ed11a23456214efb272f763858bed72ef919ec1ee7dab5922e45a844bd5925d90516283bed72818b84d902b105698e32b908910653c656a29c7122a78ab516c98691712f45c38cfd62fb27e48c4696b3f16a78c5e0e11a41cfc52c5d2f7daec5a9f68bae44bc5f7d82c67e3d62efb8a88ccec569073f0e25095b1783b2552414c948ca914f16246a3e2efb638b516a5cbec7d97317162234ad2c41f483235630d3dd8e0cd45562fb5cc8dde871de508ef7a8fb1f73f153070ef2fc8d2a2a4ef1de54c654a1ea8cbbc1c50e465eaa958852852c6502ef262838ef0f59ac8cf611746d44fd3bd4a9510778890ad5ea1f4468711065f5abd5624642551a5abd54aa95d8fb3c43ed02789fb17095d056a4ade2a9054a1d6aef1233eddeb15c84acc429e6a5489a9c4a911538a1d071923220c7114e3889aa7e7141c656220d73050b91763291aef5288d22a98a467104c9c453a366a779ec3d50648d31389154c5355c9de8758bed8e23321020ea2f58ba04204e22152156b1c919ea45e0e214f19884ccc498c5e864548a9c4f156a54253074a95a29c9fa0c5ac1ca0a9b158c8a89534fd064ac1ca1a564e5514667e5f7aaa592ff)))))
(br 93
(br 145
(k 9 14 0x878684a9fe2eb12328692a11b0d2f486a2e9511a5462ea10b9256a2a5839ec31d2211927ef558a0c2c5068d548b14847a8c78c9f54a294bd538c71fe43af4cf4d83fc94a919ed1508989eab52843d90f31a0c419315aaf47a8f57faac5087755b3d2a8519e5c92233d363ec21d217da944dcb943886a6a8758a34468b148aad8e13d55a4458a6c7f8879fe43cff9aa8aab5889b67a35a221c3ed0d4fd0e8d5490b0589226f4d848b3ca543bec1bd22ab5e8a512f486a2cf092a2ab1a1bc490a2e5e8fb679e44fd0d54a869aad4438278fe7b8b858c5d4a4359e8d1fe858cf4d5278b8cf1eb0f3c686ab4aab43f83fa84719290b1c61a3fc0cf357f92f25aff85cc41fe3da866af519e858fb0d1623d90d4c51a2c467a34a721e7ba19310a198cf45aab45088d284f6f59aa4f174a8939f4a1a6a93a5449df6ad131909354365e4d428c35621069299efb262ffa9a6c839314944dcbc7f8deb17d9c45a8ff41c2d7a41c839e3250f14d8953c60f0d1e22551a10dab9fe8710d486ae7f9fd6aad10e21c95b09622acb590bd55227e87c943f95220e49ccab12a506539370d0f221c9b1ed1a55854c3c90a62ff41a544d90d41c95468ff7d87f9ed56ad638951ec4688d568b13888d1ed2aab1ea3d5fea727e1c4f58787d88d98cd47aaa5fe831f66789acc4f57fa6c494ad1c495558571255098c9ba4a6f4d90f262ff41c2da299)
(br 137
(br 103
(k 8 13 0x14352c5aa0a7d8952a557474bc5092aa3c850d0fb3f9093ed055e8fb548bd23248423c7f90ab5197faa56a3ec4cad42a51e4aaac20471a89a28d86cfc4692a4c91e43c9921e16e8c91da2a13d85ca344151ad110546a54a955cac569322647dab57a2648f1f65ca1a8ca3447ad45caac0ba8f7da85520ee23b3539aac5695e55a442ac7f7da642ea85a22d457c143f4733fc3c1c521478fe1e4b526a68a34e6fb0f6242772430f49ce6ab4ad4c5684c91e0cb61464f6ff508ad2645064e8f5a95325e0ca8c9c6a68f7d827d2c254f76f2832721a2548d3b9195047147cfd56ef)
(k 9 14 0xd1434bd1fa4691938c3c8690f458f1414b515b0d4d4a9153199f85ecd44c56a4c51a3c5530d97a1c4c52b3f8874166a255a2464d154919778ad0509ee0e2569aad662952a44c5f62844acc56aef1317da0ad14c88aa62a708f21506a90ef7dab42c51e4aad57a3f49d90e50a14485195eab43bd425cad54aff05ac3d5a15aff528ad2950f14a56ad420d4a3b87fcb494c650f36a85de3c4838ef4fd53234fb191074696aad13b3fe2a83a85522a4a511952c3c8cc145494ab55e846ab4b11b4388ef569524cad50515256bc61a2b478aa454a3439a1e1d5e229e0a9126220e0e9909f9fe9daa6831ecba3fd5339a85a2b715a4a97a779192f490a556a0459a8e290a770f4145bbc61a41490a8488ae4829e290c945c8b98cad49a8b9a88b9338912c48d1a31d5485b8e35149cef4d6b30d368af2422f50d38a773f048af495388730b57da5a8c9c4da9dbbc5a95a3f52a5e9356884c92b2108d4765a234b18c9c5deff989470fda3b443c68f0d10e464e25051954a773f3bc23aa0a2da21a2989b4a0d5d3f77bfe2a4fd2b4849dbbc465411732b7e90a3bc77c855aff2d54aab))
(br 65
(br 82
(k 8 15 0x2c5eab71ea214b18cbfc5b9fe232ff21e98a330ba9af45582a6a6f55b9f653d0f4c45b61ea7c661612b310854d95254d6ef50a92f6a60585652b8de41286a68b2a50b197fc84264a19e90b3ee623f50b2161e365a1c3c2870f85d3e4a09550cb4fb2730529658bc60e20ab7254588b590aa5eb172422652a42c5ba6d428c8997a8242f5879ec37932485193dc2c215f6242858cbfc4caac242658c8b148542152b17aade9e1197f9325ba84132ff9088558bd56aef)
(k 9 13 0x871528c9de21d1a3bd192450aab2322c61a2a4a17a8cd152489630d77854942f50911a6a658c65feb70fd558992856e04aaae6ed11425893225556ef85850962ef31cd113258a55fe42c859feb11622c5de10e8d2c5fe1de850ef0bad1aca428f85aac2c61a7e8bd19a58a44a1858b5284b17fadcdb3122e4c438c65fe2a6161df1710d345173bd1f0b2627aa321531942bfd6210b2c62e8f10b8690b8bd3c414b1a1cfc688fd346627a93f8cbfc2152a1e44aa448558bbd5645c8bd3c8c9ea68bfc668869eab546562ef5bc5427a4e344f521a7ac162e14382c5d5e484d121ab51a25ec669e07186a3246686ab1eb171195e891285a2b714f14277858bd8c9192de1a2169531deb4d87863aa6951e2d11a22358ef5162284b168c65fe0f54cd343d563190915e891234853d5623d54313134687411232d4aaac4aa4224a98aacee4b50f68842ac6321631925a9fc3c25b31a9a86ab7aa85de7b0992629cac5fe163193c5055b85aa32a91628c8952c51954bfc4c8a12c5a22328716ab154ade7e464879e28caa410eb18c93b4e60b0b085af4d14c878a1d521dc8c9e25a91aa958ade1a2a45490550adc2d65a15295788877d93982a643f85ad465a4e53150df64945ba87398289cc352578ac62f07))
(br 57
(k 9 15 0x1bc4aad48ba84a7aac8c8d12541c482a55335395bfc4964222e562b4b12661a1f47129c3cab57a26a7ecad2a2545eadc9289590c2c255eb17a1c3c4a93254c669eb2d12fa9add4228456a6496a869555bbc4de2e2d4a15b84dda24de2e0be96a65dea1099868994a97a77ad616099779a24aa846881eea6474abc47794b2c52a5ead5fe06350c77d4d322bd63170a9d45354a9a27797a58bfdf642c4c91a45d2aaf08597d2aff132234999e85aa664221485aa62fa647b4abbd573112f8c9197f845bfdf642e1a959372969bad5053c4579feab152579564687f2bc8f588b1a1bee2e2d4668793356a4bd42b715e2b26d2bd2aab77c541ed2a5890f5ba1a3c44aad44aa84ff2bc0e32d4c46350d62fb8bc1c54a32a19fe0b946a5ea90ab4a85ca62954151ad17d8992a44cb44ad0a918cab7da56421dc4a8b74c9362d48d54a2e1a1c4a91527d13246b4423552b921e4848d50df6ad057d0df63c886a62991ed6a26335468fb4cc3d93146d0d56958b8ad16a954642a4e225e9a9c4b92561a3c4569434aaae4b0f0d15495a2f4a92b64a15b2f15a2d53321334e22b48f5c8af1314855a752644d9e41fd32b513538952345faab26a86a6226c2aa63356889acc4e28d4abeea62b42a68d5492f2664ca54a0a5e7912f31a342828d4a8f35356bec4c8465410ce428f5690d1314c9214455aa9bed2ab50912655a15c469417ed0c869fb534aaaddecf)
(br 153
(k 8 14 0x10f1f6344b915a58bbd1e2425e962fb22a52bbd36ff0da5897a10d85a2eb18a82d5de9b529bc2949911aa1458abbbc668a990bec2a64266cdd1e1de791decd4db3c2e522234ee15a33ce3210cf3fd425cb3516484469fa85cc442ca958c5445d9acf47aac508952de1e2b45a94245cff9890b83a641455ab7121568ef509724a8b9256725aa9452972234b54a82ea1542cf45837bbcb716aff16f1541c255fe16ea113242ad5dea507dab52a1f6ef668fb908791e246a561acf4d84c5fef11feb5152569357f9194d52119f0d97bec548992154a4d867ad52a29454a6a86b3d5b0f438668a9486ca1b45f0fb42b3cbaa10912f9215299ead2e442cbe2159e10acf3ba555663)
(k 9 15 0x132122a72856f0f2ac3d532fb1fe29c7fa84de558ef0b54cbfcab7dcc4778997f8a712246ab41f61a434ef569ea99254a10912655a4a87aa556a1ea1f4b7b6cad434d8781c61a8c93da696d958b73f6b70f1224c899285624abbd567b1560deff2ae3278890bd477c649fc961e131639de5e92a90ab485265f620a6f2ac4aa4a484957a87aa9e330f10afb9c8539def508577a84b95aa943bcde1fa955584dc344d95a50c945692550886cd5394d9c41e36d92a1a95878951564d92a710fa4a85d50936852424a84ac84fe12a574dab5f6cf087a64a53c887a960a42cef0ef4c8ef4854a0a1a6a64468b93c92548542a58bc3cf6099234fe1a2a13d8b920aa145892d4d370f045936692591a13647b3426ce321a9bed9e33cef1722b4d12c5de8d0d115468922712361e175212c5de7b0ad284712e48bcfc3d60a90a961e20aa12e59e2b42b56a7977a2c5c92521e7da0ab940a425e885c5446ce5a22d4f52c55216b212628aac5de8f5585abbccf08d2c47aad62e8599f370ef091284f6162f552d4d6e2d477a8490a9616132f51427a8ad254b527a929eaa1a69ec5095a1e4a1929217aa962e1fa88a548724acd12a45d4268c152109548542569a292d651d67c3c8384ad4c56c3cb2bbd4a43c56a0e7f588711364a88d50a149093643ab59efb04ca84b92555e090ab490a8495a69ec5687b4aa961e2d450933212168b8ee27685cb5413da542b4a125682214eeb17792133450973050853b8acc3cf69567aacc743))))))
(br 85
(br 137
(k 9 16 0x16f21434a0bbc444f62be82bd13da9a6a7895325aef8892b4d4efa0ae43d8579ed7a3fd354143fe829aa0a8b2bd6ed116e4948511642ab43095eb97793510aef49cb93352a15a389728b2bd7a1e28b046ae4d1578ef4d4853c517591276496e678683c5730d2f419d9a4f5e2955a82a5929527a484a966a847d9e2b9045b363244572b524e789526895116ef1445730d368b92f4ad3c4852a438911345fa7796e2dcfd17a613c44657a85288478bd429e353a18b923a1d682b754a2c5486495ea62a68e20d271a2f10eaa95babd133f1a28f89a8afa0d2dde11f2bda2fd21af70f73f69642bbe7612af70c92f4b7448cd47878c34d133cfc3f57a68c7c4c92a8688f2dc16f2744bf57a0e63c512fd68abc429722dc64a3c2dcee359068913a225927b578254f6bd2e41126d25532c914e4b63eb739bbea6464950993990a5cbbcbd26a16f41448e6d17fcc49a90d8f9471312557a5d3f4284915bb44a3c355e282511fb59232a0aa4649614651e7eabc282bd345fb3b9f941779192f44748ed0572ef12a505222e51d0895bd0516d17fc544852a16e478b723e7ea9054cec7bd047bc7516ef5c87b122ad21e7f96c7f9112e55224b412a7317e87fd9413e7e879fe893de328b12a3bca91ecb744abd7a15eb768a9419b353183191a9399e564548523482adc88aa25652b278687710a5b21a214b7508b54a88f23572671424a912264eeaf11223442d04ee90a1a16e892422168295a99cd5215a3f4f6911521dce68d0af448734687b2a67348adda223c3da83272b619246895a0bfe9615a68bfe864c4b947c4295a3253327a99cddecf)
(br 145
(k 9 14 0x66b4442da28bcc42bd3f5e8cd68c6485c344a9ee26c89578732bd7229498a2a93a869563bbc4a89f1ea95668872621feb18ba5433e4a3fe327aaa454a2e464f57ba7c4853d495193d4e61eaa97bbbd9243cef27c2c5063bd36652164f8589461a42cb127e4a7110f3bce61df3d7ba2442e4a988a893d88a62ef8b9250ce83a1a557a43487c947b952ef0ef3fe3286a9c3be7a4dca714a54bbe42232a97ba24950de4f9ee878669ef197f858a9c92952f777a0d8e850ef2559e1254fa8445d3e48552f509f45e627a88d42d5e9524a7a8ff3390b26e92a6c85a555ed166893a170d19e2870f3fcf685a54334837a90b4aaa44f450c84f70f52ba54e62848957bbc389423fcef2434345d2a2255e4f4a97ba7d922046d2a487a9ecd12729e2e54c344e94342ca1bbd0a1de9acc5ee8910b9387b42c9b669521de7fcc47da1e7fb34a941a547f9de3be162945151ab10da959c90542e4e2555224a4ac2cff0ff4192afb66b458e9917a77a2e212bda18ef7b8bd3449ea427bbbc9097a688f54f52177d0c5889f2c66a33d1a9390d4f52177c5ce610f3fd9215c8d67a54d114a5047fac4f742c58a173348af4ce2168ba7c2829cc2e4b0f08598a32ff1ee29c571dcada1687a1bbd8ead)
(br 65
(k 9 15 0x58bec989427a8ff455533512513e54c667e9889552c843fe32454456164c4897ba7e6a0ff9fc647f89f2561731909252164f90b4acc4369274a90a44842ac62af58b89f1528f0f1478894c64e8c952f714b49e628ac2e1a434f515e7b0b757cfc579ee278b513e2252a993987f921859ccf742cc5dec91fa10dfe7d87fa2a42cff5b88d112957eaa66a42c52887d654b41617250af0957ec460a58bee2e21654a7a19d152a6328f10546ade1ab9058c2e622449f2c458832a1617318c84f9633f5c84dbed0b25458c34858eeb9091334e242cb15cc662a4fc4c52b1f09b9e8b7869728cc3c4e89d2461a1230b5cabcf63342451e3f50b33a5442d16b95284f61e85153879fe27a7977adc829092949ea1a2830f3fc9f8ca164142848632869059ec3cff5ba2c778ef0a590c2d6eaf44af44c88bbfcef5b82dde25499a2dd4b0f16e5ec2c216954149ca7e9ab34b1a187da83212c666ff33885a3c4550b47af4224a587829617193d5fe77add162324747b9a95277865255628f17a66bf4529deb713166848ae4cd3d90520abd2c51e15252c8452c14cd5bc2d5ed122a4557a66915334ef4a89d13f456321ee9d989c49e9352f662890f61fe669e46798a543c8ff3393a54b45fa484154654ec349519ad121a3fccd688fd1fa7fcb4cd4acc44ea25324347f99b19091648fb3fd63310ff988ef868911de7fcc52a1fe66a4448882b17a9ec2452a4950d464f558c543de624649b3be420ff98904915e87fcc519122f5649211ef1927b4154a250ac7)
(br 57
(br 103
(k 8 12 0x415373dc3dd1219afd5c8f73fcfb3f52aa905acf512568fb5c9434c41c48d11acd989533267afb4ac5c2329d2d4a94495a19b3d4947fcc52b2111a3f52a2360a4d5057d93d48490bfd055bb449aa6620b3520b391522d54e235724acf6a620b3513ea94cc538a94a9925cd4df62e5ef0d05a99296cd45692b174f91716f354689116a892345492a852424aab68210a5acf4d148415a428dc4f8b9fa325fe95a19311a2fd03ca24815a8ad64cf44c4c9869fa9515a5cbdea6ef)
(k 9 15 0x34412ad18f9fe8b25a9f0ff9e9f72113e2e6170d05bcf5ff2b1ea86a4a2f4cd7d94f2570f2bd73171354f8b94861625535345fe27aa125456af457b448795eb98b84aaf44aae5df4309f3455a508d124258ab466a864a1ee9f388668715ec3c7ba7d4e20a66a2c828ea915c8506174f17a5cc7c859fa494f5256fd37943538c921abd4dc3d2a2e53d15af72125c9929577d4c1a2778f14a9ec4f62e42e1a47511505dead5c92145c85c34a9a82216ad90bbd9221a85242a0a16ad23e4f61e445de3bd5e7b5e88694177a1c649ea8b941445de7fcf49ea1a7a90d3c9a321117879ff055b890af4879fe458ff9587ebee2e21e57c5cefa19ec345ff4129e0953795ebd15ab97b8953d425612bd0957e93d5bae61e344a09e4889a33d172f777d4c8288c9c53724286a543c9a27bbbd7a3dd0515a955cc2e9a8905cbdc869fa264b52167a4a9eeefa99214341b6a61b53e2555ebd2425892a53d1f66b445648526696a78f7a98a59e49548686ef85868b346889957cb43447b17a5c9b53e19a8d57bec14e326a6fb9ea42ef8b9174842652aef122d10dabd7fcc42a450d2a86d65054f8a1a7c7eabe2e4dc9bc645666317159a7c3616232bd19ad11ea50e63177f90b12abd0d13fc4c4f268c2d7a2bc1455b0b5cd2ddf15))
(br 153
(k 9 15 0xd12f48ba544abc42557a853342c4e25c89b2b4216628a9c4b95e9a23d443cf45299f212c5522c4fd1fe9b19e7faa45294f8ac2d2a6704d17c1e55ab99e84491ea92dc679c64217afd2a4989fe87c2d2a12a1c572ff4fd9a8b0cd8595242d124d8a52247112a58c555ac719a435726389f254b908c9c50abd0e2c70bd47aa5122e4569194ad1ebd15ac7528951fa38a2c9f08b23df6254b995aa49b67bdc1128563892a14f13c8c716acf42ca08be4c4f538bfe420ff42d1e51cff42d5ab913952a2abd21627d0b3690b44b242a6677d86496a67235fecf4a9310af85c5562254b9495194c45b8ff47c545087fadc8f68a4a4aa94389422dc8f5c8fd2bd2acf6685c92b5342cff0b92d5e227cc72b2bd4295b2e4adb1d528918e23242a24955e972a50b93349a99ab510d5c9192da8ec356aa94790d262c942b3dee631a2232ad638a1102549a28f6689099a15321435eecf27a7a99b170cd7a9a2152892c61b0b9b86697a63cc413f215e83ed0b216389f2f442e62c77ba245899b150a97b99acf38852b34cf14a2c68e67becf710d9ba9e8a8c752c2e4a4f4f70cf45b342367a588bd1122359f0d7b84653e469b51533d9a14b3d3342d59ef754a3c4888aa1cf745ab57253)
(br 161
(k 9 16 0x2a4c908929616bd0b9548ad2e45715a5ca94479726d5e90f45d0b172ff6899c224ad14256c944f9c4a708598bbd92224ad15b250897ea9c929a23fc82a7cda715e856a1d0533410f153c4cd7f87977a9c3f5173bd0e2f4d18299b0b5ca2c23c895e9a25c85ea24d147ddeaf13a216a54c868c2c47c9f85c9466a628a9c5363fc713454e0a5b897a851fa871ea1a2ef85c851211d7f93185d2c7f8e277a16871de4c4a585c84244853da2ab156b1c779a216afb908b53442355e3f471234f145ae60a28445ae59acf24212afd778c729c5e98e5714e5c98e9f1fa15a42ac58eef1424a9192845ea42ad2542559b4d3d94d24a5392b213d54a2dc3d642c744c3ea617b0522acd27cc7a384793e7783c64a7b2429ea261f5b0c93367e33856a7d8e778ad294f11a2cd87a9e2e3c44c8b9324da788f1a0a5411f4abc5721c4b95e850572f12831568c14689422848eb44e22824f90d1f4a91f5c845ae4368a13dcf51914a8ab454ecd7f84795eb92628ab24bd11798857cd5173be2ab11155ca2e2945cc557a455a305125464a9a688924a4aaf4b552a63211ea929252554a8aa62cd85850972a905cc1522d11417f8ad6489ea62fb282ff5aa5421464bc49a90a7f9fa2d53d345e3594a852a24a12544a8955abee420e23c5125092ac91a278ae60a284952d43c62eb904e6828ecad728cbfd9a8b1424aabd9e63)
(k 9 14 0x4950d24a869943252a3ed425ccf4389423354e5cc64478af23e2e2e4958f84794f3f7d9de091778e2c919aa708564a8464a54254b547ae5ef3112a5c9052c2cd4864a868a72e63231dde31cb927a31e32cd5141fa77b267b597d89120ab9254f5162828f5255ef27172f10ad2864a778c94aa148c9ea264a15388f2bc9f929724fc9f0fd5b656929eb0f4ab369a2bc57c5c27d6290c7c18e64cf48cc84cd9fbec63bbc4a842a7c42bbc956498ef7989ec25522262ef429522a4851044a90aada457a16a8f5c8bd1920b79cd6e1e712329a9e2a710b6497a951ee3c54eb945854c84429ee7129cef63a242e4b53351e344f51eb251ea7899aa72561e214957791913963c9492973052549292acd8584c8a73bd12c7232bd0b52a51eb97ba948299a4a8852a41c4b954b343ba55f641525284a71c4950e24a8a129c7115295649051facd5cbed1649495578a14345a9c44296aef0a93bcfd5b67a86a629520a2a61a7eae5eecf)))))))
(br 77
(br 133
(k 9 14 0xa129a5093228642589cc58a0c52a2a454e705132264b12dc8ca62b54f84aad42dd4b191625b94b25908828a11e646991234c532b110f4188ac14e6b7688a513743d23579315aa645a88d09998ad4e61ea2963268d341ccaa996333123268c5506b777b348a8cd24698a64918858ac153e16e4c8994f8ad2c52b319084f9e491c84273072255e5ac14414f65481f4f6af319054fac418d315893148d5a95868af0999895e0e7315ba241d4515689099aaf2a290aa5332377b240cd68c8d32242a556821c9591ab51a1ec98a1a9920e26646a922a4849591ab592c70b1a88669ee821c4a59083354b2568827cd142844a154b210f68aac406719516892456e43cef38844a949f42b363213ea0d4d2116e3889f42c6439a4621632d113e57c360a4848f95e77b34428ef41d234c8f69512144488bbd12163311538fa1e77b34e3191068aa0e44890aa34591877d2d3748e630d5a83889586c546689f929322555b230cd92a1a4e4cd8ca83072422643fab439a7d2a132af27d2716e5793f5366cc592bd)
(k 9 15 0x32452a62bd0b12bd9a648538a7989cd7a7b012b43399ec8acd50d6488b06f2d4f6735e9152958e97857b24bd31c5ea245a9621cd7a97cc45e98ea518e192c75ec1ea69f056a0e50e62952325689598c8498bbd9221499242a18a54552199ab58e1193460a4c52a58d0c4f93190a2a2632131ccc29642295078c88b1cc9092a8598d4d7aff04c9a2b112112ad14cabcef668af1fe9510e31aa4434fa54a7c1f45890e5156952ef6483d99a9912a439213dd3ea915e29e8777921242957f84aa42c91e53ead63829cf6334a937cbc26a526895a29cf6af0e2454854a84ab1d4eff0a720d8e14e7b39a7c428734c854ab44fa166624f3d2c52f3354e24f197bbbd7b232421cc8724b2154931153214a923123909cdde19a90a1a6892a991254fab55e0ada08c7331dea0c8c5790515a9539d4c54d5e264a9ab4e643c1ce83250e6a7428850c6399c59a6509513e869194c6a67145892a64ad5783da9c66a0a712550d14e50d2b212622654e3350f9292b532a64a99aef39b257acf))
(k 9 15 0x22a83aa431a0e266a98a877a4e66a74f6b104cac4438f65899abd778c71debd2e40f6b1638ef2a57b3d18e43d7a8918ef58b8ef162a927a4489faa658a1632bd0895e932c77fa9c6683fc15626497a1623f453bbd7a7b8babc1b49d262839058c9357aa1441e622647b41e1a1c4854c6322330d45deab52bd92224414fe435ef072a620f537ba3c7b5c9173fc9ea3268dac214e27e9de54d4d232bd7a1fc951ea9d0e26d20e8c9a217dea4c9192a691d460a3d62e851058384ec1d151b51e51ca73dae420e44c9d3a22258c64fd24a71369070fb192250abd2bc494f55887ad4dee1ee852f911214a7a0e21e32710f738bd4da0c67ba1512a963a7c7f9150ad23cc6f13bd721fe7b077bfcf6ad6487b14d4c51926a4299b133d8fd4d4cd2a4c72f2a615361113352b4c6ff5e88d3f43f57b130bd3dc5d5e0ad3c9ec8d20c54c8d4555a631724cc264a590d4c998c661214236671556bfd8e284c93fc6496a5e883c14f75cd1c2245ca965f330b52f47bae4da8a91751c5099228e715ad0cf6730bd7fa2e831fe3d94321515638ad1c56a2b436a2a839c4a1a2441b452f06d224e2ff5e8f72870520b1714382bfc52cbd72630468f2ad638484c6ad29c5a94e6d225920f642c64294f2ad34441a244c5193693144a0e715e86d296791122d60e52bdc3d93983c1573534f8a18b671073214e2791193c8713287919a6531a9c77907464e21c463508a1a327b0e28cd4c8c8b293f432725499b534798d4eb508741477b34f654d2f2870508d3891e164ef2f5353db34c620b4354c1e6a673082a34b5b0a6a630789d4712056a508f28f105508733c9ed3eb9142172fd234e61fa892844c521346a6954cabd9e8b))))))))
(br 125
(br 126
(br 104
(br 138
(k 8 13 0x69ab423c989ee16af17a2cb3f2bd7228c56b4c5692a9fa4eaf8b847aecbf22eaf15eb985a4c2fd5224c89aed5a4cd0513f3dc4d5ecf0711e55a22456d14174792262731116578675ea44479275fa1e0caa10ce955793324c6728e7ecda08a1abc7328c9fcc439866cfd472b3d88f2825059b0f0ce4cc99c3d16bf1424a92224f05478f6af85aac568d34a9051a68f12782aad7a1e49392b49cfb050f2950a59e68e1e62ea35c8c70f2a305097a5cd1e66267470e2cf2e67e8b17a3c52ad35fa7c4f8955182860a0faa9216a15f9732b3387889555973271495092a27ca35ccacf226211ebf95a85a612ea118eab0cea909dae4fa414ab4aa8e7ec3)
(k 9 16 0xcd57a4c82aca22e8cd4c8663aac89a22c30f715e5ccbe320cd9aabc5c95e55b1c1e2a12557e5eb4e2e1572d4bc31cab19ab9958ad28caf2e65f111e2172a32be5f1328e9da5e428b982c6412abf698b9518f14145c9e263a565a3c66b179f9ec418b9498af31d56216af2f42b29596a6aab87828d26bf0f625f3f49abc0f66f96a6aab8993506995f05968a331c334f65eabcd39ad2457895559359fce62e28a89aac95b1c55832abe8abd0ab579464e67e14695a6ae6228902565b535583dd2b2d1ef3561817753559872d0af2e5266185e9729344cbe262e4ab2270515661a54ab9a699a7f2b01ed7a4aabd0247955515055ccbe222e4bd12f28d72c32ac30d274cd7e1e2931e2c3978ab669d46197a8518e5593f2772729257cbd73058ca5c25e7b9d45f336aa0be9f9b98e2744ea0c5589d5ebbc97ae6323dc5e9322e55a31cbf2ecea2bcbb2acb94dcc74ad54469372e65f458893b15f0b30cab0a99bd562648717e5189357a265e3dd87450265269d5f9762bc9d5e89d9948d5c89d6184bcfd573589cc46197230d8e4bc18e9596b0e1e2ecaf18e5d95f4518e5d86397231d1b051765c9942ede227d7263a55472d8b8bd13e619d4509765697a8518e2972f5cc1633070b99a94126f5917261ced2a2a43dae4bd26e950e277a6e165732f888bb156255525d99c579567b15a5595e51d375dcc426ab94b95e2e4af5dcbe26172f714b5ccbc2fe6629753152f1979d422d4b5cc163217eab07b41abc9a8af978912349512a9996aee2ecf))
(br 99
(k 9 15 0x43c8334ca320a52882a8e560b9519a72b8888b0892557a2553756b4e2a2627334c4c444bde6f1124b07a9a7c3bc891473f9584acae6219a504f14ad0c12acd4c67e24aa4d0531112af93a8e2a254ad0f6891419289ea26774312b19a52cf52a4a55a334a592d4e1e14193a8d4317e295468299a0a556912a395d1c87d4c668cd419473b8caac2acd324a8c99a4669a7b05dc95322b4b94fc1c5487b568a3a7cab34d7e2e60a08d5faac8aa7e1129d2b4b92ba7d47613885199a13e529476182ae427e0e28c5c94b05b0c945494a4a9133d13d0b93da8e4a52cd328d4a274bd13eb91a6a582c65020f64153e414a352ae4528a5569133d0a72e54b19888ab0a924aad5f8ab2959a631324f8ad255567317241d2a8309556b4c528d24651a15aaf2fcf62b43e92ab912a5c94b51e4aa54fa8de3170a55ca4a334bf3de622b52d494669ef3125a98866a9445c1c66cc64b53318549075052b2510e24b594a9eead07920e8d4fae42ac87568ada59ee2bd9b313985fcc44aa944aabc9591592849532bf3de62ad69c2c5e93a1032506740a9d4a2f4854144f9074c53a54c94e220a9d1e24084fbc4519ee8192a94838c94093f3de8241de22948727ea314183bde32a93e9150f652a168a8a583a044fe1e839c427f2b52c448887123e162f60f314a82054682c64194a55189fa562228e2a0979fc460b2b13e4b91f0b14e4b93a4a84a9ec8f52c3c989ee8292911f3b51c1d72c3)
(br 94
(br 92
(k 8 12 0x54d9e9712e9f091274f622e9f9ed9e8593eaf12f42c9799c679ce1e2944fc1c9793ecf7b899cbc44ab43c922409ed2e3bc4149519513110f22a85582a4497a16334f68157a4c336a61353dc3ce622289295ee44c88a329f87387d4c8593f334b84bd4c8f1224c5127b57aac1ee32465220aa274e3050ca82ca42a8f723c899ed022a6bf27c99b3ce319b088ca7e7b0e62fe2e8cb3c97a889f14b1913f1513f3daa64fe5f130bf99856afe970b9885fa1c7b22a9317e4792b8588acfcf6432321c60a2950b1eccb6112f27c7ba99be228b09d988931ec29ca59797e6722a4d553679ce1e2042ae7e917b85fa74791843cc444aa449f8657ba052ec3)
(k 9 13 0x3da2a67882a7c4fbdcbb83d841eeab66887a9c9f67d442ae262fe1683cc45f99a2fc5794569cbe222168f2ae2a116a70f6af15e11ea99473dcfd16ab89a2425c489365fb3ea219c7b4acbf25625cafa9c1e8222a33aac679c46694a1544b976a582a069254c3c87b4dce61e51e2bc5f9e557151569f92e4bd7627d534bd5f1109b9b9274e9570b0bb2bea6274ab3b89d0f6ab448578e6ab5fc4e62951560f3314e8889ec8f5289b23cab19ea70b625dee43a950229cef13f9da2f1312298a74415062be2615e69a95df5310544d2210a77aa71398aad1222b2910a8f1767b90594a9c27e8b20a97b4c8399e216a6f747a7c4ed2faa87bb3e4a33d3f82a7466905214928f6cd9f882a44cd8a89fc5662ab38c6444e8288845c4e622bc43aec970e288bdc1ed5e21d7613e614594f3dd225794889a32516222be169722e85c542bca2b4d1944e5e27caf85cc487a262ec8cbddde2ee2e4a51726313466a6cf399550f25f8d341e5e858731e627312324957e19e732262651622216d32fc9faa713989448b8891ce5e899ee69a451e13388a2e4552587d6410a8acfc44ccd16bf088a320a63d8af3f98a25164545fcc4e71325251e3288bdd56ad))
(br 119
(k 8 12 0x46450c5c2b53d495564f4cf8b88babc33e4aab89855cfccf8cb244dc4a95c50a328152856c4466a531919a1954b174988aa2e9524e8ba8c4d5418a941283254b54a1c663135587d226a53349ba224f62e89a548b92f889631575189ab59ebb1264a53555935254b0a244ab3ca58b96112e4495625cbb67cd4528930f6ab33cca12f45a94954d513318992f2ac99a5ecf292a69133dd42988a6a0546a58c88d0af49956519942c849bdcde951461b52e44ca35da962222651845c4ca3a3aac19b635d95e499492bd47172260cebb13e8b99b3e2ab9)
(br 139
(k 9 17 0x51a567a92a049292af11464f51955a8433e3227d4227a87a2ca344840a4a7d2248988b27e0a66946a1579071e28933d5ac90e60f6a13f8a1aa6950f72755893578ab0f6f10929c59e1428f2862559eab0ab2647f33e86f1318ab2743dadaf1498890ad789ee273f15a508f14c90e3d84d525a1c2d56092bc686a9678ad284f149c3d1649c15654d25434501ecfa9550ca44995615a714f89fa7c46aad5361126254f60fb25255274fbc5460f627c937892913ef18aab478915255264a43a90a3ebc53ea169afc4a90b2169323542568a9142814a4f115e4a83fbc6969383843946810a3788af28d027d08189818d034966a8443a26ad0a194949409561474978a554a0813ea943c48d3eaa458de208d5494af1a48919ea54ad67aec0f69f4989d2ac9f3981433da54e6ab19a1fd2a19a6754a4e1e226f111a4187b5fb3ca187b2360a10d356693522626ab0d233e5e4551a414cd54d13338bf568cf2fcf69320a079a1d649ca2b05319061e48aafd269f12609578a4d9e50c95558468f6cf1e2935fc3d1608d4092a8327c678bf44e6a2059a4aaac1f49fa34495e28aab51644ccd5488abc52a44d05254cd40a4d5e17f6315e9307fa5c1c23556234af4088aa355219446a3cad4ab3c4586f12acf4bccea55d8cd1420d3653f8455fd2c32a04a90ca455e250a542045fa54f6ab1524bde24bd02a517e2b4bf9f9124fc4970649d2e0e12b051e49abc62a15452de27952a7d46b9)
(k 9 13 0xa342c41d153c55a5089d85a4c2a9114fd156691542e62ab06352887c1c52c2d264548aafc52c3d56bb09d1430b14abb28d2627e7b444536a70f0f747c2d56b915621e719487f12e4e5a68f03fd8e52a352855c3c51c1d3a13a9709d4b9768f1312862a88a8d72c31167b9464555a23241de29d22a92907454888f134e2b314aab42ac737b8f14b88587da3c55254591569a857e13a9714a3892aa308542d15508a32849552b4d861fc2fc9fcbca9c152661a5c0c73f97883ccc49cfd7e4fe0a8b0ab414a58c822e73052ae16f7078902a58c961116f10f3298aa2212a912051182a8d7230c34e62bf14d4c64eb9012b3169afd4212abf56815a5345a344aa84f15cc566a9f0b9898c32e461c946697261c3c5c97e4bd0f3dd87134b8952b4668ad489872511a2fd86b9172176ada0c4d9e156cd25467ab4469e2b98a84ab0c4a9ee51ae42545fae5568598643c5faac2ad7f0b17e9f45c545f9762ec97ae52607d92afc94ae53e2fca32722930f949c428e8a28c9d92a844ea545f946b961c1e56142ab14622aad4993e678a155b241127898d530e288a8d3e2a61f49531bc59e08989d14a0b3556bf0889e2692352f498f14a41165252c64419471514628d4b114f878c55114648a9534bc8d8c91978a2293679134649f22a89a3556b906494761409e244d0720ef138888aad2a3dc3c52e495ef13129539297bc3c559e294c5542122752144a53a1fc2ea5de27d146a58c841ec32513a1f45fa6a8d228f75299c2862a4a94aa35cb0e7ea9))))))
(br 131
(br 97
(k 9 15 0x25296a4aa917a54a7a454b52157e454d12f4a9589271921a6890d3460a5f9622c4bd34486a4aa92185f962714987ca7495ae42c6a2414b14ec36163447c9a2a121ab5141829a27c849a1482a761ab117ea909d415725a868c14e22fd0542a7ce72709d4992e12e4aad4b18687125a93ac44aa95f210aa1294b16884e92f191c48693a9b5e8bf254b53d424e564e6a69fc9439849c34ce283254ea15530f1fe12eb112a43aa61a14221d532f12b87a7e7fa1a9525ab13884097a4aad47c88d68a84829274fe1a255f225a711548d6881e4e33f4b57ab147aec4b5271e54a54838c9cb92eca50c90df2d38aa52a1c4bb24e42c939c53eb912742d1ea58280de7fcb4e29712587a2a50d1942e5a4154d4ec3cd7ca8a5b0b0246a30d82a764e8f58b1c8c83797e959391949c9b5a91921a92c9d7a14b196898e34454c3463882a34a968c8c26c4689731ac4a917a9f86c9c4be7e162549f6922a454b4507190ee254c66382453e6326d7a28e9fa0ca12555325429191e25ccb47aca4b0887250914f89d12f93a7e9758827d37291364fc9d6a0439493e4d90e4f0949d6aa92a45530d091828ea1d53a27493a329758824653554b552d10a94989d06f93c35364fd4549c4a64e4296d3ebd0bd50c5ecfd3ec738bdc7c9a24ae2a3465a2a496952f902fe871196a328ab46ae1fea517254d14468ea42d4446c544ed1e4f92350dff2d638a92767f9a263c64639a2112478bec72551a3fc3eca55954c567e4945b4b1c957329125af83ec654348d3ec70c7469522fc94aa62229478a1632d1054d7e522fd259d8a927e5f0d7b8869a32f0d18284ac34f910d58b443c93ac7af8b127442b465e8f063688a912af9346bebf24a689e22761a56d8363a7e4ea3)
(br 81
(k 9 16 0x45d0d1174a51a8cb1c5f9722e562106b163cec9992d08d4a9733363c8c5c976264a517e8d63863a1a5ccfd6221a7cafc2551a284957caec549f24a83e91349638c75ca944366628315548989e29556b25fe6321a24ebf7c8bf6887babc938c97bafd8e02b49b3bb245cac64f0d127649275fbe446a32d197858c34f922a1ae32c77f858c543c57e344f158d442e5a231cd158c662e7b064ced1e326525c8b1163157f8b91195d8b13fa045c878ac576a98b8a927eb12e45a9624093f3dc8d07b9c56ab154b261a09faa64ac90ca2c4e24955abb7c89f92d4fe5e91aec1f4658a896a528ca2e7f52ae5a2870fe21a6892a54cfc4a871689525f9793f24a96d2c50e7e8f8b881142a915217ea2957f8af16256c34214929951e4955a57be49512a91a2e2f91ea964878d2c46c340e34b8ba041c68693be4456524bde27f8f149df249c919ff518681fde34b8ba543890a4688d0ca7a9c53a07f49c87293c52ad15f91512d3f852bc6334b22a78c343aa2e812562849d3fa542fa76458bf8b8bf4bcb1319234bd1715a8bc5493c14e2454b0a97412c44567e4b6964b563173fb444fd2322affa082fd2e5ea95ca4c11eb511722f0d5a9c48921a3c62e9512a454f143529388869ee4aad648a921a2349d6885a93a7107d31aa67e46491aa5ef610a992927234a9869254c82d6327b24e2f4b22a92a7e4fe2e2347baa61a265171ef2368a157e2a43466648c3e8a992cadee0b58ad0d1914a3a96aa99fd845aa2a92897c34ea3460a24af123249cb62f4b22a17c93a0c9d828831e54ab15c89f89fca6871546452e32548af171510fa48c9eb624e549d463999450ada8abe8d464a97bc8d8e9f)
(br 73
(br 93
(k 8 13 0x2c47fa54589c44be5a2b5493b885ccc88a32a4cbd164547fc652748eced10f14a83a8fe38ca55a494329e27fcb4c648c38a4a3c52b2f15acf3b8a1cbd0b45be44cd23a892f57897a173310b99d44c61e448d63513b82fe17330af859532f45c3421562162f53443f952a1a4856afc7fa1ab138822d7ead24ea121ab12a64a22a56b44a95c8b6c3ca6a1622a8d1955ab910b33ea30d0b62972f38bc496bfd2b2b17a464a99c8ad11a38ac45687158c64a986854c55197fcfc546564ad3925e9ca4af14b6963c67f17)
(k 9 15 0xa93e50e0ff3113e8790f4fcfef14a90d21a957b90d43c78a1a879fc1fe1af75883c53941a4b5311997cfd17093c35ea92be424f253e95a9f15aa957b242b51628492ab52e1e2ad14b40abe2e29678a649d08d274852fa4ab1116ad8684b9173fcfca8a16af2da7ac3c13aa1a286327dea92c9df208547ac43f89d3dd0a42c7f4c97c2752e445197b9c5a204342bdc4364e7b91726d274e9cc3c5ee1e32b939533c47ba7f0d45d6221a4ad3b272624c656f722f3f569fc3f932454f549492a2b3138845cf9389948d0fef156a2c8b8f14c9513e51756abd2abf19e274b61c486c9416e4e9d07188a1a1c64a27e328515a86a4aa97b842c644a4ca8c8f74f9c4a94589f2b44f8ad31c64939ee224ad31c2ca94b91910d3090d8a8ad15b158c840a630d254ad939549b15aa957af4345ee398a693a8589d86a2e9512949d174eb44fe2f4d14b88d0d14e9c485ab5162ee97d0c274fe8697a54c3c4657a2329d23246ab5a22572554bdd9e11538ccc17e3c963194152e11538afc38c15173f12a58a0a1e45eac491c152e2fd4b2c468c14e727078cacbd568bd1d41e34d4a4cf9597b250c24592e54ce61e4d1a5c14e2f74f88127ebd15a9f1a22b44151552e1a9f22e8114d8aaf4ab192a69195323293a2b3b689052c496d2e2e7f22a4a93e4594b8ba3447aa6454ad23e1a25505455a28bc2c7b91527f414aaa55eb9))
(br 65
(k 8 13 0x7887f6496a4cd2743d7a9b0fe435ee21a7f094aa61af733d6a0ff3f0b138ccc13b0d85c9c2174786aa6233539f8d13070d0ea829295a94367db4e2f75c9530b938a7b33232163338585cc2e4e975ea7c48c5e91b1713634632136bd34686cf13e4e5927c92d6892d49d7a0b98aa72b125b4b8bc2cf6af086a64a518e1623285cb53348c96a469998dfe2a48693f7fac445c54cfd628f1177f8ff99842df28bbfe5a878ff9fa650e50423542d113348d1b0d14a264d22551b17142f967aec3dd5e12aa924a8a8631ed2396ac62e2a48c976b17f848deea920a7bae49384ccc5111c666bd22ea1a4e49cf791838af49999ac53ec7)
(br 93
(k 8 12 0x12d17e630992565a9592d31bfc438c73fe5a4b48ba1d630b152cf00e24aa64b17898e2e2f4c74ac5ccb6161c4d1102478a91367178d242a51eb925a7c9158b9cc50936428b95698d9f430bd3e488a32d10b1b6c34c615263153157f83891a54a2c47a4a38a6c730855696121552142a9152854590d0794aab43c9c5366367817f2b31c8f25e8b4c95c8690d58a1c7c972869fe26c8718e24a4aa6c7aa2e1a995f98e173307f4c812a99969fc2fcbd2c4e24cc5e9332d4aa6dfe2e458afca8a5aff21a18e995f896a6471255fe9b0ad588a1255327f3187f12a5e84acce1a9b67867d8c21654d9cb398cce3e4d13c8679624f12af915258b46a333058bfcf14a9a22f4b138cb50f23)
(k 9 16 0xcf15f0b1fe858c7038c1572f74f857c642d65292aa59e038a7deeb90b94f929465ee08554b3e1ebf0711e25fc955a5cb1cc7530829fc8298d722f488ae5ee21d1727c4b44397850952f1274b967c3c5e8a1252a9678b946454ca53ef75f8d12f45ca7c509724cb3d5e2e4ad10b1e54a7b0b95298c25b0b5f91942dee9f63d0c17aa931886d441c57b199d894aa5157f8712a5192229485aca5110a15f97b255485f9d4bd8cd4c0dea925f195e85f494789c492d4cb697b2f22aff5f88ca2a92afc5f9254665ead0ff8a8ea715c98d3e2f41e53eb92d48696a579728d13a2845e96a9f38c644c8bf2d4e21c676a988aa4a4a850c950a54ce2bf31aa59e05698d7e1c4ad0f27515a875ca7c24aad63868a1b1118e86c957e9910d3450e214972d53e1e4c718e428712e4855495abf31af6173314a5896a2c48aa057a2a4a51e2b52c67213e50afcb5428ff1432931c2a4af2d4b1998a916a5f9632791c353212b27d922b58f0b33c6785eb3e1f5306497b2f869f2324152992c61abf31c8691e57911262655faf61628457b2422d1ebd2a6c74f821495aa68f54afc7ba1a8caf59f33042afcf915ebd99854afca2af5ee1eeaf20a1e5ee9f07b5e87d4cafd8f239290d21ef90fe3e59ab109f86ad44a5257b915042a3c8131a4639c955243df2bf1ee19ac9123969ee9f54b1c495195f8ca5a8cf878cd24a2472d4cd3ebf638163499288f4a4c78c8a9194b586ccc9498f237baf4e2192324bf868bd94a1c455295e89963bfc57b3c5f95a434f12b55e25a7f42d33639272bcf70f6c721c8c0f778aa57e22cf75e98c14d959ee7b27d7e058c36172743d9242c56bfc2528ad0d5a9f638ad679cd2a9b))))))
(br 136
(br 81
(k 9 15 0x9fafcbb31c3bcad255764bd7263a94639a631d0d2e67eb116a3448b92eef5c8af0af7bbbd8e344788956381c58f4334da2bf21ab54c90d34477ae44667e5789977868a333f11aaf8bb1d627b22e77a1a3e497c351712f8290ad15d8ad15aef6388131c3fb443465ea925eef5c8f93448bbc497a7e5ac3414b196891577ae4a78b99f898bdddec758a1c789a2254d1578569a24acfc958a9344959f9df2f14a4567f175d842b44434f1458f17cab48a9e2468f142a557e434455199fc5c454e21559f9944ba9632d11e2a92ee589772c5ee8ba5eef5ca4c16a711f43c4e2ad29a4c90d9f8d11332f45da67ba157e3dc8a92e48d1754cfc34647330f2454fa0aa3cc64ef52ac5720ea5292a3dcb469c54255323a9252e4c7331722e5125294f0f73f3591934ca91f234d4af111a69c568f170ad9292a464a95c9192a666464a97bc8d8e9f18e4b44acfda21a263afd3f3d8c727ed15885692ac74f85699b3f7c8f92550d15a4ab1c58852ccd8ed1468b916240c5cc70855896a5cc34d18c82558e890c74f8c7334bf7c9c4234aa4a94ad12564fae5522561dc5f9fa8e8baec0ea2a8af32c552db0962b9115af92d16254bde46c777aac31d0d3468ea790d3465e0e23eaa4d11a225d5252ae42e6a2959f85a973511a31909f344c75296ad32084aede2557f4753c68868c64d3528815a92b3f2b8bf27c456564f88a90aa9256b55fd1c388c75cd3c2964286cbde2c3)
(br 86
(br 105
(k 7 11 0x5ea242f48b5d858a42a763a9452952869a217e9722a4bd2122abf31a3d7a25c58c547ba6ea563c2c23cf14357e4942664b17639470992455f171214b921514e657cbd7a7b25e3bd6212599cbc294974564b212c426f2f3bd2ef75e84c8f138a2c8a90a25e7338af57e9311e5f8a70c73763878dac78cbd2e0e64958e78c5c78cbcf61377bb1d4a9f)
(br 93
(k 8 12 0x872d48690a5ad4415f45499d455a2e256162168b254935f878a4c1e5de1e616ab90877d8d3f58c5418e6617b5191818d7b330638698e99859230b199c64ef42d5623285cccaf116f149a5c439134ce162148aa665549897c2e1a243434cc92c5d2363858c5c496869789191a1cacada937890f12a45afc8aa344a9332561f0b12a8aa4a1d4851e642ef55be45e9de254ef5c92122e950ea50cf2f97889087fa198c43eb21e6430b12137a7f23638aca430f242ef55a94688794a9de137779cc6892ab922a90a3cd221f2b4fc23d362bc8f54c8450e4289bbe824848688724d722a51f3f136af9790d10a0f32177aadf2cf)
(k 9 14 0x49bc45e878d6449cbc55c4d7211e5597278d0c558ab78c4ca19320aca8b173dd0de2935fa2c5ca320a95eb3c8697abfa884fc645cc2d56097c9495a8af4cf4d842d564647912f2f4faf49f852cbd3eb908d559474f8872265e11f1585afd173306525c859cd7a6784da16bd03c4aa993d8f12e50ebf4584baf445afc2f50a5a842af4b908685afd17430bfb68a8a5cf9ac93715f5e99f3db1892d642fccfb68bd344cfacc86867319e7c89b46492c2d7a68ccd560cf3992e25cab9f916bd17a4a899cfd5245ae43f85ca5c85a880f67c9c6868cbc4b945afd270f1134bcf62643985789af616266bd2e53e051196424552abd12acf4d92544c9543c4b93654c851510b8697a68875175524ce26087154aae44c8f18988ac5d7242d7a217154aafd26af04593eab1165492e9386897a4caea8a55c8dde0653c52622d57212161170b89c357e12e9368895214859df45125309132ad0a4bce67b2169793242c9b99a5c42e2642c4bbbd1949a94429365c84d89b25caf77d14e627d0b55c8d7a44c86a5449aa45492f4daf454936d11269f246558732149949bbd9ef71ee4543cc84529233dbde1621f0b1154ee1f33054bdddf2343850e422966679246f74f85fccc14a63a983f9ec4854a63a1c5c25cf987a2a079909ef43528a1c853225cbf264909eea599c2c909213dea623e66234484f9399e6869f459253c49ba4b211174f92177937878acc3c859f321262f7a99cc4494a7c9e21df45154893e4a590a2a2423ca9e7f432a21df21b1a7e19d3f27cef2fdef230a5858859bc46afeae2171522a92be44aa94ce22a528f9456b30f17f5f51d3fa1ccd56c7)))
(br 61
(k 9 15 0x7f6199e5a97b0d2e45e8a5689e319172ef16a5c8cf2f44aad4369e2b9a18334f1538f189ad45f99a8991378ae63244dde8b04fae6461a25e99a9cc662e3e45cc34434b9859254daf485b44efab85c9fc5c9a2116b946d0c3697a295a216481435e3193be7eaf0779310e315a3aace612a295734f0b18ccfd8607f5cd3c29e86336333f3be460fe952e41129ea9e7f4313f5892d52c662e2e4b1286bf0a590962ef85b1c2f56a77895d8c54ce65896b510e6485566392f33de3430971cd7aef4a8c7294b11433997e50d86216c758a543bd0ba9838b1e863bc48686a9a6c2fc9ba19c4e6bd928b53bc58853d0c58b0d4ac712e31d0a4f52f398ab31d9abd8c82551e2649563ac4216835798e25586a50ea4559a18f433bc1cd9b0b4a82bd9b4330d4aab6887f1021cccd5e8a5638a568c641cc5fa2c958b8b11c57a254a5688a763d0c5592b5e839a2aab295a263c2c49bbd730f0955a8c392850d369fc9444d564fc57a9c8296a71a9c657a4ec5892a4654ac315398c2c27ea78ca4a4fcbf4ac8d8e24646491a5562c712e3992f448971ce4a48c9fc4e32bd778bf30c27e94bbe2624cc397af48c92f4c616b58687307f31d86a50ef4c8ef52abc979433bd53478858692363ac5a2f708ba5e7343497a2a892620fa63d1e2e4844c912f797a7d7a0fa0ef44d2ef7688c744af42257a638c71ada2c35288bbc425c9f388a568b1c4867645e7e0853ecfe5f0d5889f13d11f315ea244fc356ad3)
(br 71
(br 105
(k 7 12 0x216af09f92a2a21cc72fd0aa91f23de164f8f920ac720ad161a947c92643616214a911934616f7529370e69f9de93578d11c42150d345f25292f4cd37448d18adfc428bf8acc53ebd13e0e2bd9894a3bd0b30d1230c98a7e1ab5)
(br 97
(k 7 11 0x10c78c6448496aa32b4a838cb5155e9a20e2bd216957c846a54d116a4ad45199faec12a2557b2d58a9e22abd2e44b9f28aac4a59b9434667ec70b9162a5638b914b195e83f97663d0c1598aae65663c2d2a22ab10ab3e6169510b638953fa95a30f)
(k 9 15 0x2d4bd0c731a945a94a4542e5526398d7b0b04bd6a633de86232b50b52e9196692a2f440d044292a695faa666cf05e972bf2d4c62fcb516b437b85fd0d0b63833cf2bd0de3cae467afc868bf98972b599a7c2f5ee638c7998b526668ac49095e4961e1315a9c439c96661dea525deebd858bd2fcf717ac74f93317e4b84fccdeebd67a6c45d0e0957ca1c0ea5acce1a4a9a2990e689af6162d42fe8614c5a92a339992d16b3f89aa59ebb04aac58e2bc3e562bb17a45562c78b84869e8c8b168aee162f4b909fc6452b4572f7286a9a66c74f89713f3313eb92d4bb67a0c2e5194584aaf4bf232cd87894c34aaa52b94c49fc65ee17ef954c5f97a5cc5c254d13190b3e48610abd2e4bf45c3caf162468b1778751b572bba19191a28ba16af26e58e2e2874f4f477915a1b45199faec92a324fd17465723e466c5445a95a30f17267bdd0622e2a4ef4667eaf216112f917a5c95e7e8b067c5e5a25642162952e4b51df0d4667ebb2a62f67e7785c97b0b45bde263e443446963199fcec7c90d19b253453616a97224a511238be552162b924a2d662718cd4c2f50d345620e3192349faa5762a44fd9a38c651646424b3f8caf48c8cf54c35ef47172226668e31913e7caa5164fcf920d76112589f2a91f22e61a8d57d7c4a9155f91912f0d15d89cc57a4ac3dcbf98c35722945d8bf4595f1568c2e66ab03e562bf23254838c659a214a92d8a92c4e6bd152b9878bf0a554ae44667e27d9e2333f668a554af5ee19af934454af43f91a2f5533f1153f895468bd1a31554c5c8a90b2a5155ebbd5e2f44acc42f61a6890b2aca925a234f12aac52af912a5c88525552cf058cc52a5c8a92c5a22e44aaa59e55d431a3338587c91a5788d54963438bc557693)))
(br 76
(k 9 15 0x63a943995678b3c2bcbf2ede2f905ab3c4db3433d36bb9b8cf2ec46b355619af978852c8d8f79176638bb33c1e55e5dbe5361cccf14ac71567c99ebb779045f8a296a735e8a563a242667331d7a2f4458ef39abc4cd7a9b2ed290cd579ee5daac2ca8d42e662ac9f246ef0ef39c2e5ac74acc4216971de931ee57a6c13e9739b4d7a1f29b0a927df2d35f833d3685af44acbf91a1648de245d2b67aa496a4267bbd7615ebd10b2ae563c536bb1624f92385b1c4d95231e16bf4a83e55233562c70ea3e8549f463902cd256563e4cf4daec3285da9c9f9592318ef91eecf4daf4588cd558458cf5dbc4c71f24a99aab0c77cb4d52bf38c947784dabc579524dccc25ccf49936f75e93f08b89bdc5590b45937335f91742c83151515e32321612a7154ccd8e5b41f6475119e91a1648d3f97c8426cbf9199e26c4d9c65e2bcbf1172f85ccd770d1260f2954d84b52b0b558ab58845a7c4b5deaf09520ce69b10b5793e4289f4bb4d7a2bc40a6c42d5e54a2c42d5e2350b45aacd35f8af17e9b28654a0c5494ad310f4d95277895334a5a183988d33d7ca294aa3d0e6626291a5466a9616ab6387d23433d2f4868a750a934cfa485064da1434e43050cf9b88d9482fc8d8e17cb155a5576d1)
(k 9 15 0x55c674bc6395743063bde46679f29b0f75e9762ad8eef04853f5fb3de2a90779e58e2ad6a3dcef13ed35e8c31eeab156c713e34d86f154a245e8589945ea6c4587cd0d0b999eeab162c74acc45e9522a44993eb1398b10f710ed361861b3d7ea97886390234df2b117e27e699eec32fde2a91522fd564ad4e4f9152ec5f93f3343cd33dd36bd38829c9f1ee9b5e93f3dd865dcdc152f76197642c7bbbc879ee9b5e99a5faac4c5561369f418f71533f61b1c33d7ef14ac940e21c67ebd112528bf3367f0f1de27f2324a38ccd7af7559170bf4f67ea9788f70d33689fb4d2eb121e26c9f99af44f512a91eea563c644fccf7b8c32accf5d89f3e4559873f638952241173378b3d7e30cc70f2bb098a4d7e4fc9fcbd86f70f99c88ca0ac34ed1709f3e97f2f9f8bf99b4d6248c9799ebb4fc92a6e5165ef70d34989b2fccf5486f112bf5592f4fccd7a232c319e8b2166199e5165ebb1364f9765f88b67ccc4f95613e836788ccc4a2cbd86f726244b4d6b0d097a2e66639336990d515ee31d4a2ecc31862fd9e73087618d33dd3ec75484b9e41fc97618ef1fc86aed273f0bf4989527e932949761bdc2661c4839fc35374985f3e53e4dd2f26f1525f334bb4d62d1))))))
(br 86
(br 146
(br 103
(k 7 11 0x89a642e5524d9de2a4bd27e33330a8a82bf3252a274154e64e9335ca4d52122631c4a926d7b0f17a3f8909d55248536af093a8a425487126d7a2f4a93be264dc485373344c9da262a4ef99a4e1a2429f2a4bd8cbdc9a9f2778655453186843aa4bd8c88b9de691df41142f98a94128250abc194e25497a86d461e0e7410e72f15686cfcaf9419fa5e1428f8b99c499533fabe42bb)
(br 61
(k 9 15 0x12742cd308bbc41548bb4de29921e4e67e7ba16ab908d342cab1e442caa9986a2c5195e3193542d16f90e21c5564c5211fcd34c8ab34d62264b11c486a2ed378a544b8ab9f9ee435176988b34d3212e39947270558bb4de29f21e788f186887a4eab156b121a8bbc52a2bc5195f2712786839947278bbc53eb9069bbe76858af28c86b4e5e34c69cfe2a2169d2ac25f4d9084fa66630d9388b1cc4aa1b2f42e1e0d322e7697c8489be4978a6cbda70d78b2443caf28e4864e87a66162ac992c4878b80f253858a58c9e31722e4d53985c3ea64550f135878954d5ee0a577aac19672308a99e4e69990c2c98962132ab9085378c5e8615f3b17e57c5d460c92c67624e87c85330b1212553228caf528791313fbc53f176993f042d453985bde46c72324b839c5d8e246c78a827ec64c9ce4e214318e225c734dcbc3987149c5c9088ad8e821cea30b8790b232242a8b1e17432169344c2ac4f90ac785a33237b848dee9b5790b45c85a2ec72630d25e85bdc42c3c1e51e42d8e42d174bce642c8ca1b2f4bc8451e168bc55a6bd)
(br 82
(k 7 11 0x8ba5e85c8485956788ab908588b169bc62e951561fe2649e2e85be490a5248556ef13e21f4121ef116278c5d2ab92162830b0f169c5c9194669c552a21cb124f171223c9630b7c9532333b0651e6661e4aba188f69c2c2ed4331946265a71790b1c2adde859a64563242d132170f1de69c568224f0b44c8bc56621565d90b6398c879167ba6c47b4e42bd)
(k 9 15 0x4fcc709b5e89b28d632315e162c99f97a4fe46930bf43c90cfcef2b8c73bc639473f58aac2bcbf1a657916c986869916bf2bd7a324ab2c447b4d8e2c4ab31cbd77c2c8b97a172a92f434c5d2622cbd146c718e31c8b5ed05562f4a331cd3588ab2fc6497a5fa2cd30ef4997aaf13648490d0d1669b1e163bc5797e64aa45588aa4d5ebd1de7b97e4d8ab2c546c79194422685ccd154592112315578931de4f8f2ab12644d569d1fc498f12ae2611e37c2c85aac9f99a2c7889faae262c4f124f31869273c62ea3097a2cde4f87d073909e27549abd9244d15286f1126af0f14d5264f838cfd56a3045de29d2bd2655c9d7e28c4f957330a399c8c4f88b1469155a4715143558a91564fc9d471710e4544c8439324fd0e2f214589f3bcbf55c2d8e18e55c849f88f26cf2b1132499274fd56a13c40a978a1c938982a67f238a94351c55a5f211264795f278590d76f91ee5d8d31a66321e23cbf29a7ccbe66bd08b5d8bf0d248aec90b4cc69985863c2c31e16bb17e2fdf27798eb125e4892f26d62bd4390d091869e2f910d97bbc15e9f91552b925e2648b8690b7cafc579a6778f79192143ea62be16514a2994b921e466435397af52617b0b07189a4e8ccfc31cbd489722e4c72f6170f0e25887948890a16c74cbbd5624c3c4c621b2739b4ca9a466995348cd37888518ef58c8d38aa16532322f6662e4bd4990d0e6bd69cbc869e2639155ca8d3e97))))
(br 151
(k 9 16 0x147172269386788b7fa4f1309d2bc8b14e5799e736489d22d7e226ff5dc3e6af91465d9a61a6a5146699ee4e1de7cccc3996b278981a3534d9a73d24e345a6a50f667ad4699525e8bf2ec488bf2ece2737c89b2ecd368d561f290a95780e29329e873f45877a4ca9a86635d81c526bf324bb5193f224a50f7316987abe47b33c2f51633ca55d98c9a8c9549ea9316a27e7c89b2ec7367db66a33deb430f652b4e1e0975d9df610c97b95e5d85a9c49569cc61721049bdc68ccd9e12e5aa7ccf4e8bd7f82ed9ea92669faf44eb4626193211a69f19267aa4459769495ebd538bb0e6f71a6938d324dee570bd4ba465287b93a932ed9f337789f0529629399bbc5a99ea90977b95e29516bd07b25c1d5ee5db3eaa28d4ad10a322d124b83aaed9e33c57af4d11268b87cd5724845387545d729f2a429572d178c6443caf648af3dd7a2bcf76784f9ecf905f97a852a67e33d3b0f1721debd2fcb99f8b94ea5c325124b8c92e59ef709f2f64e48919152c990895789a2af4983dc3c78a42af08c9ed921ed7af717a2f4b99f98c8c88cbc57215277c84f16497e930ef908bd2e52e7cccc7c89faa5e2252a94d61f13458438b949cfc4c88b2bcde43923173333193f22caf49a5c778efaa8912c498a666af90879fa622265cccda2464ef90b3d763e4389df3f2e4bf0f14d5729f27e5cac41548d13e71448f17c8136753b93f273db254627c4a9164fb242564298af45f93e58921243335ea5c2f44ab26422b95e19295789eda70d)
(br 156
(br 138
(k 9 15 0x1fcb39f29f648ab27d7ea322e344ef234689deb1b38bf1bc31a2e8719e7f7caec04aafd574322e9da8d8e324216424aaac64a4e1e2acc90912349555b1c24ca59092abb09555afc192f97fa8e661fe77a2ea31de8b8cf2ac8db38ab235f2bbb199c4b98e11a7cb3d1714a55895468ff58961555f3235d854b24bf25c48e8245d23589172ab237caed2645c5491958643231293d45ca425552a54bfe47671194d58e68893235533b252869fe5597e3bd8e1c592f951cfc4d4f9346862170f0c938a1a2e66aff3be66564a1a94932d48d3252a1262167155aec4f84fd0d56c712ac99089092a5c8909f2ab27e9f38d0c9fa4c9a8ab24e161451a51d3f335f9474ec90a82469f25049f192f923666ff1726488d63c5d468b0e6499292e4c726e63be6461ec34572939d9231cc2353ea311a64a4e2e11a9567abc22e954858e255a20de3da544a8f7216483fe8246a549092ac912abf4996728c99a172112a3fd2938afc4696a64c5d3e42c51bfc50d2631d4631cf71712a0fe4ba55fe63ced62d3)
(k 9 18 0x2c47aafe4ef91233e592295a2514a528a5292a653245593e45ad663210c9192b12fe56095a9aac9aa4c54cd3638ab34da2a518e9a89ed4d2a689ec7f98e1c57ef90f611b35549f254da2cf948154f545a7e6494a6342c1c6b2529eaab08b7ca164fc7abe4a555d0c9f8f52557e2249dbe592931323d5262b6ff3d8c752b4c4d4f5a989d0b538aae86cf90c3c2d535254d13d94a678bb24ca318e5a93164a244a8a71167112ad36388b13ed35a9ec518329fd0b5d88b14ec769a944995e2d576cf90878cc42ecf198a54194f15da95f31708bb4c6497e931deaba9864a2c7f8f18ba8c8bb4d3e1ee57a4c5a89556d928b0e24ab4e1617e2fd2643cef23557530879d9feb108b34dfe9f1ee2fe4e2d6430b4b88b08b85a2e4ad1722f0fa99cc42d9222e9f90a45a557e9325693a2ea321631c589e2953be761e2953be2ed33d8ff21611a957fcad2745c93a2e9991751b1c459468ba4ec91e2bf7c8a89a27ba43531514861e26b2b7ba4c254f795a433367c3432490afd161ed3e0bf4ba1485a76f5638c727c4f9e29708b5f85fbd58e689ee9a27c7f9e2970bf31e6a7a96a7b9f864a7cd1918bf3dd9e15326a7b288e2c919267aa43d9176999e9f0ca2c50a2adea2c54ac753854a4c2894a8b0d15594a2d4a54fa8c5aafc3454af71352958e48d35295a2b15c93b031d6268a14f644d34439562153549cfc31e4225cc7589ee26a58ae455b1d47232427bb3ddf19))
(br 138
(k 9 15 0x45c5585e92aab879cc7f10e6784a9cd562fcc6bb0ab4a9524d4bf1f2c94f8ab68a8c5e92a2f4d11414861e95558ab0c6cf5d864c5cff0911c52a68aad460bd4d85ea45565fc3c5f992a31f291a16778a13c62e28438a352967aec4a8c9234bb4397e1fec95188d0e268a544aa4556c7ba99c3e4d1484aca82909ce1e1e29519f213e4d14d85f92164a547f97ef913ed1518b142c4a5f2872528ba425e9a24a5f277aac7797a1a64211e69689f2cf5d9e4172cf338cf12abf3f9213e429a6621d22c7558f908d949297cb3c3e43fac4c62347c962f149c5c4a84aa42cf3f869234b11e2f9439212c4f93c527235d9353e4d10abb096194c8c908b9b08989d4a13e6531713e63864cc52a549f2ff51cfc9a8f917663a445fa865217f1708d5fb1c9f988439563fcf6c711a254f7173e5e22ac8b9ed0b1929f9090b1f2ff0f97f9ec7f8631ed7ebd1925d972254a0ae57e930f14a8b93bd4626a7cc4c95216b95faac989423be429f1a9173bcbb1e28b87b908713c5f2bf0e24d5175ca7c8b8f97faf49e14643b1c932f4899135c8f942d763fc90bbd8eab0f29f68a2c5f9de0ea3db1c3dca53e2fd3731c4f8ef3dca4f18b935263173bc3d93e58b1cd11a222e6258af5fed30735e90b45c85af4f621e85a2c68cfc4a97a85bbc98a422a495345e3174985192ac72e53e17a68c4c5066e94a544ac859eaf)
(k 9 15 0x18e2ad7667c3c18e5fbc62e10aab28cc933cbf2ed2717e5dbc627310a32fd3d9fa9618e2c97a4a9ecf9938689df2724e7b1eea526a778a90e6ef7bb3c5fa6693be627291627a94a2fdf2116f94389d31cf13d89a954f514d2a84feda55a99ea7b26a2a838aedeaf9176a55587a9cc9d1763e4d139aad9e2fca315e3e61e7ba4c0e6f94fcc627e7b26af9388c92eddeab17e2a55e558ab152c9345461fd77231ee0caf7398fe57873558499c47ca827f282ef5db3e2621c930bd31cd3a98bd31c63b4d3e8903fac5762c49f69a94ba8bb5281e58e1e5776d7abe4398735595e11e691eaf95db3c22caf34d7a1268b12a7f34c89abd7e27c4fb4ccf5a8328f2a763853b1de27b8b8325ee9f0f727516bf1263d952262c92f4e6af21eab098aadf252aec318e6388a54c52a324a52ec1cedaa294aab77b1e17211a25e93e639e22429f2f4d11eec713f3dd8e573c4f6156bd09f2f662bf1ea9f93598b1d124cc7ac842f652f76783d94b210bb49847aed9ea919ed115626b3f4795e1ccaf2ed9e5754abd8987b962122cf9ac3d270cf5a845cc4639a66a52c842958ef15395d16222e7fd2cb1aea7c52b1c67aa452af41ef2333eaa1ee8b28d4ad10876787b1a2cf87cd57319)))))
(br 81
(br 146
(k 9 15 0x2e5ee9f038cd5eec709f31e4e2765f211275c9474ed8e7792f908102b19db1c589729f9f887152932ac5c8789d552c30c730cfa5881fcfd2b5ca7d2e17e9d2c43eae42fdee13eb92ae7ea90bf7b84ecfab110a3eaa67ec73be461debb0789f53ec32761ec91a7caf93ec33e8cac712b548792a48163ae54b1925e9188f1192fd86b918658aae7e2bec317e152bf7bcee422c494956bb778931de91aac55b24939619fb0c4fc9f98d42264fa3c52a49c78a4ec32ad3abf7cc4c27e666984a952ab15269b0c4a8c94b5522c5a69f958c91a62c4953fb0c1f58658a7c54869b0d42bf7c8f92421520eabf50bc5f263b0c909f2214c75f8c757aacaf85fbe68e9f938930c74a941909f231c63a54a966aac142d37c98e1727f54b0c256b93fa7c5c92a7c98e1565cc645c858aad9b6154c8e7e0a12c556bb31ddf150a955891aa53e274919949da467d588f90f225e873eac5762aca916255a7455a559225449cf1959369d0e27b9a64e84daa26513b57e7e97b4cfab11f2288ea4a89725ef13eaa5860554566278a5434e5e559864fa460d227cfaf17ca743c5234f84ede27d61aa57e2c491d44f12469889f0ea3eb0de2bf5cc3431cb9b0858b1dea25e992ac69a4c9f5f8f1918a12e45c992691922fd729f152408bb31cd34290d2e469b1c579a6f13eac62a142813c450abc27d2a578f510a57a9c5790d699f562c70c73c532264ab50afc508ca31c9f2063227d7eb93d84292aab07f3bd263bd56a10ca50ac410b27558f127562c904faa4b13e8ca27493ac43a8faa97ab1c52d2707d788f149b4d421e263a643ea7c4aaad5231cf11425593f271424fb4d3abf7c8950f13f8652addebb05898c7b27cfa27d2ac716249d19254a978ae54b17)
(br 151
(k 9 15 0x4a9729f172d10d30a57fa6d2a294cd1264fafc5a94a224a50e3494ab0dea29452ca5a321095294b977887264a51730514b2968869a4ef1177290c62664f357cc4c324b52ee7e296345a7210f53464e69dbd3a324509214c5eab501c59b3f262508d3195a32749afc6894abba28509a24a821c9deabf12a0c62ba554abb1427aad6525c89514ab90d33d9f252b4421535939a73178c5c5c8b93d8b952852bc42d54a16a5f29d93214587d17e1ea896494a5a9634909a97d3a5883d92ebf5a9c43a8a5588789d53f4ce6ab94f814b2d7fad429526bb16a528a55884fd0f339aae5de10eb50b594861992f52d5fe0eb355ccfc2ecb57897323061977217f9e25ca95521eca520a3dd4b2926a4284090a89b0d4af11055889d9a8652c54ab968c64254d12043c4d12fa7d3a4fcd35488d44c91a7ea911a9d4c868a7e995d84c53f319273dafc24e69a557e9f5a881345192a40ab4d938758c9de9f16a2744ea7de3355c89b1129d13645c9f44a345493a46854c84f14aafc6992310289438951c5234f827e4f311a64dc8493bc4f6b56484f89f93a74989a290cfc1d49d254b5908a978b4c4fd524a8ee1a6894f81f5a69f242688d1485533f2fbdd86274a4a433f0f76187b9a6c34296a9714e5c85cc9c29e7f1934cd19d9ec3d4fa1dcd14e87b9a6c34296a5f3e5630d)
(br 139
(k 8 15 0xc78c945689132345425444a32af638909e2955f8951e28921a715a85f19aaf0f14aafda220cb51e268a326512a40aad727b242788528a5a256b219e8b52fc52b1c2ecbf558bb2fdfe2fde22358e95988c72a4b51fe5d85f63a9632194ab2ec4e9564c8f646afc3d86511a955585f52b1da21f49d25493a964c67e6512aab07fd2e32a55cd944e896b452a579522554a2541552a57a25920ae2148d38a245487146893429313453a5f05f2b91549d3f34d26955f8988f6955a90545482a7478a544e8e23dad43c4d1466965aa95729f1312464082fa0c918f6a763994909520f6c7829f4638caa58c93f4c4578651f5a7158686513a32c1432c54a55c93518e5ca94968d332c55a2b114a31c85296621765fcc43fcab5d97e64cf52a25458c561a2bc46852abda638b1c4a4a5bc52abf11a428ab4aaeda2f9)
(k 9 13 0xc32c47a9355ca7ca4972c72767f8ff49e461ff3f48deb2107f976f9998ff1873b9089f9f33b1729895f9fb0c989f2ff958b10c744a7e2fcf61c432b44b9588bf17f5f7caac7c8bf162f720a3e8f95fa768e9f13f9d8b578882d7d4717eada7f3b4487f2fcf627485255f2c393c3493a7e14b4110593b0ebe2d45296a6321b0518e86b0c8294aab262295313195733a38c32a4a6a622e54ad122ca6a6217caf52b1c639722a45cb44c7588a9172d114ec761cfe76049afcab4e9722ac9f2056a30cbb31cb952d344593f548ab2629fac45ca958f3b7f93f27e9aae4aba7eff0a53e8893d4ff648853fc9d5f8a52c5355ca7c788a54d572d11ee2955e5f8a52e4a79f83e972bb27ea77fb1c2c58e162655c96aef91c64b1a7e9998625263b4c2d5166998c335a28689f11abf45aae8e2fc34e5663d3c30da631c5cac6322ac29d0a29c952e4fec3afcfe7625ad12c6ef0c78c8cd6886193f612c431e333b5c9eb3f9182d6428b0d390a54908b94fe82a93e44667e46552b10ce9fa5a2c5a6c72c61354a95296d26ae0a9b0ae452552f514e4f8b92c5de54c667f231de14a649737533846afcb52e5163d4bf11a4fad4b169ccdff15))))
(br 76
(br 146
(br 95
(k 9 14 0x22c4b47d85b1c85aec3dc3c19e78a2c67aee2e1567b0a978956cf87838b1c7bcc45dbe61631cab07f31e2e878c785a2c45d0b3690b7caecc7430bb2ac9b6789b27c26e62ab33e1a3dcbd0da4ab1c22cbb32c34438c65da5e17331297b84c616f763838a66c719a31d2b1ee16f75590d18f2d5dc8c90894d34cf1e20f68ba9c84bd878711430f0f9318f91b4e2bb2bc958a1254f67f8b8bb12e5d8ab271fc579769b868868f7509fc50a2c0ca6d8b916af1f25e8319961a9710d3e4ca3e656bb85a4c284fe42c712852e21695578a92167ca851610b50a04678b13f90e45d269522c7c99ea95d87b21a549f26710b4a952af0934a952bb1ee3dd0b3d93f7ca2d57130b14387d8b9174f84e98f0b18e78c5e624bd131219791e63c2d2e2549f07d8b89585b1c45c98c2d8ebd3d92f2629789d0fac793c2c2c445926714e8871f58e28498a5418c931eec27d78c5df2d3)
(k 9 12 0x4d92e12eab5489b1dea10a98bbd4898a13c4ab8b8f526c90aae169557b343d83dcfd160e67b8789b3d466a844993e67848d370d242ef3d9f55ec91562aea66989b9189f256ab09b255573348e1a07b2952b538784aaac2c4959e8b132a0c2bcfa4a8a51219ebe54ed38b82bcb13e92ad30a595aac26252a55569b85b1c5794e25c8bb1c85d843bd5e933e8c942c77cf445cad2a13e8b0831958f6138882a7c909621ee909cec20f7170f7b0a430b639f42bdf252a55a61ef230af32c2c33e662be4e7bc3469a165284a8e232d4452c859f0f4daf434e5e91869a8471121779943c5527c9de90cf6261f4652462a65e67cac4bdf29199e9b868b10654392e52cbc3489aa54bd2a6a62865ecf878699f43f9a6a10a533dde3e5a66506540a42588b10cb214a85299e7c9fcd350cf425ea1528951627124ea17c84abc43fa859f2b13128655aa7212c52a548a9157277cbd62e0c7529f411ed37ca84484fa47852bbc69be542650a53e831d4b214a8a548c51642f950cac50a461e46512313e8aa17c837a04c752a6c4c52a548b17cbd616bb))
(k 9 15 0x7325cc933c9e9a286821b2187a9cce10d879eea73987d224d14baf438962bf05fc35022630d5e8bd2fd2a6887aa04bd17a66a54d1858d154abc21abd2941957af91214357a2f5f2679ce1e4150d2d4688cf86af5ee24268c8c67c3d0b12699853c9d3391c355e9b085a253e42d0d43d362630d0bd4369b0f27c1c61e4ce1acf5a84a9427a9a30f14254c5c54c348ba4268a1b0b2171357826af19fc5d0d03c52a509ea1ea4793acd82cfe87211e2509522b2b69eb214b68649c3c94a162da7ac861b3327e436663e50d87c4d7e8b242988486628903ca964248662951054f894c9d5e44d2ed15e8908bd2569b0f1315e92aaf2627a8f53da7d6a15b4bb444bbd4515f212b3190c2c2b6d13d642256520c254a5450952f57cc3c4a542448fa152d116b31389293c52b1712968a6a8b8549a2f19fa62515357cc4d7ed31292532b26c94afc25aff7cac4959365a87fc8ccf5fc8424f233e56244de33d117788bf42e43314a82965298c5cef0631c68a89a1e85be4858a569936779162172b19ebf4a86334c22e8a7fc2e63215087795238a4c7cb4c33ca631843be5a70f1f30b26a9484abc65b13069a5e4248647056891328a48ccc2d4e2589357884dad4951f64244da37514e4c52a68865344e293893778b6a1c3450e8d12343ad5533f26e2a6420fad12626585abe1abb))
(br 97
(k 8 13 0x4e9630d4d51914a296422944eac5f20bf4293ab18685fc8458a262fe16f90b198cbabd1622f53b0d4b84f9f2a121a82ae42761a7cac44b562232714eaf4e72704d54e1572b85a5c0fd622c4a5af9fd2a454a50864d897d252b85a5c25d15589cd7b0f01de7eb17c895887bd4e2a10e21c47f968aab14a92b25ab12324b4f94fd561e5627126d7abb12a4153a11938a9c464f29f5e9055c919255214154a065488ff3f0711fd2a2f4f948cb4329547923290a1e93a7562c71154a89f3e53a10b1b64e8aa7d7a27c951394aa454a0b29ac841b57e48493afe1627f612fe26f90798aa7d42d3)
(br 105
(k 7 10 0x10b7c92aa122a42df2a90f950afc9490e42d1528e85be43e6168aa857e9f13e12143aa616a50f943854a4c85a5e7b57b243e552215152a5260f6af1f2a92965e122af1218a8717caa47ba96161e4a912b3112d3dd2785a449fa6242df25850b8a9c53ebd)
(br 73
(k 8 11 0x45c3e53abf2e4589523e53abd1720afbc563175f9fc29552152ab6497209d589730d10b8aa557e217152944293a1b4a55496c8a915589cd7b0f17e5c93f242a55e84ad52b910a66952bd67bdc4a9f25e99a548951fc9ea327aaa67e254cd2e42e5024a9fc9ea327aaa62e204a922ab117a54b248c8658bb35deaf0a12a4bd36877d04b10a9349631717a15f215494222eaf58c2e2a1e2950eaa110e154855589fa5a658bac4584a926ce258af5f212a2ea844aaa59ebb)
(k 9 15 0x45c2ed6226c655ec2ccf21a878874145d8feb18ba1621f3517a58c5c45d62ef17b0b32a7a45c85a2e52a2b4715e63cec2c62e176b13dd564fcfe3233ca927c2c5771713ec77aa0c504b1545522edde19b174bc4b94ab18c82fd7a52962c7162bb8585497e2a57a8b156af2168bb1c5e95667aee42156970cd5e9567b0f59ca961f5314a678a14f8b1324c72f4639ee9f33d36142cf5d90b19e87a2caf2167c88aa0562bb5585ebdc3e55252b1c6497aab050afd9e45d5632467afd3e8789f6389f232cf7ba2cc62f47ba2eb10f958a1c1c49b5e9ec7ba7c5db3ce617a5d98e13e58b1e4f1722f0f1ee638639ee9f9f8cd4862a2e4bd5299f1915e1f254aac548ab7cac5762c49f63bd5074307aaa48aac58e1eebd31d365d8f917a2f4c752c65154f89f17a9b13e7caa45dbbc5c8788a2bf1ee9b2ed530d0cd1f44fa6d5227d720ba4fa2c388714dbdd7a2a57719678bd17a54ac49f0afafbe4588a9a9c3c5e8852f5624fc647b97e17e8558c35561521f2872ad62bb2322ae56b9054c55562bc9758afc5f9622ad2a13ab12acaf7cb2458a422e4b13182be92b14862a0cb21528b17c89d1e52124ebf98af61733052c5d726488ca2e8b5e86497a7b57837aa485b257e21b3f232b9678a942c858f943ac42e86f1a552cf5d833aec4a8daaf0bd2e52e3bc58a16a9578589c45ec2ca914258bbd762ec54b3438af4456325493f77b24649155ec2d165d1622f6c249c93c2c4a8daa95fc3427e9a9b4a95f854519504b1a3cfd7a7799e2f4bf85bdd5713))))))))))
(br 133
(br 91
(br 105
(br 134
(k 8 13 0x4445691a45d1132a4a5342fe72895a817d7a1453a56afcb142cc4929113465e27497aa62620c3290a7d58be44f89d5f8a92749197acc4e94b5683cab492a7497ad66251444e9656d52b50774eab70544897aa48ca0a9d59c8441672516222449d0eeb10b1aaab48887913b05909a289a6856b448ba7c155224e92f13e4eafd0a5aaf66211348a22a907944d2238a743c97e274ca1234b9289f44d2f42af43e8773450a8bac5f327112226891e55a1534b9088d16a9f1261e53ead23246642a9388ab27c8caaa27cf2ad0979a632a96884acfa5489c9f5a20793ed34ee9307d1e66e1e5378ba7d6315)
(br 104
(k 8 14 0x1d5faa12944ca0c97915588851427f5fa4c4554a09f2f2fd328b08b13d323e5155089cc5c8b528aece51128442a6566871317e84c4be9f8a8a12cd0e2be2627c6d24af92cca690e0fb17499174fc55627314a2964a284a95f890a5f312424557e82cac908f94850f4b45ec565e284a95f8a582c96c2494968f98782ecec7521c1e662bd8acbc2146d5088b4c952bf9ba3c43ca5928af24b1fa59150bea511e549424c88f22c8752c96421669912792a960a2964b6ae93c7e26ab09927298c7c264a5a866b137e88fd353108344d1654a964215a0a28550cc4a5a6f390bf9bd3410a50a1c54a3c9e2f53e15a52cdd1345cbe2aff)
(br 89
(k 8 13 0x7e8d6872629910e9121e2b57e8b0872c54a454fd509fc2453e4c8a1438a12b62622e851094550aa124456a656216254933253d42652f8989126562ad24289a5ea1a29cc52848c1452c863e1432548448c161eab232296421eaa5978294caaacc4aa8b152c642fbd67217ea14c5fa2631f266abcbe26284adc848290f58dbca4a667e8a5908508e2f90bf3894258d244cc868b4b0b12866617ea17ea141c57e296421952b58ce444cee14b2145aa64a9d)
(k 9 14 0x44a748ca4aad45448a949789d5fcc42253249416a4f44d13314e8388f331224b091944dff155688308f929f489226ad52c840a136afcb1a6932294898289913221542bf132b14166a14b1f1fe2ae8f11e7fa969b1913331079568ad2951e2b44ccc482a953b25908508a192c544bd255095b31232928ad226629d8ba7c89a22246327a847d3d2b2423fd6248513193d54a3d48bc943d65e58a27371199a91990a3c276a59f4a58c9eaff0f54492550aae2aa928251622516424448fc869a227215285fd55138a87109184a4289041d364288a941fe7d9092113e7d38c563208f3c922ad1c45155223cfa24c852ac8f56c5423cfa23d5aa5929394444f92147892a757e711fa16b09455279794d0cb39909271354aca2fd4462604f459949f08549cd69d5fa243fc8f2bc5d24e79978499951924a79908479fe5145e2605145bfc3c90a8f5fab662bd2429792b4d52f898a286d55af43f52f329279aa749789989a145597a8b90ea50aa9b5320b14be4e85a69551fe777ea86622c44f9612151e5faf44865a5fa74565620dea909bc5d3eb1162993985e90ea929499478710872c8e2b0c843b97e328772fd33b4a6e96ac53a7d1612c44f89f53cee1952b9ba14e621ca5478bf1dc3ba1ca58931fcda57c5d3a2434f55a864a11e50a641432f8a847cbe4a87047cdd2554823ce23bc9d254eafdeaf9))))
(br 93
(k 9 15 0x2a4a6bbc56a627a89b285deb54142d436a85de0daa1688b55e85abbcbd0faa91062c536d111a2a56aad15244d0568a841b5de2c4ad126a1689962a20c45906ef262bd52cdc58a263a8ad4c458bd56a22a6f162a989091758abe662c6de838c8bd12d83a2ad1828d12f4368b1549052d57a415a3159b856962ef2f468a0a2bca958877abc8bb0c542c69250d2b485de2c5eaf987a3c549a22c47797aa529a83aa5063e4d10bd8c9a27908b7aa0e1e17a2c5de9b2a4f51de54ab56a4b49d93212641c869aef10696aa49b9153cb4542ff24222aad3c883ccd15588a9133439620a23bccc8322aef3ca6c83a656a41e0b0d15a48890bbd423bd4317a53da277c946897a870999696b2103cc9d7a3455e7f8d12854b77c4ccd98832a44222915e911549c41747549d22d111a3fd0f459134891123c771de87a2cf2ad242898af48552106af1e49168a862a3d444d7a0f32177ab44b626a1529314352526292a1c5095b2115e779ff1310f2349968b35f2ab)
(br 135
(k 9 15 0xb91252b5562fcab5caf424d72ef17a4b5111a30548556418b93bcf5499210b9958b9336327aaa45c921334bf24c90aac48556838caf466bbe9a8919a243250e72bb195e1eb171572b25666ae5262e5863fcad26c4489156aac3c895a4556b95e857a848ca829101e59a7395a6c2e656c36883459a47ccc1e57293079a5a42ab7785495a68cdc20e4268bfc48a32449ea2fd2156848af4ad68aac17abf569174acef558872fd5217e82aada2b945c545e9a27785c9a21dd525b15a5c8f23460a90a2c4957a495a266ccd560cd6888299ad157916ab419251065caa42e67608ad25728b82b4586a507d8a94aaa817e58d247149cacef568ff19a5e9ccc312d529154d6965f839cad9aab688cd20c732aa4552d7f8bf4e83fafc38cbd1e9310ec30a92757e24471122d166aadeaf92aa568fd508669328316282a85a2132d1162828b1414e691162489424154a7f07348882a94a13fcb45694a20aa5265a28b32887294cd0bf569ea50a1482838c64a9bd496b459a911325095225ad141522075689ea3d65a91669cc90a0a2647aaa438ab57e294a95644953252c8454afca1c15a28b5592519aab0fe9289aa932538afc5fa84122ab92a940febf4154217ea192bf53a07596a12912744e891295065648a94ab112d2769305509fc2950e1c49114ad182a2d72b3)
(br 87
(k 8 13 0xb50ef264ee334eac91a2778752d69a2d4c94c88912566a42c95e9212f50d3460a7319a588d18297a2f4ca2c50586a0c3a99a23c655e83aa7c89af4a5c5d723bd17468b91ea44935435729f10d2e60ebd1159b883c9e1a20f2d49ca4c5572d18288ba4ef515a3ec942f4ef4495b311525e9de8f15a9d0ef25e8988966af6622f5178a9153d492af5f33722644d220ea4c97b31456420b28d1b47d58c35929322e7791568877ae5314650d3469a434b92844cb464a4b4a14950d0b598a2a1954b1917a20d4ad19088b08cd0d12bd24e8a92752b460a3d446ae44594a4cb459a444a11de3b877d862ab914a55e2b190ef2f6624c64222cef8a85ecc5fa2f4a949e22891224c925455422c31520a174fd8a9d51224496a668b20c26677199414b6228952b4626ab)
(k 9 14 0x19a9f115295732f3fc2e62a52bbc295de7fa0c61838a23378c95a41c890a254b0e1ab509f4bcff3bd12136711fe106bd4fa24ad8a856a1aef21a5692f92af5f24349b8a5c4d2186bbd66c910629ade15253898f922ad11072122a90c352b1a2345317c87cab4b922ad17ec4dfeab1214461a494652b4d12562757a9ba2e7f9c4b926ea2aaa30d6a264ab4186713cfd28f11898cd5ca266223c449522a4a22b66268c342f662688d186bfc225522244356aac4688d5584454128af50d568750ea5123552b98a8bd24a464e29d3fc455fed1155929070d04f3353a56952b98389909baaa654c91154c344947124a68a649e8b83893c679baac908a2928654b492d551938a7566bf172868f99b84962eb13359221b078282762e4cbe4495422c51e2c61a5cb442e53abd5f90d3244eafc5ca1a295a305618d111368cdc5e93768c1482889d1456c369620abd20a9f9bb244f9a22d57a434d182a6c9b89f4356a16a9f3a84fc3441d3ed182b0c68889af4d18faace727)))))
(br 131
(br 93
(k 9 13 0x2347986cbc0ce8d1e61aff2bc25e79638af15f2f86c9c31ca10b986a5e5e5785ec4c4bac51e3fc285fed131c4b9063c89729699a0d630d8ac642a55a7a9175c9fe4c44ba472f1334b0e247899a46675450619d2ab186ad4509a22728f5c8d12964b91eb9978a12e4d1149509732b052943495cc95fa11eb924a11f415cb1ca0b44578afa8c364f0507b2be961728698ec618e639389726c3c88caab0d33a1e6613189a56ff1a23464a98b1c31e620c6c792a221668322e19d6645a1c98a8aa88d10ca7aac6aa6386ccc25e638698f274c857a64479fe4942a8f2710fe95638999e4af86ac47fa843e5fe2cc8b2561aad20a22a812562e2b61a689255447963ae526bf099598a1548a17c85aaa4bd13225cbf588b18b843afd5220a83162bf688975ed851e3d40c69946a548caf4418e2162712652a12a9950be5fe495491623887fc8d2a8d1620e2b1a48b14aa5c49488a54d14c892a4c8d0b33da5562bf638b796f58afc296a14bcafa4acc2fc9720a955890552b1c498b35092a9795e418b15fc5c4983fafd2ad10b3344a94984bb1cd1589c44a895549863445f92e9558a3d732d)
(br 97
(k 9 14 0x7123c86ad42f65e86c6408f8aa4aa12e656525192e57a2c242a748abfcb9688d10bd42c661abf1254b5194e8b55c861232812c4b95e92d3fc98a4a889fe5cafe5627c17b2d58a3cff7c8918b98c9192d6232f12f3fe4623d2f8cac44650abf86a5c255525a8325f268a3d6227c545630d3460a4149894192be4bd13e5e850ac49889f57e4abf7cd141524a97b2d2830595ae42752a2752358847a74675f858d460b0d4bc9c5096a5e81ce4a42a85f225c9f286a3a66bf093afce2bd25a4b493c957e8cb443465a2fd2349e6225d230e2bf92be53a25c4bc14b508b5faf42fe4a82b457249c3a854ccd6b1925e1bc9f93c1417f5153d499982c6732782a161af71727b88f588759188caa4bd25ab9172790a9388a49667196a5443525389158c8951ea4a9c65ab14b8713dc38a547b92ab3057ce26f498954b892a5a8ad7d1eb16482927d3454a1bd6609537a4c9758a1425c4a9bd6624c975889cae53e711392822c6736f958589bc58a5e5e15158c3452b4495a72b993a3e0ac7)
(br 89
(k 9 14 0x2f4458bf4ebf44e89f2c5732d12d899394b59a2845ac345a942b921aad0d14e8bd5c868a75332da5abc6489d2e44ec365e1732d2753e10ea8c349d5f89921ab525c6f21a1a30d4384ba744ac3526bf458bf19224d7ead16a6483795531c357e9957ccc5c962040cbef6254819ca467b2154a1c496b453209d5cc1496ac49687182a652e06538a744b8934e8969ed2ab11396892b10a4e9174b98911065b48812a27d22eab259982c4fb25254d196a657e2a28526458ab45696248898afd33250bf998919c8bf24afda89254c65a7122a45e72a883892e5a9564b1c1333aa750d68972495238284e91986af4968ca2c49f82ae52e4144eb442c49f92a0ab95088caf50d2e56a227194741c5264c92ac726698905256730d6489cc742f4a192d14495f224a9892568a66d22620e34b92be4a3896a4a99a5d252b2591d27299c64499622d53331a9a74989554666695c3458892a1438a743090a954987125499a97254cb1d7ef7)
(br 77
(k 9 13 0x4b5ea57be441466aa42b53a959393349c99a4eb17c824695568ad2726724a9d58c9c4a96a11e31a5d63338684e91f2504ccc4f222a6358a0b0d57b2452495496660e2a115325255ee2bc2be4a54d1e24d3b2728a4a89d9888f2764af77c84c84aac4872724a938b149bdc8ca4a116b54289192a92abc8b4ccce1abf0bf4161a0bf58a4d3a21a8ca22b51fe4790e23d0d4fafd164144349d93a0c96c8c4ea1a5f8b14790d525314b5ff334b847d24256628c85899a97262c94143291ebf92d4c6496a4a9192d5621f4930c6991ed7e82c355e28b232d48c89d0e34592afc4656a49c8cccd7f0d7baf41ee4ac8d5a48c6692abd4b891abe0a25448cb49984c93f25668994aaa424705a484cc8e4aaf12352cf212791cc52aad64892a14459c4478632f4f60fb2525532af0ea319491c41f4c7255e81c4c725255324942c699cb4c6714faa57ec7)
(k 9 14 0x3f9054b886c15eeb10a10ff059384561a7915a52ac5054b86310d8c9427510d296d138c15eeb912a58a0a45886b25ee2247d2b47b8f258ae52ebd13aa9a1a4352e24b532748f24e9cc360a21a1eea72322b1921a52493d4d175e9156891f055c820d1f17056c95f24c4a5c957b532c29c8994894b3de6223d630d64abc12b39589022a2b1868b1434bd345721622554236cad3a13a56ae4f93445455a4ec34de28486ab48a95ab94589d20ab90fa568ad5caf426227e4a7aa764ef90f215a5cd44409629d93892ab4b999c352e2e4409054e939415729515a28a4acc49188ba5c953af91622153a1674ae4a9d5cb44928ad0c6b127e4e19666254ad416570d0ad434aa272216670d3e83e8e3252b68a2825895a7f27256a2c975caf5ee3450d07b5c93386a2c254ca3d9230f627683277c9330cb3949da24cca5a0b275ed4c17b059c8589a28f204b98a861456664b515a5c5d5ebf1a23e8e2455722e4959184e925294f2b90bd328e2b14b9251ee712545452aa92bc428afa96919f64a1f4e222a7f23d174aac5920e29f11e3ea460de7d23e4a0793f8de7d0de8f3893922a9ca3493a5a8a8a59c9bd2ab11253e9394951549d234aabc9687ece6569386f978794f95e1fc3f8de9d12da4a729f3885064e5b13a6f47ae60a2629504b989c4688999287f2652aaf1ea215a210ad113a429944cca60f661919f64a20ad146496bd4a9a663dd274ccda17b7791c95153889d1846d214186728a8da49d15219fc2a927454da429ed2ab112e1e64e15f438a94b415fa12a308fe4ece44965a82c9d15479052347925c25a8aaf4feb10d10a6bd92a0a9d38ae57ec7)))))
(br 126
(br 152
(br 105
(k 8 14 0xc32ecab14a2149523d2b2b57e9f0855092a23d4a032bfe26a11fe55a55762544c99421d429d5fbe40bf3295b374c94a1064490a32a653a55acc09513e43a15fe21443c551ea12757e284ad039a849523e6e44dfe995d827d0a4bcca9908525e654ca75660f74b0b339913130ff5da5556d10990ceab4a8b310a47cf6ab4e85f10e18532955283c9ee4aa9427dee19d2aab2ba29525a59257b9255f8614aa655ac708f5d88f8a8b32b42b4ab3c94c2563e7ba5832a643291e890851c64a9d1fe4e98e47a5422dfe25c9f14b8f9ed8e24a5147ab57e17f373fc8f8ad7f97e5317e8f9ec2b4e64443bbfc5fd1d128f8985113a4950ad10e222c9327d1234489b48d45688724cca116ad27dfe12a9f13ead6398431eaa16657994ada2c465ebd)
(k 9 15 0x2ecc708f4aaf45292a5eae45c94b334b904ccdda25cbdd6625c7c9a3273dd862269905f4bccd44d32d11fe264ffa58b3346272d5da844b8ff5d98e1865d98f2d19e4e2e4bb15e25a2be4e955db445688f99d434ab1eb20537fa2c972ec4495a1ff434a8891ec7fd0cf2c7a585ea3c5e972ff08f5ea5c5c9a223d7b2717a68abc7c97a132af68aee2627c50abc578a609b4ab1cce31caf0a15799da337668af0cec32e44492a56b1deeab14d7b8b95d9863fd320a0c4cf6f70ce49cf6bb558a12e44e9355ca5c2b461a86a19abdd3e1767ba645084aa84cd1251ec9b99d42857baac6193e4ca6608528a4c9f0ceab0ca997ba75660f749cceab092bdd2738a742874512f257b84e957250993293a97a58ab5d8bb11e4ea4cc30752555eab93a8445852d5332a652e5784ed2d66558ff2ad76ad7c85c88f55827a648f19e6e455fe8b0931fec35097222c9b1252153ab34cbdc4e81952659cdd3215d2799a8accd2755abc509721848d2855625493aac17cb332cdc89916ff4caeda22b456bfc9d2e4278a4aba4f1a2569725322a8f156679b9fe3fc9d2e48f4bccc5c93a55c9c4c8a9a4d1e4e9720ba7922556af5e8991323887156aac555761c4892b456913435598c26e6524e42a75a2274e22566d15f151ed2a234bd2bc9d5ca4c1d52a0c29510a9d5584950ad12b421c899b8a9be64a10b3768994aaa96954cacd8ebf))
(br 146
(br 124
(k 7 11 0x18e03fa5a747b95a31d7b555f89d6983895a9734caf2fd93611a62bd925f8d30c248aac55afd2a56d042acd315aaf89855d2c55b4c55bdd8609947b4c2be26ab5d87b9a630c934e9f415eab1a68f3a8579ee699d45d4ed157ea10578995da3cc70997ba9693a757e264bf2f448942264bd57a3cc7047a640cb694caccaa48a75a615a2fd3a2ed2a551a6579764e95b591a62ecafa99590cf4193a4556d1)
(k 9 15 0xc315661aa4408ab488612a691569515caf4968ada0aa22e5860e230ab5a6c70c22a455986952a2b9408b950da42ad2a61887a84ab41572156b91221070f27241c150214fa8ac2950774ad4fa8a0542bb8b810681829a76110f177054095a5cd44558ab3391e34d5b415e882a048288f30d2a56d0430b4d8ea517e324d38b834d8f4117e2fd72a1a48a111e63972bf0955f99a2e6920cecda0aac31d5a50b4da3151a65c8d33dc579ee8110f26cbf61a747b9a6ab13a579eeb9508972acd3173053242acbf34e2e4166a1c8a9649c4328f7559921ef4f82a044e9722e5565e8b982856952ab31d920bb528459ed73050fac94094529443cf6b950d26c254cb921e26ca998e6553e0a649728122e34d0f2fea62e45e9730f34c274a226ac74cafeaa2e4bd17e999684e92c4e9dc87d4c4cb1e0a44c48c142ad0a4b98ebf12e63b35927110217ec34e9565c836afc5ca54cd9584a97ebb12a5fc3c4ab4e2e156cd2e66aa1a88a50c92fe56a90a56393b490654086997e5599cc29509da797e33455c766a156d343e56a11a6438699852a156a11857eada089d1ee991724893731d33051414889bd459aa11594c8996387524c9f2f4548559c90a994eafc244cd19a731594757e82a2e1e17e992758eab1422ad3a2ad220bfa4a5e9d54c97cdc438e642a72c74cb4da2b3))
(br 137
(k 8 15 0xd3212ab20a69956c31a65588115eab3baec2747baace2bf04eafc5fa5f2b59869aac8aabc69b0c95aec95a2a9aafdf2454105f2ab0827b9a6578f7429053eacc045cd556f92ccee23cff22cd395b0c7c88123cab3b8a54542ada6f995aec30cab5492a156a98a9157c87baad66bfa4a8488a8222a7caad762541cd32b328288a2abd698ab08f5eb4c5ec54445415e9322653a3dd56b328249e2a176ab9abe57e1a655cd51512e5784b9173555be44592f054a2cdf373988f97e8b25d56b364ab44455620b2b11196af52e11f2d5254a414a18a8a12ad051ed66b909aabd562ac2757e49d57357c87f986a107fa2d4257afc50b4c47441516b9a487749e82ab8a89aa2a4d533371322153abf2ac4b5324b55f051354e92d10a88cdd3255b4d66d1)
(k 9 16 0x1f42f4bf3e55659c241a68182a947ba0a1029b956b366822d561c53ab30ea34e2af95f82ad9a84afc7ca1247b0ca8a8284aed2a1f21568559bdc3dd670530c84915294b382aec8ea6a1a65dbe68a18cc334c2829bbdd56b34288b9564cc252a12a2ad670f82869a3e2abfa4a842cd8e222bd31da65042cd2e558b3639770f2828ab4d2a43cc734c698ab7c85266b0f59b25ee1161f2bb31aac4b88b8a89b9fc8aa2c9baa6972923feaaa0aedf29317a4462ad328a2a2c76493515749508aba08bd2649d116ab132c7aaacd7ead0935f8bf558d3266499a631cf6bf19aaba690509330d1e63afc33622ab0bf4f956d38a83dc9569af466aec43d9aab1424e84599b0f0754c88b1ed2a46aed56bf7c8f73344c956638854eafd0559b443dd661ee8f558f79688a99a7ba4c142cd498f6b314d4565ec32227b91525c9c9ed9aab8784ba4cc30933dd34689429c899a2e23155f8a2acc5e9661167ba06c339186599ee22a4baacc30ab284f6b38788d2048aa84b321ea55dd260ab91862f5a62fd055990217ef9096acc69cbd05618224f92be86ab12ec303b90e33aae1eb334d7f495088894b26af944556c73244e5f2bf088aad8e649352845598f115facc444f22f488942b35f92ad35687326a5295f4321e458bd5792e7b20ac321e43cc78281ce0b0f3dacd722fcab17ed317e5e85647b4aa0a7315e5649563d0d562f45093ebf69a2431d7e03cab6b2c72fc9c8af9ab35562acbf61be40eb5931c45b355608b558ab4ec3c1951d4cb1d7e82811642b1d324eafd0569acda31f))))
(br 86
(br 105
(br 151
(k 9 14 0x4ca3eff05dac4c70d11e49cad17095a5d92133234542fa2abb49aa412b15262991fea55d8ff2750d262584ff90a657e8b24623cf624e2ad1051222792f87fc547b5f8446565f22a21a6342afd2612a734344c5263dc5d5e2233726218e4e516230d0c6ff4b8630a28b10d31c9c556b6988790f3558ac451ebd1354362a2750d9389d22a9887958c352e24b2110d4de2b176488b9ed6a22a88cdc68a228f2423247998a32ff079589a290a221e6630d5ea7c88817a4c9633584a2a4fa22739b8d14843dac4215a29f4e888a449713a4892eb1116c92228c9925aa7e1ab31314c8bd1669908ac94ae55cdea5458ad98c254824457b15149254dea54789924a4c50d496be4c4a52c69248531243254c9bc998b1162a5a4890cc5254c98d2e42490c352515c6494a324a55985fc9d2e235271851f490a52369292abcaa9274aa3e0c293d2d0f48e4a993d92542452c84908a51ec9614a3dc964f4d0a5214c6398f6434ea92c8c93a1253499ac8891327b5fa2f3107d1cc759b8bf22c45a5c7b388bf2c64a4ac553ec7)
(br 136
(k 8 10 0xb10a947afc2ac4f9768f92c84499454b9132431f1ef373991348490c3c7ba429f55937494f748492aaa52a631347af42cd16499154f88d2268b559253dd1ed11625157e27c97908a2af4b51455557b1313eb107b23d7a4993ebf938bd17abf2664c66e9f042a7e6eb37bc3449e624863e13eb12fe5622b2b121a6c7c2f57f3115598a2b7f38842a2aab25c9f1312953ef712e478754553ebf9b89913342a2a9f2668aa5c25d7a4553e4cafc2ce1af713259a2a4b87952c864ac7)
(br 146
(k 9 14 0x45d37263274f89d4345fcdd265f13e162735e864d7c9f2fe1a63a5c2557a589322fc428e6f74facca4aa251d3550642544b12a2a094958c9c5d83e9e51f63c869a2ac931bc9f1ee3f9184f8dec7528af0ee1dcbeab0fa3dd0a9f1594a8acc3d627b84c93e7d908fd6757063a95160ae7f17a4c9dd6647cbf18e6f4b84597c6f25c459324b9dd5625c59bdc25d15294fe4d50d344bd42ac4429164352ebf4f94c2f4d1498af17a9717a23f214c962b33988b17e971662fc6f4bac41bd2ec90aaac57664a4e1a2644cacc4c8f752a2d8e18e599bc22c9790c7c5e98e4aa2a31d4a12a8b12a52a143990a9159c3d566721a17a4ca7d8e099a5b1ca7a6353908254b163d1c27e1b4f8a8b327c27e9f151264fc848f8b322e1e3dd3eab22a09998d2d397b89726642c730886d3c47d4fa088bd246393a992be972109d4f8c75fbdc4e94154d8f0f3b8c917e9508aaad929f15e4f8af5561a47d0f27d56bd12243d2a4c8b14852e2552109929ac53e4855e25c995fb1e4e7b14128321938a8943270ab14327afc842fe4e7ba434d4b8852427bb1d4a2ecbf44cf71425dc842ed2a3253e688855e8bd0e69963c9e6228251184a118e2674f43cee31e4f2118e4ab462a8f)
(k 8 15 0x1152d444ab6455925f1768aa3227d6a71132264c66894a478992684658ea50d2bd324be2d4e26b1232ab315d898a344c4be3da44856388510a7b4f842a7c4650abd2aa43531acb1d2e2434511948cd4379194fa1e855981ed2e465174fb1d4a26e5f17a1dd769325c63a362ab1121459524c53e12f0d2461454b195e84ca247b1313d49a226aaab1214c512465233da7c1336f98a3c8ca42a56383b8f70f08564855dbe329f59bdc3f89945817d3731a148b4f84baf4909ea993385353e5e963191630d1666397a2349310a9f2f4bf31b5890a7c5566227e327ab1c235630d3d92156d150bd9bcc51ebf0c75959223c52c7c648ab5acc64231cff45cf510f47cac8b86723cc245d1b378a88aa34598f60e230d6556b504fc5e621c4b13191ec92a25656248d561a95))))
(br 89
(k 9 14 0x24abb1fc92a230f176529923bc92a22bf99887222994761e8b0992f52e2d4bf4bd7709115446264d4d19789aa4c88af57eaf0c92f5163f8af1fc3fafcd117e2ab114baf5263450ef72a62ab15889092bc97bde8a44c28b2f84ac4589eed1509134dd6a42458ccd0f13ef703d921abc4d5e50cb14be6644def45649cc579212c4f78c8af077a5e6758c65763bd2f297215a8485164855f4b0ce24d1657ccc1952625d3e5554b3dbdd7e2c42fc979be668b044e4b574be42af15597bdd930d12f4845792f3343c38a4250a724ae86f7499333dd3e0ef3343cf758887ac5a29d12a899550e23bd0c675f82c52142593574b89125c58925465226712a90a2c8cc244aa1207358a14ce495514252e45b241548745b4421d2a4e84d22a30d5516bf8782964a8cc3c39bbc4589f42b2419d0a1ec3084d556726745afdeeab09d425624244450e554f69527428697d149598a1a254f94864a47498c9488c24444613dc3eaa995f8555414a99c52a3204c92a7358d56131f0f73d848ac438bdc95338f710a3b8953dcc26715b52cc2a99ee4a1ec958859b9219292a67888428849cd22b114a426aa951215762287a1c3c7bab21237b9864a10faca428b424f788830d2c92a2a90a2c4a9cc45a1e86ef04d22a50cc355459554eafd561ea9512b5117e8b1214cabc4cbdc0c69ac853221290d4d2b43095262995fa4258c944c8a5a64f637837d7c90a62993bcbd92c7)
(br 93
(k 9 16 0x77c8490a1ab510d31e4e18f2552e42bf0b59788f24e4319090c643cc945f92a48516445213ccaea62f4ef2549aa4a22c7942642ab099558993cb1c5aae6870f10f5897e496420f2ab05fc46562fe4a9090d9798e662aa8cc3458af41ec8558bbd269711155a3245c3bcc72f64a889e463ac495878a1b1c63c6477aae42a507fa266750c45a4e84a3c23e2217d25938a1c4e1341558bd22623c5f58ccd218c825e9990a2c3da556a1274b04c97e1a3fc3aaac3296a9990a2c31879484aacacbe12589d2cf69504c94e664e686c75fcc42564e909278992b44c1574192c842ae2650527275f9213d4588ef12695a98bf12b11116848775897e484f343559ff2b87be43fcef5584258e3b9bc28a6c8797e87086cbcc6971fe18d2ebd25e3385c9fe7929a947f94f3feae0eeb12fd1eab998b90b187a344dc8f58a84b50b94a98ebf1574788b87848ac4458e69526e7977831a5487a6e5ca2d7eaba185c91ab11fe5c9372e55f0f26e42562a11162e477438aa91a714a853e866714f3be870958aac3b9092bd2a3fc7f956a121ab945afd2617e77aac55868a2e6e77d0c9b8d1a08d12f6332f89c545f8b19795e1ff314344e57e97d2525087ac4792fd56777c887ae40ce95ce5f24ae124c642ff1fe49931445215457f0d03b96184d0e1e7f8610f6790c6675faad2a1dc9528421a875aa655210e3fcce8d0ff4d90d3fd32792a23c94f3fcceab2bda20af869fe97125879feab5e858a34339bcff14384a4b0f09526284a1d1a1f52f2f12a255564ad430c69292a7b4cafd8f23)
(br 85
(k 9 14 0xb9079a185cc54f9aba7c7ca2a90885456268f22a90864be626ff014c673097e6223c26a9097ede33d0e2abf0be254d13795722eac9ed3f270e689a4645666163354f87922e1a77842ac4588e29524255c8f0c29f99848531504f2f90ce544e29593c959224284d5c3391e162671e509a4c9c4253e19dfe244510f2b147ccd7a970456868b1e4b177877c54458f32522a455df114a921246ef08558a72f922a7a90948515a191548e4a956491522da22a3250851e48ba0aa311286928d143941119495163bd0cf34b23292c844551906791a2b2548919153338f3250f2b94252eb15e87b19c848cebd2742169a7c933121584aa7aa3a5cd0e2a8b5fc3c25e1a24739778f913e4a93445d548f6484a83dc8d3e8514b444f67ca2d7e4844789149eab0d10a4894b190914b8ef529f22149191c944dd0f92a3246499a8b2591c457af71197b8ce099254aa3cc9e4a21a92c9d2b3e53188891272f925c8c88525e4b2111642afc90a4a22477888bbd09879ee9a47c9f9891f3bd257c9cea621c911e48922292be4438f2a51257c888a448d8a94a6723295a4a24af9213154f9ff57998879ef2526e8f9153de4b571224a9111397bc961e7fa3e6711a4a8929e4f6bf9183ba74790ce1f375458689dd3b390a5458a50a5255124fcc44750987a97233c9844849a529233c89f13eb12fcc6851621628d48a1221c9508d31afd17151314551a43d094552a3441564a8aa544961e79a58476467cc3c254f62448d7cc244a91a84c5562464929e47cc7c565094ac3c1e5a21e532ef909ce86c7)
(k 9 13 0x2c6a6525251155890f19998a299425eef9995f0d2127bbfe46bd0e644525919f21ec8752843c5452c3c2665e1e50e0f6737b92b23469330a4a672f3cc8c4392abd4bb1c9090f929214bc9390fa9c94e60e72724ea5b1c348e231cbd4864a978691c52599a5e624ac4592792c3419d2a2c463c864a4950d97ccc58a6e7f98f438a92743c58ce438a425883c9632792a5e730e2909622541e51f210794bac64a43490c965f331fe4858e2c61f437c84fcbc9087727c4cb1e5e7924e43cc725ce225ea1cc642952c646c9077c4d5e3fe1e3dd494cc86abe323dc899ee4aabc3be26588bd7b8bd21aaf97a5d7207f4ac9c23cbd7cc3c2c64e3e43f917158b83fa557a3e5ee9f10d496421239094b49e628a9062613f317babd921925353e5ebdc7ba741328b9ed2a22ab949caaa46f75e93713b2717af77c9fc4e9ee1ef0d3fc97a75f213a751721c53b4d4f87fc24b95ea5c4551e195414552a1d47d0c31712e1ecc3535eabca693910a3fe873328644cf6f79887b0b95ea1a90cbd2e434ff4dc87a6e2765e977c9551f31326f0d1554de6689a86ff02be869794662a0a22b98aa2d7e93)))))
(br 136
(br 71
(k 9 16 0xbb12a255625c832ac57ac317a5d84ba958e0855897a9717a63a966614ab92f5ef19095588a56198e1e461a5d7a0b13dd4ac712e52af6321627caec52b0da24949504a97ab19582bcf29377c54a55cc3c4661a109499dc8aa632b4a8ac8b198a55a212f0d1094ba544aa9443d2a5db458608598c4c42a728aa540f289cc49599a5c869a205598d052d4aaec329414b52a9090d1528989abca7a322c4a568c3c779f225e1a29632f75e87b9b498954579315d9d44b6624ad2d4ba544584bbbdeea510f959df155caac44c55a5656176951ee5dbbc3885595f1344af6620f7a9af444d76879eeef8c844936f71337bc661ab506892b317b925879254342d52a5ecc64e1a2992d48692d98a55761135790abd0eab90ab42aa44cd7a61ad5122c49893199af416b3386831ccd7ac34b850e1f2109330d334a8a992893116c35ccac2ae1e63895ac57643c6195f5593f334595ed18a8bb1a218caf3eac492aa449e1a1c527989270faf792af454d5e5598654d1324dee878a9a4d135da55f2bf0f96396a5b4710e2bf28b135e86397ea90b2246c217e9f38af64a0f752b1c4c57e898a9a95eebd8c8469545fa142250a25c85af8912153e215522327d2246557af41c66244ad61a1254c50a9f0bd2ee4a9922aa91ee6184f9ef2563a95a2d3)
(br 61
(k 9 14 0x4956644b4c2ec5792e3caf61e2c4992f57e1255f9eebd8c84c94b0f68a0434d7a093be57e77aec5fbdd2a122bd1ee2461e3dd0f668f75f8ef2fd7695928ef1de3361e4b5eebd8c8b1264a51323bd2abb23ed32a62f47523466a9445a56822fcb1454a5116959d89292a7912abb14a2ecbf4aa2c52abe870f68aac5e8bd0f777a9632294588f7132bf5e9c64a0bf9da4c8d03ac3eaa2adde43e4a990cd5592569a95a213646c8c589670f0995d9254c5264c566bf10f95a3e4aca6d4c96a1e8ad0cb348e4a2a6a19df2d25a7bacc93c8e62ab4ab1c6397611357af64e8c855562554bd57c9c49eaaf75f9273dcbb24e7bafd6a0c74992e6521493a7213f274be8abd13eb569c34969a2868ab7784b96a5597e9525ad143412b2d4b92d55bbd761268c8ef96a5c2f526bf638bf1565faf45a97e1cd572b1452d453d5ebf91c364e2543aa948c8bf3364abd08fa555652b44528952f45ea95265981ca544b895379b4689162b2734a95d572b0ab2cd2a4e51558bbe1eb9)
(k 9 15 0xbd1cc34cbf5eaac5f94ac717e2f56a2fd8e4545dc24f723e2cd7e6755a542f66630cbd7b98e30c3c8799baf4c7878b12a4bd31da62c4a90931eeb332af45497a4ab1d7e2c4a90793de6e91a1ebd13750e1e1764322cf717a6397e5d99e82334f29555c942fd022cc9f2fd564957a156b324abd3be1e156ef7b8cd4bc59912bf0cd2c56652c3c4d912126bf2ad66574ef52bdd8f1921e698b35f8bf49c5faec22d6652c3c619395997ef717e548b12f53e5054d52b4e6e14a8d1262c566bf12554843acd4ad363b445e9761e58e25e2ae4ec30671e52ebd0ce2acf2c724297aee46166b18c82f4b13c8a926cab2cc9733859af4a945ccc25647275f8c30cebf25e263375fa2c61c9c5992abb5a83cb1cbd2624e55159afca696651662b52624cc272bf68cdd2f59c65ee166b3a7c4b93e224b354afc224b3a2cbc5a89325d622d52f4f89325c5ea7d7f271564f84b9e48d29b195888923519548ab27d6af769c3434c6996a735e8f72fd8e2ecb52fc958675f8968cf2b5daac26e8f99d2d558932ecb35fb1d2a2ccbb09b5e8955d8bb59c3c3e8af32b4c2bc975e85da5cf92cd02bf19a4aaac59891b34bd5f821e6725a87a43435296691aacbf4ab1e4a31c2bcca242ab639212bd2f5dc8c246955dad41453296ab30ce8903c994cf310ce3c8934b95e25577239987c92f5115549abcbb93844aac5ea4c3a92a3296ab37bafe1a18e5d9670f176599334e44e516659b857c9c5351657ccc59bde1a15f232ec9310f42acd8ebf0f215f250aca62c73c9162244c52a791955f379985f99c0f2952266e44e46af93895294246959cd549ba8725878989573e59a9518ea596aac8f95627cbb0cabf25eb39b85988752cdc3b887a15672563b4da299)))
(br 76
(br 146
(br 89
(k 9 16 0x4c4ca9713a514cad317a578774acf56983bd169510286cbe66878af34d0f0d3296afabcee95c4e42c90bd1965a143215789d19c4ecbc868de50d562a2714c4a19b90d97a2c3e97a58531484ca50abe662c5510a9339165855e810955483895516ab0e29d87825b6b3887d97a75a616244ce255cb41c53a4861b050f65444b98ca1c4d26650639b956a17bafc8790f828a15f896a841965ed32fe8a414a11623be5a21e1e9799450897943514c4cabf9b832afd0586aec2ad7e09399afd5e16954e6696afd764b4ab12d4ecbda623aaca5f3725e2c4f69d0671cd3a2fd161cc8b2faae1e0ca9684fd2c41cb6debf25a97b4c196b29888119473b4cdc0f74b297694157f0d7bb443ba564b92164890963610df2b6992d324a9c14979514843ad661f2b20a1ef2d325053a9dc64a6ce234c87aacc926d2a2431f095485929b1624bd0fa8a432b0ce579de978b1162959685d94b053243194ad3908d37b8954855987d84ca4c47bac5212b20db39214612ee62950f74ccbbb084e5a68724c4e4da7b58905152632ee427d0d31ecfa54539486da0ce4e8da0ce3dcb521a99f6b2524a49f32d3dd21a286125abb1d49d989c57e4852d29425b218f8b187aac3990a2448738882abd1f43ceed30ee13ca9116bb3a897a1f6942afda2c7)
(br 93
(k 9 15 0x8312b4c52a689313464e91aac6892724ed1aa898b1c2fb44639a20bed10f6c7989f327484f21ed2326291b1cf918e9b8f6369f291b44cabf12a55868d5449da3694783d94a9511ebd11ef92467cb44cad30713c87d1952e2427d2429552868aac68b1e470f1a22f491b1cf52a258a54d1878d118ea590c144a9315e8e60bf4a8975eac51e244b119a7126290852986c220c959ed62955584b9f45292e919944854a4ba472b26c196422a4e258afd8e2fc34e627ca3c5fb1c91839d4d277c8553d87b66aada32d25a9194a49c87c8ea212b2d1030f0951a6899b65b3112a43d02a58b969095a8c3c44cda4ac3dcc52b2d778779cc6d1372fa4e1746d0f2398f66596cc49b92d0ae37c3ea7236881ce5a2ac66d4e1e7b1166985fd4d17156ef96cc4878ef43c77a1f2b53d56a59092715e97a8b230da5587322e8ad328a484bf55cb5f2a1)
(k 9 13 0x65334c9344648ca12382ac4fa14b053252a2bda2c709597a9d3f8652f52e2f4a1a5f2306132be4970ca3087d368952a9ed8e0c73e9ec18cfa4aaf44b8da31e46655787b9fc8b25d42bf0da1ec54da277c8d5e48d920af91b257a1a232c34879ee17a68d4d5e7b0f740a1b230af938af22ca97bbe57e48d0f0af2a646c90a9a86999b6622f45eaa5f217a344f6af095d8ce268aa646bf63a6c549a222e90a8490a5448eae3db455e142af21f2325d92152335a3231a287a2c8689f4ae4648c95b348b3d889a2df2f70a1994da44df29186d48cf6af5f84ce6291afc4c48fc8d9a3e4668da7b0f7235f9c40f343988a191f3dcf73191833a4c98a429cd0c98c8d4a950ca3d87319c7b334a54d833a947b19a98c8d2a2947b21f332632325a87d0ceed163aac54890a555615e7d2549d1941f4651c6c28f09cd851e1ed3ed15e898af44e646d112e45962f9036b455e0af93be49750890be5528f032ac5f27a8a90b123e5af9389231ee1c4659c88393be5a29d5f8a90af5887112e2b64152c8414c653d9f2b1b089f2a4b1959f4988589eca5b0a56950f63e41b6b67b5880db5b589ed2a1ec3695b14df24b83694c36d6cf6b12a4e2bf049d2a3b9ee47cc4da254770eeab11e3babcf62bc8f27293afdf243c8f52b458ed3)))
(k 9 16 0x4ac11369abc63accbb82d8434e6e11abb17ed37f8bf2ecd31095facd8eb1176167053258e698d38fc8407359cdc51566c912e2cd5e3fd161fe4a96b09485a6bf12a167099b895be4b3a290914a91c85febba4a8418ed3938d310a32afc7796669ad414b48d76f9a28bb3fc2fda62cd77379a89bd247f85dda66f355aa840655d85797e6523da7359b9fe1265d966bf166c916259b4d8e95848b30b364839967453fd6b4b0bb7f89563c8c5087fad4e20bf5abfc256a53cb1d2ad390cc42845da4ebf25643e6e89b4e6a9682cd3a7f87b4c5232cd8ebf12d4e91f4c58e47dfed39093711f90b1e0ad115e6496a3e47cabc8b5f864abc2631724ed157afd262d4508a2a5a93a85f24b52768afda625ad151566f51925a97e3e6662d432552c71f290abe46123638c73455f051211373157b24639231a298c9c91c855ebf4989716398ad47ca62bf07da4a4e2547d90c8d76524bf2d4c917e17eaf2ed6a648d131c3eaee0b213dd670d))
(br 105
(k 8 12 0x3e4ab07cd4cc757836c9d151152eaec7aa62208989f32748b2556951929d08aa555649c1e64ef945586484d1242f912f7c8a9a565d4aa4c2564222a95689f2ab5d91522ad13e4455a20eb277cb0c4550a9f5fa84289f23e44e9a251638f90fa3681f9f4f57cafd3e174f95589dbe43d52aab64aa4285f2909395a527688954847ca449393957b4418456451b4b450ea963a944e94a5489d07993a2a5da56621f4a24144b9f27d1279585b3ba55222ed2731c215562fd3f3112154c545fa42274a9b0be4e21f298a1496a4448aacaf12149e629d10a414f72ca95a2bd)
(k 9 15 0x274b9192bd17af7232688ef414a997258c3d7a2a43eaf592af09ca960a12aa90851f4657ca2ab164b1c2c4a122b0f3f8f97b89d1f28aac58e1625e92b1517a6d57afc04ba764282abc578f94eac59211564aa4549f23dd264fa8427e2a3ddf24eac57e43d21414589210cab1a99213dcb199a5c638af93a1e0a2328e2c743c7cbde8622a36abd260512c4fb1525e66bf5ea6c43d165796222c3464e7ca2aaf5090f3dcaf254f954891152459f22452e851164ba559249c8690d57c544cd273de6221aaf8a831cad2e9510f458a97ba9572173150d133a9424513484b199a5c4c66e90a265f88292aa52e61e8b0d12e92a3286d5fa0a2c49b2a64222a5d20b0d89abc294f9998a0a94f989bdd7aab17e5c9524c5153e41525d96a55420d148662345218a9f2a11f2a92429692e24f3750490913778430725d68cb6621dc509a32710268ae62a24f414b5f29555855919b1c54973e443c8bafe2a7d0bf416c625ea24143baad5e1a295a2e55c54419ec5f956f925e5a9558887ac40358cc54f91ed62465528325ca28b19883cac50544d22ab5eaec529375099226e85227155585e97250c557e2845eac4868b15eda42ad922f6322f65a7725a2fe1a2fc96ac57ab94b84bac4204911f2715e896af4955891525a955caac1de4225e90c55a27ca85761bc7ca2ac9096a554a415724cc792669d12a388cb2d58a5d8e2acbf17e96c546497e2fc6397639ac65af918ea521a6388297ebd31c5fa0b0da885fa5458af4c74e852562c7162bd17e4ad62f996a5e4e2c5692e521162c71625caf42c5a2638a11594aac65690c544597a63895d3d396894f50d2790a961ec3))))))))
(br 137
(br 126
(br 85
(br 68
(k 9 15 0x1ee878f64c4f1444458eb4151afc1ee961e2b952852ae4c913d466bb112c28ca92f19f857ae5023c5110f63c546b94ac5ca0875465613c5112aa9e90f3de56214519d67f415f878c54951e288a9572a902963296d8428cc44aa33115c887cd44750aa14645693542d0592ef088c75417b82157f411720e6f72928b5fc76ae1094299f4110a33d3b1d0ef6494113fafa2f1d5fa2ca0b4e861354ed051d23e2231d5f8504eebf13e7e5061e8b10fa0b4d6e25a679cc5f84c66b4b67bdc2de7e28278ade1e3dd7e8b11f9da2ed33dacc23252c9796d849fc442fd6e4592e57cc6a626a96d848ca5b11153459a657cc4f6087a7e93212bf95a4ead27e2462b1917e7785f8c2a590a8acfd162af3f3bc8f4b81ecbe2151f3f10aef699554549fa4f3557cc682bd09d34d532344d61f1da488b34e2234d1d11d57afd321cca0a2a51cffa58757889ec7d354b51d87a2c4b5315eb4c5eabcf61147b2a6a09274fca1469355053abf51827a4e1967ea334c41465459a64c51557af44751626b530de9ad04878a94566f1d57959699d56ed126a1d49fa664463a13f5fa8ca58bf39a2c979aab6aa0cf54e4f4103de3a856497ea1276f1a48f722269adc4aafcc99e849e83150aa48cd44595e296654ec75a233c459465785169adca284b91657a4e822968b2beaa286a55155569af41cdee3c4ae87ba5bdd1647cf72a72719f3f5188b4fc368ab5357afe62f9)
(br 123
(k 9 12 0x54e624c410543413dafc8e9728ca222e52e222b952819abfa0a54b967aa410a7b5091d19f355684099e369949511e51a9572ef11938972478952e4ad4b8506328f2228cab54a1539fc64a0a92952329da6a88ab4f6bd0bf398a091d42d7cee15b1d5050e0bf42c74c30e7530489cd5a13b1d1224bcd4e21428cc74254a15fd050b6b1f828587350ad2febe2159f1d03295f42afd422fccf4ad042154298a220ea5290aa12568217f4119a6197ea1192ad9ad4cce4fc8ea6b4b11f43d16334ce10aa126266a557f5313a569414b52acf3dacc5e97e19b3d49531146339534126a19ca3a0a222be0ce612aa71a9b3662bf4a931085494cf611465286721cb342cf42c3353a815e133d42b2426a92a74ca24ea5cc52a494af94b0c6a31cea7310e6a5c74eabf508bd054d2b313c81ce6a6550845d2d2714b98a6e22e6a7338afc9a8ea4750a5453538b255af9)
(br 57
(k 9 15 0xc9087d055abd087a2da222e6a43e5647caf20a9ac3ea677ae47f86d24e7b5f85695e5fd041ec978f97e57d4d7a1ec3dd4c2bc459d47fcae8247ea74523aa08bf13b1fa9c942bec6698bf0f6ffa5a4f356881b5421ed2abb1a23887b4aaf44692ab977cc43da82254508d3b0a62771424cd0fb0a628b9a935504504af34e6a7726a4d4f65263a4c5371de828b688a4a3b5f17f47958b94645eb4c1ed426895a5b97b4177c540cf414a97207b23572812a29ba0a2465a958b807ba5a565abb15a5cc9dde132488f2ad20a9683cd2d0f2a72d3d8a3a4ea319c7ba0a548ea629692d8f85050f33d8d5117248cb66a8d26a49e2e49ea69d68b3c8e83463e67c748ec5e6622eef055d3ad18ec7da6122d10d14892acf2861224ab3e82122b79ad4c9a89ac7c4ab3ea67b2324d55a1a696d25356899e1a33514268cb6a71d87acc4e97a5f899a1e57b343fd1766aec494989e555388f6bd0f124ea5cc4f228cc2153a5cc443d1b3538afd2a07fa8c9994cea4953d42b24778ee19e561c6a615f254f62e4ac8b34dfebb0ca4748ea1265468a310e673a8a5cc5094aafd4224448acc988e250522bd12a4752b0ea38cd61e2764ebf03b9167978845a4c851d5422a31d2c3252c33538b2422d222548b3c49ac3ce2bb56826f1da593749cdf452821947998a5450927a0c542a71f7887922c9d34e9649e8325099bfd27a09a634caf9b85f99a4ad4c5fdac2cd166993b431221551ab787cd5a2f9)
(br 178
(k 9 14 0x1764e992ef0d35293ab3102bd0cd1decf0bf4eacc458d39faf6a232466aa414f3f459a6bd0bf5999e7ca76c2274a915233d3ab312234d66bd8c9c422cca29d020ca42c7457b35093688d1b45da145dbbe2a11940aec5dbbd4a2fc6187b6697f3f23a61c3c42b4d660cb2524a0b348b4c2b94f099e9768508b34d8616d76a57ca844dd02368af6795225d6612d4d4f68b176cf06d8aaa425d158cbbd1a2c2a8cfc8aabc975e9172dca4bfc8f1e22de973f25c33c409ee2e77aec3fd0277a8d4ab9064be54608538be5764e8d3598d35e8b92ecbd21e43d5f99acc9a8715ec542850a26491176a13290f52cbb1ff3338be51623a650ee3ca94489371f3332c32b45c540caa1184ee28461244f61776138cd462ad1222b448d062a2749110f4fde28b27ea32a245aec4ea5e4a1e2a0c5412e36cfe0a8acac828cb2d1422b49d388cf43d3f2ae9fd052221e9fc154140c96c225a6512d9f99f05091a08915e871282911e55b1508b25e7e2457a34c3da2d5a17ef91a687acc971464bb3d3b25a58ad25a6541443d661774b49df221e93a759f252565266e526762b491a0c54de154bd14192a74308e2ad12e5045567a34679764dd2e275f212e5999e91a09966ad1)
(k 8 14 0x192ef2f477acc8a869a3aef19f1709db089d5fbe64a710bb8b8548dabb77966324a32bc7fb4c579de7faec328eabf7ca840bb25cf651a949dc65de4144cd1651a962eb91865c9662f493a75f22649120a8d2969392792a759e47469aaf3b1422f50249d23418ab442cd22408815e9150bd988a978869af42cd1661aa43d8a961a76c325388a0a3a2eddf1511d3388fb0c61aa6a089d8eafccd4591d505a6b3508a91224bacc5792ebd15e549de8d5c855424788bfa0c945999f3d25a6786725d66b91862bd7e2bd721ec975057b314a822cd3a58af34e4a34d279acc450522505354e91f4fca0878a763b0f45878a749169acc4d53a5790524a9d20a96a554623496a5576cf12a48895245862863a2a41fe8b66a849514691a0c55a25d)))))
(br 93
(br 57
(k 8 12 0x78ab4829e2878b32b5a67b02865e6f59892bc5f2414f11a278b4cf71725a34df209568bc4d398bfc4183dab5a6bd13282952285de5e8bf0b22b50e4cbc5f212aa90f1b18bf45ab441e569b8ef9691541c4d52a9941516a17f882a84a2bc4425436f05489550cb4ff4b0a14a8af68afc78be62e93046aa4fa1e246aa478a6e99689151f24dda30f0992628d68822d3265235f2f117a8ab4d5a12b4d5fed11a6f94dd42b7017a68c152da9a5499418952b48caa428ea224c7b1535396b451a2541c5f259ab496aa57ecf)
(br 46
(k 7 13 0x3c4549f447a6e505317f89378a549890514e8d34d022a4a734dfe0b721c938aaa45495e9527a92a629978b4459845cc5fe1a298cdc1bda27cbc42ce6e2ce5a2cc5262a98cdd173b1e22fc8f838f17cc5c9884b10537339311c516ff4983ea62d15b8979f2f13fc7c9c586a1043e772b143178392e1432d43c4a8af8bbc45bd0f3da5f0559841e5ad16185992a255a2af2a59eb9)
(k 9 16 0x9543c59a8467c644386f2bcbf498d15b8950834ab448167cdc438a18b8a32fc87167051a2778831c47b59ced174990f6184a94a832fc5462e779a28d67ae4116ad7c8993795e12587b456e0a545c3d861ec931bc13243439262fcd33d91537b443d86f4586f498ad43be65e4b4f915192a962ef10ce0cf4aa34284954697e67518ef20448932d117e69a54f617e571426f0954694267498454a59b84f87a34a10a51ed5a50b4cbf1426f458bd45c5fbe48284ad062a3e4cf1a67b9ab450eff0bf38905409e2454cf0e2bd07b28d020f651a0451acc20dfeef2f4caa58c83e51e7fafc59b4c0cab3122a58b838ccc328e3257cbc55a2cccf10534d3281152ff11a24c8d0ca9956bc5a204cda4ca931663fda307137116ff2889b9456e61c543290af91de7c8ff0daf111934cf6813e62ea55088d2045691ad10ad1f5a277c54b330c5f8a946b3c2051a5089ba9620dfe37c5de2a55c824d4256accbd16e5999ed120a234bd8c8f921e8cacd3750a04549a22328b344bf34d5a277151a30522ea550bfc4c91a0bf38a4c8d1a29956892be51724a7c966ad52bc45f902688ef8a83d9f56661856a4c54a359e4dc4b5258bbc54ab918d944a8a12949933d665e857a4cb716ecf6880faef5297a1c55319262950991f28d5390719d52d11521ed2a1eca92624c632ef26624c992366ed13e4ce2dc7ca648b9eda62949911a255327145a85fe30ca52542546552acc0b39da948e9d542262ff4abe40fe37a963203dd2d4a7f1514cafe4b170fa2a4ea1bcff4687b4a915285862a4828eaa15b87cc752d117b4c947fcc532d17885989577cec59c5c235a2c31521ed2acf0ff33c6f28c7f9ee2e43c518f71977a957247)))
(br 97
(br 123
(k 7 13 0x166a13445096664a33532c25fa6243cd30e2bf4a85fbe48397eb35088b2a6b32f6322628cd1c10b31a28a9085a2d7cbd33e4b410a996cec7c92e21e755999e34d0f3dcd5a29d12a1ec8b509195497a4c4a72a5a2ff12a8ca22464a125d665e8bf27725255a2b9)
(br 46
(k 8 14 0xb91f259a843c56668a7424e56a914e0853c50e53b453a1e24ea1c93548f1296495e29d5996c538bf3c5521f32b1a2679f20f74b24af159c3d3a7f13a12b13b4b5fa85f213ab95e93f256508cf4d5726724a4aa755219c9689da867ef12e4204965ca75669720a2757e03192b5f5fa85f22e47fa0e67cb4508a17f9733f548b917e9d09d5fbc5a2a309d27e879fe274875fa85f207b43a849d6897ad3059bc40e35359c6495027e99d7e4ab378b453a0877893ad10c643be425c854153a43c87a7e8727e87c15e2b35087d2845154241da29d08ad24f9509158c9a2ff1158c8bf52d0f0fb3f928b30ee428fb1568bc5528b)
(k 9 14 0xa9296549e29d059bc53a7b17222a8d1d4a55499c2fcb717e677f94b16ef10b6ff13a275e2bf9f85c9a2b714b5d2c27fc543e8ea528f9388d15baa42ce4a3d8d15bbc61e8b0f13fd4225478a2d4a3c53ad31fe6784e9733f14a7cbfccf2d92f3fda62843aaa48d2742e4f667a557ea317a152c94086997ef90bda88654b505b09c53a17e7ca747caa5e2067c3d3ab30b338af6321fe78c5425f331e33f4589da0a9d23a47676f187acc699fe0ca5fc953a4fc8b27b0f256d34288b116d352be54223278c54cf1e2a50828a578cfd164bacc41454afd164baf57214222d3f33d52ff27e508a946bc4235164b8afa0abf51ae449c9392e659685524e4b9966a21ccf0a237902711e26997e67a8c8799e4b89fcede27b928d317e69c9459c650a9d68d943e5462f5a60cf519673312e345e22f44bb442d8f6b35c87b0b32daa47c966f14ec3c5e8f1275a2d39d87887b4ec3c4bbfc17a7b4b947530f612ad13e546770f6b3a587f25ca334c2cd4252952234a551bc43f8c91c52eff1e2548fe19c7b4b9a6255469d9581c42fcce464e2a94e8971a3191a2bf5c8a91415499cb77f8bf4bc3396eff78ccc4e84ecbde2295fed30bd5f8d13e63e142f91ecb77fd2c4e8d15c9e2285357c8b93c4a983878a74b92843e87c9f4eaa91f228656a53389d22ab914252bc4f61f478972a51e29d5bc3d1647)))
(br 105
(k 8 13 0x13a4287b39851c749fa3e7b78c5c4293a9bcbc1f2f13d88b2747c8969eda2f18b845b449a916f97fafc0ff4bbbd5a204f126e3dcbc142854094b399e31759b2459834516b30ad346227b978af25e274f6b38b825f314bab5febd15a4e844ab5e23fc5255a44bc54a2b4a114a4c922508a1264e7372ae4c4a14291d5047ba5a741163f8892b4f73b9f82267e7b8bbc5660510f133a96628909d2589b91e853188703fd2e4b173da85f211152842a6442a74184ca7fa9662891fe21428c551e1ec99244e6ad5e84c4af3da57470a13dc7c20c96264a73983990a9945cdc10e7b50821662890ca9a90af94cbfc214753d8b316627f173fe966b1f2449668b4c87b132b356bc5a2b7)
(br 89
(k 9 15 0x4dc4592ebd11d3e502c910f45889146ad64bc45190f1e2a38e8a31170f3dae4458fe32497778c93c47f0cd2e4ce83a5e7e19a20572970f7053249fbc55e3e4335422f632812745691966bc4194554ca671763a4548ebc4f6b987a4c1025ca5ca39d8c92fd3717ab9458cd2e44e8a15c96c3353319a6896d023453a1c45d5ca5c1729732676af15d4561e3348cb24a14085e9a2972a53a4650f4144ba0a879c5728b498bf0e64595e4e849a85730f3dcbc0a55ca8419cdef10f133b243c526bf1925f89319a5f9ede33f458f12fc78b25462fcc93347324a96a7e9dbc44b45fcfde27b57c5c3bc5ccfd0526ec91325493abf0d13e63e5f93b0a5449067f13a4cafe7ef14593f11f789934b17278a0c215e24eafd464ec7f15a8c89968a2ca99cc9d1534183f9ed42b9068c96825053f8e84cc96a61ec8c9a31d9dbc61eb704e9ee9654c7b13a275a21a31d5ccec282a9a8e962e49d3dc142054a24c912957228ca99ec734ec65061ec49a757e132489cc5864a2a4a38ca0592cf)
(k 8 14 0x28424da22962ef10a98c8f97894229705045c7d054687923e8b42bc5a2b70a2495158c9173fe9629681254d1828a5a54d145de225ed122a96bbd2e344224ca68bc4a120d6e1027788354c6488c1411d1524acb5ff4b8bbc54ab90a1225020635ba844e9157f925087a5c75e2ad7c842bfc25dfe1c47578ab552c919e45c474f98bb452618c3aaa43e5317fa644e8ff2e55268adc788a12b4ee1613c60e7cc5ca88788c2752666252df2ff4a84abc44aae48ba75a2939587c87bbe47ccc532ff07ca2e99a25e21f5724eadc3460e7c9174ad155c8839257cc5de222f4b3dcf97fa4d1619aa5ae4a5bc4264ad296a17f8a10ca9978be43fe0a3c62e262f14c87167a5467a2e265e245cb75cb44f6bf))))))
(br 131
(br 93
(br 120
(k 8 15 0x262f93448b84acc488ab5f268a4cc308b9f2ad438f9246b3123a8a97173d85095a408a59ed2b17344388ad2550ef94c9172ca345fe2ccf99194b8bd452624af924a96c5c4449193f8bc96a296acd627f12d3d84bcff43e4751499291425252b2d4c62e514ad15a5893243a55f2515290954ccb44b4874cc15a28d0f648d264ed62284ad0f62b42beca7ba5a942064ab18b875142c3234ad68c642554a4c92922e97e0c5693238892a648e2e93f5acec19e8a879173465b23438750ada28d18a95f929748792b7f94524b4b8b9cc1632d3f84acb5fe8795f23498ff02fc94ea5a9c586a915a4944ee32b50b55094b56a4b17549292624c54aad0afa2f4b56c95f211aa926422a844c47c8f725a592587ab5a2b7)
(k 9 16 0x3e4bd0cf5faa445ccf3f887a2a96ac51a19ebf54a545e953192124b6a2549f208184c645452b2d8ba8433d525e9092632d8bad42a57e152bf3e859952bf1532356884a044999e24ccf3facc5b9864948f67aa411b0991be54224e46afd2322e11b2d49e0a24d7e23527919cda34525a254a8ab4a89c4a13461e2fd191a3150b58b85093305254732865b995a32d05ba2e56285f208733ea2992dda30fb0868c645aaa4b70a9464b768cb43e4d15bc3c24cb730cef2721871056a34a94990f6790f5b97412d8ba85262856e7324e1a3512a2ad24a7187c8c33cc34a83db3cc32dd4256ad4b216a952aa0e2f945d7e1f3559196aad19e1ed2330d1a5b871234b78b848e869333c7112667a34b77ca86132919e24ccf3f891a4cc30ce3db3d1a25e43e469311910eb59fa1ec325a478a149b3d5216a43c972d692872464ed2f8c8919fd0f38a4c43d5150a32212a138b3d6641425d5a4a8ad46a1c9695e234715f8972fe5e15f2d91a4c87b0c579522355acf688b2c6452cf658961058a54f711468a524c496967b8c893548689529338cb43d8e2204955f96a12340d14b512d3da551a8cc262eb90b59488caf45496715a42a968b4fe32d18a82654a46a8445d423896222e991c6a295232bd05d16a715c8619265b9746192671508718caa65aff))
(br 89
(k 9 14 0x24e1f3b0cf7ba1e7b12f878f721c3092a4eb0c935fa2c4993b17e2b5e2934594b48ccf1722557a67ad4b7a7ef112d67c3c568b133d424a52abf3d8cd3dd0f1176887b5cbc43587ba84f143c4aafcf6b109d3c4e2428f1568f13dda225c38bc5729329628e5a52d2b7b9250b98ea5242cec3895a2832542cae1ecfa89fc9792f8aa1212950afdee2f493037a750a4a4b93c4a9a74e2c34587b8af78c8c0f6b996a66494294f72d78c5c15e7b5c8691271d5047ba6245e5a7b4eb3e9621412f4999a1f2912e19acf99849d4ccf87a742d52e0de679c666878a49c62ab907b56885689724fd0f5293f43cbf5881c52f3f10b0f61bc6771906f4b97e5799e24e7e2b4858785ca4c87a2a96b3e96192810de61a7487ca41be768b8a524da261bc4d60f794b2437986f110f4984953b0f6796e5621c789729325a788de223333dd7e2d5258790f10f9d8afc950ef142b0d16a9067d2c3c4853dafd464fd0514b14a8313e7ef104f13a56bc67e2829d186f199afd164ec5c93b2b09d959cc8a8e616138afd3a14a835c93b4952978a2e1eb7)
(k 9 16 0x47a4cff0c93dad49387f49ae44c9fe454f110a78d452749afc1ef5149d7e1ec8d49d6acf0f15b8b75a8b520cf10f15281ee5a92bc56f4b5c8631ec3897227492ae696274b9999e2b7266428a1a5892d2de2935f86793b52c855fc645f99252d6a8cc249294b8cbc50219eb5262bf0bf2b8f1296b52fcf67f0bf326128d4ac5c24cb75c91516b2d465fe25a8ca7f3b0bf969e28b125788f127649bfe5b4b8b8bf3245c97e6498c2952e509929319222d7eb707116d7e49d154b4f76496acf95aa42bcf16696e11d4f50aa10e23c4c654ab42a29da96f198a5433e4f25648a5b3c4ed264ad9ef71fe1c4f66494b1294c52b5149d262756ef125211aa1a2917127294ac257ef90969ed6221c7b4bc3c62e7f13b25cfe93092a569dc14feb15c92946493a525cc14106a557bc56e071789ec1fd195c9324b52782a2a4284152d94957789c48b9fd2a4692b10b3b257174ea4c2343da565249c42bdd0211a93cad3acf1124c8458f6b93e91a3c50ab75fb4468893548a517a9d10aa92d849a74a908d2a6768517a2949d689edee232bd1193db443451a24eb12d4e32b0759292a5aa5a4fcb6a94b82e6761f4952e4649ae56a90ff649275f85493abf78be493a7e3c4be2859e2dc8d0f73dcec4a91a428f14b4e249d3b2b5fb454643d05184851a2f10e243d05184973c482a15a28d11523c85528972153a1333dd0aa10f19290a9d21e7b9463dd0aa568c64789a2b717e0b5b08e24e9611c5ff2d1253892542bc67e16a1c48578cec5a9e24bcbc6f07196bfc464f142868a4b2d464e2bf9984192d4b9e33f1023a90a494e2bf7b8344b98a96b610fb2516a54e4a7113a495e28587aa516c3)))
(br 136
(br 123
(k 8 14 0x2e45eb4c5397e3bd662e4d15185e8995fb4c699e2b33dc8c21a7c9a2bf9da4c255a2549411ed6a214a91194fd7e7b59b3c2fcb52a4f134e762942fde2a94584eda71f25221ab5254a99dafccf51852b445f9a614ad368a328109dac4b569c348c93b8690d5a91952bc4f6c304a95b5f5f8b92fe1a11e3daf44a95a5fa4af908f4495a27eb97893f5fc364e4fcbf17f0d0e211ecd30e7a33c7cb357e952763c53f459f2478bf518852d61a89096a82599f91f51ae5522f45991f0d09fcf47b23d7a11f3f2bf0d5aa245984bac57aad6987b058d1d5347aa40f658aa68f9faf63223d0d11a892b45056acf13d91a3222495a08b13e55a28258cfcf94794148c9fc644492b2d3daf49192727f192772d478b151ae5deab)
(br 132
(k 8 14 0x2424092155832b4cb516e195a65aaac5b95625c8296a42aada73d5ea245a9295f8bf3bd6622c2d4bd93a5ca36189711b052aab50b3498f6bf5d8b525abf2625f828d9a5dd7e7e0bf2be62cd2ee2e7ca34a0aaa2fce29bc9c9685acc52d5dbbd569516612a8d5d8459774513f2dd667cd557e19eb327a4aaed6a09791af45e966b7698ef0d3598d35e859b4ddf452d41debb4a8972edf35555ab42ac48cf6bb4684deaaab939272dd2317e7b25a3999a93aac4b5053d99ebb8b8972ad7a16a55d0cb75984aa3e9584ad564e194751533da565aab14155ad5deb9)
(k 9 15 0x7b2c5572708d5a9625eb4c59933045a34b1a8cfc9fc9d562ac588ab54acd7e45c9fc8c4fd5a9322eb124615a592c67e8d15615b3f918b124d66a95d8a8ccc4687f5896a54cfd27618a322caf0ab458b52b5773f02b57e8b9982fd0a8b9facd6e097cfd0ac317e389662347544adc1d4552167e2444ed5ba2a24b35bab4568972ccca16e55cfcb342ac5a6f116615eb7156d35e8a325c2c51abb4a8952f44aaae4a17b431662bd7ab75c8bb15e5183da35774317252855cfd9a5dadc14b3f55b4da20d39f8585173f5cc5c1ec2fcf638d0cd3112b79facc0bb58cfea20b945cfd6e10b3f69c35e22ecab494b917e5c89fae4cf95a54558d30f65b91ebb0f62267eab8c857aad72bd19e33cbf2bd561dd769b8712e4bf5467e156bf06995eab44af4112ab2d828e7eab389de8b0d0a3a289734c67a8e561454c9472312661a5ccf5d88d1629928246962a355b464f0515a30c68868d161abb938a5255251235dab42a4b7b285ba24d1a285496e8916ead34683330ad346ca22457b468a0bd869a345918952b456c945b946d1a0c9d56152952b5250a0aad0d4a82648d55b468a2ae4b275f82ae8a26e4dd5727528c32dc1bd4a1bd0aab0a952c867a891625e9320b739af51e2f55725186234855b9450ab939944aebe55a668558855d14a2ccd7b0d08525d665d9865b95e224af55826577452822248da2aae4ed169861a142ccab6688d08f43956a95da5408321cab54a557614ad315252cfd8608730d527d055aa67e93a557f251760ab9fa1586146619f4955f8618a3699941f5a685255630d27e938b71252a96f3305bc9438d54ab3f5dab5e2f9)))
(br 146
(br 123
(k 8 13 0x24c5697e13a78a4c344d335a645f9a6284bf13ad34c8d313f69a65e27b5988704eb4526bf12b2fd52b951c8ca597e4c84284ec6696a110a4cafcf6086cfc42accf64d5191f2a0c9c94902a995afd46cf08b7892e1dc8b2548faa422ebe94845c7c7f9db45a6678d1254a91293c5427b2be284f9789528b5fb0c7c8f6668a11f3270b33e5e238aa57e2fd353bcd31195057a13fa0c9d195c878a326d5fd1c548a95fb3d1e12a548a91529567b0c47d52b921a33d2a49df23e442b3d52bf518cf1663e64ebf042922b31227b3e57a1354592a7b24ef9033d7d1642acd7e2543d8e642922b3679c425d624652267bbc3d89758b4d5aab)
(br 124
(k 9 14 0x15eb70b7146bb33e96ef16e569df210cf5b9533f08e2849d2b45e95a4eadce727156152bb152c32ad47231522ad5a2b45599e9d2a54613aa35b83fa84ad2a45693ab7a0856aec2ad4256a8c204cf2ad46a9146b78a83dabc5d94639d4c4c96f0d16e679869d12a1ccf2578a316e734eaac33d762868a4e854d46952b49d55d064ebf1525056e2dcab25caf075254ad5496ea39088b24ccf2dc2756ec3056aa676499862a59e5ba8c4866a33c8f54857d7d6eab9980af49d2e2e1eca093b2b67a8c2b61a2bccf39898ab4af21aa317e2755a73af85f95a73a0aae4ec9252589922fd2724f0d4a586325564a449d7e68a7449cafc8576ab4c85da1c3299286aac5293a2ed42908a18a85e9750d93b0d1e09db0a5286d7c0e250a3d772f2be1775f478a9077af87b8bd2d3a55c84152529428f4a68e15252a2c50a3e5f1513a5a43ddac5dd7ce65588f1a29117e9d86c9d6ed31666197e3f856b24c301ecff17a5afd4613256cfc0b65fa4cab569c5762bcab12a56a8c28d56bf30c3889945d2f0bf47a1cab4a837a4d5abb54849afc1c455569315048ba4d7eab13ac3938ab05d5094ac322e649625588f1524eafd86a315e1949ea5497a9637b45760f72f07da2927b29454fc3dd2ec3175fa65a62ac8b0ab50b4c6988b4cb44389421c4a13b827f17b0b4cca0e28b5fa741b5762bca31173db4c69a9647e669fa2c3088b36aada2a50912749fa2d5622c8b8651e6bf4b2be97a2e6f27eab5dab56ef1)
(k 9 14 0x16f212465b89927eb712b235585dcfd86a9246244a12a4995b9232ec8ea46992829f94ab7558a9284a561b44232a197473a99860d12ed5b4306750da22649356aa646544afcfc274568ad344a28baf868a455741122458cd29693295bacc2f4b1559a66482ad7a58b4c5792e879662ada6c9b08ab0913d88baed6255b4c58825cc267cee42c9568bb176b113f8ba4c4eb0c8b8b90993dafc3dc5d5628c9d61c9c1471715a51a1d66097c8cde995d8b915ab322e97aed26455232ccb1085a8c75564bcbf61aa41bc28e767b5681eca4aa2b38bab56227ead27e9da2e7b04291f3f56c7456ac5560d197a8d86d309122d5a4e85d9a6a92c4b90bf69a74da2e49911e5f8ab3ba74699762ec97b4cf6ad98854aec4fc755495a8b0d33d8875d8a92b5172f1a256cee2a1a6652fc3488b4cb442768bd84ca22d7e9d0bf4fd168789d245a6ad59adde30d0bf59aa2545a21662e52a68a8c8f3f8b3142ab1665eae45cb44599a2cd1a2bb5b85b97a959512c62e9d13f45d2aab14a4cb45a625e7121abb25291b4c33646344cd389a6ab07f1c4d35e93f86a3c5c8852eccf868ab33ca56882935b97a5673061a2ebf4b1224eb3566b78785f97655d4433d7e33e5695282177532aea2bd0b74e8b15fc3433d4633e1a14aa35c86794aa30e29955b464e34468acc8b9a224c5462e7b22e68a1d760a53dd2d66619fc8b917559862acc368c9c1765fc5d2a12ac92c61a12b4fd2a99598a513f5f87b59a65a2d30852746d8682acf6912842ba6445887a7e7b43a95a21a2d3045d26bf0f07f69852b0d173f59adde305)))
(br 151
(br 93
(k 9 16 0xff1727fc644092a3bdfe86ad44a9a2434953451b053c43c5614a9a21a286b3dde464e2971f23e50d3450e1614a9a28d829094359f230710e2b94087ca34714a9a21f2a12ccd10e29512aa967afc2a438af45e9527307797aa72a4e2b58c8d314eb51a678aa41de1e69ac61a253050a7879a6ff152f11e269c35a24247faa48a873878731eda65288bb4d0af9082a2a7db08f14dcba4dd0ad150adc0848f665698b50cad3a88d32d5633d4c47ca62f125a848849c6a2525093e5627890998afd2a19e6990938a5496a12ef26a22e8a555451d49538be42fe127789ec25a6b35081c64f234142d6c30f0b193952bf27aa296ef18690f48c043b4df33587bfc0df23a292d4abc40fad37fa5a1ff23a8a521bcb71164b8f63790ed378c144d61e829e30d68a6414ad31164667e1a27b69c3c69961505522dcd3689de5ec55fe4545264f230b708745cd5fe16e73948911c4a949c578f2b786c3df22548aaa4a2849922b78ab448a9314556e07b45adda70d1264551a12755455520de8b2941bd0f155bbe5e22e4254f95f85ccd61e2dc7b699748c9358783e52671234cf5f8b3166455455e9eda67312a34d6634d7b2312791935878b12dda70d0f61ed2a1c5663bd0d5b8ef132b367ad612ad)
(k 9 16 0x1f33312b1c4ef4bc2468833ce64ed250d12ed1389530f1337c838afc77a5caf848679c46484996d9ea923210d4999f2b9ac261ead086ccd92435335f8852e448c341ed429d1157ca1a1924249d50a9e56730992a454a757e2b4549230d64a2e1eb72564ad660f1429eda234478c345fcfc788d152889112f154c3d16c31a25988a9cc54a3e5627b0d1fe869e2893443451a47cacd6274a5129ada844eacc5293abd10a285e2d13d83e54a54922788a54550998a247f9e31915229e622a522112a90859fa75e30d0b30a278c555210a44bfc41512f152b4516424f11095fa7a16696c14f9426c23fd623e5e29512b13d3da56b38484b9e27b22cb77ca8417ef97888b26eb32f4398bd47ad49584cc4458b32161e9384b9672982820a8945addfe22c7b116b778b45320c909dc5516b778c3429c972ce5645859a2d6e13294accef11594a8abd28a2c6930d3dc244b8ef344f6434bd2fc52a66788bd3462ab745bfd5ad30cf939a630c4ba468aaa45fadc3dc9ca4923a289d8b143d162ad37889dcfd2304667f3b549de9721abf08ac357b45a76d37f88c9e2811e295a5434e922e49ac662ab3034d0b2778c346985fadd7216e8cae495ca62a5464e49c61b4c8a94ab778b460a0adaaa6a2dc516c35f86a4e4362ac926a2b433ec2a13462abf10e276876488b5b87b9396143421d625bb462ad316222aad64834c71a2a6493a4d7e3443d88945b4cbf5bbc5f224c2cc815ab3cc3324d319e918ef4b8a2be50d5f9a63bc86c8c972fc86b4eb67b232828cd5a90d648853345b9f286c56be234ad21a851f2cd1f286c557e0ad8ad152916a64c35a68b2468ca0a17286d7d23465059f8b721ac369cae12a3))
(br 86
(k 9 14 0xb933c22f093fcf14a95233c45de25b1e24fd157fc8df2c908abe5fe3e4f622c7fc5c45e4e3fe2a45de2f949849d15254f6f967afc22c67a761e0a3516460f74b8b96ebf087518b5459172dce6c98482742fcb5a5ca4f7232428c94b94b3dee1168721e7ba4c0e264c8dee1162dcee1e7b15f1173b87adde2b31160689e2a517a68c55fe84a2d6e1665fca491a2e479172de5309166f117e4a9de252f1455a2ff3db4c22b219d8a93451d15321918778d35eadc5f9a634cb559c5c3d8b11a699598a2b4d7b238489dc3c4399e4251594afc5fa1e4989f96cbf8b91743d6e43c8aa929ecfe46f17caec8ca3a48ca0a3a52a2a8b16eb39091d28315688528f13463b331a29a91d9fc548ea327888fae5dea3067c651d68c3c99852b45e22f62ad37f8892467b13f51cf68b0d344845afcd317ebb3dc5c3c9221e5622ec8b21e17e468ca44f654c8a92387915459a74144af45062a34c8ad0512ef2821cc9ac8e1e2531f23e77d04b169ace122448548c19285275120ee4393ac92f6465b10a788b71c6664ce2a52c389928516ef10b73bc55128b16527e9398c9a9498a9c59224e8aa848d1d4791273c515319272aa2484965938957889aa25238a9c57ea304a9c48d5f8636485e992ff33e6628291c544e90aa4aa31d0959ec842aa122fc29ebec9458b71c53b35879651df15939cc2dcca24e7b2a90a3c935475313892733c426be45921a9c3c9394190bbce60399e50987868a1e7e8d24e23b514261e5567e7191aedf2ab)
(k 9 15 0x1064328c8b8f159b4c0fed11e2276a14eace1e1e3171f2599053c5a2830a17c89fc15a2bf51929274f111245d2950be45293abd2522142ce3ea578842bc443c5442a95fed1699ec484485a68f0f9a0bfc909f2f109d5f9a626428d0ac91325290ad314a4cbc5f24fc8b97a3e532d37fcc5122749fc149dbc42f62a24e7eff8c84fcbd8abfc8aa12bf22b0f167051318b882c3d66f15c88ea94a0a7715052c55a64561e27e87a3ea578be4528214a315135215f29922a41912a569bfc30e3e9f92d878a5d052914a9fcb5e229c3a8fab92444494142a962b0568a2c7797a28242af612135a59a678a64a51165188f266ff69a15f2042d057b0914a2134142be42942961e45946857cc84548b5908857cbc67a41414e8b34dfe2460a2c2bd84a249fa42548d35e8bf34d0f599c63210f67a2a4767eff0e610b0969accef10a214e6215460ca52d8498931b090f3fe7a8569be5422343bcb3849e28917a779665d09ac3ce6518bf21e9fc642797a89459c47f90554c78a0b659f8a52a4ef5193f455055781cc5da0accef87d857223aa5091296831526a3993f23aa523b1545850c548969bfc19666938cd9aa2a11f44a8c225fe878ff47de28aa2d4af91354b448ca4f6244578ea8908fa2ca32bd12a5a093f0e651b3d1b0568aac22aef14a428d332be429469a1e857ccf54210f4fd4eb5294a92f63202ea44b110aa18a81fe6ea167c144d61e78be5a2bb)))))))
(br 105
(br 127
(br 126
(k 8 13 0x5db445e8955dc5c25ed15ec544e877cd45fa1542344c75694a296a1142ef15ac710e2ecab4a95ad112a056a2e862de96794f98697af62b3114256844aac50adc27d5a2967b50afe2e7780f6f14c52aa513b988bf17c715248aa55e2ad638ad0674aa5e22c45add7f315e88ad25312b44148aa6d3ebd10522a98a558e4e44a9ed86ab1564581fcf33b2634ba48509ec8badadda31f1a20a355ab456a958e22a712248aab456a941c4ad8a94a9b2ad7a274a12b43d8831069f5ba94528a52ad5ac70ad64976ef042afcbb22a3a90ab75089b8d6b756b44329a22a689244d15b89fa628aa7ce24c4915255abda58b72ecef0979d4b2a149bab56ed111228d5ac70b7a9a0a2929b97af67719)
(br 91
(k 9 14 0x296cf2d4d53d5b50d1091526894af18c8f12843fb462b37212244a18ba1a4a498a7a79106a59091568c7c948a58e8890fe21d062f4d6a58c852c849f2f458a42a90fe1746518526d18a84891ad129a2d5121fc7b152689ac32a0d4b198b89494b2129a8ac348a86b2c54b17156295162c4a53db463f390f54348ca1a2b65282a7c5da3e20a9f21a4fadb44f63d486a32a9126bd126d1358296327a8a5689f42966ead06b9b8d18f8989a315ad934359213445ecc5158f92115b15ad9c5172f1215285252138a2ca18a8ab149152718aa2da22ec8545c8a835aacbb8bce662344359765f1f24a5558a9c42435b4483e93a551465893a651621ac838ba15f23443eac44f8b13b8b146955519c62b3904495b152d64210655a24ad488ab0a2a90792fab5a22a67c93e790b5b0879555a32f22a5ac844e96aa338d361b332623c43d88352ce6322b6ad13a1ed5a71034ce54a8390820d46b527438ab61a15b90bd47a94920e7e1628352c641ea5ac85130d242a09412c6724365f15549152430d090d34af19098afe322b641a24a590d4c5d898aed1e4c515498ad23e4d2627145cbd7a4648ccfc90cc490a1b5b08b56c542963223e7541454a96424bc4295a52953418ad34388f69087b2350e5f915295633968cec8c894a862a1ec3c55a3c42b5273f1e2a58c899a24ad98a2e2e4544761e8abd452a2a07149a2cab9fc65522b48a93f29523192121c4838c82951655a2422cf2ad8acc57a2147894a2250b170a52862a2ac8b2fc2647145cbe1ef57c8ab4742fe2e8f8429eca92b4a58cbc4528a58cc3c13e79568a4885439854a1e44387b42cbc42afd420a28b21c1d516bf5484392641cec3890e7b58c55a343)
(br 86
(br 161
(k 8 12 0x528f1558f72914b4c55613f17282ab44898c5caea92282734a91798b1c3263eef3dc245582158eab9183ca2cab52898c5c789ea98b1cd13bcf71d0f1a68bd9889b0894f92652a2c58aae6e24c4f92655a24639eca5a4c642f4a50e24c62e3a8689e57a9f0bd5fa4d160e24ab1cbd4d84c62e9f2ba9aa92c73bc9896278a54d13d8ef344bd13e3d8c746a547792a255923bc22467288c3492544a9c58ea30e2398f2254bd42ac55715)
(k 9 15 0x4a4a6c64909522aca5459a31d4544d88d1469f458d1454a50c73463a58945561565f2424a9925a8995fa2cf71f08fc54a5518a54351f3bcf71709194a42434f521a485eb5b8e917485124854a07145828a2c38aacbf1d14a5d890a95162fc5e622ac215630f09327c3ba3e425f846992612625110d469c5468b8accc1a247d8f492628fa54ef126b3a1f5b3d8144bd8ad9d0f4d8a48e2c724c468f64c49158c5d562f41ee4258b44955dc8c3264217a6898e5f1c49545e621f4891c469184bf15263a8e320bd3261b211465fc66a647c77c668218e6892b1505f0f69517a718acc4ad885234468c7aa9c4468f6958ac3463c6412a7b90bbd633b0bd17a634b9264348ea1a8abbd1f14a4c97a1d47114a6f17d3e294990a28faf4c62f5275b458948eac92f490a948f95586c553605149962242bd2c52f0d5d831af4931924f92631cd1126953bd327b19215277b2477b1cea0ea87b1d320cd0f242755ea6c24c9968897162935eaee46176931e222e42c90f13d88cb1d4a21abb498a92630d08b378f6464eb2164d347aa9227c9352632324a51927b77ca4909de2629f2a4c73463a9913f498ef24d76242754d8908938ac3490a62345218ac7c38c6516bda585252e3d93f948c924c49a249790a630d17a529692945d9273fa48a578c6464a1a4352a54849ac5a2345310ae9b2ed7a2547163c56772f))
(k 9 15 0x1361ed3e95242a109b5e9215fb445d9a284bbc0e2f93bd765f8ef5a8a56885da84950bb909deb584cc425e427c887b45215484ed4b17f5b459314dc856af514b908b1869f24341ae971954813abf7ccc4455f22fca5ad642f50a9638a92c4b590c64619924ec9b5888f1529b5ac34e21ac52a6c4ecfa50ac48690da6a0a3d4a9436d613e711525fa5b0c7c8be5089dd3435c8d52bfa4864bd50d1ea86915436d61218abd50da5b0c868a18aafc90a1ab54a8b1115a1a9610d99a1d36b5779193d42fa9422e456666b0ca7b52a549e88d8688ad2d690e32d7a8891f4448faa58caa423519a586510b199d8aabe51514322a839dc64fab1020d8e6521632106b111558a361a07142aa5ea2623e61a434f97aaad2ac92862327da585ac31ca34b52a2418e512063254905589f692153191313e6670d389230aba1a63152431f11599c352ac308d868c38c88127c99235ea4348ba428692b31071a492b2304ac5e6286be53abf12198852e2e9da0c4ee42718c84cd1f3894b1533b41c85ea1c48fa0c2c5073b16220caa9c62a1c48344cce1a242f527e296aacce2b0d2964ce1a1ecab8bcc52a4cd4b26ca1a46ab77ad672a3))))
(br 119
(br 126
(k 8 11 0xf753a5af63e079a99eebd95a7c1773d4a888af5ee18eb343cec8c8c922299639110f73da9454e32c9598955d91509f24c6a14a93a9c648c9a256c457b2f08d192639ee8e45484a557747686424398d13bd0ea61ee76125a9a546883ba56a73d15a47da22b4950c242a267a4f48eab5ef3b8791922b4314a568955d8ad64cf423d092a7195e8ad46592f70ada085f46a3aa395aac156f90d62849ea150eb36489594b3da7c256761ac7ba5acc68848b469627cf91ed2aab5e83454253cbc3d852a4c7b329023e47b55a557717)
(k 9 14 0x1565ecac6492f5e97626e770d2a70f1a22f44b52155aee4a45c31dee58c8e1e2d444cf4428c70f6bb4a8939768f5acc42cd6af584a642ac2c64b234242c65e2c6470d63847c248ba5f0d5aa8c3dc4d8c73dc8d171239088e8f72327691ce5eeab87849cf62ac7b7ba4223e5564e7b58cec598f65191558c5c2cc7b8b9212c458a427b2ce76122a8a54a314b1264dc54faa8ac6472522e25d3e498bd8a8a59ec937b83daf522296919ec5a8b5a5a7c4a976939083ca6cbb17aa589b25cb39d9ed632f8684551e49d152ce529f1125982f697293dc5c143291e4858f84a9e48593941079a096b214491f45d6624f4128421692b18aaac17b15256972cd3e2f45890d4baed2628a9498f691153d6522f4b186d2cf72f84ab41532d123ae95242c3d4a295455e852af66231cb109b97962bd11e7d92891a94bb12f4787955af4409561073b63ac5a2156b516b311174bcf64f52155a56ad848b50b12b58e1672f0d139a7d7a7b027c97a2af4688b356b1cf613e93a522b47ba2af4b5152232929a2a9498f6c74d8bd1463d8b538c641ed7a28d6a8917a49ab557230a94484daa5a21ec484f6ab568a55144dc9423c7b52b44498c73d82b9ed56ad5e8ab4c4ad5acedee1ee851213dd56ad15a3dd0ab11621f29b2ac4d95a7b7baf4112f72b444a3d56b50b5518b558855ab42ad46b590c8e1b11))
(br 123
(br 136
(k 9 14 0xa99192b4d12b67b8fa7c27d6a15a44a7d7a4845ebe5362b452932b32d4ada3215ac792af4f72f1f25a9253e4c752919495520f652c65255e8829ec4faf4a9146494833da95a2c315b8684daf4adace4a4952615abf0ad92a32bd2d498a4a464adc342f5f32597a6d3e1a2a310a225525a844a154a07d344be92a95468b08723286a4abd429469b6193116b0d08f8685489e4fa148696a8f44858af4c727d5b370b59885697b5f11d4c6beb5869310a95acfe327103e50abd328a91f2bd3888513f1bd2e4faf55b2555ccc5e9a214568a635b17a515a231cf17cc94f61453c64af90bd92b1c296520ea810994f9ce8a4c54529c529532563b45364c45497b250a94f87129e7f191374958e27d7aad55c8c5e98e156bd31d5a0aeab54ac7988a927e2a57ef90ab3893f56af41f2855895256b1e4a11f2508f92a5c58afc0f681589521ed4ac3085528a509353906855887b56852c9552c7688bf30cad0fa5683198e652b44998682b44bf42831ccb551a25fc14f6b12b62c4ad23d2e23df249d053daf49895b3d855d6ca744ad61b3b)
(k 9 16 0x2d6429498e9512a50cf4d1166f50b39582cd0278a567a23ebd14b3da56b3688525024a5a290acdeb0518e2ce569e84aacc4f92959ad6622cdeb0904be9278c8d2a688a51665acbc4f9662fcb5909a3237a895242f516661b463e48c4fcac688712b8b32c47aad6932f8c894acc42ad4c7848b582fd7eb6c31f2ab1572b1925f9622b69fc7d873b095a7d6626c54ced860fa82cac2154e3eced621ec254bec31669f5acbe1aa30a52c452af494a96b3978bf3440ca6897e7b5894ac72f6762c52f12e528a359a5e9f17a58aae5614a58b1c78b445e83e9665f9ec9b0bf58ced8e0bf3da76c73c5a299918b1152a5136bd2ccab30c9495626c7b4758f23878931ed3b2fc54a76bd1561f2a920aaa9e2689533b6192b1526887d63ced62a386c942cc49519a1b1c5998f233d8bf254a9252bd4984aa328eb1c38a32bd2472108eb1e472555849e8e94a7c3d96624d7a1663d9cd3e1ed8f23095b252a4ac3dad53e4a566232266467b63891cad195ecbe122532b045b2459c3ea647427e66b392aac1a4b14a88b255925e8bf928710915e98e7b16263c95573b2564ad5245845a56975e95b26c2d4752f5174b0972ce523a97b2b4f9251e2689d52925292a92bd13618ec92f6b73b3dcbe1aad23a1a2b32f45997a2f43460ab322c254d182caea69f13b639095eaac2958e5e9a2c38f8b34ec5ea76928a12b45999c8f17a63cee56ab14268842a964ac38784a55a50afc3d895d4d3e2449f55acc6195656897d2c55cad4ac70bf2a6b34f986d12661572ba38a51a36997852cdc2ac48a7d6671a9af632fd))
(br 91
(k 9 15 0x3e6d62f6a68f0f97aa744855a689f28296b7a84cbd44cbe4ca3d4f94787c8732a4a9d6e423e4e2f54ea2c0f9a9c85ea3d66ebb24a3d4f99e8b33e43e6a6f59088bb460aab1f213ab1869191a32543516294f9053506b17cc35761f28b8f926a4b3d55ccc8c93d5989bc657a2ac8acdda20992249123556d1828d12c438a9a7b1a289162b3869052449c8adce5128a96120d4b2127e8686d5f89cc549ca24a590aa4558908db0d9f8a18a822d4e8f2ad4ad108b34552489052434929d5625ea74eacdeb3b25211e55b460a7a858aec852a61a2a42a51ed12c47aa8453952589426d8a8d10a9265165593413c909a32f7a855b450d829c40ba8b97897bd64282a9d124bcbd053d4e42f51124957a11aab68c154a29489265410d3212fd05153358852a69d53cbc8693ab159854cdca710aab11e1bd56a5162909155f88aa4c4294a8f97a842c4fe29ce62fe5226a992951e55b44244d197838a4c3e92245d1aa758c34908a71434d2429997bd5f32b)
(k 9 15 0x2ec57b24bd2941eca5a9aac2ee7e1a2a18a9212549cc154ac30a8a127ca0484ac4528a5b69f248cf92ce13494a85dbe54223cc74a4f9688b509d26e46344f62bc9d2a5f2bf0f61ed3ab37a8c72ccd145c68aac3454a59cac638715e863ac52a2ac26ec6852eda3230f6475662fcb3978b307b55b4646f592a642568baad6a08561a95f215b55af60a13f38af64a8c859a6453936b1162a530cab15658855cfc92c8c21676a1acd3208553cac91c954b0568c44256a68ba5e24288aad120c63d9435dc5cab59890aac254f655b1c485572b2923894e2acc92c52b0d918434326b6c7979ec4a8955d97e932a248a8250d3b14a50c44ce567531665052b2390aadeaad18e5d8569368caf48cb1d262743464ac73d85fa4c4e98e7b052a1e6ebb8b8a718ea52ed863443464b3d07b6188ad064a951a2504713464b05558bb17a68c9452c5c52b0c3e4b33467a187254aaae661a29512a68c141427b4a9a2c310a10ec7528bb192b315a52b1cd122a17d4abd97c667614abb040a957664a9c27495978c6b30425f252a557608bc25f2a122aad5fa4c46a827c8ad2942834363976959e82cca5a0a54b6922d182aac2862a2fc559534788f2ae7a957c87d2849552b0e56fd)))))
(br 97
(br 131
(br 149
(br 135
(k 8 13 0x27468a94a916a7a929689295f929829c4788a52a41ce523f5e20f1829f50938acd422fc85454a507d508b752c15a24155308d5889b82b1deb490975e838afc5fbf445add3a12268c143e9e54a1c4688e28f1662757a9b2dd623c4fd2dc7e96ed1508458d72f07d64ac42153633d16bf54c942fc5f99f25414e22a45fa0a8b5b92f2fc5d8b3398734e517057e8bd2949d127829c42c49cc158e68a349797e2ccbd3460afd116b73dae4274aa22c58976974685b63e974d8b30bb1ce52a12749497a244d182ae5fa0c6971fa4d9529d1fa4d952c720a5ac350a26c37acc2c4a9499cc4daec278a12a4be2d4a937a2c2be9fca54d2bf390fa84d263e9990d4a576973885a93a551421ccbb097276aa92a1b27588bd5a9c44b96a5da3484972528b94ebf51e95)
(br 95
(k 8 14 0x57d3ad109dafa545346892b5f4153a93152b711d494f127242c36be2760a9f23e2e45ca8442a751a22a495e2a1139829e2b97e827a756e5045ccb4f1548b7054b3e4a711fe2e6232d504495425a97221552f199a2c436be589723c55223c9d14254bc482ae5fa24a4b622a9071319fe9b28e7fbf6660e2930e29f10d2e63e3388f16a7139d7e4e9703c4e21c5f240c9492c353a5a87524f25508f108ba4a850d081136f13e90b255494917c39a348aa152510aa924e7e885388fd92a75a20c64fd2747e0a4e96a3aa7c8a8b749e0a0e3254eb445a8eaa95c89d2e41e653150631c6530910d46952274b94a5fb3f24a86a12435fe5449b426523fe5aa0ccc0f22a93a39c9505a990586c9d2aa3)
(k 9 15 0x67aec4a89f3c50538b1c1524aad44ab246892b058f838bc493c153e2d493c14548e2f167a8c255767f8bb5c8d1176b9272b118e5d9fa93a2a790a38aa4e23cd15da860a1728290d2a67ea31724aaec86c9d6a2845c8c75296a58a3c829c45245497c7eae62a2964aa37887f9e2bb0b327cf11670538b1c55c4551a64b1cbe3c4b52ae93c153e3c4869e32767a8c8f5f12a152955a9e22beb116a9507d284b94f89d4ac164e2c4a906b548929729323d62f122a0e35f938a513e4eae5fb05639bc234a92f8a916a789d5054f8f12a59e1a24aa3451aa47f99e9b5d84d952c91260bea38f8ff5da34172932ed1a4d8a354bc58f2316a548f17e850a94bd1fa38ae4f21ea68a944093eb50f10f53acb4fa25aff4daa44b5fa548a95296ab95187a9a250d6c4d95268943490c94b51e274bd4d95325078a5b3b57d1ab92461f2689965a71589271624cd361c55224b5322a92b1d0d93b252313a4ec38d7d8e2a4fd5c91f7fcb52a0951c63f2d454979fe8f8ff5da6c34488c352a1768f1bc9f9283da357244486a4b3938c9c295e2488e2244714a852a55422cda255cb6cfc5867f1549cbb14238a531f5cbf60a97)))
(br 157
(br 99
(k 8 14 0xa5125529527d13a3dc9d4586520d26b909524f055c89d255660b7053c52309e47d2a971ee464fda79bc41479a48795c888a34fd4ac3d4a2e495079155264b93949d3b19097b19768d589ec255663c4791e2f71493e9a3055289516641c648d5886f224951929b1624a9ee8354a143dc25ec3055c8c91723f53b0525566324972544dbdd5220c8792737a4c8f97697589c425493c157246468bc49512aa7c154a25c3ca4c9c915af8d12564e29493a76326b1193886725c9546aed628f15f2f8e291811eb18688f688d14aa360a23de2255921765f27e3c95d96cbd2ea3)
(br 134
(k 8 13 0x116f10a3648bf1a2a317651ac63217ea92ec548bf2c6329778cfc2c4e22a5462dc68aa2a35f8cf17f51918518bfb6aa44bc5493a5cafd16b7545e208754ad45a90abf10a4bccf4d84fd066758aec2d485438855897e971153e8b10faa922cbe1527511a4ba145b552b5388b55ca8e33330bfa88b19f9052fcf1344b14e882cfd7627e4f33c8f12554972445514a93abf51c9c2ed52152714b85aa6c5884aac4b9a8a5c8626c5f92a5daa4aa136b30b34dad41c536b116242aa4ce162549ac38a6c3d936b3095388b12e4f6971a22e67e5996d3a1364aad45b9192de72344829c52e3450a78a74789222c2b5564e242aa5170f12616a714b8bf5184bad4b1162a346827a1e5f851c95e2b10e21ed2a214879c516b54d822d6a42c3c48b249384792bc552f7)
(k 9 14 0x1467ba844aad451afc43cc93e9120e292a8cf750835a8c8b5fa041ea4ac3d0e564b1282f74192e464a0afc338e2a145a748a8712c44b88545afe3225cb13dcbf92bc4454752d50e4a8717b8a10711d4beb5518a32c28fa2d7eb92327884ec648ca4af15f892aa5511731913a5c9e2fd4b85499c9714a5a92b29232285fa2a49794a744b8829c51622a8b3dae42162a94a32f18782fe32274f1a49726720a2a57e4a905255729717e5c89d13a4f388a525482a8443a0ab97e8951425acbc4e9e2bf5484eafd6e8b9facc3f519999eea28810b5999ee87a4e71948fd2a494c667e49c3de2292afc93c14253494ac3c26d7e5885fccd0f17ea90715fce5161fa8123c58a752f19a985b3dc879fa415158c8bf54a2c8c952465057ea5d72bd0f7918a93f64a49c3de3a92b2427a38a92a18ec3ea64b423e4a91a84495ee4964ebfa28b34b4478e30f0a31c53a54afc7ba86494879ee7154a4e059a967b0f7ea86522842fdee12eb128e4e19ea37e8a33dc1d5463dd0aa113f49d7e116477b9c5532578be4389e25c9492950a21d5211942a1d3a0852da4c870fd4e9edee20ab91e24ea1443d72589052fc5cac63221eb97e9ed2e23c4093a47a34918b6a10fa4085f2331f5c91e972662f91e2959ef116e5484b53f4ac4525b088d2549d8f88f3c48ca750abf518a10e2970b996a8c4b52e87a3c8798c5c87891eb75094511ab9588b93c5533f5d88f1fa2e4e247a5c9f8b94b947190f716e2fcfd1f5c85bcfd1f0527254a2a464b72a67e2a4b713a5cc6666234a97bafc528a5478b71c6525749721438aa53a455055cc3c2fe669f89797f330b6a157f3f8c8978a95fccd3f0e242bde4a4a4b2aaa2157f1987bc516d1)))
(br 145
(k 8 13 0x27c2f53e274f154bdc4345fb464e2fc78b4448c3552a304aad49d28dee2558e0bf545eed10ff43cf7a8b1d1a2f4d18c8b52c4a32fcf90e2bd17217286cbeb6c7939ec1668710e9517a86afc3fd627c8b12fd66719995312a3d494a549ef90e20a49c6677b27c34929252550a52499c34e2b3878bd99e9d13a5a89f33d0af10951c53abd0549c652255314953a27de2f97b8a92547f9dc5f99f2717ef9518529525ebdc5e92552c14ada4aa31053fd462f5054284a592a92f4e29563a6c255f211ab128c9b0cea98688d142435434a9c42f4e29b10e4b546a927811a5ac261b2f21acf3b81e497235724aa94588f24aa142f9fea30ff518bd589c58ebb)
(k 9 16 0x16e0de41b1d52c912f869a2f11ea5e894a8da2bf16e3f47a92aa911154ad447d2f3fd527ea5e5a28e7fc54285532516f290d18885bb462b4116e0b5d85733f548fd0e2a95e82a6236b24a8addd1f68cb57e1528697311177215a286863ae6b22e4d14365f1525e5f8bf5b88325e6f2da3e8ea5a50abf54c95e253553292868929c43896eb931d0d16a78942a9a684aa1471678fd2a57b2f0b514285468a5285fa1425cc5494c947a9e25096d5a9c45662a92a15523e45fc34d15bdae1e0f72fd7b5302a6da8517a9f1bc38b3dee33c5493a4e4715adb51507d428e2bd5fd1c5ca1a2e471678b916a715ecbc5c9062167a5057e4a43897287b68f721d1f1294bcbccf085a48a1928b5274e2bf598bf33d1f215a210aa92741c4ea6787143ad61a2fc8f16a549c42fa4a2753d418832fce2855edae328b08540892d3443ce2cf17f294e85a9c5e2232850b14ba3c4b57e2d413ea6bf8c88cd4e1e715e80c6a31c65e7fa5c24a4ad34bd42897aa4bd38c3d8e2a5251fe970c78f89792b2425ccf92bc421471509ea4ac3df20e2971094ba8c4096292afca699e928b12d62224abf97bc43a96a25cbf4290616a6f20c4a65e9738c640b54a9c6522c4b712a8516d2f6927197c3e1a9b1ea5c97a3e4d11fe5c97ab51fa97968f90a95cb1cd109797c35e211158cfc6890d344bd58d1c51b3c5c8b131cd1136bd4bcbe3215954a1c4785a9424dca4e2951114390d1e25ca1b3f0e2c7a6ac426e1a434d15b85a9434d47845a130d34454b1cbd38cbe1ebb))))
(br 123
(k 9 14 0x78aa45a91a294bd8c93743459c6486a32f154a2c19e3457abf9b90d8c85297ac78785ac35e29b26226ca943cf1928670cef1868894c4929314fce2b38caac54868a04f11525eb1d364c454c94639521c5255ec65572312a0a955a564a98846ac4a92d45a952f124f0586943286b1294a968cec6392a31e6215678be4c72945f92755af64a09b588955ac1449c9b5abc61a17f43688d14c4254fe4dc942958e5e9a319919ec7a8f555936466123c4971e26489b5f8bf55ce4172712a49b78c961a12f1921ab519ef10a94590d12ad14d8952d59ebf10d38a4a5c92a2e632ab888345e263c942ad2a2e5a263c7c2a4d12ac21552bf928688d15cafc639a3058fc445c92a256229284a91238d7c235127a95f3282f97e3fd7d2b39648974452f49e0a49c93c445fc9454cbde30d9d8989eb390a49dc5c8e2ab5498f1907ba193524aab4f9254658e3c4429e32568c144f98f0911f49556908f12adf2494b9156956391f4951968c4646a30b912aab88868c3c6885fa2c9b5085e966655c843acc3e4b3508fd567119296a8e3e136bd15619e52b3172d192850a74b914aab17238af46789733d72d113a295724d8655588ea532525275389530e2ab42ace3214314a7b1494f5f2a12e453972d187888b1c28d72d182c7e76fd)
(br 127
(k 9 13 0x1354844862af5129534a96497f0d0a9a5a0a414bf292978c85aa0a4bcfe121310a95cd36971978cac4093e6392a4352b2ec513883aa5464b1d360f15d8c99fc65521925c83c5734b38a7c538e246572c72429582c8c1f271988a4bd62a1565fa2e3e26c54936bf0a94a8e2c98685cb1cf918f311f22ad52f50528fb2114e5c9573f5485d9f4a72e58f19919212629f8aaa54b95f8b6d2c7cd7d9282c3427e89162549f4be18d0523e5daaccf1573f38828a0ac72a54e29454902b55cc6657391399883894f21a68bf7c8f919286a32a920a1c5925aa2e7e152b529aa15d8b911a50b445a912a90b95485399c8b68a94529722d45fa24a554d341eac99c8c910aa1a6be61e4752114d95a8495ae4536423245da85f331176172bf8aa1ed11620b945c542a4a34d5f8bf484712c56a10638ce44e9234d64c3666b71a28a8711f2a3262509925f9a28b8f8bf2e43e54652d2ea10d163c1413199afc1d4857ca8d422fda2194a55cc746383a97b4b988344f62a5474b4b85390528d72c71025094e12e55a8d734b528a50b92a546ab05d9785ca94a951850ae4a72f4d182a5e7f1914223c25abb509ed2a13b0507f3da557228482a9c3460ab908f4b8b93da567e284788f282ae41724e67b4d3da554a2fcd10fe2168629b3d4795305d98d4255cf4f6957cc3e56fd)
(br 126
(k 9 14 0xa49f2a1344b90f95082fe6a4d5114aaada217f355c9c422d72b7052ae57a0e2cf25f156895f19cb715338a925ccbd67190ab157619f83888f1c573515e878cd46717248942b7091286325f89d205372f598ab4545ba3a2e65eb308b5493622c9b4e89555b3da3250e220463cf4f627a20a9d59d24298ab275553da7af9508508f2952930520aaa935b09943dcf57212a5ccf43c92a9e84592eb982d24459554e8ab1565c9ed2b396888b116b313ac710a5b85cb44bd3dcfc2e47d6898e79166528a55c93917a549a36d5567e166850faa5a4cbc0d61e692c752cf6333b14e524599c45498e78a9e5e2f43c4faa95f8bd14a4bd29549f41052a4fa48d4d6671929150973eafc0e72913b490baf1828a9d2478db5095facc1d57ef95083ea84912748298e4950578cfc3c54950c542757ef968915294a696652cf452915468a51ccf2494bb2f097455525eafc4693a524f15285592e915e89768825ce278a74911a21ede225e927d59c157220a9d12e3cb1c398599ce86ab0ab25255d5d2f4b9534449daa688d0c88cbd6607e9d4a417e3f39aadf27103c92240a944b94d5d87d2450939a8652294d16389724ea14e8bb1228497438923392da48a127355888d343c9221cd432912ebd094a849d2b84e91a7313a5d34693050e64b976ab5c9ec535150e2a6ce55611684974425f22e475a69cd421434d52850d34971a2f94ea3d2b2b)
(k 9 14 0x14252a2cab16250aec2c4bd4ba2a52a6c509625c8b12e4c9789ea116a10aab10aab9274f51724ebc4f6162f14f41ec6d78ae67e4e49cc14639a2f152a2b2b0ab10955a54b93468624f3b0795296a2acc74a8956893f22d095cd0cf617a50ce23453654c8e4a10a4bd4ac78c854cdca7465253443c96a50e0a929a29514e8c8a76884daf4a59295115663d0c93c94176aba1b452a16319495e2166950ae2564f050529fd66f15c9ec494b95e89fa2b434a93f13b93a871568a121722e54ac7788529569526e38b45f28f95c442ee7e22ab52e444a7444aa61a15250c54a56889d043a149d4d88745bc56622c9d14d58c35f213af522a2e45cd353b0d028a228b44844d361a4fc8a9130d7aaa43d48954942142631425ccfc3c5528b8a841cfc829e27f20a8b52b4422d724e8b98683456145aa453a75ea27422d52508651c4b94e94b1978ace7629a9d29490962a90b93389b9730545852cbb82a34a90f6a108b82a967e137528a55cc162ad11221fc8b9b8e62c4c986894a849497f534e8458b14e943055cacc3d450a14a5a989d436be3d49ba850d2769a94be656b7)))))
(br 93
(br 145
(br 131
(br 147
(k 6 9 0x67b4431be415aa527a9515e5fbd5f32928a67ae448a622f612a884be12933b884ac4a694d84cbcaf2fcc6544518bd4d92a4698d9f0d1724a8718789912b5f3f8b95f84ac3d2f2fcf6c7)
(br 140
(k 6 10 0x10e5ecbc2e50e31d26bf2bc388b29c57226c568e28d86b3c928b516aa36781fe579ee97170ce2e4f2c75285c95aa6c5cb50af8bc9562f10b52f40c63b97d0a1c56ab18698f09)
(k 9 17 0x4999e58bc478acc2c5febd2522b496a55e24252d7fbe456926c70cf4b5e24b5097f9091e24b5097fa562e43d4512d4abc44b5095095a4b52aff7c858cb5a21fc2c4e2931724a8e2254b99694584bfd8e8d18e142f93447c9a32916668ae42c432a65a2295721ed2ac79683da04bd4a445d2a59ae42fc8d569721ed2ac784882a963e4d1a29e47c98e4bd4f4a9a22cc51b459f2d22e68abde34325e31d7e878c72e5622fc5cc3d266790d085132b5869090b178acd4231c58bc55b49052962f1598b1638b186c942d4b1868a30ca43d4ab1598a563ae4409265292b4c84999f2ba0917434c722e63cb4f1212bf08496b6795bfc95a1b0f3d90d3fc4cbc5f245c84b1c84c3453cf653d0ef112b45d72ff58a54fe21e67bc4ff1e292929162f1a4accc7098a65e27f815526f156be4474f94c8af2fc568e30f3fd630d4d8389e2f907b0e34956b1c2b6922c5062c4e30d099828639f42fe8a7fac4a125278a8aada4899418ad23aa2ac4e2d10e22c61a2b4a5639a2b9063ac298bc463c454a22f2d1758bc25424e5111177fa228758863a12bf063335095850250bfc143618b9a286b3d4643498bc55a1ec668aa284b196a12ff09b95b3c3c4ff8ba1a3c4ff68a1d321fe7d0ff96b347f9e296cc45f98e8685acc5ff0938a551b5117e33cff19e7fa1ab521abfa88bf21acf08da4bfc5f9294359e0b946c35ff513395e2e44c97e5a91b0d2be1e254d14f4518959ec445a8afa2c34678ce2c443cbc1432b97b3ea257c95e217287142930a54a841a95722c5eaff0f14a8755088d68b3c2c2f127aff4a929162ff7a92517ef51e27aa55a2991fe5e9622fc5cad50e1e3253d495499c65aa9)))
(k 8 12 0x24e7b0a5639664248d212424ff5149d2ab910ad10f109578d0cf7250f6978ab848f150882c45a226b09869ea50c69286b10e27b09b6389b5995268c749a9a22c552f592a6494951115a19e5e250d550a197cd612162b309fa1e8650cf695344a99291d13584cbe1a4244868684a550d7aab44ae7e18e4c4b17c9a28d2a53533812e469acbf2c4cf6310e908d12f5633f8c8952a44a98f3110620d8e58c469362ad076754c641497ca565a2560a2e45cb1ca98ccad464250512b3116254c341c4a72e58e29553190bf2c69fa12932f66a344a92f632ad23a256129890f42425613311a287a130d9a84696b0d54a665eff))
(br 149
(br 127
(k 9 13 0x10910da69357cc3c90a123e4a58791943e72ad1215a8ad1c497a841c69a7987adc78a328297e4b8f9b189715a508bf334e24abe44aa961efd07ebc52d0fd50c250d7c8b120ab720a2929596a1a8d838a121e9915a7e85096b4b5bcc47897e272ad15a508a12f52afd15a7a8e23c87950ade1ef9a99cc43478be4ce458ab21ab51565a9434d5b9172545592ecd12e55afdfa4b50d18e0f330f92b556415424350f0bd9f97f191195895682ade721c4ad4645f9e22963282c845fa3282c244d5421f2a14a88ccfd09568284e2f95bc3e5e29687a844b54278884a3c789427b87a545594a29542cd0952b4f621e22e3a25612a10e2ad7cafc254b9a6843cf69552c15fa2bea583fd2c8e9516214b57e932d4abc4285fb0522e426be42542569362b4b97eafe0e9313996867ce49ccfe321e2ad24241e5a1fa651d61242a85f20715a94b191f28391d425faa1272838a57eae50214a5cc14838b952bc4568a55c8e20e2b949a5c1c572bf15aab6394123a83bc47ea0e5c9077acb43e83ece59f195487cbf4b5414415359c9073e5faf119e525f22a4546929895fb0a360e11b07294f97ecb5212a22d69682c352aa3)
(br 131
(k 9 17 0x1053c43c532bf0a128c788a17eace962cc2ce96995f8bf43c5181cd2a5cc3e868d12e78951424b3878b35fbf65e7b15f4782ed7c3fc5d722beb94b85b25c9483fa558e28c5f23d735f142af84b53946d7d1f171a25c8a125dfb2f829391fcb10a9235633f092ac6be11a58d7d1f170ae05e952e471338a92f9511724a8b9043afa551e2fd8d3f2d8770953890d5497e963f52f2f7885cc149f8b932942434f223d1a9518e789518690d5cac42a4be2a64a3c48d24aa12c4509e4e2116651e47ea12a10713b91e8d4a886a34a8a12fd1422eaa5732f878ad494948b1638ad789c4a18c73c44696315af911436a293a5412b2d43e86436a212ab131e4eb92225c8114ae9511e56ae4879c51a2853625278ab445a12a105d4aae5fb2f1e22b438a84b97e8ad284b946871234b91511c51ab16392d0e22b4a1928b1434f14a90912a575cd2cff175fa4c4781cd1ed14360a4a4afa3d0d5a8a13441e4e32907149c361eb70ba2967b175721732d1424a9675f07b5cd2d6a07b23692a1344b92be5ccb45cc9e0a21b511464aaa49285492b2f2362b5f07f0be9912f9292f8a9c52650cf74b788952e4334c645ccc828f24aa1a28495788468fe952a5729321a5c95178ace1e02e6868b50952434714d98c2d438a4aa1408f12827892596cec4698d522643da1438a35a22672920b0d07f26e76318a89c4f6f14aa8c3c52a1c52507f78a55422555a254ad5ca4c15150a6c78902a99292516b291325abc4e243ca8c344083fd44f6f14aacd7ecf)
(br 119
(k 8 12 0x22e888b728d150959089596c4556f901f2a396c5d421265ba8c499152951a09b99d4a9350b363225a8a92d8ba546892a5d63246452c5d1d96a8d56fd0cf19e2b526973f63219e1271533e332f16efd5082848f8aadccf5a84fd464690aa11f2ad2aa28d7212e3d851d7df3411463dcb52b110b92b5464c4afa2ef94abf557092227e893173430569427aa4df28f27a294a11e6a64248d2229297279a19ee2e23c0e63ca5a7ba694a3444abf4399623cab5f3531ea9f94a8a899344fd0911c4a99cd2a21562485151ccf2ad7cd0d561ed1525255a943d6a628652286509a27955be56f0f)
(br 91
(k 7 11 0x1423cbe4829f361105458ad284bd27ed13d8cd1e5f2ab11e558f223cd166ccc4587cd4e5214a14b2156a2c66a45563e5338698c569428a8b10f2710b1468713cb441c51a29c428f6713cab42b458a36a6f5085848f2a17c9cc559421431533e6e2864a1ed1521acf1427a8b186be4e293)
(k 9 15 0x14d3e51617ef9a8a12630a17e9e23c62a15a509ccf17c8f19f84cbe6134305097e8b7e81cd425aa1a9984acc478b19988b26566166ad0651164a962f156a94534713d5f259a64c613956871889faf916249d32204f12c47ea4e9931d34a88f222292d45e28a846d453914246d848abc5f34316250d191e225542fd5293517efd4caccf7171e25c8a1bc52a02aa2a7f4abc562154b30aaf91728b5f8455e2ad11e2360a17f551f33d78a54599521ed2a82ae622234a10b35cc14cd7e8fd264ad13256a942fce2444fd4abe431cb93c5663c62a25456bc5f3431660cd7ea8422de2ad24ab13887895478ab40f3437891b1111a213295095178bf52a12af11e2ad0f12852a5fbf5727b078ac4aa254f21e62a1c423622285fa957ca3e2e1f28f2641e29514ab90baa17e8a14c8f1254bf56a2c46a3254cfc5292aac8b6a55fa3c47882adb4e6957cd444b8952e50d5989aa550d7cc265e9315a7e8ad2987ebe51e4442352aad212fd14c4696219a58c56be3f5f28f9986319a5cbf42552d489724b48895a255fa633dd342562212a63568957ea94468f52a8e22a4ad34622344669c41ece6957ebe6a6264ad0ad318ad255ea15a63222909c5e22e4957e9ed3f15a58511b29114685cc44ad58c54548e21c5a22da0e30939a55fa12a552344890a6305f29e12254aa2551a730c6469e43b93b2f9c55af9a1aac55859a5459ae4f60f1a194c3e94217d2a931f22125f978f6b34c89505555a1af9252869eb3f2662e6867901766a9316ab397c255acf)))))
(br 131
(k 9 15 0x41d3c10686ac44352558bc55212e1727123d06b18ccfc2e65a319162a420d63199f82b471a8a7ef12e5670f1622c5a211931ac61a1a42a51986ac566bf172233492d4a4afd662d57a15b0f24af17c91943c2e56259afcf168858afcf11e21636d5faa416a42db4b9425631986cbc8c9e24fd1e4655e2cc58cfc78be47c91a0e3192cd630d0b91c4aec787919232d11192bb1c4695115a42c65630d5f8599f268a842dbc4938f17e85cb44c71722e4b138c36329727e504bda48a12aa957c8712e50949c3cdb61b0f0518e2b963838c5511465391fa5d6891986afe5e9310d278af16aa93f65a2c52f054ac5068f7894b08f58a0e3218e7898c265064650eb112d468f17e8758ca4d7f170c70d1525e2a908b68bf62a24ca8ad44c961388b94f5495489ea92a17ecb4a5896d8458d255214b497ebc62eff1065a88c838c656a5fcbc3e9734107ea5682f15984a9730f0875492a2548d51bc4b39674c88d508870d21d4664651a8b54894a6566bf6891542484ad44c9527ecb424d7ea58957e9521468352d1af117228d0610246ad4e3198b8f12fc2d47987856c6433916a91169b5fcbc688d15461e2b4718c8a91649b78a361a12a2b4a92561b0f1325494226cfd2a52af17cb3c495f268846907290b1388a92c5070d8c88caa4bd12f25f4b388a958c356a3e441b445e9f2335a3292769e8d19793b0f25ad35630d878568592c67ea915a2b64af91322447922d5a11a5512f38a2d521e5630d14214b8bd151a52d5a24a9966b45e2b7)
(k 9 15 0x4565f1921a3f612cf25e7e8fd9b8b72cccf4356a19f390a567bf633171267a8fd15667ab63233e1a264ad3f420cae3499a5fb3e4a3f4889fb172221e4bf569faab0992b42349968bf57e494fd66b3ca622a712b48ab44568e3193d439906f91fa3e4254c62c5263c46343a9443926b356c5c568f126b1d9283e556ad7ab3e8622a434f57cc5c1eb178a8ad434f57ca4c2352e494f5116fd8a9f2ab478872144250e18f4959ab48a8a92b59e710b3509a22a4d178c94079588b184a1c3e52229b095893f78a4ccf5682550e38bc5094cc365e27e5e8f168c54a50f14399acf058cfde25e843b3da3250cd528a1252d17cbbc33c3e5234d9e8f13448a99e7c8cf849c65e244568fb1522a3290af958c356f0f22a0c677c545a90d5fdd4ce4344551746cc4ef459154c42357f0d3bd4625cb51164252e5f8f94d4438e29987c365e484d128426dde1e2f92f55a12178c5d1568cc420c979c445a5ed122ab18792124297946710dab15ac356e116d11a3151724751550bbdfaff))))
(br 89
(br 145
(br 131
(k 9 15 0xf131c4aa1aa49730f1923253e4f50d438205314a94af16785ca7c5ca4ccf2dd2c33ce22fd0f0f17b946cf928c931cbf43c4c5e2cf4a9732b087d4d293c54217ea338850b34c90cd50afe4a1e2c71eebf43d2a3c43c52a58c3d727b0a11ef490f14993e952e4b62b4639e28928a78a84a58c93c58e0a184c7dee3c61e9509dd5c82d2de21e2a587ae4f61eccf068cb5098f85c9e27b3f99f4b0993c44ab24f63c4bf49b1c8493a438873f94b4999f0f0b94f85aa7c931292e53e5b958955242fe9268d15313dbdce34304e9e3497b8a32c45ca4a33cbfb2a8214aaac7cbf58cce762c4bd34478a943a94a27d0a31cf73d878b445190a529f478ab476274f14244e98e78bdce3490bd33d3a639ee09352b1c5793e49b4429546cf78c9413e5e8cf0ea9f6896ce23dae697191266694624c9297278b3e962bc1bd5f331e212ab186c3c6790212e49b453a2bc346a30f8690d494d133de34b3592d16267858c94952e5270f0f167bde56a90f9aaa6209d42bd419d2d64885789f4288c2589e2ad20a848b114281a28992b652146992161a638b1294cf789340f196b24bf33d4633c979992925e58a0b0d878cf19e19ea15fd145f92e5aca4f17b83fb243260a5fa4d8e71a49091315e99e9d12daba66071a49f2bf2d5ee1a4f92935187ca42fcb5a8a1212667d7d5187c346485490ac949b1c334f919249b1e7a0e32d0f6428e305a483dcec3395ea8cf61a25ac90e24cb3e62f14a8948cf4e98f1917e17e9d67a5263a1b5119a678bd33d3a24d8f2d14b18e9313acfaf831e969313a86a3acfa8c3c2534912995b3d4233c2655fa49f34528a7ca57295f89963bdc294b1a493343caf6482bd2a936389d3dc85264274a52b8d2a367bc64a9b)
(k 9 15 0x55a123da54b93445387b4a9a23c4789fd732b1563d89b2a45452a4d9ede32505a95e63a6ca94a943287056889d31d0915e3993af52962bd094d949485530d9785fc752b18e274d13992e789c495887688c9344ab7aaa41a2ab434f13387b4758e414bf2555e9b92a644a9529a8488e24aaac9d27a8ebc509a18ab2744abc497949a1943aaa6b099589b4261a485492742549d42686ab7a82c4ce4eaac68868c747b438c91ed2a58bc64aad14631ca38a8c74fc162ad5e992156ad2c62b25868558f618e39aae86ad878a34fc4b52e4b556c718f0f88bbc7a9290f6c71628eaac639a2f19284dcf4d13d418e789ecabb18e20736898e78d8d3725829313d6123d47119e9b173191367aa573910aa88b94b8cf31cb92c67278c944c4e24d8b98cc25462521ed5678c94f51ea978f192c744da321293dafc4ace6a5b2687095685c8b95abbc24a989c6863c632779ec5e88c9c442cdc515f325262955f9295a852c95e29b1f298a4a254b94955225c2167a928b98e8ada2dac639edde4c49f0596697f1d17aad27e5f9de7b8caae22f7))
(br 123
(k 8 13 0x17b192d4264a386a868c891285fac91326697a638bd5a886a52711225094e63bf5930f19a5c86697268bf60a2f49d08a32a0a84ae4ad8c91909517e52cd10f415fab950825e327115a2430d43d32a90ad464befd64a4c5f851c164a0854dafe0e232bf151868718cab5070714dd92464a341cb94b84a9cc9d5fbf6a6334b90a33889496d377eb2452e86b50718287d8c85c8753ec64388b968c15fa9797a7c2fd05928b946411d429c632bf25a8c8b9172811c4a182c7c338f70f7eaac3c61a0f19a9ec648a95acbe1e4349c9e22f8f1a4c6420a95868829e30d92afd460a91fe6f0d03d9372f3289a96a7b4e9570f21a1ecb52fd3a0f69155c655a1251e2b92a7570955f9e347a89fc1424aca50d10a15ce29d5f84a541b6c95e29b21aa588688b94ad61e475255faa60ecf)
(br 135
(br 91
(k 8 12 0x9333a147f0995f852932d182a2c50932335221a299294ad45ca425959424c629e5e2fe2234466bf450c26a62a49b2649128652730d12c458c957e0b1499fc910915390538a2d930d2421ece2589293f49093f58c94416524bcb1aa9c57e1fc499c43ec947c9360bb2f3e4b624a4f3db3d429d17e0e6916685f842a849182839a459a45a0885274911c442a9c5093a489b422433e0a84a850a458714ed24f61eb211524eafc68b35f2ab12f505160f7412c53a14182a243d87b82a45562745047b488734ec144eac542b9)
(k 9 16 0x50d7ef120a2b466a54b978c442558e5c8649e2509727b8285c9fc7b1e2509726766bf4324bf17e4f4a937b1d2a3f47ec14b15cc1c2d57a22cc76482fdfa8b1ccc74c824592c7358991924e98e5cbf54e0bd88bf4445fa99084bf52e0bd256dafd45ca42f8ce464a919afd1c52e324bf45a044b97e0e29715a8b64c344b99a2aa949c4fd5fa74828829927183864a0a714c8889c4957eb1c838414cd388ba970baa17eae5272f0992c6227e845ab4991524293a2f4c92e516fd97842b34c91e256ac439a64c624af128654a644a57e649e2ad0cd2fc66bc5f22a24098ec90b645a865efd4992550c274fe0ff4378ab42a2f13f8b18cc446397268863a657e334b9508bf2e4cd2642e60a19d9aa578bf4f7172861c49b45cf6465571ec3d6a63d56219c9d3dc942fcb1a4a4a19d0915f54cce9b4a858a2e771f284d4ce343568568a94650ab10339529542842a6d5a68be44594e8c9367b889430cd3895a68866a052a2557267095a1d04569a24a97e2149c99c48b459af904a9ce3e244852544a94268867112225e28b5cc14254a733b36761ac9e972a78b9edfaab1560a933a5525788ab0feb916a5cbc4f63c4d108b788f7250c92d4a145cbd32324b50fe42a126506742922ab0ab125279ee424a8ab5fa755a2a5293c4434f115a3da75362045fbc466a755325037a2d524e4f14a54354456d044350af90f1a18a1204f1a89ecfe951254a5024161a2d525414cd0fe13994d4cf945a55e241497c94d109578953294e9c41946f4a52aa890538ae60ecf))
(k 9 18 0x16a2de0a788f15fa2c4fa5c19278bf53e32450a52bf5b8c92fc2d4f6f167a8c58992132bf3d926c710516aaaa0a78afd1610d64adc435929f10d64a0a52de2cf13a7c9025489f56899275a2bf5192f27d2e2c4434f6c920a222d15fa4d8e23a8a8fd4249fc752925315aa83aa765abf252c90bf3d93e4cd4b67ad44093a4a67f051154b57e64a0ac70bf4983da8d9e13aa34153ef1a49c433c4f99ecd5084a67e24d8efd82886a52a325286840bf53e971052c526c76486f1267f1469f0328e3510ff5f51b3de213e5b854bc59e1e2cfaba8c94cfc22d6e22d9f330589f4d113a589c526c75fc9422ef14f8975e807194d0d3ea36489325c8bccc3d99220b291e2fd4fa8d7e3250552d2d06b1ec50d513d9fe96f10ce0debf0def145ccd9e414f1324968a5828bf14a589bde264c5c16c2a6be6f7887f649111fc9b3f57e9363a5423e3fadd464b83fa7ccf5a827c9333ce34b2dc4996e4f8de27d2efd828a32c412a58d7d3f3fa4c9f33de2b9))))
(k 9 15 0xee716386698f352a57ef70d14894a6497e286c709b78a54a93459a3bcd17a8c919abf0cd5fb444d8cd38b1cef3d85fd44f11515fb463a24477952f547448a3ac71a254b35630f04ab24c71524c52abf2e5ee2a5313bc3dd0627c5aaa47bb1cef448b123463a74b5334e31917e389f22fc6696a71549def514a668a5336923345fbe63e988a97a8c777a544a92b4655277ae5fe17f353e4c72a44358eef92a8c0a3a1b1e2a31e1a06897b199f99c5e8bd11ad158a4c4a84f9f31f4ae6a4fe323e47cc253fa19dea308fa348ea573514f19339194553f05f262f958c2686c77f85fbe52b3bc5fbd407b4ab1d36324c777c9421495244c613a952f5261f24d8f92c4e2950f948af4d12188ea131f29c6304aa4a7b4891d49c92bc4f2436384ebbc7a9e2952e484af47c8f21e279528b11e492bc63a84b1cb6122f93fc4958e325df1d17e90bd49aaaa8f85fa55eb0939d0e1e31c932fcef0c727c93190bd31e6a12335959ea3d5df0f17a23a9b6388eb1ddf257bab45e98e2c4f9264639ed2a1094ab1d5a5c8a533505688a18f6951216397a27af14252aad19a54b4446952b99582b43da558e5e9a29b2a64a15ac708d9ebe455572a915a2352a31c568cd49d2abf7ccc4568b917e713e553251722b52727c29e4e7b5e898a3a56cdca74958f197b83da5c1227b4a9614f55a68c3c2e4f6af0b12991f548952c526224d12b6862c43cc84589213cd0d2d3db1c63849b1e4e224d12b51f7ca8c27d4614c7b0ca4492aa310a39ab58e464a2c94ad24e528ada2925969ed7a1cc8f962a35cbdddf11)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [107] [] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15

import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3`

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

def rootR115 : Nat := 0x81000800000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007e800020000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([89, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 117
(br 134
(br 91
(br 128
(k 8 14 0x44d4e61889a16815acd493a5689be4908b5859864b48b89c145a822c4598d3a6913a8113f81aac216460fe53cfc28ecf3b81a663a16a4ea652b22b237c90b30e0a16a9690a1fe2b2304ed5e762aa9d9f833917650653f94f599bc0d7b2504cc8676496161cc8b116538690eeb9a64bd92cfc12242af64b378188b2644594e7314f031034eb0e563145693a750758e88b62a349288d18a695383fa448523612bd13a3a8ad8a88aa2d8a26d0a9991d348989924689a068b569232269192b496068b12d89a46a722649d2b81840c859fa5a8b91a6493b0d3a1448d1454f94581912549d432a044fe3a2070b44e8a246a99ad5f1370b98a656b11)
(br 86
(k 7 10 0x42c8d0bd92a44928ed5c98c489729294f2314248a171309104e90aed9398e863b48e91d44532769fc9b8eea78183b57a7f40c13a9bbb4fe6310a3f93a7789aac1233729aa712288c96461d4992c44e448d34fe4e617370993fa1648d2b88c94918b19d88d2c66e95a9e064253907518e229d078d1e7288c2e268b)
(br 79
(k 8 14 0xed274514fa5a8b1285da7340ca2a0644a123e893a8d034c882ce47c891829f451a0699669092657a40d43768a11032fa047d0a13a8fa42d03392656b4917a2056a4144c8a3110e681206914e89920655c9151a74bd448631cca2a0685ad5432520e44478af5078d9112c4ed2f6562d4910a246c9d8297a85082a04aa9297a7d2868610a3590c7b29a5ea2ca699a4e97a739184249d9dd0cabcac0e75795a2cab85f16e7e9b81a9c82891a073520705538bd84878c4481c1440e0acd07340d22bd9282869d93a567340c52e2278a8ddab9)
(br 72
(k 8 13 0x7328c9922c1bd464dc8b89895cfc8b81a9c3b9721fe6ec315626441536414e72581888a9c2571139c1428e0a40e4a7d409050d294a0a3a9554ca8cee2274729c89bdc30e3689bc49d93b4dea229eae5243fc9495a9e7f0345a74416224e49ccdc9ca231345840d361dc8b51ca44588140d361dc8b51c1444d16ab929254dc9baa45851120b2545a7586116ab0cb1125255be444d03288731b489a2cbb05538a34cb341ed420a6814d84953982a0454d029b539034c816cee99073408994148dd34eea76190514d4a50592a6c4a5054090346a9c8990b81a6516c518a4e5131134da6489ae27da7828e6e5ca26858483350345a74299033ea8c22d12ab1239f8694587b9a6565bd0b81a6e4abd)
(br 142
(k 8 13 0xbd0bd2169ba266951ad45aaa4628ca116770ee675aa640ee855353a5e9522243cb14518850ca753b90533210f2448a73b91626c9d29c790c6895a94d1daab1da755484e9164113f51cee4599d33110a329d6a29c459a429e22594e853a745aa3c2c8ea8b5488b4c853925348ba9d0ea28ca734ad44587722cce9944bc42d54622461b15322922fa247d4e889274c519a1e58a991365e93b2513ac3089a2d324e86522546b53a89b2f430d0a88a744dd1351ad442884a157a06b06673a1a15114e9395aa9cb2810fe518a340d4e10aa76184c9d40fe753b8db2507926e53a173f426861de4a857682ac94538f761a158a15223c9b8be853b9d41aca79ba168113618c7751a656a2348118c6187353974156949de8684986156771cd4e851860ee8d1754f4d0ba3a895be4c6256632ac753b83b0fe5f1566740c953aa1)
(k 9 13 0x3ea74a1132c324288894bb5427b14344dda4caac3c5115a8a14a5217687d076cd2e5025ea8c92925242ed5ea6c768ed50889bb489a6556619114945c8fb0513a2e6164452589a36f1519dc1fced83a369188ac1d1b9b888d75153c64a49422c46268b0b50693b56a89235461f48d214898c6b51628b0b942912bd4d8c5102b55090342d132ac3b9025ea8c9ba0640e16196268b0c340cbe3e50b92822dda5ec2e6e44627314c82f56a9b07f40894a9ac33ba6441586494fe5350b5aa84559133d9864c942a909ba256a335324a542264b5408b53b4a1548f12057aa31194867630e3628e162d451af490a1699929031e254e070b112a69db319b894cdc3de9e1f4b1a3c2e268b3ace42d5364e98620433a649d2864a2757224a5aa6c19d36990b233a74ae2d4c33b45a9daa11322f64a164bd5a88a99cbd76a6c76a2e8e274991164c943251164c8485112c9cd3a1cd42ed0c54c9251112c97c54ae53ac33f8b9495530a9768ed5c8a1929cc5ea524cc4dee2148b40c22c9d948b53143dc9d76a14a22142ea7444502458284ea057a730a94691b42888902734eb0d4f2b))))))
(br 86
(br 136
(k 9 14 0xfb227554d44ca26b511f4ca6a2aca983eda6869993c944e879214172ed85a8c3fa9c7694e9d55840d4ebb1da53aac76a0d1a0b6b52343a9fc3a8794b64a5ac2d32771f62d4c613a8358858aed0e21c3b4c61fe267b0fe24eed3da8c3092776a0d9e1e43c4aa7f0a2954cd3fa0c8fa560f73f858879388318e86bb4c8ed1037d9db192268f84ebb64e6310e8d0723dca64c93176c2d5695232859724c8a742e062647d8ab92a149d2d4c626485c94a707bd0d0b9288d538acc9c55cfcf776a1424a76d0cc6224287251ff4593a64aa9d418668b534a545ac047d82a9d5da1d56ab924e85c95469f0af3d9463b5063b4b5af8a7146b5a692328c1a54e18c7576a0d3e28a8d8a715e7e57c8ca895f130c6bb0951d5da83438a312a5192b46cf7899ed9e2548092b23272a2c4c21d2abb2aa1944c52748c868f9568a4ad1f4aa0d32a923e47d321d56253491a570309551855c6d068992b81d7d1a2075f0768d25648d1fa693a992468fa1d52234b12ac48d1a40d0e558b109197c91d169a8d21cab42a9c47d5643a56320a78dd4d0309d5590f139a9030654cc8c9fa5a8f93f4b6470128a81c944e68e40e7e1326591a0c1ee8a9694f9cc4e168b)
(br 118
(k 8 15 0x4c8a3264ca2649f21d6a041a7e8f271454289f28e970b2170717a20d3e594b4cd52b433c8b50a31e4855585a90b43469327705551af485a6a4650b42a2ca225412aab12abd16a9fa1cd44969a9f8992ac9f7bc9c4a849e86835584d686834fc644792a4e5161e4a322d7a296792d53220ca19e4b54fc2c20d072289544e1620e8b9ba34c33112315727a181dd57439b87b2a45590b3d98e26264ab1f26354421c55a74c7271324593f0b92a8481a261532aa66560ef1f0ee4aa6495af6862871f0551f53213343534f72b54a3221ca1d342a485418aca1caba1cfc2182aa64ff5113e55a764e28e834651f10a4a91d47d325ed0c4588b4c8418e53e2e5275ece616f109398d0606333a54875d8872f49f07d212339a5066342832d0cbd05318e864fd0949c95c1c30ae506953f87d23431a1422b0b4650681c1d16b1)
(br 154
(k 8 12 0x13e1a64a538849e4b509f5a945f2184fb14742c948b0ca314f228a9d7a172fb14389972b50a320d52428f917e86a714e44e121169ba9e366146cc41fdf23ec19506534eea708ac266e89a2d1a0f74294ca1a2681841cdd1346c245ca4afb10355a2d7a911f65396a23e95a26a728a81ad443bed1a2ad0319e2a72755be4bd92c04233033f841af51a44d23318ab2363644c3fae5f611b559fd4e1fc8d4e516b1)
(k 9 15 0x1272064652741ac4236834ca4b0b08cc7d274194618b2549e0622c49d06991225ec96174d1273f9274a89f0bd939fe4a2728b1328362be4539160a18494e7711a62a2d56217254f9030eeab2268b20242c8fc9de2834cc745593e08b89a86a726ea1c24b5468692869f2863ee4e29c8b62aac8f8c5539f65a8a18d9092d6868d7c851404f11f684a4a91053c7d0941847d4e84a354647d09a1cec92a131d5e845a3450ca19852a7f42d6247c8fa0c539093c686bd04252a7f21245a3506b10fe93909213434a8fb629273164af9083b5916538a150e1222d8a3152750e4b1d0a7c55622869298d1320245522455e225562834cc2cbb592368f91f22b0bb991b49d09a181a5094aa0c58d514691585a2d6218ca1952809e222a8d50e12832a247d1b549094968693a8c0e5061065191739a7853106245163992c2d7a2f4ab21251a26a107f83cc449d47011565e8b9c2d270ef130ef434cbc63a125959392a49ca34c545c4c9284cbc446ac6368311b5491b4684fc964ea302664a633f8a1244f13d848af49f12a8d5188fa4453932f11223eac50941d0df34711647d2b2a51929f0b4189f3e4539f28d1528594ebd5191d81841a6428cc542e62bd1168ca16b1839272625a94e84c745a95217d4248be47da122128348af441ac686ff125246a246d5149d4b9890b116c58084a86141977438485a9d4928695a94280a7c50e128d2620ef5140e0250e12998e9152a475152871099b90f4324e276869f1529393192848a0cbba1a65f212a5cbed0929e2e442a8df684d0c40ea240616202990f230a2c9162c957a11b4f0757cd741fd2a42c244252abb08d8490b45c6d6323))))
(br 81
(br 136
(k 9 14 0x4052108d3293927d0a20a7d17620dee45a14449d5520812aa0a9f12718ca909e3dc2d3e755cbb43b5564c9764892346c4c53255c2d213ee8e42e020ab051d429743769f6631217d893a7f1f76aac80b0d72950d10ea829f53e1d5522047511492c2d221563a99f474a831937792725da8f2124b0b0aa42b4449d760de4dcb450cc6f1a3a5532cd2269393624ebb0650c6898ec4ca72e48a1f446a9c3088d26576950752553eb9a6895404196261ed2a26e02990634a87512a9980a343e86b809434a80f75f31d0c6b5ca7e16b5059224d12a92742cff2452a28693bfc915c88d0fa99029e7f034592a9111a24b0346ca5a872748eae24eb97f90b2e49548a7eaa2ac2aa64539a245a343b8c632845c4cb24a9727515646a445b5272a82a8c6899282a9f4fb0c68920d7242c634aa7e8e2869908d32b449ac4c40d1a67932a726a0ab3cb444f8c689a1c963a26481a3496a6d0b10a44e9681cd45a9a2618489ac774cc9e029d)
(br 146
(k 9 14 0x3b45a93af91054a9da27c814ea0c2054220468a029f0ee40a853b1d13a6892a1ec6740903344de76a642660a5e82ec34c060a99ac8952044a93af92f489a8699a383c4995b68e7527c4caedda4dd4b0a8bb5594ed0e3a334850d24dd02b509ba05763ee029513e112f110255b463a80a74202d14291d13b01409474052abd9a98c5088e976816681d542cf4a81d602c30ed32aac8ea02814e853a748eb3466a544ec9c3a8d1418a1204d18e8cd5dd0d3248c30951289a2485513ad1c4c90b3907968c741a48ea0499918852766a93c057a7f1023a8754e8bb4052a0ce8b20a1163acd25468bb53248c0ae952a30337a44348f6918348c228cc4ea0ae811723e92d4152a6f48d1c2050620428ae4ea40d23390a24092268c748fa4e4d6060cb03065348a33591c057a9b05aaed014088e8912860a5d0a64759a2453a810409d572ed558b550d290914e96b1d29e24687050815cbb53e2544a976509bc334912149b828274b5a5d44d14063a8126e80c8c26cd12747e0ea5da8442b4686ed4c83cb44814049111612347404ba083429a48e9e434a466a5544cce5da1655ca8b21544a588bb789119ea6b5ce4a8c7496c05025308368922a3a3a80c8d7b0b)
(br 156
(k 9 14 0x42d371235114f2124f0129e61ad622d225adfe809371170b8988122c409bd4e405137da842165541921045c5505909f423506d1548814143c53e2324663f6323f0b409d572ed061956917c84f986910ab2ea860a242a9244ea3e4619a31d1f6619a25ccd444d167dc150226e8ea52751168523a550fe548c6284f7054cb34349da18c50aa4ea2024de4e6309ba84ea80aa5861f4854f85c91f49e0289a6e6311f2a8cf9baa43d8d680a270b40898bb481044cc4a17f903370631550b40c4c9392782c05323fca744c53a26610b28994e811130dea78eb4482a170146ad44168e22705408a9a35fe44d1f9a8ff1fe613c5010ca3ea056a26e53a3453a6e49e026520a539f42a90ab96183288d2ccdd0110ab9135408419f42a9648e94540d0665468989445c9849ac049f91d7ba365942a9c215053e841d14ca9926e8992742cc278a022a50b1f45940ad6d62529ac7c819018f8f793d34948a8ca5524a5033fd36101bec164f371011eeff4690349e0b210fa1f465458810ca991f43e92932a2ca60b57f88319c75409f6e30ba787513240a0c4094e23e85a4ef121681419f440ae5da2048d1325151a652c61561621655469233513242d231511a14e8d40ad48590742c559f90b8d8834589f2e2917ba15a2bd)
(k 9 15 0x3ecf904ad344cd15f2a10a933532152f96184ca05f75120b211323fbc4204a93451a08554bc5091352e94742b457a3c4d148c49ca926d02909e28488abe5a3474ca0c4e90a7c8a98289d21425552f90aa54c15864693f51c42d2b3b12b351525d0b99a8834de2a3ed0b26d2b4d26a98a12855e89b2a4459a28d4ca445a9055c92a2e484a547dc14f9048becd193af42564e992a9052f4b55484561268a0d1a9f16a2d5e26686f5489387f78a7468b34ba0eabd13e68a4e78a7453ad69a49d091029b10b668a754a4e6f4c91330ca74c45398629d135abc450c250b1d09d2163a1172912982a4453c75523446896b0b16aa919a6896b1d216549f65ac149889d2a652ed4f89128ec342498902b53448295248850a14d10dea92770322e3aa71225488568a0c26261949215487d9da84aed4295468ed2b247502485317f94b40c85a1a3405ca1662909d68e2063a425229b12226f1b78947476624754790aa42e48a90a83205a24c5db0b5e84a99abb26268c742551a5483aa54c63c4d13fd1c4a89540d1a2f4954d9052c7292a31d5493720c95859bc4b4a3c860a1767f095a3a6ca9948a4a6e53d15052d63a811164f8bd4d8cd2d61623b45549094b53126f210c242e2a5d9365495d27cbb31ca52aff106524328ea5ad463a1070b4766225515234a92869b94bb53307))))
(br 76
(br 136
(k 9 13 0x202a91762a4bb41a0a328af0a295506a92ecfa4fc8b14b89abca93a8235061368353b442568368aa50aed0a1c0e4a26d4e548750fea72a5a2cd1522029fc0ca2c4c24a633bd0d564949115293c05862350b256a90754fa4a82acb27103a8903858ab46e4e1f45563a6554cfc46a1648d5244d4f0ca28e6568dfe4f4525a1dca9328821551d4491d10b250eb550a9219621f4551050b6568d0d069d0c61d49f2ed038588b27d3622c9b10b45881a25367589898dc48594c93927618af21c31a6c3aa2e274521693a7f0380ad42c5160cda398d362a454a6c4595657953473a88590b4584117c7d0fb2b28a3ed54feb123e4c49897e8e50c3e8ab3f516aaa94186326c8593631a140834348d034dad53e2345162681a6c4d9170b28a44d2742e62a98093f257530c628ea7a8a66d44ce2a4f723127a2866d450b9fc0c4acb640c7f2aa7b2982bac48fa1681aad065354555492d44bfaaa336a26716b2d1e4af31d0d7695)
(br 131
(k 8 13 0x12a489ec252409ee7ebb0953168e8584ad1d362c4958a91314aabe8e9b3a929494954f89f1dabb0bd848bb7d8652528fa627576d24475da3b57737057a6cea4f92b4a484d1c94a04ed5da5686630913f8a9234c5204494fe43bb576254a91227f3149fa5627d024adda9b0874a98a18c4db150221ca1a6c7d76aee520c5a895195da48d8ec0c22e8e116ff3a86b29d221474aa2c53a45522448f0d68fa8e8b29d8ac312a2c6162f5361ff4d12b051e2ed548951027f9da204ff3b6869b096a629522aed58c2c1ff214c52aa930898922bd06190a62a90fa2d74542454977314aac415265aa88b274a9a29210d32942b451a83)
(br 141
(k 8 12 0xa7488a78ea043d8ef47040a6cea26d2212295a6c26cb13a9228ba389c9d455a444d9161628b26cea48d1e0a1bcab22c9b8ec4c3a92242ca94f8a93150b458a299af927e45c746698a9ba4a53a4419b25286a72192a9f4dc8c428fe475476287bcdd1a20a2163a22e8e5d48c813a9230fe5491a629343ba9d22c31561a2ab1a2b18587ca3ad12f41852761a54fe24e42d2330af430b353651c245026894748ceea7628d10f98fa0419495b59a26f2a298c8d5248c82b0c5852212a6f5882a4fab1245f36b10a8ac2451d277cb451a83)
(k 9 14 0x2572947440d534166f5911d9fa3f6b0fb618cd2f49d89d1c474a9cde061e34789bb42257a4052a17695335432312a539424aca76191f23f471228eb34284eaed558d12ad0618c28502cd05301369b2384a3e6350a55774317627cbb14268c759a21c9f5a93a768a109d68aacfe08327cbb4060a13b4b1a3438ed6489842a7cab27687470855095610b431f5760caab4ebb4c727127a9927415294762654c5da3b278189ba860a6bb406a70509540e572924f1d40893d4c6897a4a85798d034325619ea645c4e8e54c8e927a3c4c7daa693c0c958a39e44fbdd0a18d7657d0dda0c64253f313443b5762f60654cfb66d46469b0bb508a16693a20cbbb591308b23e9e9bc0c41a076b378668b5acc1482aec82c0489a8681c750220b5308b82c4c0e64227def43a393716a9ba5b01919034e413da22aad15589b0c6af509d44ea0c274d1246a11f8f71a29da1a7c4daa257aeddb0b14295845a8452e06d18e9052ac47d16a18086718d7617a3191695a3b1308b5094e5dc0cde0fe33a843aad4669230509194855e0729416b32b1f282c0418e8618ea64a606bb1ee45976339a212bacd160244d2b50c61a2681d2ea31d4083ecce9b0ee2ac33a6cc7431562ae868303199d3641833d4d562d4a145c4c5a86722d42c3a38a8caca595181c7426c833c87f22d425ac04131a198c7b4a8b527ea89e52d40aee46c5))))
(br 71
(k 9 16 0x1a258a451d1622553e12a9f258b53466a09f7dc14f92922befb4aac6a67327282858ad66a33e3b1311a13a9f2b2a6a6ab12ada28307f0a19cb15f209d489425d1be0a274a12063a2e49112aaf2aa9ca5646ac412b2b5889522d229d9ab0c50dfe3158630d02186952569cae468a0d1a18ac3186345068d8e85aa169f18a4ab0e0a068a0eaa252d195a749c92b9bad44590661a556222ab1057a35533915250c745c9525093a619454e55158cac27284d0e3e9f76c1c186b50a155b144e9a63a1a412a62b0d4211222d42c5558852750b4f97430d3a40c2564ec3509272070b4f9be0a1864f936b504a8a131b0c9f93a7447d4255b15f205c9d4694eb0c4898a245014aaac2e52a4e83ac0d6a9f9a84d8ab27e0a9a8a18eb344a51d50823e4133ca5354150107f1e48b5090b1d55b144d462c75864fad50215eb90b96184ae6af14fa744d98649d4342d3e30ca2aaea89d449eae858ea85db250fb5c952214419054688b42aa4468af3aae5da1561f53eb908344d2b82aa59a049d0bb9a86834f9f4419132e48317241a7e86ed152319434fbec107a1a56b9404e6406064ac3cd0d06d122c2e50168916c34e8a190b81a7c9588933e3b1309b3a8730c74312742cf3034fae495885a36266189b22c9d81c056a54c47d0739907432ae42e9e1d42bc9d6198d03a190316b434f87d9873524a1edf661d0d23550b589c04618b130cfe20c6330e3e22cc367cad2b11)
(br 66
(br 131
(k 8 13 0x5da9c5ea6c5496224a76af536217254f85da1c4c5215ea1276a6c769093b52a9fa198c5097219c915883b5524ee32a74f85494268cdcb910e53ac47692a252ed4444f53a7e86732325e8bb1224f9bc488734f879425768194853a349294e818e92b2ec142a950d3e344a146ca450c75da2346309f29d3b43252af895252a78ccfe23030753b552091539daa92e4173294eb451a34485a7c344b91a51aa71fe286f176a6c76aa57a11976a54275a28d116689daa91478491950c4e9f48c9a5da631155153976c2d628309523262a2d4223262a2c5891a834e8950ea8b13d444ed2a93d4e8b1245118f876cfc4593e8e835488109d358f6488bd41a344fcf648876cfc9d41aa44889f922818eb154ec3)
(k 9 15 0x18a512442e5364f85330d4e41b44558912989caac4aa7ce612aab122a761a043a839aad221cd3e27d093449541ac4344e6618b929c4d94e4fc9453b46724d5f6034a6aa7689628d26c559369124610723a1a7e1226c899076b0835393e107354db445c935153474194ec378af42ad062f4ab898a913154a4453a0445a85861025ea9c39a26b50fe2f552c378844af48124446a86131d156244a1928917d8789225093e56503252b240a8efb0914ad4e484a3bc64a4ad2114f397dd4ce61363b9174727a9c8aba3bc62615628f215ec95064644193948aa44e5421fca9789742a5e25bd233561c144955629d3e0fba38f140aad2a0f70c73f40becd108197d1aa70ee42cfb106c34aaad720751730168a6c29da21a4fa0d2634aa7d6a122a727c9f8be1fe3627c837b8630c68345a55621f661a541ecbb5384fd0c829ecab41bb47d8bb14c7b5a8ab0f65d906a77690c257056196a6885bd4739d7df71b11b3989fa1a2661889a86ed41bdc8992b7882cbb63a1565355d1b41a2d5222cd12e43a9161a2b94684699d6229c6761cac4598622d2555881a34ab30c619574353c7426da253945458a755c04257574fe063eca7558d11f49aa4e9529c3eced4952a514a953d0ce69f1a22a58648c3aaa53e0a3b0ced344bea91861d5a2b9469560fa391721fc83470793e8832b58a0d3b11))
(k 9 13 0xa75dae51a15e8d26d7a2f4d11059ca522be769588d2567eed54a0c172d13aa0a4a8815a8b908498d42950d13aaa4b57684dae4a129c212bb50a5414f514860a54468ce5daa94689f15253974579525a94e811364f952ed5ed0c4958a12ac550862abd4e15e2551617a6f2067f290919ca570503acfe52252a6cfc3ad4656ed08b1d491a49062352b53c7552c309388b95a27052465c8544aa7ba7d0651d4522e2675548ab2bc20e16948bb439132e5453a861c6d274aca195757e268712b61859a1c860aa94683fa049f13e9107d13ed12e4ea14eb91f60a0ea8b32aa59a1f676986ab27c7f24a28691cfc55d2ddabb14e187475587d29d3ecd14e21df651c49d239faec67cadda45867cac9124f0161aa52a2ed012e41d6028b113286bb46a9c33c54a1e025da548097228a67172756884499d2a9b1720e6692052a42d1d91a7d6b11)))))))
(br 104
(br 118
(k 9 15 0x23b1323b031133fd034dc545491d8184d95f29476262a4af8a9d426606085789730b0b985c645c8b9247154fbee72a3256147270a5d0d274cc4df24e4509332b07526c61956a34e87524e14655a1a75331d81939474a12544ea7c2543353e8ea755620c5ca7d7aa30afa98a9abc1dc4fa1a064e6a6ab3a906146ab266a1a745589d31947534fa66172514523c50e3eab4c88ac7d134ad274a850e8b134ac1ce8693c953a274157434ec744ec4c46932454a9478a9948951d5732b8181327589d1c2e63f39083918859993349e4a514a2973715563e9f7b8a324a8f1338ca2627e4a9d07f2751a3a892a8d3eb913f4cd2a898aaa563e1533aa64a3a5440e869d92aae162ac5193646ae4549732b136578b95491f22699d1d56750b788bafccc4ed0cc648c4292a5cccce62545cc8d469f7dc449a8ab938ab4691f4ac2e5f68d1467cc9e220fa0e67550d1495bdcfb898a32ac33d461432555c9c476aa8d818475573513a1428e8999c9d556142ab2e49d2153f2585b042644caf48d518b129c455627f14e29e228d22aa995828ce29d2a451a64518519968a8d8e861a844548ac2d3261abc3d8951e27145aa4ea2329d092a8e16bd10b51a6431a168c90b8aac425b474e494d54a1d16225563228aa38ea3450d55949398c846d163a0e67d23e2aa94188aa4b0b1727b0b9a188510a2683ec54e292a2e6663256a1879214a92e666274b9232f19fa0ca9888a2aa9252a9c6666172752328525296a5686730859491947442ca68610a4ad0c9faa494c663e0b9334186e2f196a55152a72585a8d3f07)
(br 98
(k 7 11 0x8d1febd11d7f8ab1424eb0df21424ebe5011f28ea02ab92a3c538af8a8ea122a712e3a206a7468245e28b1ec8e88b80a9d7b0723a476022271d5093908d89c74139338e634cd47f90397c751b0155b0440a461232948df62460e14e917f881c951505593b258185593a8d899ff1d7c87ba5a3c93b2541c8eaa41764a25e5d8eaae0299)
(br 102
(k 8 12 0x153294fc1c839294d5468109524e9aa169120e7da0546bd20e0a9a6ca9a0c6df60a140c1e1649c54bec54c1dfe991138e828d0214193dad331d92838c6d197f93513217b3551c6e16053947293fa1699031a8e5a85af60ef115646c91a4f154c849e361567109138c6df7151154883296b438e9352d6731351be492a6225a8d2660e4d49d26c7da0e991154d5f6ab3a83aaa4538a29d55219d6a8d22a2acce1f6ab3aa667220c9b2a49a93541a9c15d3653ad454b0c92952999585591e28c8f46aa44954647a7447d318a814e3eab3a94342e4a998e88f50c9388f1ee6b2b10a4aaa7190958fbe442a3e92bdc85a7e42d464fea6272b8c2d199984ea7f4514b4a96b2da1c1d3f11)
(k 9 13 0x73609f24e4267357d81ece34342e0e9f888cf0b960a34f9127468cf5cc4602146f91d42168151c0480a12425f228693a16cf53450ce693a76229f92853c448f1f240a8c8393542d0228df217493a167d88a7c42d1627e361fea99cc4cd3e40e57114789f09f1d4fa8b0fa89c2e0eb18a84eb044e8ba274ea8f116a31fe1f4e640911404514e72547a0e48c630ff13b0193840d0d01389cd8241c4a60e7110938c950151a7c14539a6ca720680a3e2244d031524f9ce0e2028f2aa81a2c0d638c04e69f60909223070ae9f5f31328a3066f0151a363ab509b7f89f848a72467f9029b1234da169f8a9011033fe8b1d12742e371514349df22751f80c953212a2d63a4e66b0b1432d626f911b9aa3b0909a9f29146d39899270954fcd5f715048a074328e8ec9df225a4da442056b1d84c948595b44e6a8a85ccd63e4e4f149c5ac751513949cf1a88469094298c77b3915214f145cd65e4d50b20691a4e4d440d3b2385d5497a3a918574766a9389d2e49bafa4185c7e4b015185a9471d28e28de28ed0c5c8ff8e95328e4a13e20546957895325441a647fa7c3e8969f53178841a3a339f502a38ac2e0ebd))))
(br 94
(br 131
(k 9 17 0x4f992952b4146b94f99228d5b4b4748e992898c9818489f5315bc9456819d46a9bfc4089b2a5fe892363ecc3a3992408a37fa5428dfeadaf88113335a6289048a064a15e627d0ff45ab56e4cca08ffa4ab428cae28e7d40c94a98a312b5313e54d17337fcc6171511b456c22148eade82236858fb42e2b4913f214a8cd15340826d027da3c2c1f522b7928c3057a44f65190b2a50620ca34f9f49489127d2b23685a084fccca730e7220c538fa9f90d0c4d8cd4952228d3efb5cc142e6562b51f8490b2b62a26c81a867109b408e2b9949032dc5c939a9c2c8184edb56e09b2168b5385d064a2d4928b72d6526522a22ca30ad45d4e16ff09b42d2a42e4ab998bb43b53628c51a269baf8b5a19153b6161c4a31da4193e64cf43b65228ebf310a396883828a4cb4a4ca53176d0c388ed518c922aed98c2d2a1173323e2831f85a0d13216a314641947262ff292ed45889a2d6e11676a674928276cc61715568a2851bb52b2d0489ec8da5690a0e862729127cfb055cbc440d1626445a9d09418a76195344d031fe40c853fe3a8293f56caa9730310a4be075392db5363fc50531789ff1509d4fcb3055488ead52528e8b0a340e3a5908b8984890b25b6cc49288ecfd3b54d460d28b276666b5b828d13ae8a344de228d134ca665acb47f8ff4596b1d1721028b276a72585c044d9538d9fe1229b2a4257133d986af23aa7408a9099a0a431d14e579533916e548b7a0a72918292d1871d1034598648515496a681186ff11d819869d8089529c4054e9b13a338ea4e5220bb1556a2c5493a53b0de2c5)
(br 128
(br 91
(k 8 13 0x13529b1d0979ce2a4bc5aa4b2724b0b5188b9991d29a5be5f3523a84c5428c40a6c999b93a5cc96464553313e1553226a929cd3b2325e42484954692e6462152585a8ece6b105908b991896966262462a4cc216671521681a671d08b24499a6a857f91d4d49ac0d3a5cc8e9a2268ad0489ad4266a627666276466b13a2ae6613f42c756a599790b48c9f9724fd3b0313248d3a215726b92d5422685848ff3c4b58e8ab16a712643fcf145ab62a44d159c890a133512140c81bc63a84a169a28c9b0855195340d36731094890942aac4890942ae64b310e64c89923a48d0353a4a9b428539034dcdc21536f12068991d44cd2ab45845ab44593292a6d2226c992068b24240c999ce3b4d246554a71029b81c953ac5)
(k 9 16 0x11f45c550513645b147d8d64588ebc4a9bfd36b51e28a8d67dabc8592340d3649d1f31445937534090b49cc54ec9490a2a9183fe6b15b389aa17211329aa5b2715d7f8855cc8eaa42d15988b545448865619fe788a730d73358f9051ff1d1169faa49c9e25aa26071619234c99438ad63a1f72144e0b5122a9884eb0c3893ab51fe48d3a99aa9057dc9c989f68f8714551f1398fb0cfb22a4dcff42c26ce274912070908f9cd2a1dd034894d1c51afb102469221cc2c9fd1f4ab0c40ad6a213a5c98c8aa3a58e3ec310ab50855c9fefb3a89b22a1c63a8d45cd65e26e97c0d1f1374bc64d553181835c0e464bd3f7d93f8fa6c26f0991937097a763b551565ccc6064fcbec842447521573398f88540c38aac31ae5f7351024e96b4ecab2e49d41a3b270a64e9722ce9d29eb3ae44883d40d3b37358952144a87148aac42ae6624863f0b92a8c0692455629d731f9a848cd45491f9abfe2a11545aad8a49d1d24e7f957150855191614655c2421556fb031ccdfe2446155a2d1b350f14588aa2d56c5978a3264459471f24e147358593307148a8e3e7d98aab1462471f3f87f2bca0a5aa385ae64aad))
(k 9 15 0x41916ad1fe56bc41e31556be419ab91232582935848c912a329e223af98dcc43f8a99f52264c942460a7cb153223af93b47ca12731f276bc43e509648f94263695105425220fb059cae44c4ea489310d2830ae85a46aa50d31122f911f31c250b64882a1281a0c915c820eaa40d92ed14954d3550d230513193a86f9388f940c5cd54555da7c9d51d0b954e16913ec954607545a744e88b55a44648f948d0c22e067ccc426c3d9371b10348aae4a474c913a1d445a455725aa88b2127324a84c6c495f284aae628907353936648ed28a5abe464c26621d41cc8b4db241ee734d94691929f48284ec94f13a81338d9846faa8a4a8cfb0548ae46492222c9d13a40c8b4da460a29c9b26464a75f22749178b156e4c541045a067baae4aed25a2165b9868a928b78a83b4ff2f818912c431a0619517319ac248e8a0c545b98b258d92531448adced55be447672819393b51d24e1f4c597c55f2f156c4c9898a193319aa564d6121640ab15e8e9b92a449f8289132432536456624558b1b10549ce227c9111557b253662c953213f1b105489096484d9050919ac54e34922b318da542369182ae44d4e20ae952e48a8adaa27bcd60a71488276927ca2a48a6c2460a8a9c68e0634dc7c244814d95c7ca2a7164c954644c92be418b41282f9263358dc54117311fe28d72639ac255afb)))
(br 124
(br 128
(k 9 13 0x12530423c479bd3228c4c917135b9271394cc4c4e626fb60a347d83ece72f898991f6c111e30d427dc964e9d09b92847d143fd329c88788c551a183271362664e5bc953a4bc4bcc18fbfc88cc45da4f45968a11055b8a160851bfc5496e4d995332f1fe11347d145b9329d32c444e851a74819868f938994d881a656f258ead41563e081c454f3526e1474b7fad63a22c16a45cbe264d4b78185ba2ea68f08fa2cfb9a91f49e225baac979164191f29cb53ed4606b47d16505332f91bfe2a0fb81a7481a3c7da06ab0a354d1e4e9351534cc4557270ab81ade4aad11a4e84ec8c4d916b58e855c4c4c9571516b1d56861a6446ad44c8992ad1a56a2c26481d363a9d5b82ad3a2acb546cd44689d5384ea356a57481a2c979dd331d608a11566d0ab509031dc5ac9d331d0b78190355ab461895b0e4e1868f2dce64aca7157b7a8b1d81a764ac5)
(br 137
(k 9 15 0xb126415f45d1552cd11a8ead49ca225b89b2dd322a49a99e64a8cb72659a22223cf14cad5da3b46496ecd2767a8906096f294753916e12d833d1464f5615b91d60a760a2dc4e56f051291ee632656f1d5a87533cc922a5a8a286d8aa6cea9928a8a96ab7192426aa23b553a96ac176a8426446a9251d331b3060a1358d992a32628aa643268a19ec99ec459a1354559ec92aa99078a0e7b1176a54939822dc5ba3a1fd270f2368af31a6ceaa106095e75508a34ab25da4d495add271464c96e514a1d2e3a2de5630431a8cb764bb53a2744c92b4ec9c8ea6c4eadd6b250204db394744eb264a2046f0df05454335031b1162a48b16a8166ce5251024588b46c75322849d24a50890a2c4dc953a4c8a12ac33516999c99c558b5264c6102a72ac9d265171d13ac95b845a8429d1d22d3ab708b8ea6426a8d9c83988d9ca2e3aab60b143b509a1a7233d46131aea2a8d2dc994588733c5ac749c8b19a85ba2c7ba0c5467933258d8632a4b114376a644553522aed54cc6870c5369521b4a94194649492d4cc618d16c91461d4994591522b4142440d1545bb4c73747862c7418d6222d0e67cd42dcc581a4f254e86308b929d44c51625e92a2cc6b722ab1045c959218c8b76a1c5ba2a117317683dc9cb792a65e227222d8a93c9462c5422e3a4252792c4418a8b8e8849fc9126e8b8a862a748b92adc48a1222a8953d397d87713c81aa67f53903236cd25f1516f97a9f3945cd449e222071d4c535a191513a3fd2d2792bb556ad)
(k 8 15 0x4bcc11871b13248d5a099a0a0c50532c38dc546696a444cd222ed13a88cf512127519828dc15423b5092430522a05d142589c4e7498289aa2a714c59b1b30417664d159a76828d92cd9ec452a49cc1093c554249d82ed2061332782a7493850a3c994dad64a1165a9573919a752ec2ae0611b5946e0ac162840c9d2adda9681c556cd9ac442ad9a3365b1b2a647d2755811b3938c7d2748dfe156a38dc5440d3a8d909287112230355c955afb)))
(br 129
(br 131
(k 9 13 0xea213294453e3689f40502b716e2de2225592ad09b64820522b732652c524a4ed921929b2dd193145b993259485caec98ab42d51a5d95a14e952d53f3d07d4853e3252a2ed032588b346288b5b85bcc45bd34ad58832962ada0830d9a62cdd9222d092624ad2acd152ad888a92343e942b708d204992dcfa11a8f2652a204c950b342ed322ec671228b46992c594c541b462a067e49492c445256a2658b01978992028ca344e89956adc4052146932c516a2b4b5478ad1c501276a74ea7c2d65d16ab78090188aa4669015a8a12749b29c9962a068a142b509920516c594c7406531a2cc99783081fd42634686322d6f2b0a34ab26522a4b51559484599b2995a545492a95ab43a8759589f11eb525652b915a4f83aae68650d2b318883991613b4696f298485bca692a10a947ab45895a4f92b318a82c952a491e23c389cd3d0a34cd25434514329c71287130875a87144d4342cf531099328ea264c15ad2543298e850a5428502368cd4aa645092a2a2956485c98d3e9b27e274ad458509d499a7e9f36ade4aed)
(br 128
(k 8 13 0x1238596e2e45b99e43a3ca78834a9f6ab2662226a5088b7da74f1648c904ca2e228f12f9a88f2dd2f88aae2a22299132c92842dd164ca3c9292f9a93f4bc8b5b93588aac5b92564bc63aad09d9284ea8cb72128d9a8ad4f49d8887520488a3485a4e991462aa55459364ece6b715a5b91a4093213a85a064a0e2409ac1d5164ea3e234526a409352dc5ba045ba4e9997bc63ab5242175238a84ccbc116b74ec95921924bd56ad097a2d56c1055c94618811a516c94e853834d353a8b0694594eab46ade6a2dc26583570d24ca6a40c9489cbc27521458ad0b540a665e13a4ca064b4524a1751397aae3ac5)
(br 125
(k 8 12 0x4caec91a6a64ab456a4b151565096a4e93e3146693b254c8133254e9bc9f0669732197aec4651b39518ab0b990a3489a325d1298c98a4651a4653a6f09d9296d5c85ca349d8c8a72ad8a8160c144acc92ee420aaa5652c9173395195a20b21608c923c5092a992b4908994fcff430c94e97256cd4648ab1423292b514ca6c4853a5c8bb55c9e4aed05d8b92053e27e6b255a8b912b9ea54549554ad2a7d0c14ad2a2c4c18c860c84715ca344a851c65254cd3e24a53d844fae6569d828b5287314944fd5f9589daaa5412a54a3e565d93f2575f4fae5da264b912a255565caecc9668589328b1253a90e4c892a7d469d13eb90ea8a9152c88d4652a4bc33892cbcee33525458c7339aaad5b11)
(br 137
(k 9 14 0x192cd15a204b7948a0ab593254242dd35568142c9668c962ca64a0b728d92cd0ab468674c992c508f11684aae6a64ab65f15055b153197892a649789992adc57d6eb508b5b88764ab5e31d08b55822cdec523a668c54ec95320994ec942056b97c75395191d0c69ea5493855d566a14e45cd4818ca744a88b8c9720975950a345a9321644594f3555b15821f4389339ba34609574e8672753623c8c964aba5eaf9f4c545cac4d916464c52e51a24b5124a8b66845d5455d1695c953a911464594e99899d0ebe22cab24a4c9fe5f1d5bc142663fa86be6491d56929324ad47432652828852d63b576085089d458a14c5327f33c2dcc12653d4c54950c744584552acf51b241623a90e425154c9fd16ad97838a744d69eab264136a14c845a74a15bcac608b70da40d5d3a205431d19e4c94129f3555ab44c93a22d5a1310c7434aca4cf5188b26d42c992bb44f656183192e51a4d48b1569526a1f49993a0c1f45bae6820fb5f55e7b2b4e84ec943c51257cfb1d5a847a34459364e8a75cadc991578cc742a4a398b259a13b2704a9528f9ea6223c1d5524dadd732b16a92a631d76846ae43a9323ea74439528f19ea313316e8cd14fa1f5e22dc9947a2c3a8a722e6a24eed2668b2c9554aaad5b11)
(k 9 15 0xff509722e6221f422cfab114e99a12a118684ae56e4242ae6627e127113eb9090ced334de12a1608a113faa94d22c8f95c4440972174a1a053e1b56213e3fd770946b052a30c9f09548a6a4f9022063aa326650c4aa8c4f8de6187d41c9eaa95c4445848a2ca71274cd226faa84fa9e561bcff2063ac126ea1893a667724a6daa847a2c519f43e94f434f845d6ca72b693d34176b640c94928813e83997439a054f438e83f9259997759d57539cc267113ea2c45b0e56b74ec1409d47cd60a6483a92244c740e29d95828a743ea4ab94f84e9f436c94928fa2ad4f4348c1444b256e05982a6a9112b9a882a7cc93ea742357624a2760a7d4fae44e87d4591d325464151ea904fa3e5664a5622cd1352060a8e91d558246923266e8b30c3251d102914d9053251d50840cad1d3253b2523a1030548a9d6e1162454eb723aab60b148a8ab3fc489a492bc63a16e8f1064dd0b45bfd6211551c248aa2c60a4a9d648a72568b4cc4ad1623e673513a555452669fa56854d516514f13fca1aad4f1d13f50d3320cb93c48a2ac8f9a88f4ac9622ad)))))
(br 84
(br 128
(k 8 12 0x459373c67e851078f91f29c8b95d143a9924694f3515a234813b88d33d33458469024cd16569f89bcfe0e4fc95bfc89a568f88ad44685d4ad074463a0fb9aa34c91069923a88992097ccd1aff23e6a8b0f1648fb3266aaf56c5418627646778e91d13545b255a4760ec507fa6e7dc851a44d3f3ed1d234485f64749d62a665e47422d0a4c891514b99c8a12e69a8d22644ce61163fcad869d5b8b7474468a2a756e14d459749ba8a8d8a8ff5163b2b1631175330cb6ccd1a1733329c99132c34ec860e4cc45a568f08799bec4cc47cae9a1f67b23d3f43a344fe5e2dc97bec8f99a4e23cfb95a762305)
(br 130
(k 9 14 0x23688a548895566866a456eb9314504b511a5c8839ea14998d8a107d29e369d0b9286367b22d6e23c7d03da34b7aaae6232b2422565dc865e0c395a82a4a42242b946db4525222e49995b34469626193f3d8d84a84fcccaf38cac30caf9593f48427d3a7691a61caeaab988bec5253d31652133a3d2555041ccd3f3d27b398d8aa840ad4c39ea84c58e88dd04f116a468fa4ec4423441b0e221327f9dab1a4a54378717686311a7b5b8ed0f6c32de9223439adcbb08da29da9f9ea845b8cd234b7106c38d8b726661d9d6d88ae41bd86c59583a93e6f14eb7047ac4994ad244e99a1028db6ae43a932c590c1c20c66a7e6a336564dc813fc2e9033f11a4acd42851a61cad0a20c9f1064e98a812a6ff04eb0ce220cc34289f122c32e8712150213e711028576cfe0e0de2edfe8d11b9c93e7fb343e8bb97a86ed23a284fb15cb9379020e3292acb976cfc2e5da46939106489c59b3551861851986753b91646a4429e869f1ee1f51629d3f210b922cab4893e28421572409f5461431d2458614f1d27c3e98691a1cfc1647d4583ebdc8b31853b3453a2c3b4fe53a669d0ed1f4a72e686f7398a699b1b22c2ea75872b5b9130fb4693a66c6c468716693b33083d4c61c6eaa19a4e922c313aa7099a4f714e572eda181ed072741c61c6d333e8428952e4f74330ca34cdf73f0c3a6861d351a4cc5ccfdda27e7d047cd66671668951624796e7d4ecae2319)
(k 9 15 0x64a6b1b2330b12164c1c89c743fe621171320f3f4ad5a32464cc445ab4b9061c6c539869991e22c83568c94abde6b1911a6488b4fd6a2320a35aa7d7247d5b3fa2c1c57c87236cf648255933fa292b32423d929504a9ed9e55ae46790ead9abed9b1102428d3259a56c65fe192cd26aad131668993fd5a57c442048d1d4c9668a3324438ea8d568649ec669cc66b0e571b7d8c923a4e49f648832327527d16cd0e661a3a26329475114585d20498adc4ac4461b259a474c90fe78c455a2369913261b258b2b83c5417323aa91d428ad4a88f2ac9aae45c84fd72789ee86ad1462ac4fd727ba1adc1eeaa1ed2b118587d17664cbd4309dac7398fa87350c323d439a87322c10b4339bde56b709cd066aad7f91124288bde264544fd92075909f48a8ff9a9c44d4eab99c89abfc4fcf69aae55b190958c8378fea32aa8c9ed729084aa3c4ce32aaa749fa66b995c45f60cdaaa8aa12e44a8f156973111431d0a4a8456bc517151e250d4228c835c82249578cf49483dad67ab98889e93aa18e84086330c834e88378a145d95a27592958ccfe0eed)))
(br 79
(br 154
(k 9 13 0x23651943143399b5821c4951225d8e6b94689998c8328c0e25ba9e8625666734ec142e54614639a74b95bbb43c6162369d828a37f899c452a2dc76a8c76bfc08d39ccd6e50d464cd1f055cb344e9565c8ab09d19aab99c45ee1631533450d06a70b19cbb5fe24a163158dccc4e973230a33088f2ad0b4384ab48285a842a54b9829ce3623cb90e69d09d999334c499c94a198d2a2867b0f6735cad62223292a74b514982905888ed92a542d49d8291976ae546274b92728488f8a9430b55ccce22632128a91b88a4a297115ca8d5afb1464683fcab2e48f99a35821cd1115311f3339b04788e6b724e859f6a34e81cd1e12a7b0e68f2e6671107399a46b70b999a464cd2311b1f39b0423c81858810952e91a73388c113b8f9cd3a42c9d5ca8d6a29d571f75323e7d8fb49d3a184b52228b478835c88f3ed573308d45835d5d823253a5cc8c3048d7f93a13a55c94d25ca8d5b01)
(k 9 13 0x19a4e442adddaff23613b434ce221434cd3b110e6ff608b92744e99a494ed7b89d5388d3349d999cd6f0502edfe634a86326d7226cad928afc6d11236ad8a818d5b1904e9c4276529507e1eceab9398afa3c9d2862be8f99ae4c711768c113a2ed731104aa163646446666952e62249c5ca34a2a362368699c65827382bec8288322225652829cdda172cd0e7151821cd420fb4cce7115cc140e2952e4e60e6a12b45da541cc9d2ee22b931bb51a222cd033db6a617311a1c14444ff51450ca45a86788ae68610a7324a1ce2a67a9bb53624acd4550513a5cbb416b1528a60c1450972ed279cd6f07064c648d0c94447f9e31d9998c4e9732311d7893a5c91d47a0d5a15fa98cf1d5255cc443d925444c65ba471d5a82548d276228398241c5c93b1131d4c4464e8cccc274e6b782c041f42866383aec398733fcdac10fb177253ea8c1cd721cc4cce6b9838c12a6ff266b78c82de66133534cdfec125629ea62e6670780a34928a19cd277d92526685c1cb78086090a51a0451a3683bfc1f4a7a1ade329d8285bc14146954c885264b7538b9464b744445c541ecb75cc166612a5cc449990b26ea70592c1d9a44426c4ec9e0b2528699943519093fd0b287055bc65db21))
(k 9 15 0xa720cfb256418b73e98219d431925e5b8811cc99bfe0e4e455a147d9427360c049285bcae3223c46b04b7808a720cfb49429cb24ccce41c6497a0e5196f014288396f0178a743264a24aa14e4c97d82153ab74e43ee4ac98cbb441c64c94828b79592564c653a20c5ba253211b0720a187058396446885c5532768fb21646987078299c233257db2542cd15628447982ab20a80add0210522661c75422524b53c1c4dc53c1e0a226ab26e02b709d0790e66a8eaae02c146880a8429b014eadd9223b071865b8ea7dc146488d5b8c35593b014cb143b6263351513292c160e0f16299a495db1309966a0b0719a10b1b162c113358c1e0b554182acff7698319048e5ea198d320c639c158219a630ae338ff31a647699aab51bec44488a659a3141cdf6b114e0b931d0df620c7b1ce668d82c1d7610750861a4b0712588bed46cd142c51f6274a31330b92bb5920ab3fd3264b147d9321326d2764a06f176ff7da347fa65821325387399a3431666c383c160212564c1c569322b593011323255a4a4589871b7d8b113146839a358b2913662b260f150f14c85dbed0719e4cc0426d33255a89b41d012a68d9e2ad8a846931494b54c987070ad3fcb93199e137254cbed9b111fe22b2505898e32ad7da2608f5898c990cd47936b909b5aca6224a511132455627f222456528d0c6428c93d8b54ca6e0eed0a10e67122b0115e5d90639c860e1725da02b5888379ccaf2ed822851b13b1108b2ecc641b059e1cc39906851764191622d1f110734d87120c7698e870712711e7f906266911ff4539d74bb8cb056218a7b26c459254d8af3a8b52bc9b8089b5d98c834c82764f250fe538858cc6c2435d4558b0710a5a93a22c47abc42a76ba8aa4f1161c165695))))))))
(br 97
(br 129
(br 100
(k 9 14 0x18e4a895184d9160eca74acdb3f12b399264d90145c8d6e252b71d424c51a6d6f2583846cfe45aa446e6e1d67e9d83fcc51141c4ecaa4d8ff2344a8d2b0d2624c44ea864a12a3e4894ec95f60eaa6a7225431a764a898683e53b2513a4e51a1f51622d130d5b886a8c24a8121a98a554642a6c36adc8a92a86aa60eed0a94d8954954e26d07429314548abed074942229554c35323ec26d43254643294e92898c6d258ac34f908d5490d0d7254089d9cd0d4ac1c5091b9888ac6df64560e8c935174998690d1dc86a54939179a86b4da04505214e9e28698e4a895188d9e28941c44889988fb251523e9131908b205074e8459073ec952249512116894cc356ecd11b8a88d91baac760e20e7ca864a234b127410b1545a848395b41d0a8aaa6324d5290da92c8d07135508912851b15868a11234ad170d11636a0e9d80bf411b86a6480a1afd4587523a7ea141fa851f4ce0eb0d3fa648a880c742fc3532405fa8b5491d3f4434ee5493a40480bf51509d97a370d3fa654e0b6434fe992b69586d49a741ce36274912da9c275029b11a3e489a253a4341961a894ca2d6ec5)
(br 128
(k 9 12 0xab8e8ab9aa2c19f355586545aa419e3a2c6439b4cf9aae4519321328933e2222c9908b67c45fa951328893b4ad6e24a99116b79191110e3ac7445a64495324bd2b8ec1dfa9d132204999e891cd426d4626d35478995bbe53a0da9b2dc2e8da8b42484a362a19ea311540adce919f118683e5074e87cc95114da3c4d8cf3e64e24a88a2446b3e6aa309b83a4e9908b26cea4c92526676b78ead41169d8387f1e62a2764608aaad1ae911640ade6a2470d15226516fd1ee2ad168d1325b840d160e9d8884bd330d08b4c93b232227e8814c91155c5411a40cecb4cae8b078e82851f4d16e4793255c7441d118e899116b716a45c5150a3e4a9d7cb142a2849fc8b5593a0c549e1b231031516b254c8a723c33a6c4d9528b8389526445556911230eb354daa49aa1a4c5568b0fe4593222c8eab29b33a0e9d7e89a98aa7112ab22c212899aa1a4cad448e1a0ce45cc66aa97487e9d4b5232275fa244814dc9422dfb150814d9193f48c9fa6b45c1c49e4af924a9aa961324d5224351a6b9d8f11fa9aa3c97a770d45b3d46bd)
(br 142
(br 131
(k 8 12 0x18a8116b291a28c9fa6285ec64fd316469d076b3d521024e9735b518852454e146bd04d1c54653a34c535cec3f5421cca299e4b1ad3a13a489cd4e3f453942c516eb52525c8b7314fd27a75272b21a28c5aa4ebe10d42a1ca3548ada8cb78e6a71325aa4d6e4c4b914e49952a17e88123c2da4268a4d8b1b0c543462a456e24d3b0fd92a32235a35b5190d3f492a1ab707148a5286c642c88d4896ac54e83896462c6d290fa274b24ed2b86b3d5243438d5486a141c48576a1b5f19ea921b190f9ad926c50ba4c86546929274d618b2911b1b0c52ca7526fd50a2c2067621a9d0b940af448902c50e288ad67e48c8f4a4629431b0e2488755a9ad164ec23ce35b0919d6369d95c48a9d46274bd2b29190d1fa9d76a84949114ea1aa91da5eae4ce9b)
(k 9 15 0x18aa1274679c4b90fe338629fc62a2c9326e36994449fa9a2a5da2a4a726d9a1424c94ef962adc09b33a6419ca34da859a26c9912240a8d7a23c28d43271f23e51e9b4e91b4a511132285164ebe58b2502053657d6ef192875265058d89d2d62246c8da8446d465bb462a13555cbc47a6b250934d6bf1b153116785e89d478b73ec94d104ea6e4a2d6362be9d5ba85f208b4791b26d465bad451af42f4e24c8bd3b4ea9290b5124a88a5f359891b133111573116e214998dc545a93a50a4a4c88b57d6e26622f962c4c2f59e19a5ec95461fe78a256e234539525353a55b162208b39a14c50a17f8594e97214426dfe755483894eff2e57b2317a5c9524e956cf7ec64789421372529d3213b6d1729112549cac4ad22a75b8f104da864a496a2495a2a310525653a053ab724a53a6443c4426d6e3fc7fa8491a4862a44a8cacbd928bd264a32dd4f4d448ab2a426cea4697b1b1722249155862c95428f09b3a91aa30b57694d4695152d4d3aadc22c5b99c428931fcea5f62a66621725ed44a6c4446c9b3a84da9c5ec94a2a324a2369a494eab725e8d895d464a5454e9991895aa457e571b10a125445732b4e91b22d428f27292a268d8bd1a28d14e89aa676a310a3aa659f0d))
(br 72
(br 149
(k 8 13 0x12524a53622c5068a6b1b41df28ca4a20e67c9622cd1d213ab73a44ec45331d213a8b5b84d99c5093a8b8dd6d123445e8fb4ec944eaddf21565087f49c45c653a8f67c14509d24a88126423645994735ba358a2a4444ceab07f55a3c3a55262a644c94e4dadd9a2ac99232465568f5ec54172b73fd114d89faa33720e9d2e4d620a5ea2422d6f153f8991078da7e2651641c6d4eadd2620b1b0e64dadc3f86b1dea29953c34929724452529c929462a2628ac6d292361347194972e926a5353f94c34da7c845a4c45adc2e66224c8ba2c8e0efd)
(k 9 15 0x62c550505cb3e6a4d62a919350ba4ac5662fd20a2562a18b15428a688162c549b89b44c156e55d4f4c53f18b237ec647ca3231491c64506361174529c952e647317e89893162d64668409172962ade2b0708d8a883ca53516e9a8b74d49a53c559a247311f641d16314db2913136cd5fa08d9bc560ae90539364d5f6851159b94e998d853cd414c6794cfc33a6a8da5f1514f237e92f48d294d48aa349ab35d2464a71372f0cf231f6458574d94e49ca60f0d1f68c9d229e1a43458932fb2622e53f9293f868b9339b486972558b933aa4839d28ca1a1b5075ca35fa4948c9257dc141055b9b67e83c353a22b1326a33e0a28d138ac64688fd5c88ca6cfa4650538c9492a264488ad660f0d5e836c148d2262647145aa444d3a22d3222c8111394913829b536b710d2dd072751a11a852dd0241d32a762ce41d4929b42862a28d9e8d12a3689544cfb67a760a0414dab72667e12594a22b714e999184d93b5bca445c460e9d20e88a561a12978c951911a11b4d4cc5429d1a2553b110b74489ba26b72662b056288a8852661b2f1f28a935415157d88d07167913058ca1b1b05bc544cc365248df30710745436a9e52e909d5b8cf9a8e94550d4c8cf1325b9b60b25669252e4435325094e2ac9799c9794f1b5490d495164ac544ca0a0e71b48df62661a6d1278284aaac4452a9d0738daa4b97db3c505234cc1c46e46f97e8fd10d4d90d4c8712e5fa0ae9b22e0ea91123e5151f28ac951e4650d7eaac48e1a928fd5c87ea2a86d65238387ec95f249423eb62469a9c4d7190718d91f1367a8d7b55))
(br 149
(br 51
(k 9 15 0x1724e92c21b2941420bb4fd33c40ab626a8167b354224a88d6c629fb071a25098af913592a221dad124abd25b3d3a8f086a258a07174bf50d589193150d2323b5a286ac486b3d3a119344c594a6f150e9769fa62c1c444e97697a8919a76a1a4c84697d0d7e88917dd27f2323b5a286b3d5218a9921a26b1574919435fa83a348298a28ae9769157eccc4d59a76b3d428b0fd8684cc34fd444ed98911494fd222c57c9593b5118a9310fd5091f159989d3b413592a15421c532cd67aac889123e4839117c9f482a22894e91521a8aca49fc14ff27ea7c450a0b18abb445c44d61dab10dab918a669fa172e976aa47e9d21d2b1929235caf4fe0b7225194ec145c9115493afd063429625c86d444495425cc1cd14e91141ce954bb410794bb53541499508e926552cd24a8c8b98391b4948c9e28daa448d0ab974af47f8e99a96e13753532a988b16b69b)
(k 9 14 0x8b26646eb63366e5caa4ab0a9459263348dad536444829114a52b1905ea56627cc6dfa1113f4ed4a9cc9326c8899a2d5da4a5fa8b839c424719ab9d21725493b57888a712667a2c4547ec35119f8fd446a24e9fe5e0bd3f91539aac889029b19e8b1725aa4e361cc9326c48c50a0652888436a27ea844699ea976a2e0e850b9334bd5588d2f412d9e950cf4aa2d6233c829da85102cd508e90f93fc6d6a21a8288b88b3c68be47ec1d3a8f0b52752624c44a9c919f228a4f83a74e620a5a9523e53a4b3f88290d5aac4415123faa44458a2263286a7516b7054ba51633c7f97849ba4679164d8b949a143fd1649a66362749b1363f5624a5152533333d528b83899a84688d192a0e9d1152c4a14296a3c8fd0fd4d64af94e93c8a874cd4c526a829fa8aac6b64c50726b159999e8b1722c62a314bd3f4588951c4d14ec95f222a2349d8285ccd61b1b29a82a6b25679fd1e13a931cc2e5524e9fc8a9fa454895493a09e9d4986d3fa2d6e75))
(k 9 14 0x1d276ae447aac3a536b10b762a643144357ab94d821a3c44d7b1b55886b14fd50a1474a1a4344dba5072de7e2644c69a868e95ea6e36b50749fafb10a56dd31b4391b5588dd6cf71d27e90d2f6367f4daa4678414fa46a1b1b5a9fa24683ae5da22a510e2cf5ea8c8c9d22c4b5869316288caf474c14ed29a829da94c366e22507091bf57b1938851af426d7ab10fa5ea1ab59283e66286ad48aa1abd20e7cb16268b1fa19f0589a0e1075497afd8c88d8a151905173353b51ecf13b76c1c518e26888f28d42f992894c1c23df689b3e1a9d21a748e95883ea244ddd24fd1b7da2715226cf509721c47488b38aa4388989b64a3c4ffada8458ae42b6a12f8a13889b2ac55aa5728d7e844a8c23536b12aa26f2126f157488b20e9b8685f1c4468eab97daa5da1c4464fe15b7fa15729b21a74aac22cb97e88b26e0e133372e61a26683ab68b107389075cab69b74aa41f4d18a8999282ac6492c1ce25ca8d7a1128b112444f756d0a9b0e240840c551a44440c54f94caac9a8fd9493526456e9a5d26283a3516a10f9455322373741c86c4c415113e9195e9fb5b459594d41f533114daa58a495191110712c57b25839112e436903257dbb47c99e33e3233c92be5f7050b782a2283894a6a82c4c20543257cb143fe929b88b2f46d9f86b838ab3ec94a22828a19ac4d9f0d19e8c84dc8e0e33d237dbf53a67))))))
(br 141
(br 100
(k 8 12 0x5150713f3a93f42c6552fd1f645873117093dca720ea34a89abdc98bec22e43a8451932957dc548a915838389d632fd54820e71548710de3a82b9d4e33151a55f2cd0fd45850c552a07b88bdc8abec26de30720e4651f23f590ba1edf68fd151d9f899161578fea494e7b95bf552254a12a45b8b792a7422d424e9531d152fd7cb1411541cca91a49161e216ef136cfc929527dc8d0711e14e815188b15fa29456ef94e8144991d5360ea9d2656e810919f29d2656e285fa8b0a18a9311f33b45cca525614847bcc4eaa9668a111e1e33b1d56e29cf74ca044e93223d5e3f5428b09b24489a2cf648483d85314caa58a08788aa47c91658a3c8a9163dd52990e63f8909d4993d8914c5ee8383dd24409fc8a99a4c4ea9b0f63f8eaa97ca8d2b0d)
(br 142
(br 134
(k 8 16 0x3348d28aa913f11707b78369133f41ea22567b2b250e722aea33f2a245c1c3388d45b3d4250c54cac24d0aa886f216df3f127071263790acf90837d644699e838cd0ba8d06d4da667f5168c142e9323a851cea4ccac494b9959ed6a5e80a288a14b2a194ea90ce9b2dc264b74e8a18b25f2e56a7f9f854932b50de9aaf66212b50d3a7f17a45a6c2e8855e9354dcea4caa59ef1122888992d5e2444913d911132f19b8a91523a932b50ee45b166216f57d173767bdca1a5628d3629c8f28cfe5485d2645088b48c156e26cb72225ba445b8754da644c51132aa59a2241564e9fc9b47946912a4995e91126e9b2dc7f0fa44aa43f9113c4ca992565b889548fe8125622d365496ea15a82ada22ae228916a811160eb253992b22c7733a84204d1284ea2229b33a658af9)
(k 9 14 0x1214acc598a2a4d5ee10aa13160aa9262629e2454cf18b2b82af4132655e8cd2dca91fc549f56a1e2b506f98af64a2562a516b5508549fc67096286d2266228b62be4142fd3148298b21458485724ac6f0f6b706722e7a5d5085d62c145098a98bf55250c3360a8aa6c5ca62a92625cbf45494ec55e8bd152668a95acc4928a95aa841029d284b219d36c57cc1c8398a11a9a8a17eb3483a0a488f755b1516565490dea11174fe8698873176560eb4920ea10a33146bf41d52b0eb317e9fe194a2aaa7583b34505317e844cadfe8288b26e0ec55489189ab3d2b7889a9cc38c8e62fd0de26c9933de30525650d21918853148b14629251549d662ff0a75788d08d38902cd1361bce285518a32566719eada2d53075eba41158994d95bfc5496e46c1c539565193a55532f96690713229dd2ff04b1bcfe4964e28d36f95e8a929c15ee9b38671ce56ff09b2ad1222d3223c994e847abc4ca2d42f9628993148d12795a4a83b342a26f548a3264a90f6a166899284a96297419ca33a5522bd155e85b9fcaf226a4c54a96289b2a42656e8b2bc92a8d9a890c54894233dd23148d3e45bc5656284a93148d839ce0ad1))
(br 149
(br 51
(k 9 14 0x314ff2326299f05078ac53514d78c442c4f136c14fe2c4589d43c69a204b18aaac88a668e16a99116a12759f0d0fb29aff15f0762929444a6a2a4a60f471117fd6d9a27f3356ccf19f270995595e56d42c50a1adb360ad11074458a1f71166888bee2a19f3529a7d99f11868753150d141a2cfc234fe9488531666176b731162948e99aa231528228a62bfe53077e87b2ac5099a9b20c4353dac93da6874d662a7f2ae4495f8a9599f834a2e0f331a22e4d111146a26aa19a7b1fa751565d11655a3542445356287fbf41fca1aca35d35b10a3450d3a47145b3e0aa90a918af18395f22b4733df64c42749962d042e5074568b471d3357e93318b5b33c67cd43a4c59999e6690733e4b59828fd20a891e2828f14a5317ec1dfebd15949e4a28aa17e8b28b27f33c4964eaca8b4786816278a6cfb25125a6a843f99e1434d33c752668f0d5a92520a8ab44ac9595168f0d5e8a92d48916e4d99e5c545a3c345589d265365bb459a20cab1529b13a4c8459369d10d4da6aa9348992868b471364d652274b27f09d2c8593f854a6cab21d6d8af9)
(br 87
(k 8 12 0x1fa83c5c62aac68953052f45ea0a3c462be45392705838a9135989b4415525ec1c4191639926f97e9c47e911434bd4151219a5e92afb0eb053f62a314fd0bd7e964468bd255fab183851d7a1554acd59a7121a4e90d5a88aa1a4b5e9fca392651c9386bf49a8add24933ab15f28f12609e7545a64828a7415521a2990eaa5a6a4a5112caa59a21a7c9656a2448110548b44889f2a92227cd2c7c8f9aacd441cff3f65224466a3622285f259628912b2a392c811f34b0f93f68e435154096446889549226f1f6828917ecd57a7b)
(br 69
(k 9 14 0x1dc5f1525b9fe112a92dc6f113350fa74ac60a0bea92743e87d256624553174ac5fb3303f57a112a9829be7e1530713a4a8ab2658af927c7c2245b88d4cc560a4c5fa2545bca5f27f26a3c60e152bd1a2cd09954c3454b15f21a2b7071b68fa4cc9366c4c54a323a4d19a866b456f45828a92dc254e958854c1cf938d149a96e38cc5fa232749f2cd1122560f050a94aa322a5d2fd7f9d4314a3c35e220ecd7f85b92b0d152bd0d14356ecd7c88f3a48a99b191d2b11192e91aa102ed352a748654c87d2f4cd38aa46898a47d9a4e4cd4eade0a152e9314951426292b4d29678a74548da7c8278dea9839c5fa911137c8f98a9111565bbe59a222f107f4796ef986957114711f283a744e854a560e11f4f55295464d1a6bfc2166a2147b41d522a49d5bd148c8859a838aa5fe2a6222756ecd8289d0c5262957c883d153146a84254c54369a4462a4a43793d7f96f05838a6a347598aa43893a4aac5fa59)
(k 9 13 0x2c4992d44ca7498a9a6788f8aaf42e498a14b144499868b1265251315a9d62afb16e3a4b7ac85e9c4315522a52b4d3d8f149c428f62eaa413a4b54add122145ec943a55275678951a2751a2b78ac14504ba86853972bd095222c54369aa93d8b1ac49516e0b78c9d2b1a2aa44aa4abd8a8b910d58a54a0a6a8896ea926abd98bf45ea0a8a9fa9889d2d4bd9289d22a4caf5a22a40598aac51e4caf42551e5b932b5126164ea348da4c96e9d868b726426552750ab29cf610525a756e5962be4214f186a22254a923c549a2b782888b142354305222285fa29ca11432782a548688d7e8b925446922b729e0aa90a77eaf4f6222c51d2bd19a5ebec498bd539e30d1622448d5485f0ea7b4a8a9254a75ebf6622c4bd0ea236522a4955897a88bec589110beb14a9112c441a35522557afd1d25b97a285594452a334b768c162a0a986945282957eac48a8b70ea7fa55fb2914e508418832454f45548b5bf462bfd590a153aa52b0583853b342549383bf44888faac66a9d2a7b0c509113a757ea554221a68af49558a3c245525a98a28a82b1428a0b0d4eaddf273))))
(br 72
(br 94
(k 9 13 0x9b8abe40cf9a9c451d8da305262fd22a454cf82868c55057cc4c136953c65a2a62a1679cae4d18285d4c4b97e83dabc8b62c1c9a8b9255fa19f35828958a8a926268a8cee09596be46797262bf4b0851a569315a389512fa4aa69f8cf9ac142ce9f9eccf4a972fd12d4c4e2f9aabec41cc596a6a226a6913254ba2550afb11e28cee4588528ea6ff8a935083459744493567a0e7120e9fa14b3a8620e71aa86f20eff3e98b39828c541d1533c8a847ce28b83851a54459367167d4c628ba91cfdfb191615963262a1241c4eb3c8cae4c5232717e88aa6cfd1c5f20694a9594c53f918719abf424f534fcde0dacf9ac147ebe6aa112688688f4e2f9172464fa41d133898b059cc944fd053788bc550740825afd4abe5050774fcf735b7905172254b93da2afd1512692af93f88acd5050a93d8ba28cdef98f84aa4a7b226928fd4abe5ee2867e9f678d347da24495462e5fb231f678c5427917070fd4a87f3f4a91e9252891578be68f0d)
(k 9 13 0x1722b2cf74a340eae996b148c9d27b9f619e44c64c582b34aa9425c8b8ab298a34b174bf47d819e2a88bed9a1728d20e628ab8cb360a47d07123a2c64172fb91d55fb3f18a254a918a93828c52a458a46957e862c5426b494ac145c8b15252afd7d8a911a4090753882a0f2d54b14a4a6afd0fb9aa22cd74c5c20ef12524cc558a3fd0712983bc4204997f8997dc559a3fcc51327d20e9b87fa7693c669a8d1074188d539079b9252253f1470738b34968369a69a20f1722cba4b43e8db4d6291911707116cf4687da334d1f68cc5422d5251c1d9b6382b44968d12e8a33ec54c1e9a9289514238917254e9250a12c4e619e8fcc552957e841e5a713f43a9453f4ca23c713f4838713f4eaa34acc483a0a20aa32ae6a1471541536455055bb459af91a2628f7106538ac9b572fd1e214654973172acf6819a8b90fb3ba1483a7483a55622e45cbec6698a4a9ec62a262210b634e45bd1f5c98a565114a9ec5c99a4a8a3214b7449592dcda1727b1b6733f2b24988b5b91f26e45a4ec62dc8b9cc1e0a116fd1069924a4c9133ad1c8990623cfe28d365bce45b88b2aaa920ab7898fd2dc32aa5062a43ea641de0ab753b34555525082beaafd155589fd1e22e558eafd26c4c4751165db1aaaa951a55f30d))
(br 156
(k 9 13 0x54b3451a5a2a52d4d5febd19a41d7af108caf45eb45fe26266aa4d17dc548c9d2898b916e7fc1d1311a4e87166c64e954c142a66222c98cb64a4e838937255e8a913ad166883d34bd13254b358af920e1ec5caf4f72925cbee9a19b1509d67bdcf19a8226b73da8c50962a8aa489a2e0a2a426c7f5a8a1628d12853a8f1161fd0249a64508fe28ebd2053654a8df30d07d459190f683c34e9548a93e44160e2c4997cc353a22c7c9073e5a29d1153a5fe435ee1330d7c90d82aa59a1172ac689535361a9988bdc224994589954c142a48b4c93af9628548a957c1c2a52d4d5d23462aff0acba67e8a837aa48b83c145486898a9d4788b4cbe57a830cf6684cc1d8a41e0a18a315f71113f7dc547da0e3ecadc6446ba66a2b3073ece99fc1552222445157d89983b1494892a65e21fe998a8f708d558854cbee22cd688fb44c83cc42dc9b3ec9441440bee4a9d0655496a4549d68b345a9524c907a68a92659a4d4fb41c3489e264811a68222edb254eb15f23dd0720e7dd347b8d109d67a05f73519e4c4cf7b85f2e5f7112be33d07a99374ec5ca6f599f8accfccf3b90744d170516e4d9052244d995521023b142549373f0fe5b91e4c9dc678fe8b5a82d4d29b2a43a8ab40a842f8864da658a1425897511204b72dea3a7e5fd176d4ebe61a1fe0e25898b5b19f4382c64ad8accfc51b3e0ae90acc167e679f2414ac877a3be66f0d1f28287fc151a20438a3482a7632628a30ff829f2830e94c506314e9ada2d522b33f11938889a4a4a5667e574dc1d7a67)
(k 9 15 0x314cd136519fe12151cb60ebd1197f8c5334bd83bc4335f63eda223268bfc51a4a4a9a2fb5ec54a092394a6a20ec514538c6426c91a8ce2e91622c471a2c957afd2427887e9d2cf1fb2341d151275149e465498ad356220ea8a052109b67a4683ac4f11a23f507589e291d34102a37d88d26e0e1733b44d27789fb715e8689eca299acf22a4554617a3dd450afb162fd19a5cbc66b0d01de4f255a91534493937255e925628a912b272962c45aa6e2a24aa6932b52544aa764e285536d10258899275a226cc52a5434586862a4b0724a4aa8b0d7e8969c45788b54b14d10d23468a146814ac359af909510774aa4455fe3a5ee2349983b4441da2f9668a6c441a319a6a2aff26a4563e2764af962891c6507132e924af97e86293a2155212b4d22557112468aa0e4555628ac4a6891bf4f188a644e89d2c4a93a89d2a532f9869151198abfc4e91625478c655e4550d54c1c4960e31457a463dd9e3241c3989992c8dd224a83ac4f186bf46891f6288f0b1344f13fa661a1631512d58c9e4af95e90720ac520e255fe82b3466a0e0cd5bc645bc1c46ba60a48c1ee7598cd5faa905793aff62823632ff11a4cc1d9a20e7d1d21ce0e8d24a83b360ad11fa11f549f498bf58a25483aa445a659af91e224648512e9133157f8ff1cc3a4de164e99a9334d5217fa260a41c8a9cc8c839a9c992828ca62a974c8dfa2548926462aa5f2bd04ac1c1d2997ec8d621e307028ac5fb235e848d62fd0bd9fbc66a3c410a4aaa4f6fd888a71ec445325b8b7368f73f11a4d952ac9265bc1e0a08f264febd132cd0995e92aa97cc36aa83))))))
(br 123
(br 116
(k 8 13 0xc50c580903171da315e216a62c049bc751611d428eaed1113db3488a3a4c912c555aa44459a76b443a8a72aca38e822d5255a2602bd1a224e81103355e854846cd4818bb14788186b73519d1228d9ebd8091d3b45496a29dda6d0914763e7b0752648d2257a5ad34202bd518a6a6a754051d3b552cf86cec888ed689015e8cd19a62a444d57b018bbec62a2e1324b6223fe3ac523a88b34fd1fe888ff8ebb5522a47fa22ed1423fd1154b35a21467526e5c88b485ff1d11d5485c9fd4e4d89a9fe8d26a8151c057b23)
(k 9 15 0x33c44e6af913a8ba323e61a7dc140b97daa4d18c93b29cb986bb448e32122f90d11f4917c99f3b86886a26f9226cf26b2380af413ac57ca0a3ec3e5033b8685e98af9424a1845be6267dc368e3e4a5a770d8e8434f993936b521abd1f227646c58083ee4f0114248a030d11d415124359e1230d06393c05231e3137ca74275f28689dc363a45d0d3e4f180ad4142f9898a18690d344b99c89dc363aed2268690d21b554890d8e848c4c33e770d9c8f933d3313a5c8e723246fb80af547251562acf6156324f6a98c83d98b1780862ce5016891723a8bc041ed0666b446887b8b87b34422d3b014cb16461328b18a22c9968a2f2314621aa38b89b18a8b4c95689242334c5688cd8b845d2e1a7b1da6684e92aab26e1acf13949d35519553252a255da26495668137a8a661b015a91712aab10619d169962be62618a66a2e1ee1a911452349d8b9355a98a0f71786c046687b86b25f71120226491a758a1da82c6501548ed4953109145d341934b45c4e1a465012033b21a4466613645cc626ed21a829114150d54892c450543532cd12210a48c3511415365090127645c3532c5689010c64d89ace44ebb49cb34b531517137cadc2f4f613a4ab3c4e8f623b3f33d56a919ebd8c91723ebd808f92f44e9721928b8b88e9c43989b4e972915ec642b28b2e62e26c8b2e57b019187b2229ac042553536848a027b33e2f0d2524d61a0c9949ee3e244c933e2e274b991aa491a1a1358b8ab9f9eccf1732348867cd52380af5f6fd))
(br 87
(br 131
(k 9 14 0x45c5ed17919ec3b55233632628ff7e8669475ec644568ea90b2c589a2c7c94e09d689394548abc57b1917a40491689f2c535cec91862be4669da62b44b0a8b179c91764bec829e233515468a299a8ad1c398bd334f6a75491d1531120a88d854514e4991e29c3aa4e8b21102398433251f1514e49bc58a47429e461432925492be474af68e25527457ecac0cdadbf5160c58b9193162aa79d9177d8a931496bc462c5464854c75fefd0f11cd8a20c737e93214545552cd28a8aaf486b14f6a710d4151546838c8480a1a7ca0b3921af11052ec558a22c8aa55fa9395d8c14f0d0ed869e315548e9434869031512264bc58a1538abb49d1d21ed4f0d17a76bc632234418f110553c34f651d16a90409ac8b12616516f13888aca42354f0d14ef13db144e9e251c50d352986bf6563443daa449854b254f0d0c9669529d0c5358c90f6c5538ed4350949a05f73f1a228c9d5e98a414ed3a552202c519a4058ad113a488a9bf5194ee723f44e922c580af4d63144788ac64c540af44657a2847f9029162b443b4c54086531652485fea93d8fd2a4828d12a5da2a447af5fa7511a2a5fa23d8a3f4813fd7a9116a7e98a4851a464c5115b0a3cff5ec051644466c1466a0a8aa348a86f4441ecfa509d2ff82aa48a9392a4cd19b15889590f6ff17a4a9be0ac50c994866a2a39a54a92f68a7fbf65733)
(br 126
(k 7 11 0x2f456cab74a031709d4057a434f63fd0143517230bd9a8b1254869d335444c98a9f23150d4c4f97f81c4ea62aa49512a4eaf5010992f68a1eec70d91cac808931ce562232b22e1ee571511739a1a4ec8c22a87ad94e4349d2acfe14238aad0d3dcfd520f71722f1548d2b22e4566a24e9d91c057afb)
(k 9 14 0x95c1421b5924cc9958326963264f2b62be41269a993279589d1f2b52f4c5a5c0478a0a2d5210c9a5b1495c9df313076c9d3a5a81fdf2b53350212b93be52a09ac9d4b809c57afb20a416260939fc15f6296fb3c484a723ee968aa348291378864cfdf6a9226325f7278685ec7482a1b4d17b3148c435174ad1b15809054044abec4ae0a425f7431924ac93828a3a57137c8499932b8084aa4c86a2a2d5f28119ac97dc9e4a9913f4560a22abd3462644c45c8e1a21ac97d895274869314562eb524606145cd62abd80853c344e90d3e56a4cc3293535c8d7b0108ac348aaf5fe1179aad48aaf6028293521a55c9df3130cd2d5f211a9fc54f9868ed335a2fb9c9013244348caf603230ed325e28289c993277cc4c0fec99f8cd8b893a74b57c849df3014a92745452d2738c057afb92a8c18b17808f918a4e92786c06464c498aac80a1a988b5315128b22e1174b868ed33440516c5548c5689ec4a89554a6a334ed4364e1127b62be6261ec62868b14f6ff13a25493a656a1278691a7b62c04344f69fa2b0513a2559a26a2564f015a8890f1a58812564e8aa3d8af9958a9246f90c527602d120264c5c2a4953162b2b0c94062e4c45a98af911f1595d2c3149548a5664cfdf71123a9585eaac23446a466b3b24e998b509145b162b2b828b508146b142628d11e899a902bd80868c449ac7498c846696a628b510568b1462af42f4c58ed6d122f6632b7f880922c51116698a45d2b8aaa44ad9a1029162b4445d2780af5f6e9)))
(br 81
(br 125
(k 9 14 0x112a922ad10896696a48d134e84cb34b520a9d93be46696a7711546a52235258689ea1a92be49ab453a344815ccfc465077689aba62a4fdfa27f1920efd12b155e83bc9c23294c5492c9d424a4ed98cfe1a2547110d93c95f20555090740c343294244a263f49fa0eed389053b572a910d44d255a90d6690d0e2508a11c503254ebe6727521a45505689153f48a9fb475e8a949df23f4409a24561a49df2cd1fa3f52593af4ee25acd27486a0a254a78a93548dfb638b84a93b05033aacb954bf41ec7c99d563e53acd0a74692529d9a2053a1f288d1ca74ac34ad85cbf63e48eaa09b92c244aa4b1512a92c368ebd9fa44415526885ca4f2d29a8892d7ca4f0d22efd4a91711b354344964e49c88bfc93d165af95a882a4e890ab8c7359c9352d5054964ef94e9091f321454869f28ad2c7e87ca747cbfd33275ec041424aaa428b25509254e8ff4abe5da093bfe42952a4263114abe59a4fdfa18ca9053cfd528d0fd4e4a7b18998482aa652512244a9e7ecd13f4e50714244c95029d13a49e120f6a120e1fe4b3120e92c85119fa561ac9)
(br 137
(k 8 13 0x41d152ac78a12809ec84a2a456028b22a80d4c41d1582a02d120e80c84828f14160317079545093d9395584c59a274fab712a508fa8aaa516f91054044052b21202d12123c602bd23a80c5cf6344bd2a49ca033545d5617a325db310c94066a92a73150ea48a030745ccc5c9e27c9091de1a2f5173e6b634480c5480a72f933c829054349caf60219a5ed444e525a49e29d7cd4d363c49cc144ebe45e93a2767288c0557270c91171d455e23b5110c99691691c34335524d61a5ec55fe11733e6ab522a454cf9aaf48b88b48e1b11808c913a474c96688bb24ed4352a4056b110f14e8bd4889d8e84261a9512a1948931a759325098c750d45898a1a8b668a95457a4950d4ece5f34b)
(k 9 13 0x928d15bcfe3b0523a49d222559224a53c3672f917a4ea128a92593c0440a6a4e49ccd60a4e5f249c7c893af62a8116a4257a102b527512272b521a409e2bd67cd60222b0119af964c5c929018a88ac04b3c75a22a5257c88ea0440b262e4345b9da21b3121b15a39d42d5022a4d1948cd2161a214a95cc748a8bd4541bd368cc368e3450d5ba4414e812a49586b267f071394448eba4344e9b18bd45c2356ed18ec7e0a1573f22c8e922bd048cd5d3177e84c5358eaa4bd7f88b9ff0523e7ea54b529a1fa955ca2ebd23e2a51a4e88ec5d6a89032a2d52244554b5113f52a474a915246c5d6a1ac8f47d3949447d16fd5ec5602202bd0bd4152280b4413e03170acce4acc057a17a76ce45ec05a26b1014e57a2dc8297b01688ed41476a02202b982a2a551da82a2a6754cec3f5195e9212f40e2fd0ed38c657b393a905334fd2a482b44255fa8caf5223f5051098c89d3c5fabd80a2e0f3321a4359243422da299b3490867a1a32bd119409193aa1a4951d68bb60e23ae9064b3464bb6323b51d74c848c92146445c75d2bd1325ea3a50d921ae4f0d7f85ec946693154c1c2451d3264a444a196e4dc967e93c35f2274953244fe3274972a93e49297224e49d3f38a7448ae632234653fcb974af49289d2f4a707b5eae4458753da552228450c95930d7e81fa88c9e1a950fd26a4ac9e1a9d2766791d9089d8b91d23a9d7c888d45351d288c9e1ab526a4d6124d65a8a832ba47b08d9aa327e9ae661214b5d29ca4b510f667cd45c93afda5835d4d393f4474d64c936e993af60323)))
(br 69
(br 153
(k 9 14 0xe91114dc95bc5d223b2544407ba29cd524ad1d55ba44dd522253ab78f91124a9c96e88a745bbc51589c142a5315b93188847d3154c440758faa5da20b1f22a9966adda23b450b34b5156bd25688844cdc958bd9ad6e3aa974bfc5e94d9a8a926291890aa655cbe2ac54c83da2ac511a4e82e9ed8aa92d6221567faa42225d23552b51152355623a5d54b145591d4c44d63b2354af5d22a4c513123a8954ad491a756f010f67f9230ff3d99e9fc7d520a933ce227647192565591947552e915691c057a2ac8ea4667c645095212241cd556e91e2918f1192a111eab8ac062efd101628cd07120a7520d9ad15b8c50ea80add3a4142760a769395ec6468adc748e95e8911d51722b2b4abf5621294152afd232629a2674043fdfa1a30546a4542414fd20b131a35b1497e88ab45da4dc68d6c3fdfa76a0a7120b139c9d43f4fa3f6623f4989d3151d3059c91511574bb41dab11bef7051e2fdaaa0c4458a668bd8a873037cdd1a444b7669960a3c4ff7ea447882ca5ac58892912b118a9592dc94ab2525fe0dea13a68b7b0ff4a87fa227d6891162db60a2dc82bfdfa08d689f48aa8488ba42fa3e445d28314944e0a8aa2210ad194964455a2749d5db2b0b531682316223141968a47dfe8d1458fa760a315611ff1f5ec055307)
(k 8 13 0x86902415e2e908ec15d213b055bc7c3b4509531d4091d4ea1a4645bce49178892a329d434928a9284b18cbc68e4645ba0c9121b158fc1c435fa13b053f47ec356e1c449cdc669d28a9da810c5668c524d1f829da7ea74669528a9317e8fd152629fa37a563e214c53f4b749c34434a17e882a858a129534bd3b62a86a234754bc60f2b05498b1118a2661ab77c8e90851068eaa6329d09d88885455625348ab256e2864a1427b4ac35fb23))
(k 9 14 0x4945bc3450952e91fa5488f4ec0696274b71a20f70540552e99d8c52745491f5ebf5563e4bd2c42022f68f0d45df29d03ba45015ea1a8bbf450952e97d90d41454957113a454a0ab71114a9527b21a74a222f496aa5fb310a9748a91524aa85fa2a56f150934e862a762208f86a75fa2d480a3e9d5bbe6564243253b170f9929253261a10264c5e02992dc828810f12e60a80aa62ee90bd7e8fd7480f69588be45cbf61a16b0d2a49b16e9d80c8c78892af50d17a67ce60a13b397c8b716a4e8f962c46031313288951748994fc9d1a23443daa59b1116a58952e92de0a4441ed52e90b55493ab78083c9629d264255622756a2d4f62d5331113220ac54343193282c053ab77c84d4ed5592a255527b27e436c71513a2561af97ecac2c49d868b50da9d7c9050ea4899280c342129d7c8b13261b254c8992c4951239684ac34ab2e67e4eaa5fa172a974becff27)))))))
(br 93
(br 102
(br 131
(br 79
(k 9 13 0x10264a6c32676ef16b204c9ab8a12d63bdfeb533898a54b93a47e88d8aa85db2b0674fd024fd721f4851aac913b8b93b84a063642476ae4889dad531842a9c40a22b525aed1921f2815a9593262e354852349584c6ce7430fa3da767f8469f4469097c992953985cd0c63132495026713292a243fcce9585a8c8b895848b51fa7cbb4ad92a34c247cc6cce18af90d54353662cb48c98b210d52e46ac34f9988399aa8b488ed4a4b945d0d50bf6af230c53988c9ce2e4a4ff778f11725092a731117f8c512ad539cac6aa12398c57fc849e2e49e972fd10b193141425c92afd314e72b2323fd8b211e27f8811725098aff9484a90a7364839ca4b93fddaefab84c90a5cc2c88b144c9aa355728710264cee7f3311a4c9239088d508a164894a469912ac90879f8f311869372225f1fa871927693f88a6c4c9933b788754751111a19d0eed5c819e76ef11d10b292f86b19e76c510a4ca6d02222951e22e522fd00ce8788a427d5c88898d2a8d0929f59276a3a1259f98e2220492b267691a6dab03)
(br 64
(k 8 10 0x1fcef103929c48190e9524681b146a84a8958498d32af1aa4c92b3ece60e72b1217da1263a190d3e6461234ee12495f676b56069b22e1f721424c618a3b5de8b999171d32113264c36460e31721276bbc8b9dec93984ed330922c64a6e06a107106386c2e761333dbbdfe15d361da45cfb7ca229513d8b88ec2494bb5dea1469151da45e2aa12929ea544dc944a9254d925256170d64885c34f909dcf51a85855424ff1704aa4a7f22a929c67703266849f276bbd9ea3)
(k 9 15 0x2349920c9d8854ca9c539253a532870999182e6628d265da9b0ff07153b151a40c86c8c3fd1148e1a434ff6298d32f9146508ea769922069b07f9c4d64ed0650c64cccf64cc5c9c4c6a728c94a668b88dc5d338a955456122931d4c5292149994639c55daa14683dccc428853f9370313640c81b261a22b337f87fa8d257898d32ef0ed50843ab5aa0f953b14918ed4a606267217f9374849d8ed99bbce6a146903137230ef99bfc4847fbbe6624afd3bc9b81bc444891c85d256885c8e1ad54ca2c21a5193675888fb2d5f22567b21dda26c849554c50d0ed389e288d0d4e7b0ed8b91186a06876a8a10c21cc919ed43091233fd42fd14604b518e64c6471b1217d8a348e12ff38be47e8a31ec735087ca56ff38bb446509389093b66290b5418c73031a2eaf399c46a3fcf71146846cf18ba068707343b549f831d0e5646d0d4cdde7b1093da845090345ce28894347d31434fb3b4ea29ced3da8d92444ed1da7ea147785f81a7691c2444606426469b0fd1faa198a98be6461c4ef455931b062aa3030c2f99184dc843f8f6a16492350d212a30388c347e898a43233261a1c53176b544f6861370342e1a40c4da8d924f52522f3176bc45a9de1aa8b2248690990c8cc64190b1f6f910b31c34ef51bfd3295)))
(br 116
(k 9 15 0x4d926b5042a4afb9a925858ff42ddaa11f67f83556aaa9c48349616990a19a91b0b991a372b7e92b1fa233413b440943093166a4644cb1643237f9430a13166b3715640c942d4f6908f12d4751da204a66d9aae6169f1564ca2a46c3c5330b67881232d5264fd91c3426612036cc5331b0ea768711b50d4cc8dfa264569332b1190c599c76b6890769ab19315492e53e21afd31533237f8284918aaac84a224462a26ca4a8e46997db1c8a884944569d63a42d31051a866715948b5212858514a62aa1768ff2628ac6c448ed988818ac2d3e2b4459d4284a38590927ca3216455f684a866a81142ed6785263aa0c6c8dbec4558e1022ec76370923a4769aff1fe78851c75251da28e531540c2c4a6170d4cbbc998299b45f2e45ca7d6a2d417d165cab448845a462aab0d23c87d5c89b315229f888518c54f89da533550c8c518bfcd5431505550a25024c45193f2313eb50c6948810f2b1ca62a4a53e0ce8b20556a17689b21a92a329f0da519364645ca6d3f230e256851c2c9b48c5478831a4d5a205464fa25aa314b51298dd2476c849e965554b526ed5316424f50214e41a14b53561a3546aa7c4f9064db1c812fc8c46e522d4d5908a8a7ed5868ed4c523929b42064a1ff21a6878c95aa8925291a2248c5fa48a1868354e22d4ea8b909592524a58ea148463cc4da1614a5119bc2c94bbcc540c553303)
(br 119
(k 9 15 0x1428d142c913e50b3c254a1678cf8ec344251b4683fe364891b98a354e254c91f22367198a355e45c3b663194548ea6267a2a84ccc112f133c0c19e98a44ea468957c88964c6d3e4cc81cc433c54454a23da4c9491209584ccc98a9b1b3d846d033ee63351fe3d8ceed0cf298aa3411b3da169ac950bf444a2a4247ea131b42c50c56522e4a11023ba1a898e9093fd0b143157684492b0d112424f14ac6df21da954548ea24449314abe53e1318dbf4256370942c7f94d8d9fa8ea2438902465221f7634fd090a24ce525262f1b50c54f946894c2440881a788193c0c7889ac95030b0fd4251a2d50d21a957c850c24f91422d5f30d40c6d9ea311510d8ebc4ea4551721afb0919487d9c4ea4d4a31b7c8931d4122938dbe59ead12181a160da67c0e4a46c33eaa98c2c909318e89b2824c63b6b19ec992c0de2314928c79893162c0d170c5a69252559e3141123e9be06499b49598c6dfa224a11fe102898dad49e8fb448c746e629525223ac74491b3d894a059f2584917049d555a4a98b1b7c93342d030a1206c5979032a6ed20685ca64a8106d37850ca526206891f425682fb05d51a06a124ec540c6c40d0b3e8897da6224541569030de33a8c93a369350b1c22caf998a094950ccdfa9786290350d24a0cf636ff8a92f23a5195333d15928cf23b3fa1c2c988936789fa62956484aa04937cc6c948a197c1751225f6962c744a82aa264ac998a2a1bc9324e9dca425542c967c0e1a99)
(br 125
(k 9 18 0x12aab17225556ed3246383a88cbb4e2ab4ab543551b4a8ed4458e2561a990ed4a90a215921d4a76a88dc846ac0cc7142539114ac35323fc7ea331b3550d21a8121228e325cb1ca32315663911142c98d82551aa13384892aab56885cfd2710d31e464fe0667055a468b908ab81a1a63898b1d0d28d5ca4a1a21c9b6389b0bec5409414ac6d3214e911023ea1a991264c93548ab5aa244484c60ee43488909194f66aa49c51ac72049551c54098a85daab08dc0cc7509351355598f314a86393581cc5728d0c743542c97e95a15663c94207318d92520691cc58efd1fe262fd4958e143494c4939fb418dc54495430512a2a290a860b0d4c891895a0c6491c3415749488ada0c547e8a9c562e1fa952b58e1228724c1852a48aac4aa661b316a9b41fea3828ff22ac74144a98efd468638818d9171d61aa3206868a4a8d8efd648fd4152128290a541179398b1b8a862d2481c960a813fc9286746c33a8e2a525514c440e924ad05fac70fd8a94e49d31929214a8a782c35322163fc342561a63a069b12a4250d4c90343526ad22e21c9986a9c0ea4cc352a12a8d2658e22f052b692c5448e930d40a8daa8910d4d84cd2139a549b8880e3354aaadfa13f8891b4ad030d12226afd4341cce3114aaadaa494509aa8b14226e4a8110b5088b4dc3445888a4286a365f4990e4da55321ab031aa24c8788a555acf053c3426e1b1b449092acff434559fe98a1b111434990348c2ba4d371b4a90d105409ff2115611723a29ff1110e48d1649c6d8a0c90812aa664e5391546cff38a247fa1a888ff0e68d0ef2726e369551911244a712288a544c9434988ac9d8e26a937f9114b495a7249a4f1522a4c6363fe2335559c55af9)
(br 134
(k 9 14 0x931aacf132f112a12d9398b114c8ab2229924d5af91326aa226491729c20e2249a65f2fd099938aaa65faff111569323266226d9e2647b1328309b429329328c2d53e5194220536cf82935444245aa28593150956a99244532cf7e8c5122fd102488fd26d2aa30915590e50c9149ab4419114a8957e840a22954d88324d8a997cc6c4996a20d322d4995189915651a45aa284d528d9e355fe33ca1ab450d3133c954cc6c2869928d9f1178875354889aa9913246d2222e94b254315222222956a9923244ac4532cf7ec2c2b63a6493210931a55196a89516a22ec94452aa3122ad2864d88393817c6340d0c43a4f114a91146d8a997c89109129e8ba54eb1112a48be419e3acc43a99e3dc452a45d22d51164a542c9064d1495888d51466212b2950a65fb230ea6491d2a267c14fd09f9199f11428c91fb1520a64a2426ac992892a056a4d475102c94ab3d462accf0612d65233e227556826d23512a28913610251518338c635cec5c92a48ca53f231231507d4f893a7d6a5688b1029ac952acf6a8f120a8ed445a50b788b5c6d25356a26d0ea4252a6296a17e4a50d0b25e9eb163a1d49549c92c2d9231c7d09f22e6ec50f264a5623311aa444d54d91b26e5452b11121a49219bb564e3551b2625442ecc5119bc961626ea7c45317e814623574bc35c6d8b23051d3e4a4958a7ec5425288a56861511ca57252564e1aa53e22950ce93c96163c5117eb3d3303)
(k 9 14 0x23688bfc23697a05130511d4449599d3e45c91b1d32fd15a20441bfc8ac8c41c6d32f9091a84ab7e95a6a90535642444a7a2ed51460bf3148c519edaaed091a2e7b6ac248d8b3c8daa48e56ff0ed07b50a3457b564615e4d956752344988555bb43d9122be46d595bf52a135a6a7f0504acfa9aae47fa54f71120a44890c14911354860a895c8f13fd2aa32122e64648d1b05cd8e4667105444c98d9fe3fcb9919ee56fd12308d98656fd12191bfd2a2430512395bf448646ff5cb553e28c4ab544a93150daa2869551bb410b48cf6956ac244ac356131ba691b3562a28cad12a56b5646ff1424f8f63fced5587b4988aa7c64a26361729f10a46a8cad22e27dda4451a45daa9512a8e992a191bf45c87b28d22214a350c158e1130509512ac591c443691688846a2aa16484a95455a2c496471b4284452a495729f2ac4688d64a84cefd11b488c746882a4c8d18ec944846d9253e6a9567a8c498cf88848e529319f113aab421244921444fa9f5c86d1e2892468889d879a7d0e6a444b2cf4a84450e95078d246d3e935426869356b560719))))))
(br 92
(br 106
(br 129
(k 8 14 0x1fc8690d8c9b41f6327d88386b3c3190e9307d9b50e11b0d11a1b4cf589fc445f676a12874a9292240c27f84c1c8692acf49ab44261a7d87dc34ed3689121a930618ca1a7da559e464fb60aac3ec424c63ba4c809f64261a814489510924cfb1924efb60a8c436127d83cc1dda1f6849db0710d3f5f6894a8812d491bec4951d83bb4da9b2024a4948fba8cd61a8c8611f48e9fb4340484c348694184886cfe6afb448a883e9b479319511545461a792fd5c4ee1a749f71b0893588931a8c8688c9f6762365267919110fa368c284d5430d0c1b48daac041c67e2366a849111fb19a7bec9d90e50c76cae4e4852ba787d0f246bb4b5abc359e424b0a6a84d0c236ab010631da7193bed8211d495123e98c67a52672327e97c9ba7e465251db29476da872324351b3b2124ad434fdf61b56a4ad2376a6e0e9f)
(br 79
(k 9 14 0x8d476560a39f99e7d23667051829193111a4ab042636336c8e56fd2564ec7591bfc48dfee91fe1b5fa224cf2128bbf636213190dafd3b6470d1fa1b64e4984d13f3066a5d04498e6a8c9b4fd0ce45ca68d999272133511f36c64224da46b04464fd30a129591c043f4ed959213f47ea4286c6d263b5212d63192676bf421347283593990949c6e863f44b4fd39c5c7ec34a8a33211193f61a9099e4613b3fcc61c4531f4e68d0e690c6445d054a5313fe56fd99c1c0e68d8282ace32d888738d8ed46c88cb63206d76c6460c164e20e24e3729183052631148dfa4448ccb4254888de91a468afd102378c1768399b647278b88d12a9197c4465a469fa8911f45dfa8488d122fd8d87ec6e66cf0ce8ba323f6366d9a927464cf23691dd48da462453144898c6d9f49048cc4244a631c9e864b53f49c96a7e9399c2464f1b919b451d43b19310c72da58939fc1e1afb)
(k 9 13 0x10120e2ba9ec8e027da9c212893060a2252380889305f6a312249d1a49828e1253bf636244769123da4c49c7ed3d12a385846c252714efd3b64648c8385f1ed5e9310631831d4443a7631d0e0e42450cc676a333b91a9c49d3b44893c5c76cee46a30fb3b476cee463eced0c709838fb3b50967a6d030d13f4c6162128d1f60a2668b9db2b7e9234adfe267054241f60a20ab17e84c65a9b76cac18d2320c871cd622463f509a1a62832323b6867e9cd5f178383691b3342420f33319fb2b216425339a9fa2aca38f9352472742c29a3663178088d8ae236b12fa4c9692d1271b2f8ce9b11246d9e51896a6a91a6363163273f88943c5df63f49393f49e0b25101938af49dfb1719e2c4daed13f2f923369517e883a0426d0351444a88dab110e4d963319692329a43cc636fb26a8b889126438ff31c1df62529322e810632fac49495a7b91c261a95)))
(br 118
(k 9 14 0x9fc2c2472785c3424e16ef1254f9250af285de7b49819e4645d9efb19eef46899a065f12b8cc8c7d9decf098b1e564c4a14cdde7b4abf45490d3bcf66783dc34999034351125e99c259eef4992b2070d163231333f509889e27b1fa819038686749c81a4f3f1e622cf4aab47da1a1058b9f4750fd4264650e169524e1024ac26470d1174a895849fe50e16ef3da8c1d503498754f84fe169f368ef1272b1264fd3f0b3d884884cbca38187563a4c7e91143436c0d2d3a96a9f91882aa4ef08191c359ee909327e0640c42d024151a9f7d87ea16117a29179ad0e1288a35dec11362d49d860abd261c45ac2542425471712646937034083f9333994e0cf034da34818ad8ba1a0f24522e5927281328af5849b16457a050d3a8815aa4dde03dd162250a355216317204bb90f2507ea4e562c4ff99c1482a34152469cc1ed5238a1c33a6e8a750a9206714385f42cef25a8ea12714087da62849cd1ab54f8cf2c495a1aff2565852b3be663bc45d3ea3968ad445513bc9b8192b7e8ad58cc47f8a14696212643ab4be22f233dc252b07)
(br 90
(k 8 13 0x2b6a1a8cfb41c82a3a56c0c83a0215a2fbec9891796c1e222164dc1e0a950ad24ea33a89190b83a8d030d0ad1073ac362207744a8c4450d1a512ad8ebbc40923868217114a8812561a7b5190d0f23a925434fb11415d220640c341f48122e43974749fe989d65a0be4d9d61b11146205527793640c40c24e31d1633d90e2055221a754dc160e9f0a98287b21a9f888889eca124c548e29f838870348eb1177a4d5acf10d25e1dca98ec055a23a8904c55333809ee220eb112062466788c3439a464984da147181c74998e649c160e8d)
(k 9 14 0x3ec1cd9eb11092131958c1c48c546130740a8c3c4f66790392878c6e2e24cab2c47fa8df71111b5591f43486893a6bed4646d254244fc78a231b8bc345363610b1b446327d3d899c9c819f64363685679174fc3395f21152494fb51cb495a4a28df614649c2e2f1b0a329a858595333838a1a3e0ea9f7dcb48b89aa4f1780895a4c93a7df65d608a114f0d0a97db3c4cc999d4f71113ba1854d8c585031b039a0636858b8a97d8889fea90831cd528599c1c55e322869f0d633c0e1215e4fc651f0734f87f1cd2aa18b824c7357a542672140cce4cce69f7db051b050a982849956ef31ca934886a0e2acdaa1589091f44f95643becf119e236969eccf8b898a24cf7d9a48b9110fec17d88bbc4d3050737d8999f73120e91c66c612b4997c95a2e738d9078492526a95a665f21a95c8c77a06496570713592b3cceb14a87dcd43047d99e6a9f21226df6c722258982952628090a43495588ef0f70d2142acf622e732bd82958884f9090e6fb4ab060a49085a37357d877ca5351de8287d4252b4d3d8fb10a3ec86c266a4ad349ac5c2161a19df729918a915231a141ee52951fe8bc160e207052062670977cd48ba0a256731946d94a5582a146bf4518ef49842aac1561a4342acd48577a4c7d843becd2950ba22a1a6392d3c4fb2067d9a52b25888ef43449443bee229511181878bbe3a27e8d95e41c4196c448ba3af186a4cea2670131c88a0e80c0c88a02ef0ce638a924bf43aa6a1ed074884ecaa28cd60223640647173ed071077d9d6230d468849f70d26a77841c8c3b88dc64da858690331e4a9121a435de9320e7d94f48c4190f071de7d87f20e2ecf7e891c2421df66d0c643861498a6c25070722e21df6cf86a5562ad))))
(br 127
(br 129
(k 9 15 0x3eab488b143163a505358dbf44f9464c8266371162884916b528dda11aa131445c441b4894c895a0c6dfb31098a2dfa3f4ce518ad08d45bf6660cead3140be993ecf44ccc65e02fa64fb3d15538aa6abcc63715022d6246ab62a314314de45a442c5167d7e8519f5dac11460a736a5582444c162895a471d129469392131b58c555a28458ab412a75284ce14285256367d26e91a36a715a19258c54a63393119e564c636162ad11daba14649626791a2c53916162954388d2c4fac17e8609624a95a8b12a5689dc5562518ad2568212aa3609f4304fa2c55b096ac6424299338d53c8672432f45899a8a120ab97d2a6285abbc2fb165e9928c5392224c992f9372d6466ae5f43ab44ad32266a221d3729b2b45bf6623b414d1633bf490a1248b540fb216acec1329b0954cb14ef3c89892a26dde990994dbb4ce3bc4894f58bf5161329b14d4cbbe132f8a88d32458ab4a6a922564e26d8a990c90ceb14594e1173126219523514cbf428c9990899588952d4a8a129920422c6d4c8991d4ceb14d88b133512a30948b56470d07d4f9321418da64b17e884ad5da264b12d422c36a664a50621d168558886a1532fd132c515228a7d5095510a484a92fd1532435621e48b5a84ca14b584bb45a8915684dced6229a26c7d9ec84a8c3532d5918b51114cb142656a46d8b051321b50d5a90d4655ad544899962fd18b050fa15a932569f42bb582e9)
(br 145
(k 9 16 0x3f51906956c047e9d2b10a3355f6182c51099db5632182848c14269ad58089490e284eaed35436ad496a36c574a7c316021427499c9b94f0727a0671ee8a758c8b1265d262907a5aa4262ed5052983857b54b18ca55fb2b11d26602748c11524ac644f818d0a26e673aa7d4242c9f5a88723a7526552e9768588c12c4fa262ed4ac64a684fa35825a884d352a12a6912a9b4cc044f89b4cba5aa1322658212b4d6aa3b0123a28b2d1f51d4fba58b21041a65fa15a6ac54ed7d8ed1da20d62ad15a5898a28443ac6b62c52afd18a4a89556856c2451bb676d58c841a647e962ad15a42562ed11b4f846e931d4cb142455a5890918a4dc8532d57491d25e9918aad12a12b095691d2b532d580b1c83896c1c96a3a998084252b077691511b43847cfb8aa1e033516a4c53d7dc9d5a2843b542750991321c51675aaab452c8798858943630554c88745d2e7a957e823e798aa648eb051b11d90c1c53932fd62be45a94d46895648c50358c709a68914050e8d2c55a5252d12aa28fb210634ac9cb1a5ac54c85d162ad10b163514a89562a647d88d6294d5a87dac50a0a2a6ea285a541e536c54cc842551a214958cc260e42458ad44d95226d6a4de4e1433513f2716a9b84bb5d24b49bc9c454fa538ad2c61228c53a3458a6dda18b2149c4dc252b3b2026295a5a92249c3d993094ad3442c9bc9dda42cc52632d0be1f4c727146468a898e4f094aa65aa129aba2d0928a990c92c5162c61218b311167cd153283067588d50673a86743ac516252b15444d8a7cb507314c843ac453d4b5454d9896250a66129514257a9dfb0d)
(br 153
(k 9 16 0x1aa8d853c15829f3a48889ec6c5092aa3354ad8abec4598a53418d5a51c551a16a1ed8b110c58aa9ad511f4688d6a88d62b053f011fa3162222c89749821faa92168e9b42a51a4c93e89105445161ab010e6c54fb04ce414fd14da898311046c14536a2c588862a7dab01132e93d8d5414222829ce3ec5262e98d8ed42c10546d2542fd0714049e234891f49ba027333b14889da354ed8590127a15e7596c444f83ea7caf318f649c158a4c42869b3d29a94a35fa95129444736284a52ab132494a35fa768e92029eada8520c4051a7b2822869a236226382aa60f2b1074a822c9f4746960a36024c515404414d219c8b54a17073a56a3045a952e976810ac14f8693049f46c04e911a98884a35824250b83a55aa3ed012231520215e937db04578af43c1c2bdab311821272b18e0e7d07b41d924caa4338676a9318d8061aca632d4a895469cc0ea712665a55d37339f60e25a8e91d469cd829f62c84455324163611b8aa7daa2247b889093b488a2462887569aa316365249551c55f621258952ed15ad51525587b22532c5748a94444d63a153154cab47495a29a7b45532c518a5182f9167b2ba8756b5602c71d2838990c983bc501629352540c598a7a854c8c14c5622c4c1252a129b314683db15931b7e8c13a43a6622849f11aa360c2507768b53146298c1e2809427b5696a242549ed8b4d0e96296b318e8519fa3f50776a8476ab40fab53a860a0ea176a7c284c14c5da2b51b262fd0c64c47d51b06be304a1a689518255522ad31483845a4c6098cfa489071ece6a194a342627d285fa20c94a4d5ab115a6298215a58d74c12f860cc4ea28c3ca4d420fb45ab44fb152224c56a2ca157a662aef)
(br 141
(k 9 13 0xb5356427ca2c7d9f29f1fa27daa3a56a2a49f29d8a354fd07ba6983054acac3a56a1f33b6287c9fac5648b5469414244090a3e5f6c555bbc5a94e13ed50da1fb2b60a546284fb04956aa9e3213ed5305d23546292a6ac5460c14f97d89f3f446ad5df530958c9d2464b11313e9d2a91624ca55fa31c4ae0e956a8a92123f4a974b1cf90998a9d2ef568ef08d779f2a7074b1cef44a658a8320a132957e84ab54b512ac590884bf4c57c8c51533eb54314c10f62c5829595bf4ad15a2b5ab098c86296a9f31dd229ac50c1828a6983054acac3060a3058b2115a1c54d2b58af97d87d2929a92aa0a8422a3a8a8f9166c6a99153e4898489aa7b5754df6ad0ea244854c84cc54f97db14629d2568ad3a932b577a4c54d52524954f9093a48abed8e13eb53f456bedf20ea950a184a340cea9cc52a990de424fb468fb55ab483837a667a474f91335398ad5dea3)
(k 9 18 0x3e8ad34a24f9304304fd4690d4ccbc6a8d5449f249d82234c914e4a8c5234958c8a7869ec6296ae913e14e7b4ab5486be44a9016a87d29d8a11a234b14ac65fa13ee976b044a86292aa7648ed3f562050962fd3e9da5a87d628b53b52a674f8809829513eb521aed46c1ec6730af19c21afd3a5527ba690d3f5f20954353258bf4265fa2660a8690d76aa48282c4cf1f7e9da3f55186a360e2b4569d2ed086d8cf6434c57ca664e8323a86a627c9823e4c7304af7e8c190886bf5270b53b6a257983210c53a63a284c12b456bb6322024ad361b633d84852d5ab1486bf4629fa18b411fa9957d8e0e931fa1167d8a982264d51d27e8952d5aa76cc51513ec13393141c7e90d6a8ad3f4d5265135310da9c9c2a4ef43532255aa8a82b51a58a2c9d90d25656ed1aa7e8fa7484aa8b2b86a660f63418d554c3f4d586c5480b047790d3a4c79383a53e6392a60d8e567b2c69ba9612ab50954ca82af95c1d261da5aa7c74a026a9db2105aa7c9520cfa20e8092a634dc346a8ed3549586a02c7115569074556a455070993eb05daef51c2c6a81daab778c55253f271aa7689f2560b2b60890862c84c72b8384452f4c885a33316aa2456be4779f20469cccec54fb04749321dae9989f20a29cd2a8d3b44fb15832123f15a983a5df271aa05f4a9df0d98921608ed12786ad4c530486a12ad7ccbc18a95434a8c8657074987c8ab8aa0a22ac76ac7c3e4c61f30d3b5df2f0265de4ad361a829aa8a84fad4ad7c8ed3e41f5daef60c9d46fb)))))
(br 132
(br 106
(k 9 13 0x101246e90b5254be48d3367912fb09189b85a36021dab5748711d2852028d20e7d4f891bb50141d2b2115a4c4fd4a88d099a86b14f9f4ad03dbb666282fd91a5632102a30c94d51a3f4609128d4f8fd4a9271ec89235033326a5684f92a8da684fcd4957ec8e031714324d622247b4a95a46c49cfb2323691ac4ad748ad14656c2c3f5322655b238087ea544f89f4c9f424a9151c544a962568468fb494cc8c9188756a25f6c71199d8b14c5fa46458a6c4c5324892f2aaa6c64264be9558bf45a95a4c82bd168d33c4da665e3244da652b010c25a95a324614a93b276952d50249c18d2aaf2a213474946429889f254829b4c89f26418cbe9526d62ed918a197c0e62fa56870727e93cd43b9011a90733eda20499518630ee40a245fa1cbc538a1c1d2a2d4ad254910634aac69a26d9e24e2fa4417d2a9b4cc8df70d080b05561d2851c48915580a1a8d4f90d24e76ba5323052a2648d12b0713580935a0892bece988a24cf5694324afb0a340962a1c344f90727d62569274cba423a8151943182932556256c64fa4949a92a33e4aad08d10e9556c1c1326b8e935468b5a47494d49abed5b0104fa64fa48d4d45421cab2fcd55ae90be2c421c992fa0ead3f89da0d0146c352208d8086525e918684cc34ed749448ca024bced7493b4dc9acfca6a6b2f86c54236028696a8907d235321f432c35625b49f5a90d4ac1d3703)
(br 90
(k 8 14 0x40440ce30720e19ea3779f47787cbecef5192345cf93be0e26a9f13349bbdd273099928992b4204994499ea37782624a9cd1a256871708d409db030e6ef839033bc9f74cdc7c895889353e64a5689f1237ca067f0871cd2a8d04abb6069b83ca4a1936495f225426d2781a6b3d11114705819f41f3154aa347cab5f608b58933031359ea7dd22c5353e458828a34994d8812228d39c54448fa56881265431d77c6c7791a3a56223467ac4469df0707f18cef236cf4083e8ef44a051aa33a4e61628507d58ba4ad2469387698c224c681a1a650e0858392374bb42546351a34b10938d8890ca9322a83bb60622c9f0ca9591a65370d)
(br 86
(k 9 14 0x2464ac1c9a9db0310726ac146915589320b33367bbc48d2a11a4ac1e0650ced2aa92c8cfb7c849d0c2fa9e57ccc28df64bd2541e6626b2541e0612b07162c13e6866577ca44a8990be60a1c5891a439dc11b073ed0e9581834a4c9499e26aa18e850916912be2a8d26a4aac424d2a997784abf525143438af26a878abec8ea6a5562a24e4aef7cc6c4cc958087dc949aa5f1525606495f220c9350c928598ac2c53d2749bec46d2f8ac0dde11246476ba4fb458fb4ac0d0eab0652ad22137499dea1768892bc579847792357a84195150f7354591541dde20cef7ca451a3bc234aa329fa77a2c49830a027f9190143a553220c2fa4a41dde9322c195f248cbe910f24286333cca1952a8758c342862a5888aa0c7b4c93522a928d31108af927621b1b21b357c93b2072f1df118aa3440e2a1066545432a9b257cac42870da287b3e64a40d238aa652240c928b12362a435f2911f28683d85f91c368a2470d246f992891be50d8aa6411133a0e462829aa228981a550ec7)
(k 9 14 0xef3a50d1de839d21dee9a2891ba58e246e986ac411540c0dd283894c543a50345779071dee920e48dd31586a84509194062e19250ca47312755bec2c8b19ac6dde48c679f6106e991ac61a2849089b1cd42ef143190c1909de14260a04ab81ba43be0e40d430d76a146087d1cc578e6c150a3220677a8451646998689f40c8abbc8ac64215023e44dbbcca3e4ef39a849484ca6c8797a761624cd148591c360e247011458c8306674512350cd603170ca284e649df62328b1550e7319aa8636ef1622466550b1c1955509b1cccb3177be4589927c8a19a9077d8809622bd433505126457a9d434591c35fa14e3e4993f692a107318ea318efd5089ba85831982a3451839a35822241ccba4cbe4286f939b05f615644bec91a02264b183c5c9488907394b05f60af1cd828d20e60ac453541b592688a6636ef162448f691b1c949472629324a98c8c1cc5d2c49998a4aef8dbe5fa2227e9f21fb333dbbc1ce2e2465f81877cc457e067795e3bce6a194c1dda0ef83a04ed1de519237ebe491843c6c50923aa84897e330742ac4a194e5090720e7b0585258398d029b0f69151b2424d62649f22a2a1c1c4487e9369318e0f2f3e5f64ec9b2243bd276497e062bc9b0be4395e18d374308197c6397c9c17d62fd91a661a95))))
(br 87
(br 106
(k 8 11 0x18b0708d62c0474a0a0cb232468d808c52c4809239890b74a660e262629313166691c1c236626285931531998c54c647018ba2c25e92a4e0e4ad078585651958c1c41d231d4c6362644891a4cc04ed9184c963054044c9ed1513280c8c488b0aa2634c89b242998ec1d030d21a1db0d8582661afd093c353301918fd16276a461624cbf6630d08ba349991c04da3f48589991c058248c7d50c91b1478cacaca370d286918632027e87d1860a9348e56223333154348e2f45242222631fa4cd41318f13a8fd4ca4e56164b18bcc60e95)
(br 86
(k 8 12 0x22a91bf43bddb0708bcd647011173b60e7d87eb0485a671541dde7cca48b9f63f511779f31b10b31843a9c8b14e8098e46202a9202769849141c3485883aa4ef1113b4c70da18a91daef998951f680aa4f90c642cfd4587697c655492b0d91a6411d7e9db07404ca21731315e240494a2e3c476c5e63071358dbed2a222fd28afb3b48da16f11fa8591b012022668a3b49998a561a4551b4342c90b86846a462a28699ca5113b60f451e23c61646d0d9ac75de12d989230d21a4363a434fb98c6c8e8fd3151d8dbc5f293)
(k 9 13 0x1194050d20253a8699a848086386a6450899a84fb80b048c83eec699d16024c45092998c1c3a9423dc64474cb015491b7c894c7494cc44594e8bd149aa53330c18b8509ce2afb2324d542444934d6631b7785892275284f926b311322c60e7c901244a1a46a13dd161afd0a921683a46998687e87b83aa448c45646a986836a533114349c35de991f625240a65dec13e828aef99a34458f93bd1afd1f23e60e0813ac8e1a42cfd2670777a644c51a839f226494a8a41c85a671598a35dec15090d20a8aaa422a8143562267154cbbdd2ed03ee6aab1165149acc48d87391be51aa11da45c99a36ef1293e51739c1c55894cad1739bece2b17e80fa9312743a2c1c49bec4c6164c5f63c53183bb491891c1c41e5646ddf3158bf498a0e4c4f90ed98888d1476cc60f43318989847d1b5261949b0ca930fd41c7ed0d6225ef9262fd41d366391c3532133135999cd1aa11458cd0c39962fb25282a2e9a9f20fb174d51a4c89891791c6c4c4f945e0e7d9cd62fd60a5420d2529e1a2668d8090d46c4492246d0dde21c4ccc63bcfb39a343692a7c88111af9a2823503178ea4c3bd0d4884363a894988b94ef928699bbd1a7b83846df289044bbe2246c8bbc5f295071549421c52aab0ef4888b5087521c4893348d167b54b25fa046d568949bbc4451d2eaa5d220b1b2043ee2282a54a2be423b378b832cdc958088b252a2a55f642cfb4047dc45de2371728afb7ca34099c5d1b013ed1608a9c51afb7c88da163e62e1cdf68d77aad82c5)))
(br 142
(br 77
(k 8 13 0x9913564874a029919e8b26274c6d52117010ef3e4c74c90318f2345a851afd20e41c2a8cb0d4c867c3463a1ae9548516c6fd1377ea1b2310d74c2c4ace632885bbe2b071258689f20442c360f0350bb486891a7c48e02c724a80c0c769218292780891406070d4cb544499224307192fd08d204c9458815388192c0d0a1029498e416369f748839074064620f2581a7c829fa2232581a25aa50c49c1ca18a92049383c2c86a0e24df31b0c77e8d543488b1e0231d1b7cc8c6494f55e22445254bd1b9186514288c95120c640a9c5099240a23258391123603034cb142261a41449bbe3618a50a7c3153e932061da734f9c60e519010ed83ca41f2a149849cc4a177c6c40d4280bc483a464adf249cda48c92a0303629032066d1239792555e066344931127073e492a032332c3532111868991b6030327daab5)
(br 72
(k 9 16 0x45860c5e6e28d4ea120e285332ad83011561b5de2ad3e54874a7c32542ef2624c5d2a98d832aa41cc658b9235382aec699a068b2924ce631b77a8407b54cacef399571915245d4232840d338a8ca8b55c051afd20e809f22368324dde132ef86907202a92021bd324050742c7ea0f1b49bbc4984cbbe3703049526ef8dbe443a4e1df073e51a49d330d32877be411574aa4ef88a65e24d446d26ef26b0311b46a2221b1b49a660bf3581a2d5611711206f922a818ef7ca344468624f0199893c06461fc46e468aa0e069963ab48391b20e8b81853883a355a4c994737791b26e8da8b0720e8086f82b0446e0eef4d53e1944adfa1932b839cc325de83c6d521068190191a648192310b0383982a710388a3646d2374874cb53f46c42c0e0e4150360a7d0213e46d4e852b43be360ca5f41e06998684fa36853a4ad216829330be93c8e024543f93e5f81a658ec50818081c64e7ec0482a0e80b153e05f62c14246ad93826646ad628a385c058e0e2c52b42b4c13598b018190512380c9c56932418ad444628551946d56d464a15a8b24e9980c0e1ad5)
(k 8 12 0x23516c5044a3444b5474bb582038b051a8b18e7d62a7c80a1a214d56090120e8d62a9c869038390d6a835503809c43e62283b153eb518a869f2818852349990d81b54998c791b153e1c445e6691a070124631a060c6f942ccb0d21a237237cb156a9920241d26404f186845a4d0d21b237c8748f186862c8e0299638f131cd52366ac1c4c8f131e630108d2254e42c6d24a32906a1b1d330d81ab45a9122471b568ed10afd18e78ab6321128d2d4ad808850fa99202788b51325ac044be02289e2a781ab61a3e48cbf431c5f998fd4be47010f943647076283c4c74cab49fa8a5598e41e36c508385bb5d2a9)))
(br 77
(br 152
(k 9 18 0x31d034fdf67564a8c8392625ab13e6460c22570b3acb6222770348c338ef96c2c93a071105f81cbc338832fc6c1567e8da5a42d6d92a2b0764a6488962206b120699236f93680e3033bc2b30324d358d9b5d2b126497a0e88903222ef8da362a3a5011df11236f99688d0b24452aa30ef42e064a4959134d18c9491ba6a55264ac949f2659190322c95a56229986ad441d1a64846c362280903445d20c774c0d013e44452f91891c6df224c8d8bca4b5183c8c3a92f46ea627e4e46b24458ea4fe4a19c8ba7c46070d4cb144ad03628c57c9111f2cf2841bcf94453ec53a97118e46cc7b8beca78c73bdf7293e51a3e5231258688b10d91c6d52850f922c7cc6c63cb64695024b0791ca511819f2214116a1a6954509d47c9961a2168da063ac4418465be851a690b4451b3ac8d8ec54c8f93bc19ddf0d23639839a2d412469ac94ce2471b435329558bf41e2819c52a10383a554640d0b1033c52b070ca20f151552b0d4c90316d3bd330d2160da45a661a0752146d86a66072511540ddefd1f2779e210b77d8e2a27c544cb2324a77c360707508fb3a5071038399424a6d3292b0d5884a8f17c9de252653c6070713e77a06e91038394612f3186377916650aa18cf2954cc356aed1013b61648e0e2d491a6420cfab186891c0431883bf47da0eed58cac105014c836bb48d888a46752466d96bed630d4a8768ed498eda1c1c24e0e505fb1b12aa98164e62fc6d2641d113192746e6a4fc9aa872727f0746e1afb121838954d5fa808671f653c64ed86c8d3e42cfd1330112a4051506351a470d4cbed8ed5)
(k 9 17 0xfb64a8c32642237235892f80957404890becf889457ca64749011f30d21a954cc144fd238da2a7c88dc55117788d266021f440c4fa07058d9b5d2444a31de828ef58ba477a0624c2369340cdb594467e1475925e8da4e2a2568da4df23e537404444c64451b2fa56469986ad4234c9435f68890524701063d36064062a46cfb406470d11b31d1a12688c6c4463691d161af94c84b5024d503125368fb058da7c0fa9f82932c774b1418efb2c6a8c353231c81bbc7798f1922a285f267c354642c63c0d0d1024f9de3be1a63c54cf74bb43be2a7c9153e4ca40cf994891901aca64509f61a1947d8a1405330d1322829950b1caa48cf91946496248d330d0c95491140532c7968e93bc7c99258c946484f9de938a8469629591bec48e0650511639414a5117786791311868c57ca6636fd13f7d9da628ed405324059207d9da639199e4042da6d58922fb9fc352b4a84cc344942464b0d8dc1491c0450e7e1271b8a90d91bed3e246fb1237db1448df648c2fa461a80a658e24ae9465011595884c97d230d1f63ed258691162880c35325aa2426448cdced53e1a3b5d24642c4914ac35017dc8e06d5))
(k 9 13 0x88962850f929afb64a8c286321467ca0c99868a13060221a1070d8da1467a8c8b9f6c14ac145090a4a8a11de1b53e45d528522e4f962958d84d53e36a0aa10533ed3e45c8bbed629560846cc146a841f68d106998daa4ca28450b041c5821828d50a7c4362e4548917df696aa43ecb196886c5c2fbee369555bf410e54a65fa2a44c91b3ed26ef8a8511f729264455deb18688a89321e4b1b12645cfb438934cc35f213581849c95357c9b4588fb7ca5556207110834688340d2358848e8a83207254cc347d8a348e5a8dc543ee2a2871b40e4af963ab47ea0a46992236fd10e3d9010fb05236fd0cb0d41a65524550d2647d8832027b4cb1d5a1f67e9d32d24a7dc6c7da0ac111b4292d4353246c82cb5d23ec46c1582811058885f4c894a6afb404494fb0574b1d3ec520a26692b1c92c0dd205f4f8c14abf46292a27e6d10b36b064b050a36383ac6c4c6365f4953f157d84fa64628891266d7d88981c9431456c0e4a48c91c0d322ac2a31b62a7df65f09fc0e4a246fd8b8c510e6d1561e53e5f7da561a0e24fd8a0e28d3f5829f182a3135438ee1ed2a4fc51a475163ab602d5))))))))
(br 129
(br 77
(br 131
(br 142
(k 9 15 0x4349d35454c444fbb44c43b552a1316528689f6ab242d67e17aa322e9616a5b91e6aa2c4896abdad84496ad521264af4fe4b07d3b53a1c4a1948ed5c842ae44fced45a85aa0c9a5c94549469905932697090c94249da5bb4ae29695a847ca8cd62a48d1122661a5cb344590d51af4388bd325469d132c55398c172d514ec54084896a46d7a4e97262a1a24448902c59fa9d6e1224293aa11025ea8c409521024cb3480a1abd519fc6693a2461a0fe9962a9d92494d54346aae46a8d54e8ae264d53fa85db3b28a464c51317ec6d0d2e50a46d0d4c86b56daa26519519631aa274bd35d5c4e9726ad6cce20427502274ead52363161a6aa648c98a31636869aa4257280af4fe08b1b4bd3b697310b95e9aa172d548d046a9325e9f262cf6df231222458a1aa855c87d3b4b94e89088523c9998a026d10a9f5a88d314a11aa76ae4aba74429aa11e511d4da4fad4e60714ebb440b54425aa205dab904ccc501132a136ad4fe93)
(br 132
(k 7 11 0x5b9033b14e74c8d32cd123769aa9d08d1d2b12661a21ab121ab96a85bc550d1ab235ea4448dda4948f24a9114e855e8b91ac5ca9d9a4348f2e4444ed24eae735a8ed24b1148cb69ac936aa7c23c9893b47c957a0b792cec8a85ea3e4b2f17b236ac044f8a71c52a48d3b4087d4c498c057a2629520240af62a48c39838a5653317685ec545093a28c7d5ec940dea751a561a2c49f255aac9)
(br 102
(k 8 12 0xbd27643652354bd91d744c9aa4ed235ec94254e9948992045e93b3b9293191bb486a2a409194556e262fd4650d09998bee464948d18a9922a94a4a811295386d354810aebd92adc948fd7c9aa3f519435f62f64b23aaa440eb2326278bb4815e87ec8c53c441c62a888a133bb51a106284ceed0c71105099ea3234c831a9d6f2b0bd2de529192576a2231490a1a88b5488ad45e93b48daa88c944c6462864aed358bd3e478bb51153a7c2561a25515538538994a9ab0d455f62aaa14541c4e6b2a468acc5da21b3714e2757a1fd032f44c13251a9d2a5ecc48689f0fe81508bd0e651a9c5e9fe6278cee4ac9)
(k 9 13 0x8510afb2d45e8bd7dbf47ea1a5ab544461a7e9aa435015ec941aa2d6732b86a223544f43a97a4eba647459494513b3992bb48889eca5191165ac4413aa1a092f505115ac05aa236bd354c90bd80cbc2d5421235d62ca41931911f015ed062a0dab513a24cfa5085ba229daa83ea7592d507d3a9114889da7592c5122123558d875245f264af64a0fa5ccac50c542e4458fe264cea1958a164ca47891e0ea9d508889069daa89d28452d3a7d64c95db131322a43f94ea3648889f29f4049492627d414a56e88c5417329444ea27f294453f0d5a8b724b0d07586c444f96ef90913e6ba8d1524f91a24453a7e1a990a78690d92b258a12a62c8cb12464a96341246a088d48df6246a724d3e17285264b70fe33aceabc8e57290c591a4af97e8b528c8b19c3e672809fc19e4a495de4951b7e88b28c4ed1b929fc97590518fe20d4efd328a75cc8c28cea22b41495221258da46de27685202a313e8b53adc328ce8d9298a892a44671fc92a8e1ac95e88aaf486ad42e5fa89a1a8a9fc2e4fe671625c92a2dc755a821d5c674f895649e4358bd2c4fe20c9f53a2c328b9284ea13ea1428c94ad45db31))))
(br 124
(k 9 14 0xab20a668718ea4c5ac4411a62a9e3a09166a4e363b433b3622991da415155e91d62848c54339163dce7050674c87b99d1ac566853c756ab717a262bd9c88f2de562745b93ac509d3a96eb52462d56ebd8ec9484849ce51d5a893628cd2d4c5888b10ea1d48b58a74c50474da933aad41bd22bd9282d4d188c745ace43467213b1d0de9192af414f316684ec95da4957ac951864cbc2c8bd48992af8dc325272719a334c51da9dad99ca18cd2d4bd3164e2451dafbdd6e0ca44656ed11195b34889fec5092af4cd9891146d39494fa46cb719a53d5f8ec458a8318a24d1166862c463a44525769d4928bd286cd68a4533130d1828d15e99a3351388858a744fad448af64a444ed11166925769d45a94e9f19a914c88d334bd0a746ce42559a7689d2f64ac951bec13b251322762292c756a234475424ec941525ac463a9908b4691d0f240c953ab7628a323ab71462d46511d4e9ee6f479315bc957b01)
(br 68
(br 81
(k 8 11 0x13921a4ec044593b1d0b5459a222cea1d5012b71d318cd2029d40adc35505849da688fb274b5346722d511212d5808631db3b8ea34334ed89863902cd748cd4ec53c8d0b8685721a8320a768ff3b50d6a99e7219c5b3b47b8ce638e8b521a4a90d47502d580a644c59a8e850a62cd8a9432853176866a2c66a9e323f48e932d580889a62ed1fa46e2acd1154652566a26d57d84953a4952a22daa812767694e8d11314d4acc4ae42d1644d31769d42051d405aa06391c85314a85718c6b29d1566a661ac9)
(br 91
(k 9 17 0x4c61a40476a870d4f9053b5a24650d11e86c057a8517a4fe1a80ad46a85f5ea4416a7509294184b54da689095ea449885365e9baf4d584c0417acd4c64ac909d929015a911475a22450184dbcae49464bb4368ed41477c74b280ad480923091da8283aad63ad14989d2d5050b2ed2045353a66b2486a32988813463a425064248ea9a9d8089d64af54e3b462888b15a21d51d245015ed3423b25629aa4057b237b9cc50a1a264c9668adbb53a09d76cd4475dad52c8629aa910ed789aa854f8d51ab2520b0921a5c94d4ebb499368f7065146628c8510a321869312130d80a14485da9d2021f632454611f64a41482c94d584a457a132ed22282a3ac50869d63a7690d1732b82932cd26e4152242498c550510128aaa82c350abd6899c66a268ea62919233351319a7697b311fe918f19fc74c6135277256491d5a89f21ac95e98d4e2624363b3f21a44c80c75aa7fcac414bd3548ea0b57959094c46a8bd86c767e4b18a4057a213016ac8c98a261164a4ad1d17a11dab019e83b308436ef2b44c973b7b859dee9b89d2628ca1acd0c9446628eb167e6f1497f8e9232c54c477c367e1f50d17b31262c59b99e168b)
(br 71
(k 9 17 0x2224467ae908b49c49c6e0a88c4c44daa7ea2301222505096a8ff44493828cd1ab091aa5ea2e6b190816a8cd3b4b54c8ed3353e5ec94888bd9285e9aa5b2227d17a6aa2e3224c78c94769e2d54462644445932fd0992d656264b593a76d580c7444521243497d84f8eb27242ff244246aa444ed3fe73378682f4fa45bfccd17a6ac263210d484d182d645acd486bb5110e6264bd338d57bbfc90a32cd9590546d111166aa231916a3fd4248c363a0ab354993697a66cac6299a3b5095ea7c354995084b68850c345ab452688c764a354888936ac76034d1725a8d231622334c52028ea22b5468c5116b54c892a84929113aae445ad5da2d46296a4b0de26e9f45892c056b351a28da122d50b45bfc45a12ed5ecc498a1a1c5f6212bd9291d24626142d52d4bd808cd17a66bec5ec246a97a8b17a47445c05aab59a82449f12d7a8b1aa5e932677f84c5099bc3498ba44fc9492c4dda1a31b4262315)
(k 9 15 0x2f498a9c192ac9ac22d1baca6b315ec942f662ed0b991a4e4465e4144d662bd32636fb13a6696a48c7699a3b6627fd0d2f1fa9aa0a26aaccc64b1b5eba42460a2d4ea2d51d3b448c145a9d65e2d44756a7512a244669d5a3058d8fd1ff050a7494d23ac443abb5560e9285da88d0c8888b16e0b1b4f87f88391ba40a78ca12e97f8e9495db430639189d22d097f87576cbc848579d8a75589f9185742482b45ff1b5e8a164a14425223c93a17a5ac8ce648cb54583693a4f9222e4bd2050d8ec24ed0eab50c98ca4a8e8c7858b5ad8fe86126b522c4056a559fc28501868f128450c3484c063b4d151524718ea9a06d84a3b015ec8c50501215421d51d08d84c056b15978a11427d1428b1223353e2a250c34f18e993250499934d21b2393a26fb23a13aab2f522122bd4fc244597a3c4b224a899d341444eab58db542d51627c92c7417aa7418ff4453e64a147fad47fa18bd2d42850a5a916753265e24c8522c45ad42154e8310a45a7c29cfe28516c98da647e87fbf4e9828c5888a12e5da28482ba51a10e3abf5921d49f0de435167689aae4368af317dbf441535a09f6485da434ff1da91b1d3ee95e81464a86a4484c0437a6a476474121a4d51117b237d9dab90b2638cd31d1a11b3523b233fc8ebb53e22c9f23293a3a9298c6393a871d592a16a8ff35485886769fe64b1c6a898d351d23acd23a4761ad5919053f50d22662c75fe4548ebf50d6482b8c68521ad576a853267))))
(br 138
(br 54
(k 9 16 0x1a275204425428d232628ff989a2bd1260cd4c51d68ad4ea408fb2d51a464fb3457a2f4ed92a3c91a162135fab9093b51e48ced338a1434334ea48b4468931508a11a250cc4ea48bbc46c065e4c4a114227d0b24cff98bbc129a9bbd5fac92691bec98c3414e6f24d2366b46369917a0ff534c941498b118abdac81c5f68d2c4bd9a8fb7684ca85018e8bd11a5e8a17699c46a3c86a659a2362349933a8491a37191630d7fbf431455d3e3aad6522c4478ea58ad66a11eb57684fc6c80ad4ed848812364798e94a344fbb49492214c354fa659ae920262891202995581e61a74c84712b28e92f84c056a0e2fb1f61fe8b3ec649c8a999d1b89a130d122e958b5426268af498b150942874a7c755a92b1a3632328698a435a31b1ab09098b457a6a98b3f4884c4cd928b1538755a8669d45ea45a31b14e4dd3e354bd48c24e6314e927e9bcc417b19435fe9b91934498b146aba44ca630d9fc2c3150243458902e93153e204869d262a3522a74588b1320870b2725750a14194d5ad8b194d6f2b877a3274a1b3f2133785a44ceb7)
(br 40
(k 9 18 0xa797a143ea443456e978d124c2f50aa7ab9cc479fc54868bb50a264ed4689932468add8a434fd2dd7a23aa12f47f245aa1fcb72327da1afd142d51a276ba59a18a2ac8766a846297a668bd3fa640e9669fd52750d586a3a1d2a9285da0d15bcc57a852627485bcc61a7d8e976a36ea671015a8cd2c8cd0e95396ec5408d52628ead42d5d2cd4f8c50cecd2c48ead5a27917a354c9669fe0cf2b0b5285df1d27c4696a5ec042864a80b245189f3256e74a9c5887d2057a4c91d6a9fc68939356323564a1aacd74a1b0bca853cbc7f232868fd3b4bd988285ab018ed5c86202bd2323f4998688174b3492a1a74a02d54889916a2dd7b390b75e9da64c94325423fb56268b16e6291a28c468755a992b786845a34c57e9355645baad7a1faef1570113d28cc580b563a0a6e921a2990d3265e990a12d4fed50d18594eb70ca122bd24ac92661a2dc68c4556244a0a85aa6719219d22a366cfc2658a0fa66a3aa14443350d3aa3a1c57a23a4cbbd3f315a866a844c97a474fd33542ef0cd2f4fb19a08588a14c5930d14166a048cab222755a083890baaadcc998af64a1935f0934696a5ecc4565114d4b1c8d224c592cd7d841a641f4eab50834cb344090aa0a723fe62bd16a2057a48d331d68c6c8c9d2434e9768992c5aa19274a84284e940a1a99668469ab010fa1f61a4351e435016a89ea2246d5ce69f5a8851314953e8e9f4d1099978812164a4d4b76ac057b09)
(br 47
(k 8 16 0xeab511ac5102648b546c6c1d52a12366bed1a40498bed7a32427d2a48af454942751f650a34ce234c90ed989febd42bf42a4b52059a2d5da0718dad4405025ac246394f3b494a84cecd46ba4929fa0f24c4e91930d2ac819fa127f0c9358fe8bab83f8e985aa47fa7c2562276aacce24c8b102244949da753261a559fc5495667978b54750d18a4abf46892a409264dd254361623ad191b3448dd250a1a4c52a8d8da64388c54887d9329155888ba47117a234f24cc056a4dc3fced3f1fa0968b64d5c1da813f8c91fd172f099639164f99c4f95f3364a335f63f4cda0c6d42d527e2d5a22157a334bd27ec54088517a9110948992810d18d92f84a4c40a9c428bd48884a44c940868c6c4291b09498912054f573988d14262a1421532d1131434c542af4ceb7)
(k 9 14 0x1d4c92c43b4fb45a3492af4628a14688d2628e9d57a3b4fb13e911daa90fb3b51aa16699c5a8a176901314475fa76a851a3b4a164876cc4ff07fcc4c249522262fb494e268c6d7a85076a844fad4ea284b5468344ea4fad495a4aed58868a32710e31340476c957a8f1622d51a768ed1428d848284fa9f16a75106389424fd4f48a359ae917a27c84a3b010bd809c56a20292a7d2246484bec3a8ff3ec34e95888d11b3524cc93b41f68d488730ed3e99d3e21d92cd1de80c7542d50a142850a143b4d5509e4509d53e162630715a962750c2328e938a351619a7568862a14398d13aa44479c57ab72623b4c9a494e484c7192bd9285ec94a10c22dd2233992c589892cfd2f292909532b25f090b73b617317488dd24e919a899ff610cab126e898c966c8484a26a11923fdfa4dd2585cc61a21b2f054c45fb3111b0918e6ac749196ebd8084c616752f4388ce48888aa486adceacd0fa3cb15a299))))
(br 54
(br 145
(k 9 14 0x2f44251a11a3aad63b0d0fb469623ed255e82f45eae6af51142315015ea2c3a8fb5ec6d0a1d44a5f63b5428d0958ca1a92ac4929253ed722e602bd33bf413e535a868a4a9ab34c5408c53ec86ad43ed096698a4056b35468fd21ab558897a143a9254f94c2e53e495626776897a373549497a368517249492bf531419254fc56cb998a4b574fa02530a23b6aa10680aa4b1212b99a8b12e64a675eba43345ec050992a3a1a31d21294ba498a3b25768670cf251232f23b1b8688dcc4a13ecaaa4ae912298c3431e628ec05fa991d22460225686c844cc056a21319109a6a4ae912295c356215cf711a5899c409fc48962212914fca4a7a3a5a84eea30d7d867769d484892a45f6bd5cb545e892af4d58c8a12de33cc43154ea0a4b197e828284a057b35212d53f49da6284c95d24dc409424192919a99355235514e31868a44ea4cc7433cae1ab7)
(k 9 15 0x2f4465e29f14e7d9193ed0d84aac5593e8108ebc482b456a9311b0938dbee0a20ad14063a335094764a5649142448868ca656cd102344b549c761a990fb0fe8590b4c9bc929f73510a4ca4e4e28249c650d668b92851909aaf499789255cc063afd18a4152266a124a4c523694bf50d08d3149f2448393c16b2414c5408b5334b9204425425a9728d0674896ab123666a1246d0949572bd9aba45893e56602404829d32505b24a6758c35225a90d4659a2450120440a6afb202b55c8495ee219269f24a495d286a4497a324d64b0184919434274b52ca1b01086a06125aae63ad521a4a52511a5c87bcd50548c64346570d6687eba4414d121925415ef1907bc952242e7295c364e1d286a7c1ef193a60a435aa91848a124a8296ad1135215255e8a1ca60a285fa2e5ab19053a744cad5e22d49d5089294eb56884ca16cd29a2e64a9d355230d8eadc24a938691d434ea4251a3fd7a10d5a9d44356a8d1a284af4126b53a9da1725a8df013b57b254785098a7526a53829d7229e37357da3412295a552533ac43791b3ec85c066a7faf4ed7e829c42572cd31490a3647a5680ad66a8d2c4478ce3f525ac8a7116fd7f8319ccb50d62135b2185ccec216a71b5388b16a45bfcb91168f85a7e6abd10b4f97258827dff215abb5d24752512a5aa170d11ba9a16fd086a459a21a8e9d56a930e9435faff1562d492a84ea0c785c953eed4c84c97285162095c34ce495eea142bb43b4d1468ea1a275488435a27523b254cb341d5164890944c8485927d4f191dad14289ca149192af4688a19290d468851fa92a457ac512976a1a4941daff3c64292ba42c54e18aa795c353e1d2ed12974c949ca570d3a868bc44687d348a13a9330d8ead56f31))
(br 145
(br 40
(br 98
(k 6 10 0xc92f4469921cd3f1111d539a22f64a7dc6c2d466a153e1064fcf51a2a47f14e80a4a855eba48d89f20d8e204bd3fa64488fb50b542f4b51ee4097b2525680b44e6b7)
(k 9 16 0x23a3462249592a3091404c953a1292adc4f9a22dc10dd24c8435ba7c4c6224cc061a28501434a32663ab52322ea8ea72a3262b7808648ea809234d07d2469ab714e978a73ecd18da1429c5ac065e0cb313463699868b913264cc431c51c363a22c42d46630110d3463a2dc32a648580c264a46509404a0a1283172958d142506426030d10219c9f4293220531425072574af42163247450b264a2dc47453af636851a229e5e990c9518bd3256e284d14cc961a10a92c642663ad112b3256e27cd14cc36222048d10d68a4abd10a92a647da4a910bd8c9279ea1219c99a7a4a9f2229497a4ca5e2345caf463a1a99339452e4a2b442f68b255bcadd2cd0670ca0cb0d64cbc648cf254c90d4951d24a7dce486b254619c978b12e4cf2b0b92c4ce2353951a0dd2ed16e4f992324b74e8a79f68d1294659ac93b42146728dde80c75421d20cf454d5f68d5c845a349d21a755883ee32869d2752155224a809d2452a427c914050b0d4c89c88520e62e90e9459f7191f70d132196628e97301151429225c86722c4cc6e6246cc71229d2e63b255ebf43e8ed5c85191d494ceed5082047ea46aab90c984c95f616e9d2c440ae4a123abd8c845a849587d2c49964dec5a972424b95884fc9d1d5090c849634265220492a84849f6b9a88a896f8324b0ba4a461a282bd2e4769255ece43397219cb766cac495ee21266a2c849274256a669ccd62128d214779f4869f2126684eea34f4261a917484e97afb2d434922990fb5eae45c89113b2522d7a4c89d5a9431d1725a8b504d51a661a5351a5752516f4d4e82dc83b2cd42349b4d103255ec2602d5))
(k 9 14 0x648eacd314468ea425258ec348e8fb668d1768b92d45aa7c345728d868811a27da34c91227562c443a87d9daa14690123aa16489118431e628e9253ed73015e8c9232bd1923a9014657b4f3b45ec94115352551a24acd6497afb388c9234549d480a1a7daf4cefd10d3f4cd3a89d335021522850a5aa7dda345093f49485cbed099ab344061ab50fb9ab144ac751fa5e27ca62e4ceed4684ec0410a9f2125cc06ae10e65234cf750854fa02c50a61a4ce835eba48e8e95e9253447da229e8c792ba59a494638ced110631d3ee9768fb404e9285fa27a7ea4ae911d63c058a2147922c419fc3fcbc42ca74f8b52cec58e9931b075254c9195525099e1a9912243486bec3fbb44090d488ff3b12b4a93e3f50d48ca42448184885245f6bd5c8b912b90a22e94344757a4cc056a0fb3b51a40cec3eced468ed6493f290fb8d8c7298ce7521a21ac966a3a9950b54335a20d580a14915e8669aa9f132bd0ea5eb44ce0e966848c958a5aa7c4dd9a3347bb151ad114e6a90d3a4f76688eb452562a04408e9405197baf4e6b7))
(k 8 13 0x3fc7fa348ea4cc904fc344fc756a27cc92358a1a28d27cc9669db1109f2ad8a284a93a8a1768ed25288a6a4abec23aed50a147699d1a4d52f24b1d42c31a16851563b616675ebf44459a084ae66acd252b5080ad66ac54687119c4fad5da1c4458ce8d27627e1614f1942d097f89f76a157ae92221fe8dbbc80b163a475255e83a9228ea4c4a4f192b2427dd24a98a68c459a4bd0b1a24aa4c33bfc29c7f2370b4a854cbd1b62b242af014a94346d0b62c461a24c0c54fc2dd24ae1aff12a4e4339170162c45fa15465055b44fe7509f50a144f992952d5da990d16282e4734f88e9cda28d0754f87568a459a142ed1420e6a762a7c2227521a99668a176b450a129444ea21a756687ba7e9f8e85927dda850734f9a28d5a86887592a12910c984843ad94e49c68cfd091e232a1a6785a157ab7)))))))
(br 85
(br 102
(br 103
(k 8 13 0xaaa649101ab4176a3e561aaedaaa54414ed4788d254916aae482833b55da48819e4aed8ea84849f23e66a2973150e22ad08f28c8eb546aab52649492a8cad12a1c55a22d42d59a88b274a911329e6aad0d595a56231924a4163688850c544ac444e92a45c65aa11982a2b1b494d52328da6ab1bf511488d53e4236717ccd43fa9f1156bec45a4a4151d12782a3b1b4288ec95467e8a92749588819c8b88a547d82fcd50b45a85aa3547d94f115684193e56ca449c744ac45330d)
(k 9 15 0x82adc8ea125bc947ea0a84bec19c314ba857e935568936a868a34a1a456f1908ec6d0a1a253a456e568509a3291e25092568c7532045c2cb7a8a45ab0d135568d15b84aa2cfb7e9352dc8e9f6fd46935232854944d5f6fd23268add7a038dae3b2505556922931256895ab74c82663b2576888a451d1117d9da6715531438cd51a1d51148ba429d093b43a51195a3a474e6d1468a724ad148adc0e33531516184eaad0550e268c744a45ba171d86ab64a3a4ad22256c34ea1273f433c2e571113eed4a90d22e94ba4869265bc744f88d8ec458a992fcc46a8d52661a21276cdc53d3dd244cfb0fb88a2c498711f642c43459466a2268b5bb5489a1a995690d106e9117308ff2dd32116b7143356aab47e9aa3f51b8c8689e453a2c9adcc83748a0cbd1b899357da46c60913a8914685f44d3293146569fa4cbfc226998da4a4dc5f74a044fd063a44cc366e2645ec950989adc9282366e8374bb6aa4bc57da31b8e853891399e49a94e8b24a68888ab54f2f102889da1da88cfe166726a21a3c88838becd1498ad2654f1b0e644d169f889a6488a464a08d54ba5da2b436a1a915382fa64b0a969168ade571507fa4f1b4c90511a2354f1d123155b8c54562211f2b133550389054cc7686d10d12756e2227520d32c511618a934c943222c5538c5a7935315eead8988da232b22a8881455538a4ca79aab5f6f9))
(br 92
(k 9 14 0x2b48515a6a9fc1f6916a95a434fb4ed0b1b048c248c9a31da186a9fc8586adc41511869fa4455a46543434fb6a84461b2747488a832576a8c4652521a92bb56e4951d0918ea1ab70fb58a0211958a9e1b3556858c94fb3b44066a10ea742c75fa434fb1da7f0fb43906916a9b492a2212b110ff0fe53cd56288c342154f1d5684689a929163353fe366d42a9c948a8a342f8b136c6e6a88bedfa06d3fc95411fa545273f64b591faff06d569f63f4e9067418fead28cc22b420d128553cd4479093448490992a44be07342a9c92c2512b75e87e9d24d4651b4d15ba3446912ad11a0da8d5b91e7502ac955a1e4553aa8ddb31044602fb4283eca786a160a495da29c0ce5f9abeced0fb3b4ce95111808809cdf6857e8948918ea4c2451a10b0d58cd47d88553c44ed56880a447ea1a6108d2b62626a8586c2441509469fa23480bf495c350a1c4fefb14247bb5aacf022d55132aa9eba61219c9f7d83aa56731438e92b466aa9e99da23edfa4d52508a53c755a19c4a53933c143c8e633cd444e6a1124592ab4346221cc2cc4e3a1418ec4e6a3a4fb26b138283393f350ce47946811b447b464a75768809357e9840da42c663a5551b091fafb142468da7d92977bb5aac1)
(br 72
(br 142
(k 8 12 0x305aa3e57b2513a6aa8450898a2d1a1f335117113f91126a92be5155bab4354bd92845bf467b554214e13d266d126cf08b50888cad2faac555aef1462256e1d4812358229c8b234857e898a2c22d6e895e94314384a4a4529c27f119aa2d5b190b75e85b8a722e6b2f0da1166a4996f254455a0daa72644bd3f9a92ba5a2dfa424990ca554b253c5b8ff134785122a651fa9a975428b6ac045b93229c9956893265aa06d92ab6620b742af43f96ed517a568b71fc51a230b6aa2c4455aa744c344c8f95b913608994e92528c456723e515388893e5092de6d92add7ad1)
(k 9 17 0xb112b113e48085bbe64abd2220a7a866b1713a5e91e508d72524a9abee02d50544e26d92860bed25688b717a8896e8913acf1f668b063305067c6c2c4da5492b1927f0130888c05322f48da7e6d12582a6a890d624cdac17dbf47b8937d9a24c8d12dcad2644956215afb9a9b66246cf71aa82becd144c34256220e2114ff35116b77c83dd6ef95e867c4411b3345836cd59f016a8d113b25049a851a4eb3c06d50c94575f6aac653a3451ac182813545a85aa8d0f21fd16494fb34636bd0da1fd160fe9987f4792f98a2c8da9efb9a847a2d6ead8a8b14442548b8886d494fb9aab43faf42f4d5978a93bcb79488dbec56a9e6b1586c4c11e6d1a20e2c18c84de6a1c632c174a34aa838c95f63063274a760a2561a0d23892a36c94e90da4551a24e929f73f3053b01435aa3544a915688950fe894288aa9b191318ab456e455ab6308ca3e4a0611a513254556e16e89455ab015e880a27310a8a34b19a86d94c3416e6da69355888b256222245b9b57a5a55d16f552aafb7cc947d87dd051244c7dc959ed507145889c6d2f3683ed0eb12f45e919434e925f1320cfb45a025d18e5e8b8d3cb8c35168d9a88b3ecef8884b184ef0e23697b135bc555b091198484ec64689d21b632c1828a0a2331236e90893046d2554f197e8b72548344468c1419516538d15e90910b41a2d5a3dd0929d2b31868a12f4ad1678dc6422e7229dfa2665f0d17a22ca756c4e2aff))
(k 9 15 0x77a32689d286a34951da6a99e3b5829d0d51aa92a74e24544291ac1749423552a9f0bd778d51aac18c8b7354cf86c744e88a89bd3512b75e85ba743ed554e8fb46b05ab0109dba50d2131946d0617a76a14829da5e98ab795868a34751a2bd3163a11653bf4539a2c50fd9982e8a28553af4224a15b9fa74bb6621da62c4df246c97a36fd0a13163a21abd31506b710d768bd84a8e2a1d2464e914399a3ad146c144593346bf40eb1d50895a85de475a24add2ed08ea054e234409124cd3114238cad1b1d68b15824647e8d186d545690d4657b3510d3a53b0513268b14255fa14f0d568869d28b05f56c24d108b16e7342a9d7a23a9929c95a3ad162cc40c78ea658a68be47e92b3a60a29cfd12995a270514e11aaacad3168c758ac134bfc47845a85016a853c342fbb419c7f29c97a2e6a1fddb150fb29e6a1fddaf956846c142867223602d53b48a93176ab5824151121afd17a4e819cbebd98ba43a446c660a7e84c642e944ddac110d22a86c4d16435132631576ab5fe0d53b51ac10d160a7442a4a888bd274857491513a896a874c14215d2ed355829f0e95e844a7446b05ab0110a3c87da2ce22f43cbb438850cd5112aeed3cc54be7c8bd202d5286989357d91986ac4da1fe76a22c726a76a227f448339168d1f288c9445dd277bb582ad849151a28f17a50912285de4bc88d9e02fd0894e87e88b898ed77c5542d526a4990d2e70114228289a1bbe12444889fd4e0fe8944cef768455de899650d086cd6e625f3589cc425eef44e2a7ca8516ad1424e8ad1da68a36262047fa34fd222ad1354451250b563229c46c543f62ad580b063a87))))
(br 81
(br 102
(br 103
(k 8 14 0x50c7311d2a2c93f9094551d468326631554cec4490b12a9f11b92892c6dfa8aa46aa568d524b0b1252864f1b8ebbc6a8d53e893a9f050e21168d93a6f48af49aa464fb56aa13e4ab555a1aaa12f49129e8b4ec4453a789ab0b8e893c6c25636730b250a759319095474c90d656a3a49593278d81926f4a9314d47ec9d064c53550e4b4f8583c64a6aa7cad0f1284bb1d2c28494e25532154585027f92b26770d2623264a3bca95686742476a74ad0ce4ec742789d424e641cde24a8133b267626b252325b126ad1271d0ea0e32540909398a9c9cde4349549b263713)
(br 68
(k 9 13 0xff829ab191ab0d2161a506e91da9a9aa53cff8abbc44d263c43c50931a4daaad0639a31b22c212636aab5261167507582889a2daa915b8a73b5093451a20a6ac9441616359f4469f2465aa82c244960a6aa2ced4f90b21446d6e21b27919fe85c248db1c436169f4cd54778961aaef4664e13e4cc944c93a41d0d8496e961e263a1a99232d510968ade762dc4bdde4be26f123289bfc5b93b44cff4c9270d0a124e3212d5b77a26d5458932dc29d6f0d0735bc1c1a45da68ea24c9ebfd32ef2b6538754149949c4e361ab191aaa1c3421b4f49d262049963c96171d13149492a6273a5a36475254567613547525a1a625b1154cc6c3c662204d59aa2e2629c4e9aa8b8c93b2167fa261fd0b9da2ca724e7f86b9d88acc6169986893c949891589a4f1b24a49dfac71fa26b498a9414d632d526249e46115409fe760eb159ac35f6c9)
(k 9 16 0x27c4ed3e0d1468eb555bca44567644c868918acec435159dd649dc8eaabd0989e2bd256764fbb4a194b398459a2ed899191a2ed0e24889168ade771d0a91f6953991b898469231549492a2a9543676c911d24a24b1b98bf5de17250cd51123645bf46497b251553e942d58c95b1326b06ba0a1283085c6d0923684ded0649523551aaad7486b20c31d062f4d526523552226aab49093549cef4653a24b4f85c74849094188b4d54e102a192b261a274ad21a1c6322f53b92b25f6106991a274942811f68d0fb232205d2869196ac2e9e464e9496773f0915b91a6487ea4ac98691149448ba5022323a51985d3c74a333b44daa44d0d1ab197fa2c409224691d49826506d13a4419224689164c6676283197f85e91a4c992a756c8e9929389c6c86a3a232505de7d4f845902a164c262a286234812f4c99bd6c98d2c4751a4f89128592730c947636475171308aa3410a3e8ea5b276aab7948b926248e33555e909769193b63a22aa14c525464264ff0d64cee0e512aa3b4c94a95a13564a54458692447149ab62602b9c636c912a49ab5f62442dc8d3296a13a24e374389c75a2f9)))
(br 92
(k 9 14 0x474b721a7da7c1d48e9dd26ad26a8e91147486a053eb50c71dcea56bb448886a450220cfb0fd489ad3ed510b1ac9d4188310d6a9fa3f64a6b48af416f3b869fa43622144750b53f51349c6d3b8e8fb1063aadc7da7dda11d8dc4c76a3a92884d152528ced7b0721a4344abf422751424c6ad88831ab41d5de31ad63a0c6ad1ee2a9d5da27e75828869fb1127656845282ad928eb1d078c5e4a16cfb42ceaed13a8693b7dc153e3f44ec148e9251d616ed5b884ab50113976a1a18e3a7541485adc3de764ecb623293d6c8ca1b3b3593b7da7c85a962b68d9f75f2028ec5c5acee6a27d012328096b1d84a05aa892024455a255fa2b485ad63a2d4ad24e9aa1675768ed2444ec760a0eb1d13a4abf4126fb4ec1424e7588a0a41e3ab524a3bcd60ea92ba61618f277dbb53e0fa42ceaed5b9012dc9e939769198ea048e9fa3f6323b5de7da7daac1)
(br 72
(br 142
(k 9 14 0x274d550c8089d8c9df4f08131c68a7632355de2f45e9329d0994eb56032721a9289d13afd80880a4abd344e2125a2c1d0d152355fb0117a54c4cb74b24a2f5a208d32a0c20f134153a6fad86ac049ca4a6ac4dee2725687192af4d5678ad125325f283892cd59ebd21a80b54b61ab0110141d7a7110786a3456a0a193071e2cf5ec64d73b05bcee0e2126894e89277078689d1279294251224928d1494e6cf778ef1533b1de93049bbd5f3e8bd928bd275a24b89c6c7f91982a1a2264c47132a355a3dc4d5199d9fe6b11ecf5e9192025ad238c9de86d3c4d4b7809078688933cc141d058ccec48e1aff1f22dd823e4c19d90730527134e91316f0111267bbdaa8b067af427583058c8a7a0d252261a24b3b0997ec9c869123c59e60d3c9d91717b092664eb38bd224cf3069ed5808bd132d515a50c548913a17b4f6ab3ddf0b)
(k 9 14 0x11b150c792af49bc144de02d510543454602d515a6a97b25358bd20a9d2470d13580b55164644449399c546a97b237d90522274c544e95a5ec9429b2319e5ec9602d585d3c3261a464fb829012ddaa2665b86b91c04f9202cf5e9cc26ac78a88c96e2dd829d1d2306328d82867c64679932524a234b78ac057a13791a2a103258596f016a8c916e4ca4a839015e9aa512261b3b07cc957a1329d2f5fa17a4ec660a0994ec05aa0f95ec944de02d51d211a4eb06330505bb54c944c3676132fd1aae90409a35b20e0b191266a9927c835a74ad13264bf5823bd9f25212212d5325130d8d8265fa3060a6aba4265fa5e88917acf305ab0106a9f4d144c36163f4275de80c3480b5492a0af90fd4359221a82b552689099325fa234409269d82925405aac17dc9c48c8db05fa2f44697aad8a8459828d26505355d23f4608bd8dc54275122349560c16321aa29d3a1ae122b4e909d41bf4544d6d545c8c3aa0a6a8a764a261aff013724cca8b9aa362a0d17c99e285828d05b927556089567a760a116b715b1508d8a89308b5ba764a80b0477b3daa06f4cc579d8578dc548a8f715cb792be46aa4a2a492c644264a6a92e76262951c47d0e23e9cc8f8db3d7a0938dc561b13))
(br 62
(k 9 13 0x82a74d52dc8d1de4ee1a990cf3a60a434e95e90d5a88933d0d465aa10535488c9512464ef67a744464a8699e7c9aab5aaa7c3bdda21aed3e5263b4889f3154691133daa1857aad1317e88daf4a11418d94945ab62a1fa76a2b392b512132ed2b5824f5093b4fd1da6aa0a89305d211b8aaf446e2aad149828ad6aa247e9aac18c8ad17a5095a8b424354d64193156c8c15b37af915414d5a4835a7d328986bfc6a91524af95e8c110abd458275db073e4cf1dac19d83062a86ad48a89d7c99f05050c6c8b8a89d1417796d9e2b633dde4ee331560b543c4495f28aa0e3646516bd9c85b22a6a88b76a348d8ee455f2465169320e455f216d9ebd56c4c1cd1b4ec8da76b72b694a363b6774383853a24cf868ad2f4c1182d58c9072368914268b3dde14e891ee5394385c6410a8b46e462630b0a16a9ad12ef7f87f33cf716ec116e9d17a549199d96c3bd2633cb71572cd0c4997a24d9eef0499153fb4525a5d7c971b17a41cafbe4c14684ebe45a84b4ea244e9196ab056e11524ac1afd2c4e982751deaf8f94e98259232ad49a2e271d)
(k 8 15 0x11906b7794e1ab0b41c3420d7a56ba41fa82c6d214767a2d4ad485d21169f324ad8c893c444a91d5ac861a1ab191fae905ac851684aa30d918ed0ed9dab444e3ab598a244a95af91da5a846bbd5a24256aaaed415d2c10ef919f2325124c4ef3a5821dae90d70d9d86497aa71d2b58d867a746aa0a12ac1346768d1d28697a1c53a1c59e1d29d235822748d4aa7c688bd92a1a19eef081509a30708d2897a3459f0d8d86ac644691267c345a89f2dd3a1c4a13451b079dc744353a8a99e41d0d20e60a763a19f0d13b8399e86c751a2347da748913a5351ac116acf6a88d11a1aa92bed3b2308d6ab3d7b010d54351a1830128492a0e67c353a214f92022164acf5e8fb13b86c1c24a9d235aac14ab261273)))))
(br 69
(br 102
(br 86
(k 9 14 0x22a9aa447115223cf24ea7ca0a621268978807689ade62510ff44d264cc8ad056e61099ade0ef19490d1f71522643c1e227511b2258a262515b8f129a2d652b7839f6f92622165a8b728cc436a46a194883d44438bf0b888548f96296f3b1526288a9f3375b90788c4d1e24b414e90d494435fa8590d779bc77a269320f111254367643626b7789150a18abbc94a22e925288c35fe9922a3e56e7787521df63bc516462862b197f88cc44f94e88ea4aef78892bc49494f10e2fd1623230a79a84cd3d1b0cb2585cc44be6a4961650c561ac923a7d9d221c931e230a7e322461a44d1d132a0c24a0a3a9e8631466a24c9dade7e2dc9f24c751469b19192546170d448fb232e909950885a65230d0bf11918990fb9a9194d4a3410e99ac444990d858937793b4cc515056e9110e6492324dde8589f24c268ba879aa862a21c9491d4a5de45d298c9bc8c8a1246a3230878cc4489894bc511244fe99ade0ed5)
(br 79
(k 9 15 0xa119ef118a92a64448f162adc6291b19d427f850c75e2fd19e8a91248c8e91b92b3c19d1ba4c5542d50fdaa853adc76bbc7cbf66249555354f1448779fb291031d043ccca77e9deed22a48476a772547515779337eb554222b3b1f278a235b13b9485f88ccc3990aa762c1c414b2678bd13a89314958c98da0ea1428f110a9d24a5e9114e9f44e90544b156e56d1533d1119e691127523683a4a4dc9dc9512bd478bd0b75ea244ad1b4ec934cc4790e2a266594493356e0e525211643ccd59ea16ac645b9234c4cf428cf42d322f477b3c8a99e8f1de62a64325053e93b44ade4a16e4cc8ccf888bd14278b2467c45fa1333b17a88a9c958a93be76cf8389116a489f42dd228924a33e3226a94cddfa276cf77a85ab0d05bb567e14c5f4983f50abd539294653185841e8a2266a751077890228b293b446cd542850284a7352dcef3991eb50913a8912851a1d51e24d0b40c541451a5b88928632455ded52421cc5f889024a5e2c5b889ac652524a90a2a85cdc1d4d58c85e9aa6d92a2b3b2764c68294843cfd319a9ff1b05f20d1a2157a1d4c5408851d53a10631cd5192dc50bbdab23aa88f1fa2f4d58c9de3553b3feb66b2364296e930bd8cbdc274ce5bc2e56e9)
(br 100
(k 7 9 0x434f91139292586a2422731448751561a9917a78a323bc44d132522b19065488bd24b3b44c356ea708aade322dc9986aa422b1b0cf77c944a64a4ed1b85c35323fd1b236fb0678a8a77fc644cc35fa3bd190554cc3477a4a7ea321749986a243f5357da4a5261a1748d8cc55aaa1)
(k 9 14 0x123436767f4ccf70899d90d7fc2c10a695e9073f4e92dd1aa71d241c86bf4868ea484cae95e907246e94353211a4ccea731f28f1d28121a389fa749956ea90fd3a51a0a72544d0d21a87235aa20e74a354e08d3291efd3a440a1a99548456665392341d3a731d28c93786bfc92a0a2763241e1a3a486a64a78acec4c9053e4e241d3b135b886a648aa1b0721620f3167bf4e90e920afd46889ca40868da4c550d6aa8446a9c948fd9889ba624a60ed18a9051a3158992922abd1d33513b058cadec6910ff234bd09d33cb285538414cf2eb544d5aa42c4950d9ab3cce81135749356a8fd22a485196792983b54b21fa839aa6333cce8d50845441cd5d28d1ee679314360e1ff19435fa0e27526a8374af552144cf18a9112a750868310b3bdd28690d4458ab50c6a14c8e931489c349da3c41512ff07f8382cb442068a7fba441c34a24348aa0a5d2043a5fe869d512a912586a0e3a521435190ef05448c57ca744357a468d14446898a8d18a86c1522252f91a305222692345a9124453a632ca9d6f2b21a46d074458a2268f3c49e9fe4c5e2890ef3a8aa9891ed1090a231347b1489a0e44d0b44c356e23271122653e462a1a3c4b21dd2221a5d5348cb5448a8278c9496894e87e96ebd18a38a34314d1468890e278a229d1a28d5b9644991a21a629a44449d62a356e9153907262b71fa2256e47c644c4895b9322651ed122683b145ba224c507345330d5488f13a3148546c1c25833d25074651afd0ff42a644c90e67833d3d83a1cb213b0722685a0456d2b77a26932590d19e89a1a9348b55431d))))
(br 127
(br 134
(k 8 14 0x835bc85374bc29dfa548f729cc617a4c99c4ca3e161ee83122a75bcac2d62213e27d4eb5042a9d7a2656a895b8bd2348705ad4f4d1ef4f95a6f191062fc2d5a10ead4dd0b12a2f54f2b7ecc4778a715a5a9554acc92b4a229cb56893548d356e2dc8c91a6b15b4920ca7162568b15a8ad19ddaef106a4a6f0b7483aac49924c4dca65b84ad3d3733c2ca77e832562568fd3bd51509ac3a93293048d466f0b6ac8c4d4ef569353bdaa0ad89a4c48a9d6e1629329dfa09150b549a8918cab49787d2456ea79d89b99c5890648adc3e922d53f61715)
(k 9 16 0x16eb5060c851d5bbb42dd83050b76a83eade0a414569531d4d62226a525558ebb5056085a85ba6b5556c744d65eed7c8a115b350a156aa42b5223449b8e2ad3eade2a2f4b54547697a3b51556adc2154e76d445e897a1d5b3598c4c535a21d51129a3aadc999895a4f4ad28460c45aa4c425f1d91ab422662b71422863ad514256a123445acc642c1769110d550c74c1141286aa9ec8c469624c8958884d51a2348742a863b317e82c4fa7688da229f2656b312545b91d5ab443b5824bd1b19dfa19c8ec6daaa12929eaaa19d4211b4928446d5522282889d48d11b88cf4a08c17691a505aa246d558d24faad8abbc44656918a09827d2528d1419c9418dac4ab90929e36c98a8589134ed0b48c542b4899a83ec2ca78aadc3462b1b5e8bd13e2f51285444488fa1229d44adc8484084d1c4a744eaa4aa748d48a3ac182847a4458a0a2b4895ece43eb243a97a5385b9d48ea34b8a52b115a509453eb242b4d625662bdadc8c5e88d2f55a282c15894e4788929d6e234bd0da60ac4cf2b0692369a918589935b15a4aa4cad8ad49d7e831b7e844878af4fa9f13e47a124a8bd454c13eac44252313b4256224e83153eab495a76113053e8513050e27c4f9f460a1c93a0a85ab1907117d3e27d4e5682569f5ac85da0bd2c657190b1266831b7e89f15aa713a5e8d229aef3e89f2b44ea0c2b69a6d8c89117a9f122ad84b540cea926e9f2172b9084f95b3515a9bc2e12ed0a9468a94c9315e84d50ab1091b8a6aad10b4ce6248aa427cad98af4a204f94f315ed5456cd4dafd918a727c538d31942426b315ebf44d6124c53713e5acae42ed0ad8889d2849eab632d52564f636274bd8cc151213e56cd458a6a7513584895a7e42ed10911a918cc1582e9))
(br 132
(k 9 14 0x608b74e86092d431d0e976962464e92dc5ba3d7a42c8ea2240bbc779d286add6a20b192dd3a2dc282515e8435c563196aa7c76a1a2dd0d13a0db4d58c65aac903e5628f5b90d354bd2264e94eb731864c6c85a3c58a74282612c632d54f892a269d2331705f2b71377a1729125308a6c64e289a52d54981c4c1b89f257e53150f950929609943ed1341e22d546ab43054e434993044ec1d422d42f5d2839829d356021deb506d74af476c341c56a810b530507808fa2172341cc174a7486a021f701434e99aa32d54f877b04bd43460a742547d8ca1ad56488d0a12fa0f0d1625451983b542e9261c47ca846d304ca40449bec88901444fb3896315163076adb4192b1368b1839357c864c94aa9433560a755a8704356eb52f4234b7838c1356322de1a9d11aa18e85bad48391d5ba748d16ebd1334ed6ed58083bddac107d25632d50bd538929f53ab76486aa4afb1aa275f62d5d2710c18287d0cf9da66716a8850fad53a57b1907dccdaa3e83edaa83c04e241d4274a34276e922a92a22c12770723a88c6d6aef16a3b58257e0e274b52f66eb74f9cc7da32748b14a89914d398899da26b71257d88eaaac18c9252671974c153a2644793224a894eadd7a3e485a645160e16d9ba1643c4474cd62a86a347c925588ef435254ca7443485c55622dc156326f5e8b742d328f56874ac4838b121c939a97f555018590143429335749358093586c5449949436a30746ab45555a4dd25749374ee1a039a24a29d2b4bd13a56cee0220e9d11e86a0ead89addaa91)
(br 137
(k 9 16 0x23a64c545091564a6412f9a91b0111ac913d9ac7542d50b22f4b5988465ab0113a465ab1d50c1c3b54e988274d576b245a91a4e9196ac7542c11f28a8c1454d5a7a722aed52829ac6c495358dbe5f62028cb5449c742763a92bb476b049abe476a6a46c8ca6ad564c554224cef2373586846cf18e8f176a1b5119278c6497a1b3598ab4609aa41cf90c6c15b8c10938cb5542112b75486aa345aa4c4651e609196aac46aa1a355457684ebe60ab718a608839f260add3a54c74b20f93053ab721a41cc13bd5f769196aa0a35672b13385b9f224ab760a74768895baa4ea16ebd2745e96ea90ed838ed416225b9824ccf76a90535672b1418c53b4448c5495f2b7142d50b74e85393ab70a792bbddac1648bd43462be4355623551b110f10ca6aa36be43444b55deed11931662608c57cb244c511449294c4274c711838b11daa08a758cdc718a8b12f45111e4e98df2b71153e44e9ab110da2c5f329089889418ad7d6e0ca60be4449f230489afc448894b4f5f2f16284a5e288c1c8e8a19491b35683157789d222f122a83b563293569f45b9824352a23c53b040ca36a0469236523060ab706523ca98ea1a996288aa3c8ac1cb10fa998a9a3d32b75e8b709982a4a5bbe42dc8d444938ec1c9aa3a1f6aac645b926c582b053a111839f3253144d5f222a28be56e4345b91b9ac551a3150d4c9942e89ac55621ee6f5e8a922ab7315328f11d83850cd5f29d5684eadc284c52de4a808b118aaaab623070c582935266b780b04435623142ea1c2e8fa932ba32692869339aa35421fd3b2baa0a66b70c5436529356c55aa91)
(k 9 14 0x2a49d285fa27582444c13c55a285ab1909f5a93a508a14c821662a922a144ce23636a17e8a16a94113a6ac44f122aa156bbc568da7c9822d44ebf4ada2898ab42f66267bf5e22b43f85d2f8867785d7e98267a85ab0108d508a11deb52f50215a650caa10a911aad1a2a176cee522a4bd2d4a10ba3f6464f526ad8d8569ac4455a591de7ea327d27a6791aa14e838a0288ab48c9fa8aa821fb414ea85ab071325685aa642734f26b574bcbead988ef44446d258586577a644044c8a728c453aad918778a192c6c97a36993559e2b4d51944e9536d4942b4caef0b256a9e0f0d23280945508a925221e0ea1404ca30460c660a8688090178a1a4650d29e4d677254051e9f21a80aa57a234fd276b71075ba644c8a760a045e99241ce220ea75b853ca58273099549424ec134715e8d24b4453e8f628f90873e52624cb7123869dc5761b114c90122e94c1c21e4621e0f0d469945e85bced328f568468b748ccf9295aef1455541fc932599f257ec1c4942c97b457e86723cc118244ade0b1914f4ec85d2e4a2b4c19a89796e7ecfd4d7885092c958e6934ecf9a2c0444846c05196085e92ca2a768d4460ec513b5b8b79f93b2b45251185911236a299918992dd1916e4b2345b91a8cc460f0d4e856adcfd2a288b146284c90e49a8349112f14455a2529da7c9320e8733d42ef064a24c53bd3e29f5144462a165f16e8310e49bbd5a10f0b2a28597c94a7643bbd430d1e29d88911eaa9c4c54f84c97b2329b2b4cd2f5044348f858329bc9362d2d355685d0ba930a22e99e8750c05aa91)))))
(br 73
(br 125
(k 9 14 0x718d93afd18a2760ac11fa82a1ad509aa764a2161a829251df0d6aac4369f20db253e53a6aab46a9823056a30482be53a356021dac11829d64857d9e2bf153e4da7f0fe494ed2230d4e98225264cc515368c124a62a75f27d56828582c51054550d50b549d22a7c8f94e8cf455aaad48c4c0fa1f5d2b50e2d50e92546a9f56b554f90d0879ab56020fa1f64a86b55925352929b151f2434f964c9492b543e46d9499e4e9aa910f941c4965286871405aa6d3fa1d5b09053e2286b453a1ab0d09d94bf5050d5869da41c415834f49d3a7595905222fd162d54882748f88c3427622fd182d5808b51fac11829d1aa35493bb56a41d3a5b246109afb54a0a3d9e3b4d53f60e24eed1aa4abf582734f8428889da7d20e754e93c76a22a084298c759a886c44d516aed4d59e608878396c4a84ea5626839fd5ab913a3a485264264db1b20a6aa849d488992364c9156aa85925041c5ab350d54893a3f9dc649aa1fd9e950fe8d93af921a213416a9b55acd)
(br 133
(k 9 14 0x1323b56ea119a1db714a5175c8309dab94aab41da64a555a85142284995b95a910e93544aab4fe0d53fa84849a29d125424fead266362149d19a995b85aa64fd2b41fd72e9232928998684fb34ad74c6c848fd5c90d3f5fe1d2813459ab728c8c5055a1a24cadcad15a3a50d8d892a0ae905f4cc356f27488b720b1b15b253546aba61246c355d27ea1ab704aac5fa6291b3a56a16b0d56cc5fe13ee91d2a124a435aa355d2464329e331a184c96e36ad1d256898c344355ae94cadd9a6d23a4f82c8da7f568b12b4b5236c77f8b12d4474fead438355421b55b1b0d58484f4650d7fadd22284ad16a56c6c1b55a17c86bfd32b766c542656a1aa4ca84b5043ad4912dab63610143ad456ae51e048a869a828cd4c93d6e891d23560227519404274c78c8d580a463a1aa56c644f95ae90ad2764a6ac06123b46aa3b1912176ba5fe1db251aa2760b191fa2d63a6ac04495da13a9f82ba572c1)
(br 141
(br 137
(k 8 12 0x85306560a148c2460b451b0505b8c9929f50d5883e89ec563b410fa8690d4d63b2550b5448868a4542214435323060a9153b143249e19e85192315229953867a44c950b347c8b91f60a8690d264ea1fc1cd42750b62e542598ead4848992d60a1096aca51d83925424d120a6aa84434ea164d18ead59e284d11273e8c1508e25bc9468a4a82932c57ca748390d679418a89115f279827ca742462a455257c92f28292d7d9e7f3b89d0894550d778e25b1fd2a47492be47c992274c9678ea3c491425324f1321650d1623acc50e7f0c9849f2213358c892a3af14550d778e20cd2464b296296cdaad)
(br 127
(k 7 14 0x444cd18a3056b1d2b6b494160c146698a828429824ec144e92b4abf411305ada56cd0c156d2b3eb541d5fa6aa2aada08d50c10c19ad6d3e2352748c1612454245830568c6416b059e8a72d66a18a669ab19918fd988fd1294d539a1a570560ba4429322658a7e8d50a12b499a0bf64619a56cd4fd19a6296a56c745095a5ab542d63a99448b1048d25aaa129d0919ad1262b5212ad15a48a662aef)
(k 9 15 0xa16293b05354749de1cc60a6a7ca764afd13a6a8b72260a689330d0e93bdfa444e96aa1a21ab1354f992ab44086796cbe45d2525892a84a739837ab52529c56a4e99778b72b482a9c53a661a1055b932c5275a21fc56bf45692550d6a53c3428292b55422856a3c50d1642c9fd5aef43c7424e9d31c5a8d51d305a19cd3e14319132304e982a7474a1ad54888cb544c9ab0d648284d15ac1c2656aef0852656a6ac363a3bd0d11b15222d5115354962dd8c8691d9290d495ab271259390d4953a435aa911d24d6321926d77886b24952866d3fa1d5b0915a20ee90cf4f8cf56c25aa33c26e9ac263274a3441cf467a760a10f114a53541517495fa2222d66a7526a889aa8710a5683aad622425aacf0d52159f058686aa04fd0d58494e5ac3433c713053ad11fa11b09569aa142d52b56aef8eae48493516e56933094e8ad15a6b4288eab4a7534cf18a649333115a53a449d1a23a58a77ad4b62145696a263197b96c5a9a2274ad07556ad4b62858e4bb184ac64ef0c924542c74388ba4a9f1426d3442e53e508653543a93164a155a26f0933cf94e93c828d18ea6a2b69a0ad949d456b24568955aa666215aef679f25b08923a82932649b542c793835542c926a4286abbd3e2aeef8e8d5215926b08b9a31d16ec9989f22d4a767d0c344a09a3291d66229cb53462a7ccace6cd)))
(br 149
(br 102
(k 7 12 0x13216a9f7495a5104ca85fa749aa569b4889194355a49daacf1aa4e8d55a8a72d8ad1e286a65294fcf913213daa56b3c574310a192ed3a463b554235474bb4d14e9322747f56cbc2759e3b4769a24b508e913e3a9e4929d2f75a87b9843e5eeb5092a23133f93a9956a3c1fd321fd5a4e87d112791153e4fa7307f5aab476a7496099869b4264f3153e4b6b7)
(k 9 14 0x1e45b9aab10b15bad43dcfead18e6a85a9aab7464c594b042b5f20ff2957e0e464c56082532576b0494a0af95ba743155a182c57ca5e2229d23a7c87ca7622c58396c8c90574925868c1414d550911568c50e64ebf42c3254ec14d51a24cc356e3141f542d516f0d1f23150560a0e9d252869e24353a33daaad898fd10a204a8c353260b148389d18ac7608939fa779f5aaa1060b1652869292653a4a54116daab70994e8993e5e233c996aab63a911197b858bf45aba45aa64ad989f21df1d0f33113256be49889950b1e5e2245a98a13b1168be51e224910b6b5089226f95a8f92d9e4488264d13a4be5b5abdc3b5f29d5b853c7453c647e98a20aa163cbc7498a4a8c27696a475a2348b12b4fa8f0e95a9da688fd354ed3e898bb4c5464e9075415dad1398e920a76b44b6b760bfc3b56e09d7e95a5110a4eade462d4631d5054482b63ab515a12aad768ad428ed4753a6321a2269d7687908f5aa1a23da29d8e9d43f96a218d52d41fd6aed12a92bf4f216a68c7476c4d3b2983892bb44751ab52227e855e02b58e87d2d5aa16b1d24a888d52d63b5f7698c889aa10131ad63a44c2835f28683dc4c616d6f1d11a5bc45da7523a1c45aa6a8d1136a8ea4d53ab776925354957eca44787750a32749a3056084ea143dd6a41492a22b511189bb425b453a8f08d8e91d2349d828b51a29d76b0449e2209d88ad63a2761a24e389de9d262a08b5256227f76ab416cfa76849e868393c5b5ab559eb9))
(k 9 14 0xff2b5d22e6035b19a5897253d5b2f066ba66a3a48aa7f0d7e88bb34ff6294c48a3a2426d212c109f2b59b15748265a23344e56aff244db31091324ad84c561ab72222b44899256ade12122b71aafd27298b141da755b9fab98ec1c274b58e8485ab0907129e229e8d52d4769d5731d8388499a5ca7c88a4a910b988ab5d204b48c74569323252a0c548adc48a64ad36cc490909928c58ea244c62229c3a96ab98ec1e1b431074955a3e4495f2ad1da6a88e9655a71a19310b97696ac10716099e66b547c9628f21a304f9a187f47ab66a264222ff8eb044c9114760e4451d60a9c304fa4d460ca4daad62c4c15a911625ca14aa4045a90a284b54cc74f21da851d2cd1078e89980ad448ab6122448cbfc929053f632465278eae5821b4f91727fb041a3275c9f28f05ac752584c1d3a2d4489733f16a794247fb0477927748b12b49d1fec18cd0c7e9fe1e45895a5ac249d93a3c4388cab4b584c1cb619a1e5fa335d26aa847e9aab108f92a748a882c24ff8c90113ab98e8ed41482ba46aa0a2863b1923b0193b058e3146a95a2b51a15aff15acd628a727ecd246b97ec340b5b8c2460ae4948b9316e2cd4f886a2a8d0b1266a24e982fd315222e4ff56ba47e8534bd222361223a6aa348889d8e9aafd5cc0409962c34d50e69d4882f91d404e68d84c1e966b)))))
(k 0 0 0x0))))))
(br 125
(br 81
(br 100
(br 102
(k 9 13 0x1311526397b19084a058e1c57b250ea409319294f0d15a4c91a4888b21a7f132775088daa4bd11e4c91b4fd2246b1ce222c45aa443526a121a38a649886f50a442867292a04a3151520e3255e9174852a1d44da049586c1c8d84564f1b9f8a2a2a92a848da564224b15464464e24ac6d7a046cd6321234912335929c48c848c6e2a2369295e121d622956384957a81264910632e88b4ec6332a844c863509224ee624964288a561a7b0558a89d46e4a4a88d49cfd13529292a062a7eb562e1ab1910b90c944fc9aa168cabe7248493a064a22638dc4505313aa55191fe939ee371524a46c468eb17a4bf58e22a6ac9cfd4d43aa2a9a89fa05aa4d24e9da63251398aa4298c4c3d9214c53f3ba9c4c9224952746e621369990a561a8927a9aa2a20424421aa4ca44c4c48912a78682a4639a9d4116c79a9c55a21286cbd071fe86c449891186c6d2af9)
(k 9 15 0x4ac8449e02d52322748d1529590885a564f0d08d6a8c722af91424aa332176898a4683a34a90aa5491b1549e1a18efd09563b542851a27d073e53a09a2365215cf71fca7319ed2b0d21a9287b8085729cf94aaf61273084a7463a35aa019a46431ee3692c541ee4a7c88d9ee2a955e85e9422f64b277e824b277ca0e44a74bd0559394e1125c62a5523626d507b2264e4547ba4b272a9529586a4428489255da3b55222a93bb5f229c93c94d52a4939274253f6a8f9469074944964ef94e98c051409323ac55aa4693a8b20e4962a3e507456129391545898c541d4993fa17279fa561a434fd13a2149584c948392584892c262b5749c46df246e2a8b071929253e440a37154aa021032529c1947597a4b0110b93901244818aa561b3f5e8fd21a80b54ed24abd0ed2f64a2f60219c8da12574a9ec2760235493a561a49dda7ea247697af90244eb0d235aa76892a62714057a11146c913d99c4264a8d95d2b1563a6c7c912127278a79fc349ca4a8a8a1a2c5dda434448a146bb47ea2a1ff157c86f1ec8d2027586ab5162849a9c44692544bb47c92544a748a88922a8b3a84ed279293538a24f64343dcd41d62638c551aad63820f2149e1a1d5fb5507b8695b4512240838a0432a0238a34913dcd493901245277e8654d8fd38c943f60224525405313888d56c557aaf))
(br 79
(k 9 16 0x716082eb052b05082a5582fd12560a469a84cc8c92be61a3e60a9d21a7ea4a43525404a225477c95f2bd1491d52a24b15435de2469d80b548a9127c87b1aa892226ac569e0f938c547bd0c31e2b0b0c73562b199d8d5494638956a9ec829aa8904a8e3154163692be64e24a4ed258292a6acfd6321a5e93b6ad2c851aa495011ed7b1511a3052a4d5251f3054e925125639ed7a0c14ec04956ac9d222d4939273f63e49d237b9051fabd3566649a5446880ccc435022033b20323469ac935a9494052524b0724af94e9445a87cad5053553a4149d934829c51a4a446c54fd35458e3e4edee49a67054ab04e70909da4860a34ef748bd274c113a5e8bd275aa2748d60cce02274779339aad47caf4e23e4869f30722a6aa0ac14a860bb505113353e42f66a4c56a4ca66ef17a82c045690d4151246df23e50d83a54d210786a743051a77b5480af45260a6aa1a5ea55222f4d50ed41515908ed455f2710f649df2950d53d88cb55122673944499c6e2a46df2ef3ebfc2461a7e8fd4957a1ac86a05aa102d510b5364e4950538af4434ed40ad4938e2ad1aa4fc204938290d6ac9ebe20a92af47ea4ed53b692222b52f4fd35490a7f053b6667d11b0559acce9a2327ec7c932228c9de7eccce646d4d2c6a6b541cc94fd93a54f62530d3f50524a99bb48690d233255e868cce0b3b1da4861a0eaa982bfe0e444b512afd07b204754a8909cc1c6424ce4e754ec144790b3bd272d502ed0fd4a89577b558214b7fc44ae8fd9389acec9abfc7f9339ac9d3b0529e7f89ca83051359c982754964eed2327e93327e99c64fd266ef309350ce154b64d4ff504c76311977a6a2461b4d93b5512b9)
(br 128
(k 9 16 0x2d49d077ad44abf44c6967ba7f0d5c87794b869d55e7fc442d4ad2755e7f90d244434ad24a9d3aabe4ef91fe305721023aabc49e7eb95a92122693be53b05092a22a6a447cabc1ee9ab920a7c93f88c34fd4a9111230509182b04579fe2be4ef94e8b9122f956aac21631e4eaf26c579114dc34fd4a8859df0d04bdf2ff26291a7f1186a6d6a18220b277ca442051249df2af4ea64275f282882aa482a22a6c345abe499bbc749fb093990527e45c3482b448a932ef1111332786a0a8abe536535110ad7fa4ef910d45952fd1527cc5449df29fa2e45c15220ff45c145152a4550317082a2b39445021951545c34454e92468bbf66a48e22ef1230b24ac9e1a12b278291748d278abe55e8d24e5c92508b89a2f310812567f2715142cfd988b926e7e1233f93a24534998484c9fd0b93c8c848ab4884ccfc8b4dc561a13255d8c9d22a58c9d21a9993a6c93a66b916fa68c14364e2c727123338abfdde2549d30486a64255827313a49dde424495354ea1b2785a4448d3a3d9233f48aa4e91c35329b63b5449dfe3fcb9749278690d31cb97e9099289a9733310b091358589b4ec9daa0ea494a29b1237eabc8698e7f95b6a8711d5561ab5b4647ea9aab28a462a0b29522a89a4e44c9f9fa92c9e1a638ad255aa911eeab9277783acbd259f893bbc8fa328aa4a9886f26b0b93cfdaa26284c8d8e9b09111b0d378912344c922c7918e90654d8e32540abc414fd2b6d5137254893324e2833599d448ca4f3f232a0c250a3554d3f53329a9f95c754aae4f602d6db4b7fcb4968af2460b2713693c95f2bd)
(br 86
(k 9 13 0x2bc24eed5ca548995e5c8af3fd138884aabcb976c34455fe5c95e3fc308279d6721d62aaf888ff2665464eb90c2af76bbc9a9de2531b8983366a71038d5636ef7f84ac34868929c52aaf93be45c8cd1354351260c4c66a1a77bfe2249c95768938ef8aa444892d555151fe93a273538b35f2ab1154459a4a82259a48c4c8992229d1366a2c2e4cd244f695868cd088a559a0574ac2d227b6389392755a2446d338988cd35fe4ce4e7b099a2c937f849a859a1452c9ecab48c55ded511148c9aa1b313058e305de1c5f2086c5652ef21a1c5f23048dc45deff0d57782a653156383dcc450c561a237157cc4cfa2270d21ad51157faa43e437a2cca55845c55aaef1136a8ef44c7c9c62ac74891b085c56270d22a4461a9522a4abe41fd264344553988994f6ef03ad743ace43ac54ce1c4f91154ab04de4d4a687585bbc3e62a713db1d5e8d0f998842477c54f989d04539fe45c49e170d24ef989cc4fa254791354551a511160f70d4551a611f22548b8a9c55e23c48cc283a15721276aa4a21492c9e6a48dfa2e52744c92abc8c95c4964e549de5d869ec2552586c1c2b871559250cc639ab234ecde53c77a270d12a89a4a505de5d1ab233dc543bd27929258abe522bd)
(br 72
(k 9 15 0x2227c8469332325288c1c929360992be72932adde29ca39de53d151af94ec3444847524571a32d434f641c49e2ec11278684cc9e4af94e8899f244e1a8b2a4272a18a939435f23a4508e31960b1c3e64e28ac189b451b0509d7784164ea902ec9cf6955584ebbc74aa44ec353214f0d2a43da2a45582ef46bf44fc5186a2a3f45598e8c8ab31dd3154683e9d22acc7505a315435324fc2e495494f68ab1c96a7e2664683c342a4c78c97286ce6221733f232928b915719b1c5c85a0f0d13f8d91224c998a88d83b44464e25ca4a464d18ab1e0a0c726493a292b3111744e8a9a82ab358d9c60a3bc9393677c6e2ad109977c35f2cd22619ae9216b9408fd4a97148c3e9727b091a2b13859dc22b0b89a2c0ae4726cf69586885c9c3d9029b2ba828306930b8a9424491522b0b86c4c3d84b511669ee1695638aa8c196c4498a228bbf442c93d1cf69f929266470d21a0de3d9f5256089fc2c55d8d4228b470df6306f85821a519ca627d1d4f649dc59b1577b54929fa8c8939ad0b08c9de7d2e4df4786877b5458cba919237ec647790b89c3455b441de6f9190b1de6f15671a3c946a9faa691935451e168cc94fa518a8b1a04ff040c36764d9fe5708694d5c5637fc66763f6466f8390d1ded1093c1493c55a27123e2ba547786f254ef24e71a3c95f244c4db44204c78c8ef44e1a435aa26c86a8aef09b63c664a7d08ea69fa48c93d064a3a94f4ed1326cae9527e638fd778c74dae449c92ae5fa4fe0a3448dc65310e7258a9c44658e6a9721aa1ae1aef0aa95125639c45353f8693f7eae4de20e51cf742e7f0d24b1540d5449d234d61a1371568a261358ab44638af193887e9344da0e6a8cd7e95d2a26c71232fd31c829fb175cd8cf6bd)
(br 58
(br 156
(k 8 13 0x9986a74414f949ad410315778992171586b548388d7c898a3552131509828d638c11aa1ee1aa11aa868c176a25de3b4a91d2c73e46a91976bbc9889977c34d2414ed1aa3551589c34f910546915435aac70f95a88ab05da434205424c8a6d2583156abbcfaff1424585093b4977898915a2a858e1daf91fa76bbc7e9dac724a898f944cff1db3177c35320814c9454c542c707fa4663165424082ca841ee1a9998bbdaa9b1f25a9257689d86892a1ab54587ca744c9024348949ad5de3bc3e8e20ffa2c15428d1257ca758eaf1aa0e321242c73bdda888ef22413d1a717c9173bc55aa6324848131c55aa47f93a4091a6abbdd24849a9aa7ca0488a2a10244a649d7cc4c22a816a94724df2ef86b3466927769078690d3b5de0c140952ed55885c5c1ee1a48cc140bbdaab9)
(k 9 13 0x8d98315085b562ac71457681ed82d58abbc2764a8d9258abe449df2252a18a8f708b6ac56630d1f2235525e8c121b454c52a28489182956391944488be476b0499cc498a222358315779191aa5e885bbd3576cc49888941e224c64f0d348183498ab1c183498abe49891196a4f0d24e44476b065a355118abbcfaff0e23bd6a21a8a9faef1fa8ab1d421fa76b1c7e8ff4c62aef11576be488927204ef24a33b1d4231d13254889fa429daef98c35322629522c91a2a2849598b1c246fd98840c6498c364e0b2a12062aef6a90711522a93c94e3612467cd4492a92456274115252ca97e93f21b49938951c62b315ea6c4fc93bbdda20e8124eef1279fa62ab868812328892786bbdaa5053113f83bb43da0f192a298c357ab921a26507354e98a8779454d5155ec649a9133bdf281b09053e448d7a77c6491a0f0da89050d52f64617b232267f19454f9a093f31cf90f941cb996c36221565ccd4888b95ecfc9fa924fce93562a88b1c8c8c70fa4c912d58abbcf917a7c899145aa254b988c3662cd))
(k 8 13 0x2042bc68b35f29d08131d5e7f9050faff20a6390d68abd3a21a77abc54a6d6a3bcd1434f90ef31cfa12377c6cff434ab1518e9288920ea186c14142ff909f22261ab566a643e60a344c71233e53a18d6a45532ef4d883a2aa921af9105456427ca1a8b22a0d2c182b1c7c8c176a2a2675f2656aef7f838cfc40bbc769493e4a18a860c4e0ac75784d482c8692a92624c4e2f90b5388f989b447ca0a44c718ab1c42cfd4666a2470b769137c851e161334791b1c91bfc9fabf1b8abbd9a8d066a8466a65162162c67f42e7ecd2e50229a3fd4d60a243ea849898226c144638aa1aff508a4a859a8d1159988abfebe811fa8a885b34ff86a65de27486a644cb04292c1468d210d4cc2c60a34509154cbbcfaff1315083b6630d4ca6c42d024693a0fda49f50d4cb358ed5)))))))
(br 73
(br 87
(k 9 16 0x893142e51e0bf0d4c8c53b5828110d33460b1626334e28b10d629fa43532ef0ef8a9132e61a264c13bc60ae5da23c9966b44263114aa2a0f70d1d260c542551e49d82f95a83dc44455dee93058a13a45562ef22294a55fa24a2061a68a74689353e545929deb51117798238b147e84f1f24b4793220aff4c47ed1582951a22560a296abc1c7b86ae48a9f24550512b0d4c8689c41eda2b9256223bc9aa22957eb34eb2b116304b9828689f2710ef3e64a869a2994e8779a271088c8c4949e22a7d8ba0b39435027b07d409a2c162a446085c9fec14a83ac348d08d88a3ce90f946b044452f86a656a1228d3a43fcda46b058a26493a3d3a3bc3a91a4ca55fb01071778994e88f1de24ea2a2a8186a643e4fac17688f125409de1de97a261a9966913515294347e9c58ac922a3f515336362224890b30c949890b4d62b13132455930186885a32612221854b45662750fd4250d405326d0de3a9fe223078694122b118da2488915948fd445158bb052a46c49dfa592129aa244a4a64d5098d9b493875494c25e4c91fe5c90186d349e3259a7b0593e8ea388da16416666ff1230d3d8915042c92b118dc55de18a6d18a1c52b4b10946dde6293c38a12315358db3423d1b9a9570e31b77c5486a364d51520286b148dc9460a02b536901304714ac9df2ad)
(br 123
(k 8 13 0x1ab2b16ad116a434436bf1b6aa7c2561a68841636d125656414d58086aad53e13a829056aa7cd1132568133315897d016ac35232715a6a9da40491045a45aac911642c8b48ab4569924db3e1b130852548f275fa5692518ccf6a9012870590860c15a22024abf525091a6992d515a51ccf325ab1386c24808c18292b76846d2b42b3e1a1aa60cac609fa6ac04428fead4a88ba228c860c5dfb7715f1aa76d2583270be4da4e5b0d59199e24e9d234d53b482a2efd609cd3e266cf2142160b1b1134450576b05a2b91fa8c84aaacb91424e95640a44285fac907b19e9588ab62e4c46a9330b2744c90b6aa4407b98c2daa44ccf88ab46a94e117132555ac986911222b5245a2cd)
(br 69
(k 8 13 0x20ad13e44cc35224546a9330d6488ac344d62af956c6c274d52b60e4344c90ead0c98690afd3564609d3f4d583a7c7e9ab011aac92b6661fa469de389cc829aa1aa389cd3a9121a7c91543ab43bdfa568ad2661ac98dc246095a3be5e1aaa12d4455dead3d8ed41476a2b0b838455deb512b2763209560cac839832120e6090ad146c1482a329a911455ded51f2222d529a27a66afaaf1577ab636ff1563f42ae1ad54887e9aaa1648ab2223bdf264c3421e1ad556913444ab1fa6a9a2910d550b243fcd577ab6662547cc4cb5135388d55087121ad553a44389aa21a84bf542c90d5778c9869f235443b243898af953ab636cd)
(k 9 16 0x2d4952628aa7c404da4256af90ef8493afd142215626295116268cb5095a93ae9115213354f8a6d444fc261a1570d26291cbc7b77b546aa2a2e495828c917280c14768b91da7b50e0a9f908829dab98b85091f0522641572ed6890522692bb4a4a4a80ad4c57cb04839827c87cad6621f2c535441c1b63262b052b057f8869fb07305271ab315c8853043bd36b508aa0ad1254ef7f8c189a84354c14a90d415a243486b55deb93a842c3438be4315821c55641572d119a334a13d833e6afd455113e4e23350a19ecd136b9284ab6abbd221aa86d7c445aa13a712349b82a1a26b5f7e90d3f426afd436bed598ae4af90d3e47ea1b2326e8f090ef5a8ef6a9153e4c107b306227cd358a455070e23451a4858ac182bfc8a89d7ca0a41494a0ac10e315af85a9296acc482a928bb0492a1a8298af9a190d3f4d531486dfc7cd1e47274f82562a3bdfa86c9c7c9de86c4c909f2869df0909550b35931b1a20a12cb542cad5de4a94921a810ea56a5482b447e90d3f4ad4a9a3315c84f13a7713af9344ef1dead1f24352a77b26120fb05454f91f28ac347c90d6890d3e5df3922a6889d7c88ab55de9122a43515778a3c94246730d26b157cab6261f22560b1b11b255fa1ee1a284c182ae4304b53e8f9132d12546892b2b1425abbd361aab56683bdd2435ab2312a7b1dac15c9d462972264d52e477868997c84e962fd1fa86a2ad51aa99315de3a482b05a2910998684ca6d6a5590d3f5055c83dcfcef6ac044d99a3bdfa2130d4c8956091b236ef6a88f30477bf446c6d77b5562c90cd36860ae4435926ab352a1727b04b588d53e99a6d779154944ec4c8da1c910e2cd7cab64e7f))))
(br 85
(br 137
(k 8 14 0x1aa60c9c19b358886acc61af709d3360a3361b1b1aa6090d2f4a09a2cd8dc547c8c760860c153a22b354144299f11132f9668137114cbe4c162821aa198982c76a8c12e486a74265f260b1477911638c722e1ad5054b3cf9889aa22ad14cb34eb390305a2275f28b0c193c5c3448ca7582c782820a858da22952761a414f911663c459a071458ef31d0b1b5e91b45c434fe15f9ac55118dbbc9a91577a1a8b26a51e1a88912445820e28dd1e2ac76aa4418f056086098b338892724e5ea1a4c4cf9abdc454ce4d527b5b1dab011f20918a8ed60bbc9a9daf911543486c4535779357cc6cfe0ef0d2f5ee1f33915f3fd358dc5445cef4d50d3090d3e6721f277838d1e6b1b8aa447cb351608ab049aa2af93fa44435356a845b55358a89aa2df2cd21a4486291b9ac9df255d1b8aa1d8ead)
(br 153
(k 9 16 0x8710eb920a4d62aff05ecac3dcd64e0ce9f2f423c677eaa5722f59af710a404ad1a25ea462a404e90a9448d160c14ed222568bd48c55fe3a4d54443451b46468c569222aff21ce23f5114a9d4455052e8fd3a519494689d3159a9fe888fd24b05464409fe09b399ac551129a44ad66a2c26b1556882a02e91114066a4d62aad18a18ac1829a5fe15a870d52b4f7270c1828ad8abfc6a89ac9cff568ff5e94d2220a12b3188854ba4958a9d48891b8a892c15191aa74c55113da44848d54d62a4949588ab59ac720a3a58e4e97a17b151d27e8e98acd482bfc4e98a23c54a4a5c9ed9b11958669d4314ed11ecd8aaa4338cd314f6c703ac459a1827576b46720fd9aa22a92744591ac511e7faf602234fd1fabd053e6b15548ed688c563ce44d51a2358a5ec04a6af0b99a9fe8085ca7cc734446d7295828cd3544066abd848b918a849721ff2b66a562217ae93b4469da7e98b114483fdd2bd05d5ebf44ae3225484a3280af4bad512a749aaed07e99b2b4a9522e49568c46621fa6aa7cd10fd3b552488fd3553eb9122cd67866cd4ed3f46397ad52be344c525501a7c445498a3b5d209180af5aa6708d1aaa1254ce284889ff3112acd3a8cd11166ba44d4e25eb544597afd48d5c988d12f6122544a9d440a22284e9344959aa459a13e42cd5ff1b8a862bfc6a91ab91728093a3fd8a76c84509d26a91111aff6287fa35dac7095bfd0940440a22b98284e91aff2e5da11aff62b458273)
(k 9 16 0xa92141dad53f6c6b915a638fd33deecd21a4489d486722c8ea568fd354ad3b5724247cc9ccd1f2ff8d89925487127988854f86acc6729b0674c89556b3424f255697a24f0d44493c25aa43511222f966a4462a1a27d3949d3649c48467b1ce449532ad6698d8e434951fabd0913d9110993abb662315833957d0c8ba566091115e6096f66c846691198bf50963884d1c86a1331109a39da28e96c350998b5431e32244b98290535612c193860abccd4244ae6a88cc4ac8c1a3c9c6697a254bd3bd0a98868c15827cbfe364e43b4d53f6624559ac70d59899e1da7eae582f718257828cd48144426d235912240b3cf9668fd3547485e96271555fa22a66cadab351357e99a57974255fa6a8712e49566c46631ba98ed26b0d4545c99b1747c5c9422452a449552128fcd6622bc918ac9c3451a5e8c5448cd2f46695e8bbb66267a2ae91271ee9390949cffb68ff2be02345728d8282e62e4164e8d7e895a3431e5a8aa4eff628ff22eb976b0421b3166a1226b3147c4d53166c5dee21a24509639df4722a1fcf786d6409548bde1a84a2b350b186a2a5cbb64ed505e9c4954888d2f5d2315824acef435aa109336931522a82b450da382f662679c44697a66ba433d7227e121231533d9ad51724a8918a9f209f5cbf4bd13e5c8fd45522d5988a3a7e1221445a566710a750e24a90a26295435156aa459a399a83561a27dfa33cc182ae4a4a1a33e6b0910d3467245656cd0bd5c884bf52a42468c159e212d5415822b3491df090a92f4d13894ecd8a886a2b59032a34957e99a3f50d6a97b3598a44ba33c19ecd8aba462b05024144a9df153a482846a7d8ac17fc6ec673)))
(br 77
(br 137
(k 8 12 0xf931c7b922bd11663b245488a92264af516454c91f251e2abd63863c544d5decf122bd3250b1b162648cd21af933e3621a5898c54b3dee2358f1108a90d15ecd7c9d4c98d9013191b192af77866ce4913244461af70f9a39226490d0ea48993150cd3a922f9a9c6d1632480af488b34868c5336232318a5e99af9075a38bd6494728e64d4e371563a64338f73194722b1b458f722d7a51c58e62768b12462a7f2724e445b261a6781fea6918ac6dde40446e1b3110e4d592404c9458338ff538dc558ed5)
(br 145
(k 9 14 0x45464a14d50e92650217ae94e8a76ab342030d4c9aa3a49905928a52524589b4ea4cb55de3a4d51632757a2f5d21fc4089d5ed243a96a4e9b5aaef18a4545ec25d22726b6aa7ce72719219a5e9c60e16f338f6ef0eab119a458668efa29d552c90e6274b914c733892b0d25cc0493a44f6bd7e85492a5e99466a04ff1221fb1549e0210232af48b64c3532af2121da2659ad1888a927cc513e5cbb468b3492a32848b980af5d22c4991629a9729f13a5caa495925466524e871122670c6855caf5fa2129f21224a9ac2602bd6abdc76a1a8a850c5464c359a2f4cd848ed12a5cb34c51728519a99888c5132cd1de4b5455cbb480af5d2284b931419d420e250a22675ca344950d5095233454a1b313a93e1529580a643d8992827b6697255e62335313a9250dab94f87b214429414d52d3dc9c1cd2b09152428734acc602bd21a1434517b0992889264852750980b25fa4c48aa44712124aa330121a19e2a0ff3180a85aac707f172c79384550da4a336307c9c6e22e6c345668889f2cd1f2549114559a9918ed51155a98a28a98bbdaa22c8a8997cd24ef2e59a759c85e9c43361ad518a928e2991726a9325eb1c668fd3546a8735e9c49daa83fc9ec6ef488f70d58ca8a8b093ad48b358d567893bf5ee531fa51cc53549abf6521fa629ab6f24e68d1e9a172fd172d567898dbd2724e34613475e9cd3e132c518ed512a4c9276ac34548ef9389f31e12fd08545843338ef49462a14e6bd15e1cc5e932af77875214d526516132338af4763b35931b)
(k 9 17 0x222b968952408d52047baf4579ed233f13f33c4d5fa4456a769ab317ba7c488912153e6492918a42d7a6acd466c467e222fd1fa66a64ed0ead510b4fa8ebd0d59384ac3636c9988c5334bd7cb1c6a8ce10a54c065e2a53927e0e434d54e4c9668a91527511e4f9125b21298931869292e50dac84359abd9a8b91733176a22677b866a24769aa2f53f47dfb313e413e808cd64a2d4227696a7e71405531506aa4a5cc35113a8d53fd1126293bb53e24efd35450c9593436398c7ca723e5927b87b1aa828fd3561b271272e4cda394e255aa5e8952f5931b086af4b1768ed98bde563f5113544887bc6656bd111356627cb258e4c5092129894e67c6c628bd212d53b69221286d1e621db257cc9c14786a22d53b66267bdd3e262ed3249a9930d454648c73d8bd3b66218e2b2708f1ee6a293275e898af4509729f31ddb1f0cd2f66a33e0a13f298a90249c24ebd98c651576ba47b93131e3e4644f98f090a13dc345ea328489f0fe7bcd42e5ee63ca61b3111f4f9df1593b5432657070869fa47d7b319aa0a7c93126acf3e53e254d514ebd204c91f2262a699f356a8c5409923257a9f3dc6ec61077eb248f8b98885e9fa6ac6511989f20bd66cac4693e2f51f1f8ab1c2f4c928881839f26788a9f28d1352051912b41515598a9f2bd20e8a9f2c906f2052264b3d9a0a92549f82c1cf911a649054f9354f57b157f87c86d779723f4d54a99e8d1fa6aac48a8de7f8b929e56bd2be3fc5ec7cda8399e9f10d6a8cf6697ac998c6ea673)))
(br 137
(k 9 14 0x8298220ac710b98c35aaa1222a90b50f946a1aa1438c52d486a0aa166a644359a5887d3353a444315f31b5484356aaf0f96290d3455ecd2220e2cd4caa47c87d60a76727515e266a9274af20a3de1a9988857a35821cc8aa1dab010c543552152454e251e4abd4789d24a8aaf4cd3153210122ea13451b051054451ac56088bb14ef07e8d21c3bd0b4aac43348d8a8859ec8786a85aa912128682752266a845e99aaf0c7668cd57a664a07d9e94e578f78693ac5099918f67cb3622262cd1de9ac348699a5ebe4668a929d7b158d89292590a2aed608c1109434da60a541f4cd3ddda10b66bde1a26acd4362aa107b7ba36a76ab2488a1a4c97a436121929a8ef324f97fce47fa1b578a8466ae2659b0905e8914cd1e4a0fe990914c99c246162c66a8f9c89cbe487326af15639111824a4ff2ae3db562aef0915e8638b147ce62b35998c913986a6ad522e9aa1a3557a335328918e4e9aa444c9274d5abc8c47866cd5aa1ab0b3261a7b7b84398a315195ec54889823fe2aef17a98848af457d47289ee2b3508d889539a9478ac342468e18b479c9392a3318694128ec592846945291fe2a6a6879abe636ad)
(br 102
(k 9 13 0x7b8a9292414e226b3b92a8672670ff3893a4a87f9c5527512524afd5094ec90c721cff4c863c5592ad046a8433deea933874aa4953a88aa344a8bd38aa4a74888ac448ab5445542fd0a78a9f229e622627eaa59f1b648af0509c4951153e552bd8f8872f54e29c3a8e948aa59e0bd3da9c54b3d931bb19cc44482a2a8ca85aa1aaa1408579fe7b1fe6346877c55110d14cabc829da415322631b7e8399feed10335749394ae22a93a87ea0a8d24a0f6ef8ab54a71357e88caf62a11efd1027fc1c1c4e67fc6e0a4fc3894e4acae22a9488c722aff2562558f1110b4658e1fe3fc879ac55ded5569251ab190d58c88927e7b152cf8dbf43bc6ac652115e39c94f62859f0909556895548ff3554e1454aaa59f11088a55522367f9ecd55391b3f492b5542236a90959ab1d5b1564ccc274ff31d1a26288a9ca16a9391d27e9ee1d2cf26672a90f76a932264a4932d59ca84ce224710d143532af27476a22435fa22b493bc8897a71748954caa4ea4448d2f4990fd435aaa10ff469aaa74885ea1a889ec254f6d521a4c9faa90f63f55222532af063c9477c35324550d6a86394f3d4944cc35faa1648859deff1de92a74315f24364a3e5de2167ed05114ab1c869fe638ff21aef222953a89292ac73fc77c35323fd0d086c70a29d43b243bc539ef170f74ce6a7793f4ce333b3d8953a8ef1df0d4cb555b23)
(br 132
(k 8 14 0x11f0fd4d4f64c5354886aa9d931b1013257a569297e9aa26a859fabd354929aa778af9aab4c2203351213bd3e1faef649f4aa8bd568ff356023f4d52f59287428d52f46ac045a97a3f4d598925464d167a0e1deb5354fd60a7c33dde6a97ac93986a883a366aa7cad5e9931915a4957a3a51168c2c1a2bd3da2274880a7daa234bd17aaf0868756cd42648d9feb156bbe2b331fa2bd5a6a886ab4bd0c98689563bf4868a727c85ab6bad5308b52f48c89d27e6ad512a325019a8af86bf4e624abd3545566afd434869ab011fa5eb24ad42880b5456ba43255a2b57a6ac643557a2b58e3fcbd68c2e2b23)
(k 9 16 0x4050d5a9da5e876a644798e32af55a3b46391e8d97a4a492a72abb1d5b1564cc4769113b50d4555a2227b26448b049a9da31e22ad468910ed83a2aad5e88ca227b3e4c117a6288f56c5593451da4d5114893544602222991358aaf55a314ed3f50d15a62c5592530953aa0223cc10a74ce2a60bf5927310d11546672c75688cc5582838fd1cc2a5fb1b15a266422b636203577ec347e8bd2b4c23b4fd9cb1e620fd4c9d43058a454a9265fa5ea44098ca552fd1df114550d0fd54a1a9906186af4ca4e4abc558ead0c1265da5e90d2f43dbf58a1fa88a2a4461a652728ab1d5ac9a2c8c3063e455050465521d52a8d829356a9ee364650b224f9304648e920ac163c841421c55b0b63c547c88d8a9aa2544f9c4a9095839828d82931152344959a84f9c49529e3229e63153e57b1ba986090d2030b56cb4466ae55d83150d59c82bd5ac13544d55b578ab1c5e9aa7c84f5aa56bbc12335568a75ec662b1b918569356ac444d49aba57a26b116ac04214e990bb429c1cd399585940642a12442369f6892180b0468c1d1a095db5a22253911a590e24a8fa751123ea7c91a4c1d530511b5e880b0642292bd44403a946daed6897b072b552143211dad120e950751224faf60e6ad26162548d1a2bd03da36031114228448af602d52b210c4f9ece2538879e8bd2bc3388daba1e02ad9a827ddac104c9da7b9c863ab8b11633d8dab427e6227c9150846a86024055ad577c5666ff))))))))
(br 85
(br 137
(br 124
(k 9 15 0x2dcc14245b901345824cc9c84a1a475a31b12557946346360917b925579168f28c4d90157a661a950b7265258d92523e9993868c4478c94489a3390732566312b4e4e71b5391d4e50111b52d3932a4516b70d12969ca4e6548a661a9d1257b892bde56222af24af78ebb4459da12538a44ff3b54622cf7092bdd12424d14693a7326c6888fc6d273de4a915baf40719ad56368882dd162754f3906529d3a4ac444465699868c74552728c93adc93c4426b3147ce628aa8a661b1b13a48850e8a869d45bc55333968b3454916668af19a8b468af06157c944459a8b4781fd4e68c6c4e99a92bdc7b93a8b5b82a5ee4348d1528ac758e9b0671567223e8b8d93923b117b8499fe476228363b35322022bc73a28f722f3934a344d60231e729d15e7b8234e6a163c7582c5076a367f22a9c90986a2c49e4a8a9254e58a22a8b4266a7fa22c74388492b0d0a0c6d1649e13352126388fcd449a1aef116b78d94b2ddee18e991264a98e5318e959164f251098d9095198e126ef237352dd17154882664f0d24e7ba1a9516f554542658e45b143894e244710e25145cd59aad)
(br 96
(k 8 13 0x3dc2168b8abfd8e10950c55dead1ee3bc39a2ac77f846abc0c33549d1ad123a2749988b1e02c521215d888a12748d2466b3308d57c844c9224e90b4744ecd542284992758ac780848c55ded5040a34c557857c64c513580a324e58a8b998b93164e11b1913349d3b0110bae92724e914e848d743a9233546a84458aea2c9cc5d1a23a9ca1c4591a7350932c5639094cd1b49c99a3693c7c474e62667349d22a10c7438a118e8d3995ec568c141cd422bd121ef1d2b62e0a18a906af07f56c9dde2bcff24e95c15a2ed)
(br 103
(k 6 11 0x769526890d778ed1ded539c9c0a13452782c5cef488285530566a8c2b61a14f0d3460b1b1116684ae4a88bb52a3b5521117690a1fd5a215aab909aa064a47532254a16a89988b361af7)
(br 138
(k 8 14 0x49c2452a0e2af0e2915e90d66a8c959a26292b668949d4914061a99101459461fe8b4258ead0993454619a994b58e099a456ebd31417a91808bd11e63cd4ef1de85c35fead11e5098a26aa126b0d345fecd458264d1668488e28b3457aa357ce4146bd2b5de19cad22ca32aaaf0264eb4757c35db250a176a0214b45c061a224c53c426691459092455f015e8af0992c4a3a855e2bc8b48c35de2aea3c34f11422849962c142655e099cbd433531517012030963b54788bd2b612212bd25623e6a950a96697a12284af51f19066cce561b58ea118e7893531e82c51422658ad18285384a942cd15abd45cd44c85098b339ab1c5688b53bbc4758a2659a22c915eb45ff1b)
(k 9 15 0x44463c749788f28692a6aad84af47b9e2c513584822e7f7baf48b26693a12c78087798e9178b545e9a2212bd18ad18d8889aa2f56e274bd8da45160a98b9a29151c14458752b5460eb1157bb48da52495623fd014c90149d1b3de2211d789117bc5c78a4ac721242d8e939fe7881170b92a44888dab97bc355a3fc4963af73c50112d5495e6393345868abc68932c77f868c6c8b2bdde2548baa4c77bc458a4a45b84cc34eb1d1418d91a45cc74250d1265bc753210b45c3456c5e22f7668a32dc5196f093fc2441c5228b5b8ff4355af11099388b9cc057a15e2465a2be4e23aa78dc3431e668bbc44cd8e18a85b1c6296e9ca23334589aa2cc726abd10d49a6a6d5788d26b17296bd15ac714793a970d84c042346d90901485174d5114a8850e6429dc48a2c16f5751cbc92285d2d167b11a254c651c22e173946d57589b61a4d44c98a85a6a6d63bddaa4250b0ea2f9136155d254441deaac94265a311354ad3fc9c45d096683aa557242456ac696a12b944a8c099869d68e8e8d1256220c23a8da954341d54296a4eef6aabc868ad136953d88bab90d888951452c256d2e8e45c351792bdddb31)))))
(br 133
(br 81
(k 9 16 0x8695a8910d5697b3130422e68ba50d418d545e0277888bbcf117a54bdc68a0333a785484ea062ee91130d20ad10b7a6a4b019d86aa773f1053f480b567e610bd356022f5df4b0812562e5e9de8517a748bd77c561224b0515a5e93241463b55122a4d16786ab1cd160c04929a21064ac5d253469b0d9390d21a5ecc4c117a58c832661a52d1b77c55fe9112784877b544364ebd30878af5a224e8324e957684abf488ab445e1a77b54204f18b875549a249d3f8683acb5deed448d51279a9dead60ae4495d21724acfcff8c8689727ecfe1a1552aa6495284254a1769ff19125a7ba50d8a91126a23ea7cd502e9095b189912a40c964f0d67b343bd1a194b9285aa132d14359a0e240a3468a4a3593538a457a1fa45e1a95040c04d6424d141a743453a4a8ef3abb5121da6692a1c4952457b191aa2059a68ba4106eda7c340ed8ea85aa255255ebbe2a28420ced1068b74905809de8d10163911404ed77b5582af)
(br 73
(k 8 12 0x1fa6aa4486b34424cd6395f4321b1b1de86adc335a23bcd18d877c6d5e334910d54895b1b458cd3dc6ab1c3455e8f0fd3555e3f486b558f43116b71a27791d2b468a461b1b36cc47fa123a49957868abd1e22d6e435313fc57a0c22daa2bc8b62c74912b6368904ab455e0ef435228b5b857ba466b4466c344882355ec58e95aef8dc545798a18b1d15eed748474ad8dba50145882a447f92301638b9274578939d572ed10557b15a2c1)
(k 9 14 0x889db311a2608ed7bae4458712552533b340ed869a315304ea49498982d1272ed33abc2629f4d9fe4347e875255daa5cc44ca121331d76cfc345321daef46b055e23aef4350934446abc3fe1a849a21ab1943531768ed92a6c2b63286a6292b347691126c88a463a246122630d1224c9a2f13b59a21a99244869da84ab47792da5a37311da62b05fe5363d0c829da5b8ed888af49ccd0338319d51f394755eed928ed26a494d576a231d12550e0a50d254463a912e48d96e3551113eed639eecd18235446b060a22a8f355daaf8c8ff17a2e552f70b93d8cd688895e8a18b995a346088d8aa3cc6af09a9da88c74ff1373a95acd1fa6a95a4dd2566a44a60d52cabccd95a2dd213529a4421dfa3a57a6ac245ebfc93882b04d518b11438c57fb1c17a6a98b2b3d94f0872b18a6a97b313051eaf80ccc334ff17b098c8cd2f5d24c5158692721a9b10d4db34ff6884256ebd13276c342f4ed47846bb446922bd26286b356ed11095e899425de16ebd68909345720bd84932ef345371b3f85eccc8690d339095b8d54c4e91fe8f999094c43c66a456133b3fe3691262434e90dab79f898a2b3b3fe36cd4591d1dab93fc9b12a2dd52cd102548d53b57266848a25fe1daa94dba445a3646d126788d9dab929e4cb36a62e44899a7fa645cbb6c70d7b8c52f45eb4498a2a68c346297a76c940eaa9334225a2c53dc4422a8b86bf4779da3b4256334331476c367e1355ea345ea448d86136a56621230d8ab5446c54ccd1a17a76aa49117a6689aa62618ba1276a34f63b499a369d116475a2c51634cc61a18618daf512314cd1da27717426368d8aba4629da20ae931516116c53b5de68b055e83)))
(br 127
(k 8 14 0x8aa627ca828329c0e7354853e638304e6669e3354848ab1eaa334304c27395ccc12b2b7e95a6687350d211637bcacbd5390509f8295a27d9b354841cd1212b1f8aaf613190bd3163a828a717a8b9a8c72a49a98ead0996389954b149994ebd9884d5fa62a7c414c599a12c760ba424d5a28c56a4d3213a143889f29f4ad1d6297a7353850c1ce63554884a90b434f8f956bf44e89da197a5690b1d15556c5612ef0368738fa574d0a90f673a68b69cd828d828c12334d1317498e77a0c1315151ac139a7c24c8319cd220d5e534f91454693ac139cac3a4ef638891072b3bd5e4c47c9832b1d2ef39c758a3e51507320d22b720ae95e84ad0c256224ce0b2b17a244738fc54554c58ea6a8fbe59ad1)
(br 132
(k 8 12 0x24abd33423d7a6686d0e68d11548af4cd8fc144fd7a0ef4318e90c7c235a3550ba49d1a4fd155e82851a5ec558e91121292a34cc90d0e8e2b7630e666d0e6a9f82c6433d62245aa33c938b9630c7418e77314298d0e6a1465baf4495464c8a15ba744cb3423ca32063e49a54495359399a16e49a462aad7cc344e91d22c49a3a4d506c71439aa7cd1468895e82b66a86a2c28d439aa7c4c91ac70730c28344af5fae90653a4957e8f9868589f30d2aa1cd3a428aabe52afd042cd66286a2abd4884a93a214e95e9cc56ccf93a8d3e284851463e4cf3990a9d1a2869d2bd8e87491586a0c22e2a4395550c7ca2b0d93a4c24cb993a8d5aef)
(br 124
(k 8 12 0xa1314ad15a53c344089d2b52725045bf5429292556852d329d16ebd29678ab61a1635baf5a217a2855b250955195a16ebd09329ab64a2b5330d21a4a93a28d1f2dd7ad193a44629313148ec354e17a4ecac628b75ecc45ec764a3149d2f4929070d21b31073628b75e93b1d68a6c50a62274bd9287b3058a11e830594e92aa312a62a4c4189551927258689d146bd0952750649b15a2af0e615a4ca0e8223e8324c39895518952b5271715a4c8915ba9e1a2dc5bc548ac4457a4c1268d2456e730388ef63518b739c7c4893a24c6296e4da0ca74cc35a2cd)
(br 130
(k 8 15 0x10d13a4a97a4f84c9426d63c945498ed112b3694d095a6c94998688cb04a6a548aaf5a291068c650d3a8610d53058a8b18e235525eba50d0e95492a5eb450617a2f5a319041aa51a4eba4518d1a6c352227e4fe2f0d0c16297ad1938e943468d34748bd68c54c1a2abc255fa5e89f24e95112bd928851eccf3a62e0734fb5486a14bd53892a3ea315233c8fb04e68d112bd68ae457936398b75e89b628c5928a9112bd22a60b1c469497e8c162860a0442d66871709b4688aa6d8ad17488b29c99344509a26296e7b08148442bc478b450649caf2e5462144c90a6d49cfc42936cf86c74244ba20c73959250a3b1b463227725267194348c850c94a72661a23e86a5699689b67e504a989994a4e888738fb4431d2213f330e6a7508a10ea292a695ba0d8cba9168c662a136a949c29d3a24b275093654c359ecd)
(k 9 15 0x17b4d2245ec543457ab929a678914ae2a92857a5532314bd68c9c26ab9344a75ecc49aa222f6624459ecd04da15065c867cd62e2e44ecd5a22f4ad136855389b13628d1267a74ad92c74579722e54e15b2729a9899f3b929150d539946b90d598a2a1ed3145672af8b8244a16acc444a4ca1946274ad49c94579369904da0c93429e21ec6a94342cc4e6a7126494994db3e3aef098cd4cd8c88bcc5d214eb922e4cc9c3c62e4c94f1d24e4d95e7b1726692b4d8b74d44dae71d928589aa88d4c5c9354189395d8c49c8d49a23738bcc4429116aa4a66936cf86bdc27cbd53a4a58d0d8b8628eaa91064d49395925464e943523155780e6d54f97aa74942a441a562231d262f49f5385ecd64a9b0a93c516494efaa8734cc609629326656af98848bbc48c34265de2457a2a6b19ac945c911a18935098a19e8abc4a699f1186c5e4e4444582166692ca44ab55119589528525638a75ec64ac84cd053e262996395209f1164fb3ec698a366a26c8726b315eba44c5155e8a14c5aa4c456b3e230d6681ce974914260cd41ccba58c4291a7328c8b8c153d0e6a9f0999894260b1c2366a1ccba11b354589b4caa444a62bd1426289b4c8a0c54b921c9b10a2e4a16a98aa09cd4e31485142455d3358b9273c531136cf92bbe3afd)))))))
(br 81
(br 133
(br 102
(br 103
(k 8 13 0x1314cd2a92c85170bd92c4c2a4bdb5838a766a2549aaf5e31909d3c63a6aa6a106f19092545d02485354f8409c41967e9acdd520319c5e3352057ae913626e4a4a81aa99419114abf67e494833f44452a27e6ef193c341333f868bd21a92823517231bdd31d3285ec944c9430d0dee94e886a64bd1d28dc743a57b357885a9333f26626642e908b508bd262a7dc5231529eb1bc5aa2668da132511317b639cc344fd3624a8aa4499ce69e45535b1ba502ef)
(br 68
(k 9 17 0x4c4e977d6c92c4d161ff0d21aef5a86968c74779a28b898bbce93abb4495a286c142d4ea1a240cec4356a758e9130eaef172a9345da0b98caa4474ba40b449fc360ab721a929d22043c6b68b3463a31cf11727f9e263172639e3170f15c9d5da494245214e935485731913f4ee0e2e64ad120f0d82a7c9c876b1e62274ff1dac78c8a927c90a3a9abbdd211b4ddd31d3b48dc15a28d18e263157791568a1a3b4e9434ea494e926274bbc8284dc6e2ad1435061d32111574a4aef0ef98a4ac711b31e2ad11de498f13fd8f0d8e890ba47892576a0a8ab443feaa78a0b0d4fa648992a3a5022b44b5e3136388abfc8b932fd869313a444e671916a8b9320ea4ca6e370d09cc3499a2f35265424d559267712666221b3940c548e9338ca62f177b5445de249498c5dda495178384853a6a92563bb6321e28b22a928fe4aa661ac9)
(br 61
(k 9 15 0xa109963bb44f9a290a2e1aa5cbb67e27ebd3449f1e27107d5eae6622f46abb64ae913f8d89ca45251c58e6a91b1422a49f122d1a1cfd7212b3f12ad51723892ac7768c718e68d6cadc5c45a674f78891c84a1b1dff1913638840ba57a4a8bd2d4ed5c84a972b54cd2590874a864b102af8b88ba7f6323678cec4cabda30706ac167e49c919ab3f4c8994156320b3f6884c53264942fd41e4a3454f3f478cc4495fb2313f4f8d15ec1d72444a12868aa0eff09b4ee0ef14ac34a5a7e12984cfe8621333102869211d2569431d143196acfe9e2844d5d250a343aa64ad579254353946c0cae935662a7a722661b3f0cea5a361330d9fc8d3629f231153b6ab331e2869da25613437fbbc7f8509aa92c544566692917071424a89507d6aa2de331908b910583bc5a23b44e63a6a9db318b89126296a2b392b4769093b51d9892515f390fa56942d58accdde0c978cc453e7292c561b13)
(br 131
(k 9 14 0x474912643a8e946933214344a4ed3a8a10658aa42e946bbc1d505488831d5923a4a14690d4caa427f05489292370546878c4d32d11053e85cc850d7fa7c8ca4a4650d2e52249492c3492ae441ba64258cb1c6d2921a5ccb45c9d3337882e4fa475393885741d8d13688831c442bc4548c94291a6512226d0ab998af476886a460a21a8b2a4ea1f49123a2e60b3b0918e9daff4f84ce5276bbd172528291d74c841960ad1468f13a44ac344aa0c54a1a1ada29121a689e2435fe9f4c841aa48ba4a4fdda95648c927c15e66830fe15cc920c9f99a7e2b1214b5fe21a68cb5252e276cc68e263256494d5763a450d14c636869ff1513f428fa0913891d16418ed0e2d13387123ad13fd8d7a3509d1d28d2664224499868e949474c5c5ca4b0d4083a5065ccec9b1d32111a40993171924cc355249475262ed08bc75d276a3486a4a252818aa65de2d43262e494b920e1b3b266ff4f90d172910fb1910d9c8858cbc420dd292c847694d3b5e21fb71474c93b4ca24573315e88d1324091b46c742157a44d634c8854151a8320a4187d27e839da7da251)
(k 8 13 0x18f191199aa42e94345c899548a0994b95e94f106994961afd17a31cbd8c82e506bd7491d17283495a2ed2729284ca4b1b8686a9333f4cc4dc6dd2ef05731cd51222f4e2ff8c8a93b4d5748c91fe99133250ea5e8ff345328386899244a110d7fce525898569523a522751421d522d509f3e86a9d522bd0ed9c9aa244718c899a2f395088d9da9499448b55d28d778c70ae7f89117a7d2358e285ab1915276ba4285317e89992925345070d15518ea1435fe2f64b1304098ed108d639ab190ed6387d285ab3129653e7e266c70d9c8469949ba044c89cd3d314893940b55d2122bd18e9913e48a064a3450d28b25136356c73117a469ab198dbbca315)))))
(br 92
(k 9 16 0x80c34fd24a435dead03fc7b5ac4529869d441cc14e84288978bbd5a0ea41d030d1e2d107fc367246de2ef5ac746393f318652d45aa4b4b3c62e3c4ef0f18ba555a272811e30d31c4d50d20e819cbbceaed0b2a190d9f8951e242c34d1448953460e13ac734480a55830513a20c8684192d3da25527576adc68a4a41cea45d254a925255fa4949a92a92c448ba4a05b41aa4f18e9d55a10786a0483a4e9290724e7b86c4418c93c34f134907202c13a92341cc140c756a2127ea250724ec1212839829d1d29293b8388160ad60a4144167f4f0f13abfc1e61b2727e7fc1c3fe865b8fd14f3fe874b3c5274a94f21b2782a4a53c41e5aff49cea8924a2d475a58b54947f9d6720759aba64ec176a7c1dab74491b4fc349db273d8ed48c405123b583174091710142856c3501939ecc14a87510140ad42034b3dc5c254eaed23a7691d80ccdded508135892a44ee1d49d3f8fd13e9fce4a91d32741827d6f0508318c9f789fa20c9f82ccd1721a8e896bc48582b448089b8d84b4fe40c06972525a78a7223d5a4cd3f418ff4fbb60e08c9de9142c244c5016a882c4cef3a434c06662029115a80a1612404fd35480c264a611097794745c9f13951e760c2915bcfe0a23696d1de27d2021224ac0696123019c895788f14148327f0142b44569274fbb4f6bd)
(br 87
(br 94
(k 9 13 0x3bcd11ab1926231dfa0ca7f20c459adab010fe1fc83a1a622133753cd63ec942726acc4ea08b569a339898459a31b1da3e9a23fc8b34523398c87d0c2489d61a13240bb46395540bbe4b151daa2a3a1db5308176cfc46903179d8819291721a47602b51e298bb4ea58d2311e205d35b0e2205e230a6d1615a7d0fa9915a4a88f489d43fac22c8614da0466205210ca4060a3ace4408fa3aa761163ac868ef121a98886a6e7715115409db3f15a64a0218492ce515b09152cccc569a24c60276a1a405413463a2b54547447cc62a43498bb498c064b4b31c1c988ed3c5a21ab390e276c548a9aaf18c8f12049122e689da83868ed2049a9035b1c427f3b40a0dd2325231371b1a241cfa74a050d3541230da1b1e4a49482ca483a62f11153e8f156a62d50ed8ac36264c492b1c4682cd6d224c8e940b54a7c36020f1405aa490c2434f13e9da751014c83eb543e8e2c748c95de7b)
(k 9 14 0x1db071db2511a324a1769ab191064e883769aae913a41d6a6ac044953a5a850a344fc7d4cb5489a02b53d81d52564bb44ca2e92a7489a02b544c34284e9469253a5015a898bc4ed10732a2a8d18278a2ac95681db15adba460c05136a864bb43048d808990fac1192a189b540d5989d626474d523602b5908a2d2c5aa242d512918fd8ad3c4688d5684ca6d6b072225696a52daa9184c942324ad92bb62b1386a2c4551a4c880c5c469330d4484660b4711aad11a4c9093f5ab0160a544151546892bb592304a10f6ad255aa12564932890c9768954c856c94f7438689d0eaad091255822647eb04569eeb6d580856a240fa992b499a4aa16ac542355a25418ceaa122a7d6ab0626c70ed4e92a44c82c056a24a9d25532d10ed4e835b447d0d6894043e912755a8318a3111e28a9d4ed56880a3ab51168b8895ac344cd5a41cc1444ea18d17262869d672ed088d54e94355a194c71230d3a845ab4989d2ed50c551a12b0d088c34ea80871284898ead44967218f311431d26286ce44e5fe8698f153abb532404ed20480a64408931d55a272631d48b9fc8ea05424cc54404204cf0d329210eb31244f13e891405452034b0ed99d7498bc4434813e932ae87da2ce41234b0b33356e72525318ec5542284c722c8b91659569ec3e81228d266627d13218c8b46a862a13331285da80b05aaef))
(br 77
(k 9 17 0x125192ed19e808ed64876b261a950ed64aa45b8ed4151ad10d5808ed6487ba2a4ec948e92764bb4496023b52564a561a264b521a64bb55211b1d11b0168898bb4749a292c744961ac91a292a130110d4962a67c9c8e91d9191d67bdd7a630ed13a6a9dae906acc62674c74c90cf6ac064222a9c848bc60f311da4c4913262b2524a1fe909e2718eba48399f015e88ebc45ec05a20c94ccc480a5a7ec8c48a3b072e2909e298889a4abd2552249593158684160f2109598a4a3c6324e491a0f1d74af482b444dd078ec3636344689d2bd0d14356e43532891a25ea1a9c848d7ae94363acf7ba2c98884af63216aa923a4e52342506bd7488d85ec75d30568848cdc5e90a549a31d116548995e9a28328e3552264a561a2f45ea0423ab54257a9d0bd25532689115ac341314a902992d61a246992d442c257ad580cfc488de1aa5ecc45ec04fe434d52f46a90d5ea446a8e95e854a6421a752cb545a9a292af663391d26889d132d52f66f1d8d85a9114cc34bd10a22c6f2d437a643eaf62ad522b0908d2656a214869d2a94557a3a4851d2284b598c55ab1d9fbbc405fa325da28486a02996a901262808e2675e8bd2731317a4e51b191922623ece4c95ec9446932494ed3ac362a1a28d1aa7ea4a4352576b247e8676a877c3464c95da99448688958687ea5602990ce7e90d495dac9033a55da1de4c52b0d09586c0532d5262424ed8c8ed8690980893c25432128ec8c6192af4f6c7)
(br 72
(k 9 18 0x15b20cef4949ba96a1c5c5eb443ddd23a5fa828538a9171e31913545a2ee922a3c60ad1ad8bd2628c88d275d3170f182b44e24642062ee920ad11ee78c35062a5333f4749177ebc44c8f18ba66d58088d33c9d10d9c896bd22a22d9e44896d577d8c2a5ee788a91e24a481274d59f9ef17749151155ebc5a2106f7868bd2a4f11525e8bd68cce022f49d05ecc4fad509cbc57a4e8f11d3156accddf4f1ee3a50d7888d2f468ade0a274f127ca920ebd17a4fd4982b44e2274d51d2811170d15aa90f186af482b45063c53380cec12a657e84ec644eba60a0c3016a93b17a829aa6163846d1b3513a4a95a0a3255e8810f6bd6ac04efa58ad2f42f602d51a25eced0a3a431d1a4957aef8ac244957a305258289f0997e93782aa482b45d20f18bbf434481468c14ec14829fa102cf92af445c996389523c771ad7ad5809011aa928952048092ad5a79ec88a0a649aa8926e41a4a4a89578c561b270ad355d2808534996ac058e237151ab0112a4b60215a4ac550199c1d7a11b1522a47450c54ea1d31d45532d520e4c4339067d2668d9098c9ae2abd7791527225662f71aa134957e9ee5762a8b07d6a8d591a0e1ab718aa661aff08ba4c8b9157798e8d5688d25493c8d15868a1a4f1711ad143460b1e0a48ccf2464159e4b47fa2e2b390f79199e31e2b250757888b23e2a1ec8f22e5799c1d7a25478ab4849170120a7888e9833349e0317212809258a9124550540582c705ecc5e2266a10bd99cc5258abbc7b927918990a68b31c92a9eef8ac35ab13)
(k 9 15 0xb53045696ae94048ca02a91d218301255aa106e976c843b52a356260eaa6932d580b1c4dc6aa0dd206b20e9ad513345a13358088092a8b1fb331d2b53b60ebd1313a56a4045ac1d7a12b3111d99ba5da23280a24485d280c8c5a8e94c92a4752d1da8ead51331202c16abbc5a95a485274a8992d51214b49daa990cab5106ad2866a92695093b55da4b5274c9133bd6a8998852dab311ab2d3f527918b53b4ef2560f0d1053b4d52f50a8a846e330568891af43562e688d548ccf5ec746a97aad0bd47902494cf4ea7dd231c3b52556d2c5e9da8515a17b25409318d98f157784aad413f339884fc55e24c5dabd0a1bb44ab558e41d155ec6427c83769aa3b51d41d7ae924e7b87513976c5450b546a8f750a23372694341d2a2f49f3dd070d29a8ea1a7693348d0d2864c9214b69aed2361333199b54f6434ed25a4c63ab52669c94d78b55122f51d2430d3b60e098ce642ed6084589ccc5824f8bd568d74b20e3c4c1286922f460ce663330a0ab6928c8d52f6631b8abbdfe22a6391577b550522a4cddeed24a24a8b8aaf43b5273c4f798a2b0d20a5e8bd4584ebb4d57788ac346abbc45af6aa831154356a434c78291545c8a982c70a12fac18abbc8a881285ef0d6a896917153c496916835ece45ea1a1ab173446ac35da2f42f662d5788788509828b6acc4d11ab1724a4c5aaef999312f44599f0d0f16ac5dee22abd49444a2ad53058f1d1aa3c4a976823445b56627b1db1533e1a2524561a8d355de4558e1db4108f76cc41fe0ef15eab6267d))))))
(br 137
(br 61
(br 119
(k 8 13 0x1f4a1398997f972750a112a733fcb93ad548aa671d1474c9338aa3a51d1d768ed0ed264fa26543157f9298484c6727d22a4cb4446eaa957cb342828ec6e2a3347578892a461252c84ca44a91d68838d564b1b12af17caf44545c9431daf88e9478a9f48accca3a66ed3a890bb44753950c5532d50d5888bd355e23c5f22361217a6abc5091fe335e2f9a19113051b0e2ff17ab91f25ebc4d53e8f91aaf142476915495f27150ab4b596bab95f33c8ea66362644c9d6962128a8992f64e1aa4c97b2524a75a5d1c264cf8dc7433e128dab48a0915e9514cbe466b3c1f343afc6c2668e17a6ad1d223555b4b2d94b3b51d099888996ac8c4e49ca85ab1533e430d)
(br 139
(k 7 12 0xcd0e65c9e30543446b542f4d5788cd7c866a24712e4bc9f438a860a1eecf11a2a4b6f986ce41ab33829f24c456eaea5be5e2514f1434d57bc747b8577c9726a8a13e4f78684a9f2710ed4c50dabaf4d578ab45a8b93c48d828f15e84c4b990a85aa5149ace4d524e5496e1b01)
(k 9 16 0x7699ac9404828ad2d6023b642a903eca5e2849334d4830e23ece60a35602bd202d1057923054684ab25da11568a4a712557a4251b3fcf156846d2a56d559a4541e35b24eae49637550d149637393ebe454892be522234a9568f99c91149c35643578082aa65093b5930d07ba12809019aaf48e8b980b46b621ac93c412a75326422d4ed29e1aff2726a94301a58cd414bd3450d0d166889284a49f56a434eaf91f2688b9484d13e56a6a8d52e44d5ab1f5e9351f33b276ab9234c96a84b5455da24cc442e56a22b57688abaf6132f86c04868ed5e90d3fcf17cab40a14952aed1094ab3642425013c57a2f4cd2868f94292bb5f21f32511a4c8f729d2b091156aa4aed86b26f66319a769921334b5730119248a03093dd7a06697b1b48c15013dda21aa4057ab9054bdcea7d336421aa80cb50949c96a128d9ef311359ca4a8dc561a3b45ea442367ba65522456e7d2122a448ade361f64ecd7c9dc8f8f1989053dc8cbc4fa262ff262bd9a87b9f40fb058e9232946c3e8cd2f522f1688ed0ad2c942af17a910f14a95a46c2456ef198b348299a46e2a3dd1b0ad78af55219c82a456e7d7c8d53b41aa8d2f66211ac950abc2f4ed16e8cb54ea0f95a97ab717a76aa63a7d1aa3ea623c498be67220ea18e86a9e33128592cd909154e482898a728d4d5f31b26ad519a2b47d2451a334915b8af1aa9112a56942cd9a9146a91146d525b0ed3549c9ab1d989394062b2108d57895488a966b261a8b)))
(br 77
(br 103
(k 7 10 0x20e4f0524a334bd9c9394964e5052524486a4ac98dbe42661a5e8952f5ab012121da92b25f24e4d5808495f2c91ab01938444eaed3546aa4abd7b98c7ca123b51146c17b258dbe5093e92917b1b356621da6a9bd4224abd24a769327546e1aef)
(k 9 14 0x1111ab211aaff10d31daa10d6ac9c9ace57b01042af61a17b0d6a88b2f5db090c76a9da13547e02d54957af711d1de755a99a43452cc6ef345da4351d44477a22ed468ed1db0d648752046322c849099db1c0eb3186bbdaa11ad1828cd3b482b443c48ec05aac73bc689de25aff4ed8e3fd161fe51dda75324c62032d424328c72791c35328920a234d515784af6022f49ca4b0d648495926a8d5325db0d1014cb4457a360ae71202750fa6321af6a60a16a8d580c84d120a1f5fe54c47ce4d580af4276d53fcedab8c9405251ff39a5a370d458cd19a9909aa369ca860a8d14249509648319f5312848ec0480c3532d51fe82a1222c7580af58e0992f672aa9f435539a5cc4a111a4c97b090a74894f4be7224a75a3c35df1508d2028ea656a4a59a55453cc48cc8c8e992455098087d496721253a99280d2e42631214653178848a028b2be2a415258dd4d7a16a22aa176a34768fa50a644251b3c4fa98af5df0707d66834a247d5a8812023de1a8b23a8098d3a335151015a92493a0a8a99a7119a3b4b5336bf1114e6882cc35013456b394690949449cf192a74868a74252acd2964c431c9ce21e29d25414550a74c72792bb5920b782a341963a19432c04329d61ab5106454eaed10d8a83ed0443637154190d3a8d148b35320ea84a2a22a82a1a9109986c04c993cbc0ae3fcc697072624551d688491069986c6c5aa02264591f43a8b23ead61a0fab5455a33911b49c9527506184713a8779bc95344714888da4e9564c957af9))
(br 69
(k 9 17 0x3e45ba2432513190c16a8f95ec043bc8d6a890a64c1325da2546aa6b015ecc43bcb7449397cc3421b1d5a82733580ad51a14315305aa1023553922b0d46af50610160b5423662b50895ac341f2951e27198a1abd3a931434355353e43fc5542354c73e6624561a8d0e2bd5683e4c6ad2f4569155ec64a28ed9a8ed355824050d14286be62a8d64abc48d15305de14b8e856d2ca976a0b070a12554586955515da2431d5a91b4e60af90b58e9aa194ff355dac123a2a4b59c9aa1c55a1293abfcc71da4e652ef25210d2f46ebef960c551a12cad42456be4389aa56c54262f91317cce4961e3073e55aa90811d4ad8a89c8818a9e24b83c657a4545abbc78c64839f222eef5a982591f222a4cd4778bbd6a46582751e2869f241c78a24508e286c548a9e2f977ab5263b4f741454a2b0d1525ea0c17aff8a915869f23e60b39086a42b52429d448f746c4e96a5e8b34b7c9213e5831d5b9f4495357c93531c839f26546923078a75265491b4e4f15b91b4e51af98688c88dc356e9d11b6891b4e5f260a360a105a98b799c1c1d505435521f56ef95e88916e77b05aa1f263a347787ccec7ca1b2946ab43fcb78690d77b542b501435520e3019a87f9aa7d1c56e4cc1c58e4790e32bd8aa447fa124a5092964663612177a6aa10fa24d43192730d28bfc31d224d54246da3058a899262d53c50903aa4c86adc77a662aff11b688d18ac15124653120a4863aa120ad126250a64989520d2831e22aaed389d4918caf43e8ed475de476421e33168ade0e31d0921a68c5451e964753d908ad84c1c4d61290c441f6624d4935691f6889d3261b391524357a2a532444953451a3444e89d3ec356e0eb31252829f50d49c6df2cd)
(br 141
(k 9 13 0x7511d77a1a99414639a2849de82b04568ea4750d4ca0a1063fabc735e9051a2bd1311130d3393112b1f41a659af9097bbd9acf1a26784251a4c8cd7c99d8f3b1025b992414f95e8af1123b8f94c48a9f30d41b35324550713246be4cf10d66972752b56a2049923417a46be61a8368d4c2d496a3a86ae486b34ea335920eef90eeef56a4c33e1a454cf8286797a0df0d4cd4c63a4df2344c70ffa9a0e67af63220ad120ac713a4955a19309264d166be4a993524b538a99e345257caf4e21fe2f60b1511517b05a9c1c435322b50d5ebe4246a643448ab5f2cf5486aa3a1ff152aa8ebe59a86a6486a0e0911f6b66f7caf42059a474ad1f2753e90919a5ebe522cf16a274cd2227ca2a7d4750d3a8cd4888ec1ccf0fa3abe55a937796c19f0554a1a2131533d7a68886a34cd24abd0bd929a33926a92ab426aad66909868bd92b25f20f14161a9521a828ff4162aa911a19a48a360ad120a7f8488fb151230583af482868c151a4e9253442d51a5b9f61a45525568b72345bd0456ad446b459a15b412d4d1123255ebe6a6049c64fa2461268c1424c8d82b04335260e2910faa95e856c54cd20ad146be58e3346695a9313566a346a9073e43fc55269296a751153e52615a68be59a6aca41fe0e1a24a868ce5226f20c7f7caf40f949ab51d3e88124d9a1417cb3439af4d548b3dde4b)
(k 9 15 0xc72f5ab010ed1270d8885692ac992be4679e2808ed515150993261b110af56993257c88a982ff0eb0119267be66a631074062e63901689075e8848faad0a1a5592568faed22e45d92678914cb34bd7c9c480a0e133397c82b50d88a72f923a76c1ea22250733e5aa90fa1253eb3c6aa6492a0e6793913b257caf522434334ed988d53b4fa495392261a9920e24a917caf43b51126292be4facf3abbc60aa6225520d54695323192234c984c561a22a40612515e8a90f24953a84af48a8ad84a35f223254a9c7f24284a34538f1424a20fb21425f2bd0cd849e2c98b8235f2679bc7c90d3e6722f4d58099273272356027f15a20ebd356026498c4b62a609f283d4c3560283901608bd47df24059f17a58769aa609397cd4c354e6788d508d7caf67221b3954c5dee11a84c542b59a5e91af91924244661268c151ac16385e94566be4325da5ebdc7c98e2059e1eecf5e8c1182335f2c92f4c73522e6888bc1ccf5e8bd63c6463933a8917224cf96aa4b73b)))))
(br 127
(k 9 16 0x82de49f484c72f463a42a1d049a99222a66b1c48d9b216a8a1a7e0a4557b091525696a31daa5e88496a9f14966884d25aac71ab212a21c6624d51990af64631c5696a9f13e4158e8d60ba4414fd9989122b311fa5496ef120a8a8fd789444662b09a491d11a5ba3a648e925532cd1d29988cb3612bd1164f919a984ad255599c16424c4bd334aaab4b509f26494c25fa957cc1c1ab310896acf42467ca2a9966891a2a3f582751434d11298a464f5318a982996ad0427caaa34857e99a4551d5ec24d60914cb543a6462862a7c94d3e686cd1f24451d48cf90df07454ea48e5214cf9a1ab437ad449c83a163a474f9668ad8ac2526354992aaa187d989d2bd2524ca44978498f6592f42d485839124d5f2354f76fa1c7448d439494950df26a91a5eab54e056b54f633496af60e35662f119b092465258283923286c141d31b889896f60b544f92a99262bdaabf43a4f61aa7b48e7a132d52d4bd98c742b4952f6aa1f46695aa1a485ed54a08992f5e27d9e88d264d52aeaf92abd98c5666ef)
(br 77
(br 100
(k 6 9 0x93c95091f24957b070cf9b92a262957889d354cd0f932af478a554e18e40b344598e9d2f44c467cede295928d5274cd2f45ea56130d)
(k 9 15 0x4151584909669a28d082a059ad5074c8dfa3f5053e47e9f323668d542423f534edf291b361a9904c64a3a683237ea0a2770d26323247418390d4948ab45f2bd20a11582a05aa23274a1a66c24d14686aa130d1f2689077484abe50586b353221a8a8e943646fd213071a213ad186be57a1fa5ec64668fd5e98ee919e7c84465af9669372e56b0d20a7c8fd3e68a2f4c73e64f253ad1c848bd5c882af64a10541e4a84af63231dd20bd92be4469155e88966c15a21053e676a71aa5457a7cc94265257cb44469aa4c8a4a6e8d4657b09868929330d20ad10a924abd7e8952f4a911286b460a2f4869a2cd7ccfc6a97a17afd98a121195ebf5051255e9aa4cc3486be59a8b14d4560a2f4cd7cb1c49ca97e89abf4f966824e6fa9b3ce645484be61a3e46a99e4957a4cbf449d330d91bbeaa1330d3444657a689053348ab45f229e1a8b1f2434f982b1c218d52654e039cc5fa849bd9eefb1a444c4cf19e5ebc498a9a2d4ea4c9318a8f667bbe1a2a466bbd0d282335234c64abd83877a4a68877a34991de7586ad441c71929a24c4496626516a59122468fad186af43bd6a0f13aa643a932b58690d17a4cc55a2cd7c883a7f0d2a4679414960e20f3b23274a4b279faf44697a4351966a2c8ca4ac782ce40899fb360a2a4d116728291cfdfa84af448dfa7bb1dd22a4425721fb4992885505d2bd14292be60e3dcf12a4839e2bd19a5497af909116a4caa45464a8115266b460a1061954ecd7ccfc539063a9523e59a26ef933de28b0cd7cb1e1a0b286b3d5920467c443351a3a93221acd0f186af5f36b06f29cd12659a435aa41d090f1a6c357a7b17a19a992f5f217a4ca833117b257e854af2a72d52586c8ddf1d))
(br 87
(k 9 14 0x1093e466c14829f2bd09d2360a1ab3520a8d19afd45860c14454c146bf58e415a23f57ae920a1aa4950964bf505639a224a45bf4245fa82c5422dfa82a127b5ec64888b53360a495921fcfd4c8b512b174251a414fd0995a95a2657a7f14e3de2e84a34f62553734525132648d15e9fc3a8cd27475649320b284a457afd12a4554e10248d4448c562e1cd2712a6112230c56128d7cc341a29d8e95a4c9924750543495344788f10f70538af68622e4349537c142b63a8289566a1af9468408934a9a3051922c905454929a2cd3c4de84af63221a8d3c4cd0ea4251a4ca54669e2bd7ec1c2450d3d8830d2308ea8b056a3b1711d5aa2b093f8711fc835392c5087ea1a88d1427c75095699a7b46866be50d13a6aa448a99a63c753256435c8c4d5fa849444c51a4e4ad2e87f13a6b91be41fa7c9c4a68e3314687c9c5227b5e866be48bc343e53a6aa4466868c1c68be53a2250921286868d35f2595ac747c90d9a91721af91fa839113562b451f31d2c81851b1584ab526ef)
(br 102
(br 147
(k 8 13 0x48e3a45daa22a919ad7a475234c84cb5492cd51d67bbc2349944850c74f60818aa7ca6a2a1eeb71d3582651255d7358e2b1d498b8a64ad1431d67c2435492b258e4257a4d44caa43a91a50532c719e0e28526646bd748d5122bd24ac91e26aa2264a661a10c5057a4c89122444a653e3a4b92244ca863a6b0756a941494a18e8914ca4c17a4ad5682246924c9418e85ea449512a9978b3ddefd04553f1f448488f6c707d4952238af4d18c93733e1b0526a82a2a244e227d2a19f491153e945a1b4416ad11f4954fa733177889264810770fa9f5a881849a3372122dda2831522d44fa64c92aa548e9e22548184844902cf24d6a2d4954cbbe1af9)
(k 9 15 0x45e46245394759eef1de5e9524a91723aef9191245c8ebbcf64351f2be8ebbd9efd01eda3198a99f0509bb45317782256a68adc4aaa467bbe1af907ca3aef408ef45c7ca3a4dd474ce0ad1468ef5b86b16a9292acf1a282ccd3e45d930717a4261a7c9a23f507434f90c95e92b0911a0e2f90f705489078eb449e3e4ee464e94353148c8691d415a30721a2448d255a2f90fa3f52acf4f899bf50d21a68be509246435093da0e1230d25441922d17c84abe4505357e9f2914259f551074354e4356a22b076893333d2f84c75df8b09f3260e10998909748932061aef679230c97ea0a891a224e1af9046b44514f96f071d8e9434d11075c92a9f13e469d286c5cf621a13e45a242849168c56330503a91ac713146af5d2122bd19ec986bf482895244449064a8bd53aa61af907ca34b75a84092abd12af98482551b2916e28af946a32bd16e4dd1b05688fd2362f070d145eb61068d2f54e45c8bc348aa3b090ea8bbe5260fa25526f912a86b54bd26a254de7511786a128167bbc97630b79899e11a54c744751a54a32bd2321325eb456ef18388c9ec0d6b7868a98fcfc284d18cc54265a228ed1468a109937b45524fd0d292a2b456e27c48af4234b7488852344d1ad3ed18cc1e0a12a51c9968891945a3b451a54c1c3252a244c953c35f33b))
(br 92
(k 8 13 0x222b521283c743c49d03aa4ddeb58e87b1e2688751ed6b2788c344962e3c4857790d0ad9a92a9f2de22fd1a2838c141c8c9d6c621a7521b1d9384a8953d89d60c9c3a4e2548c1939d43064e2250730460a7632224c19a9533b4f80d6894fa756f051fa13f9d94d939130504f946128bbf61a49c44ad4b187b93c5c49e3a4cd3efd77b54245fa12a4288ba169af124f09414244e693bf4f61055b92c1fd059c87f788853c632283055493f1a2f15bcee0ebd)
(k 9 13 0x10508d2a60a13a9f0e6a97eba45e9257c8bd1d28d3f439aa62e20a8aaf5a3070f78b9a21ef170f99cb45061518bc1cf922d4e344a71e27b94f3b5b83288d8290a8315aa754c34918869faa91aaf115a6a97b15258a1274d50f992a1a68af4e6ef0d57ea0a415d211f7ca0c7cbbe1a1070504a9f456be4a17ebbe8208d35542454ad7cd25311fa82ba43dd063e52a2743e53a9377c362e1de19eef5ebf44f8c16392a5ec145697af910512af92a8bd3556e354992f48b9329377c364a05bc7e2af90bd235257cc343c63e678cf3e51a12a86a4af924acf5ec15a32705bced3e3f4ef5685e9aa7e985222b49f16e49a2c910bd8c96e48ced0a1d31743425be468adc8297b1916e4089bbe4bd25bbc8696e8ccec3a50d3e51a5b9052f63217a4b7790d4d4b720b199da462a2f456d3e4158e33d7ae923a41b450d0830ff2513e9586be44948abe53e08d8abe5112f55a2d5251a2f90f62048d25a863aef20a18e4ec1632355d23549f2f49522a9289f17a64c7d2af986867ab47ca4abd275de919386092a68a347caf4435f2415a2234d122a67c657a911d27c89296af98697a11a9d14e92a0eb524a74af5a31d08bc352a5eb24388fd4a8428e946af45b8e9468e2b51f283a74a22d46890574a74689d28d1fa956083ebf4358fa8d1054693a5a9c59e9f11a3f522274b507d5ab3d3e20e67a748a8d167ad63a3e47b122cf5ebbce709))))))))
(br 133
(br 73
(br 99
(k 8 11 0x33542990b980bf40db0d48942d50891ee76c9532192997e93119248ac4896ad0c82a3220ad512a998682c4a14762ad522a2859a9977c6c4a8ed4c94226c76ae462abd12424344ea3b64aaf8aa3c7e87576875254fd668fd21268b343abb53617264bb41f432c043ec3532d510d4c8755cb343f5113a8ef46882c951148b155e7b1da8288ec141c53a4755eed928629aaff2128ec1632424a1315150629733947c162612afd09150b544889557b1602c1)
(br 87
(k 9 14 0x2028ac942e60a7698ac108d2c60a23b015a939475da2028d62c1c6093a769011f49ca2a454c193c758a66ba44fd1b1db076a8b516b154783b67f0518a41d6b173d8891fc3dd144791d8390749592ed4cc34948ad31458e56e97886291b1d26ead8d8ad1d2808e93b55a41482a028d629942028d62a045a98a264ed56bc60e1ab311ab1908d6ac046ab142360295ba51b0e91e3015a846c04e90ea7d6a91d1e27535438a358b079088ba4a4c48917e6f730b52c4916a8754c848c5476984f156c1c51c1d49978a034bb99254065624298a2ad512d4c69711899ee1a8b07fb548ab0632236d523e1a1fec104cc35aacd112f111560a3e561828f22f1914346ced98a2278c355a132c1808829e28a9d44fdaa82c04788b1aa7318aa03170d541861454f156c344c9aa446ee9f925202d543505309058a82b50d4ca522660a6ad8de32b83a5486a4a3b4cd225d20cd90a666d6a95a3145c8f1a1ab41d4fa76876c3532d50cd748b95682e4b275265ab333d8b53b476cc476c741335d6a8ed3565a3b672355e23b4711daad1da5ab5411cea354be998ad8c14d74985aa18539768b52c4ad3562b33838c508d4458a7b18a5a99a314cd8eba48a8b19296ad51554351622c869d2619a88688d0c2889d4518ad151d2c822d1b1584ab46a8c96695a4aa6636ef04ec450522b1d6288290548b148ea0ab518a40480972755ac44f6222828ff46e3ac52d49d18a917484058a5ac744a98a314b58ea037d10141483c756b5113a2763a80c9444888ad4ed98a2a1db312971d839d51e2029524a3c66245483a23553c63aed236cd4c8414ea8086b0ea8f226959f63ab511d7f91d8091549e0ac50ff23cb93abb582d1)
(k 9 14 0x60a46e91824783a95ab93d89b1053d8d541582b980a545692a3b6463f62a15acd3684dc551e3b4991328119a6d5b866a84b919a22f011d4ad5ca54f70d222749822e42d53715172c1478750f166a649f983055bb442d572275d241d2a08148c9d1d07b5a9071ee2eb98690d2d486a128ec15a22d4869aa56ae50913a215630da875688710a9b5ac75df1b0f11ded5989133558242474a32929decd14256c4cff3d8d13bc909a277c24929decd263131de1f4cd29aed688710ada6bbdd280bfd6e1d4ad2448a891405aa7e89f7695aff838fd142d520e869df390ad778a16ac544355af10d5508ef4355a143152160e87111778d580c24285aa3bc7e8d577c355a0a16ac6456bbc4a9df0d3d86a9e31920b0d07756896ef5bb367e1a30743478bbc86859305424355a8711721dd277c245095a11aef1df19436c6cd15a48632838cd6884cc7468c54b7ccddeff8da2c78850972d508522dab31306422b476b062e2e425572c116eed1727f92a2e62ead05cadc7fab53e222ad4ab363217266c5c429250ad215ff3545dfa0eaff182b97692545c5095b35668cd2e41b4cd4dc956a9f7485ba44245ab1d0ad2dcbe418d54452acd16eb90ad48a3a122ad12ab57f8b5245734d1324947f6a9621fd5a19b253b53e05f5895a8519a4d9727f4a91d1d4185fe1fd9a5c92aad15a5ba4a26cf69f5a82de9ecd3fc265aa51d4b54d5a2b4f65bc4d17318685cc9424b313fd132e56b0d122848855c983050a6adcc17f9314d8c15cbb486a0a889322d5d217286cfd2b1055ca7c82a4a995bb35a2f7)))
(br 99
(k 8 11 0x455113f4d51aa7e9314564a672323b64a17b3180a3c849a24c5da435fa435093b5aa444fd1315e89f5cbb64a2a492ae4688cd84cfc3b4d58c8a13b495494929dab986cc4a74317a32532314cd888f1424468c93fd32494649fe9950cc422d43156ac4c868ed18a52dda7b8883264b0d12a22d8a649095ec05fa404ed1daf70f76299a262d1435db112224453125525868a5c4462c75090a63dc9e02fd1de3be1b1b4c85ec9480c244e92aed24a2461a80a642064a4350111a674ca85ab23)
(br 123
(k 8 13 0xcd6893154ce45e89986886a0a929b5a29123274a1a2e67e678c5334fd11e5cbb46896a76a4b0d98a7c74898bb525869a29fa721524316c98a6a7f931769d49f99e56565353b484c44314b53b6628f1d288bfcb94f98c1a21e33186a2d6e34498c36363b43146698ad15bc649a98a428993b5523b5a2e92370db184ca122dce968cfc3552a1d299548669dae92dda32b172429312e5529fa1a0c4264a1a3110d1669255eade324fd2b1258ea56bd152688a4d8d7a671fe5c8993b552334ed68895a3a71524b3c9442ae57a4305ea066a1a35b98a4a2a6929f8b795a2dd3230ce2f51e4dc3dd1c86d2e222f5aa49478b565608f7694786a643450d4cc442f6461626723e62d5086d1e62264bd44add1713)
(br 87
(k 9 13 0xfd3a43b4f16a939749fb311fa0a19cbbc77c35aa1de7d0fa76a6481235d3150769fb0d0e2e91db258aa3c9292590892a661a43656234a0a4a76af486a4a3b4ea999c886a64ed495930710d3454b9884a83aa561a993b60e12b0d2d5099fd0c5488d868ed5e90738886a743b4cd779168d09d3192538af5d218a76aa48d0ed3f476ba6c68daf4f62c74f03d9f5df392362059a46e2b0d6aa0c3bc938c98abb5321323bcf693cc6223b5391daf1076bbcf74b49c3fced3a992868751ed7a2727b77c55aa4844cbbc8a9e250499409932b0d51aa9931876d4c78a02929da635e87b354bd2726498ddf4b83c4c2c5525e9253f4e21daef1de3b552c911b9296a769fabd3d81db0d4064e4ad9a9519a8b0ed6690d0f68da862aef1258aa12435015a916bd6a84abf4435fb631011230d83a368b064a3b1b19bbc50876c1cef98864bbe4a688779da689ed0724eb199c4968a49ddac98683f5252d4f70d24ed58098d3323)
(k 9 14 0x869aa74d8d2344c7e9aa3f4d5338bd47d4c1dabd1da9919f1189cac2c57f749aa3f4d5338b12f4b535454c745ab360e0e96aa1b150e95e98a2f662f118a6883abc4d574a1a35632cd5b878b54fd1d23c5aa4050d7e94c455fa434bd78adc7ea2a434d5102bd41c1c749fa3f4e92990d464fd5b95d2d4436ba8383b36a640484a02d53a43550980a1afd202335d24050d7e909335aa671d286a3277a0213a6ac0612435191d286bbd9ab791a2c3390920a3a63ad19f83fe7230ad47e9fe851faa93353e434748a9c957a86bf42d4d52f66216a598ebbc2d4c9265524957a68a7e3a486bf48c85ed25d2868cd9290d3e28315222215aa5e93786cc43462a21ab514d0a2f5531d0bd9288d5a9a2434e929b35de670913261a2a5fa21afd132234d5265d286bbd9a504fd10a548e966bbe3a8490717a7ea3ae91155e9ab197fa2e462f46497a4caa423499669fe234b1264bd98b444257a2f499548bd415a33f1256a8992359a1a3552a658953313a492c357aef0d1254d55889512aa94c8a99df25424d1192995e9fc1c46142932234d52326889986b3454e623c6326886786af478b156e3f50d2f4f10fa989d286c556213e5ea146697ae91d266962d118a74a1a9954a2d071b)))))
(br 99
(k 8 12 0x455110bd988bd325094962a18a7d193094444e97b257ca3c4950124a8ab257a48c7cc4468a6225e9348d11869d486b259a16b88c342031186c8c86a023fe371510d6687bc451b62be5521fe829f280b1491992cd50a644890d315163e901849014353224484a3480a12bd0da849e20db2780a66624950921a4050d5e98a9111684a348090186a662a4043fd5d1ef2586cc480c8c102af46cfa1d47f46cbda36674c89921c8d45c5542d5)
(br 123
(k 8 12 0x1a25ea1b3910da390d2f6728ec9490a1a21b4b4e462c05a2314cd2d49d7cc448691d24667c057ad50b73551b5e84ee1a1db3b90adc18b1d3b6424ec8ec6e1a9909ca367611b3b0c74b86b5662264909015eadc808a1404b731642d59184e9db25444bd11e334ed2d70d3146698a8f888a3c345098b1d8da6413d4053a6318a99888c52f4629234717a78c764a3348ea1a92922bd13ac59caddf28b17a315f23e61a1333133c19f3566a3a868a3c3532f98d92308586b3c6796a628b17697a17a869db2721ac54c84e96b29122bd5bbe64a2f42829598bc44c52aed26a939da55d2a67c35ab2b)
(br 141
(k 9 14 0xa9344bd17a68c54324d52f464c36621930d8a8c5355252f60ef119e8691541ccf2457a19c4cc54cf68c14668669f45ec941b4bd9cad51e0cd6899d6e234bd1153a8a9419230d262aaa1a254d14351110d36adccecd4cbe45a8c5548c56897a47466a3b2924a5a9a27521a9924a4c94ed51fe83a2abd7884caa44690733d3a4951533cfa3549962a1a951325a90733e8233e4abd0a13162a67b460a1425ec948688d62868a356a16a68abd9a5e9ec6697a2f64a07f3aa4c3faf56a8f0cd316522444e9660a51d2729d7a19ad133adc5a98a5e8f12a63a6686786a65f32b1e2264315064e496bd828bd17a3261af1988b73245e8752f5a2ff0954646a932c55e89968c162a3c45098b050994a4d578c84273252421d491a9c66aa0d525a9e6262af60e33449662bd21a4e89d33592244929d4c95ea3c334c594a0a21a629a28d5e89d21a8aa0a8d33adc8a8915e8bd23488b163a1846296b110868d8699a997ca2c3560e8a9f22727caf682192cd8496a1457cb34889f23e63ab520e8ab54669aa5a8d5253257890967892af4b58a83996b257cd54fa2dc9922492ce4494e2429327f21229d6e732528e9922642f49539b261217ab7265f2cd091474c93e9e2448c93988b1f49913b57916a77fb546a8f92227d3a9323e57a1fe78af5113e67210e4310ea717a4c9fc3a932938ead6620998ead48ab5484b35422f499355114e4af8d52f43f92699abc745b8954c88b6ab249ca6b15053d7d6e49d2f4cbe457e3a64b3e1aef)
(k 9 15 0x4145ba2213a43612bd6ac044e89d889322756ef922a6786ab3e0a2dd1109d5eb56022744ec949916a6693a5eaddf3530d54460282824ccf2dd3b250b58699a768ed4ec45f32b04cc362258d2d275aaef0cf2c5f25e905122f94047cc95322a4d13e6220b5426030d0b542602bd6a8829626797af920a7ca64678ed275f3119584445ece61a9907b4e4ea48b55de7f21a5e876ac4bd13a6297ac97c8274b5314c60c7273abe4689de18af93bd1a0f93eaa4cd649ee2245431592a918a31653211da3259a8288d23a92b258af914264878b259a2d4e2ef0d20cc533a8649f5093b4a0ce464c94c6324909934b1da1e36d31657633d90148482bc48ade478a02b522b2538af60e1078aa54d111af90f1256422351d7c9deb51de3be2a9083ab44ef8e892bbd92ed1f2778f9478d1255e21f278cc4829e2d13a992cd1271f3531c64a4548abc5a222a8f809014552564af484a6249df212332493b1cae2a48d151dac91da488ef2f4ed64d2ca3a5664c9e4a1de76d2d2724e77c8c4ae4ef988c35320933160ef11fe7886d8086d988754a499838ff11b011922be9aa360255dff312ae80c5462c1d172124222e1293896a4f2b109aba968b9884ccac7f897a36028b8ac34315094e527808849e29ca4f0198895919316a6f183854d2b3ec640e28b7fcc447c0480c349294e4588b48b162abd01cd9288d2cf198827275a5cc43b4aea18a911276a5cc5211253e8c998942f126225298a4b4750c560e2232729693cc43d9231586bbdaaaf))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [95] [89, 107] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15

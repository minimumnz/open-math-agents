import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3`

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

def rootR109 : Nat := 0x3000100000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000004004000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([92] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 106
(br 115
(br 128
(br 111
(k 9 14 0x6d04fd462cd5f1940d14538915589f3f843c4d1f1039d95f254d890a7c2068fc9676b73ed742949f84a42242a32be1647c95c856e21e9fa55218c813f09486867f10657c2c2c68f55887538b327f434fc64848a0c263e4e53f8c9191e6429b36d3444845d135291359cd5214289b1fd194a82254628ca72cc60aad0b1911243d1342adc23d0a4489f4a9fcba484998a329d0e4ed3f19242b73ecf45394640d3e11eab29c2331f59a8cc621c5fabca3858a340d1314620f09538c120689558418f3074fd0cfe294b308151a249f0a79d841b048955a456e2241fc79409227503d3f8f2a50ca3c90781881d3c18c5f9fd0d1f277078482f8b2a57ba149f95e3c8b324247e7e2bb3b83d0e127b8a1cfe066d4dc748b89b8f84dd8e560b726ed25109ba69e51226c8596e42451a86f71b53651106398af3da866210942adc426264263e9b59c34177174854a4860e47d172545095e5593f2160a1a22690a2ea523290a2f3f2430708cced174a9130319a51ea1cee42c19e91f2262ee2f631e50907b5f8631ed4e40d1f4d91f45d073f0835d9134ec45ce6bf5091323d5e4652b4f887a2e8f0d68bafd2b1071f55b066a4d52b22e9790d2146d19c869ee879ce576321e1ce3e23e83a567390d4c22f350c72f84857cac83a9e434322e0c15fcd63e0bf398a74f90cce9a8d)
(br 129
(k 8 12 0x730fa6323a751074783fc95073b09ea4a738389311a7360afc43d0e3a445e8aa09f421e4a1f62e84b8cfe1cc7188ec247d41ced6ea516e3f917092984fee316ebf11a8c8fefb9f88f4f44788f3196e69c747da3582ab12f14a9f9fdc61fdf627a8ea948e8fac147a8c9da428e9258393f48df61d438d078e85d92907242e33eced6e4cd3b2763ecf421cba3a8fa4cca18fb3f36c7632247213ec9aa4648d0790c251a9f0752963a3689f9fd7a27e50d079dc75212760febd23a299b67f2527e83cbc2ab1d436761223fafd7b238488ccfc46a1a5ec8df69b)
(br 93
(k 8 14 0xaf23eab08759a8c504ba4ccda48a9c38cde41ce3849072a71f21a90c8d4e246bf14a5194f1f109878a32543ca962ee39a91f0fa8b8579954f210e38b865282898f891a434d13f1d83c26867f12a4cc8e29e9dc3cda29432a049a9028514a224da29d0b338e84fced3d02569b2fb1848d2b4d9fc242569b0f1ca23f558e91fa28539be7b3320e0e69b213ec642cd5e20cb35183fc5c1f69a4cd574fc7f8ea1d4b0b1078790921d5e47d5648d070a683a254ed30afa6a4220ce317eab2be2e2fc27cfa37b8e662ac9f2762434d99a462ae5ebf242878a58ba46e31212569a4ed234fc1e120db1727e69c7d2327e579ecab8851b67e14c7b5794329e530ff0769c84434a220f2140c254e8d)
(br 66
(k 8 14 0x8fa2e3be46528abac71759859a9c539c61bd67179f8a71bc3bcff9e97a552baa6843bbc6f23e3a7907f9ed4e29eef438b1accdf3f9983ea94978a78f8ff3b3fdca1e46522e534b34cd3f8f8a72dc6f1fe474117a47459af67f1984a8c2134d5284d62671c25563bcb716f131415b89dd363217b199ac25670f22e2cd4e48ca7c7ca714f179f88b92ab32ae1e11eab28c51939438b1a8cde4753b1131347acc2267e2268f1bc8759a46a79984d96f4d1464daf4539451465594e4dd363e45c599371f8ecec8e88fa254fa6ccc48d3648d4e43d673584b4c3051e3ecfe15689518e312152d0c369025ec8c45d4a91a354e23e3051eab27e91a9da611295a0c44a3c84b8ca691d528bd91a9d6e4bc2fa1b2b1a71f08e97d7b2309da834d4fe3e50caec7e470923e91bed36f7)
(br 57
(k 8 13 0xfb2461f63e38cef8bc8442e9e3ee5e2174f4bc434bd4dc7e9709042d1348e9e7d11b17908234bd5f88d7195753d37232631384abc5089b24a2be2ea19088faac89abc1fe0e505354ee2617b414ee3e9b84b4c3d846d360e4254a2dc8d2469d89dc1ce3849fd3e29b0934d2b3bc98c4d56284955992b11777a2671cc44685eb8d2b2314738d0b4aacd5f0f0a594c6f7190d7d8fb1f69f10971abd1a48451c7c7d95f2b1f68fc8d360fa226a6576471f04fd7646e30c1aecad6e23eab25691a6da6f70b72353e55847add824652f38c85a32fb11e23a5ec65671f27a22e90d34fa5e837d8c8f9e63aef5182856681166368b35ea545988f8596e47447d2dde7d29a7794d84860a9a91a5ee329a91afcde28aef182e33ea355f33)
(br 156
(k 7 12 0x4699c4f96ef734c21aef2353e55850ca6a726c5ea1ab77b88baac46a1aa769a444f8a189f26e472545c4f936fb1177193f4c68623f3b91a9dee26c2e91f44d2346a9da67f08cbfd2314a408892069f179e88916675868b32457aa310d11348e6614cbf8baf5224346d09b3792353af50207f1eca647c5c4cd1336a463da9d1aaf)
(k 9 15 0x2de62ab23e95a864f88f5bbdc2ae129da263ec9db8c53d0dee7f046c5e863de56898ef06f988f68d99abc8b83ebee7e2dc44bbe66a30fe1b47f2122362e795591327f075391311f2b57844c5c44c7d46d30ab1de9f2dc4f9fe1e7b9232ccf70b347c8447a468991d7189559c244f51ea7a463bd3f335794514e2af175994b2126a1c6a7c843daf69a1df174667a464b742c4d4f2ef8eccd462cca716655c3c14e4ac8d1da08912550d988912566b0909129e8f8e94f1464794e89a6851a2489a3e7b336987fa3e5d0daaf022546f78f92327c2d9c6af1123c8caa3848af1433f226285c70f9a9fc48d1311f44e829aa461e47c4fb05ee2448f57859a13231ef1f51adc1f55e0fa328f31d246af99890a6299a469aabe1eef08f2543688f44a45563bc93166951098994f8794f99a568f57828309449fc45d1347d23848ab99a454e29d1f2464c5418fc2521166778898fccd461fd3d48499c75410ee4192644d0f41d0e5790c2ecd41fcfa2e8775594f3dc7d42d3ae9844f966212ab0a6a726dee3bce32ac246e32474353936f73f8951de47cee3f836bdc8f9851eab0a09b4de41d230ff1f84a6c41c6d1e84dc8c27a8d90c1cfea76988fa1c4d9bca71fe112a7a3e1645dde1bc43a9c47d128f69ccc14e378c2b340861528a79c70b08f60966d314d43bbcfb2122e919fe8f87d9c67f9a91d2f6163fd1f6988fd044492f3b9c6510fe529826527c25462349b1c62994e14d3614cd3479b47191e38c8f469dec110e49936b310e34d1e23c8d10b719de7d6092b2fc5162eef3d849c2d664f1c61e45f9c67f9a849afc84a4ae3858a711e4aacda648c48cf70f14321779855f4b)))))))
(br 134
(br 89
(k 8 14 0x439caa11ca951029f22e848a107341ce29f1074fbbd6b0f10672a2e3954e4a535848728ce87a4c3e9029f5abac7d89b5ab7c2849587872a6c958490f1431729d0942820eef43a8424eef43a6d6ad31f66f8d31cb0b758b11d44469e75a044f94f37a22988c26fa565a47c5390ba7bbe4227ca7b7c7dcbd171294edd71f8491f0b544bbc2249e474de6f8338a75b1bdde7502ad8d093e92a20a5457128955129f93a8c4661e8b9191f48ca04a176822ed342d1940ce44e69f2143c3ea221f4519bc4fad5022329c9d5432782826d6b2111345d033922e26d6b2706b4a91e2d5270f77abc848978eb8f9bf1949d0b5187d10b3eabd260ed83d0d270ed3a9093ec653e49d0f37c5798d0b34d2abb)
(br 117
(k 9 15 0x50e469f0a7a449aa4d5f130fe0e5939a69ac3d1f558bb3949504e6e2b540a22892a2508c653da691518a6a42a310539929415272b4f9dc47c8f9fcdf5588c9bcdf109272558c9091bda64f5193fc7d46061a19fc8ca8d2b4fa0c1a6ab0919aa72afa7892a430307f5595f13072c94b151c2e86092c2cd3518698df45e327557ce444d5e24a58c2d4669b948ba466e2868344cd327c3fcfe226164263269a8e3e0f7399269f12692a2e6fabe568f1262148f0e5769fd6e1433dca4819cc4b52b46a32931be51cb1aba30cec309da4a5bf433fa0d3f0711e5792b395393792928f1308550ca1d2e531f28e4a4bda79438fc8e122869f1ec2731f3aa8c8486f1fd1fa585187fa1bde4e26e1fe87298187b8f421a367291272af7687b0f71f3fc53e56729bc9cabc2232b3c8819c51a9f5a9371514a43d9ff2120e7fcc4eb470552bcea0aa7519e0615e757fce493a7c42d13949398f8a1d464e911ff2b6fa6c4988d5791b126f70a19cb4d0a17a8928458e728d0d3155023ea8c6fa228492b26c849ef434664246ca1936f7162d39ca1506277072361c46183d0d232d53e102d30fa46502af0771bd021bcfaa3041d0c44b4cc2226727f1050ee95a8495ac672949398c882d0d1990a15ca102850fe4ed3515640d0e128907fa2f6341a468d5d8a1a34b7272d320a8b8a19be8d2dc7bb4e9e771a62dca282a244b626918a337e3e9b0a1ce43fca751468668be57d0cdf4d96e2961be72f769cac94a3611a8324cd396c1d22a7)
(br 131
(k 8 14 0x39a8476adc31906a712666877ad498bb4e69f0ed3984ecfe8324c2628d5a99a4663e498ef2c69da0ca98a8cf69642676533f9cd3f0f11d11a3fa0c4391b46a454e4642536325aff3fa0c48c2192984d1cfe734f81fe872d07f24687094db7c1fd1d508ed5b89dafc6723a7f37d3648c4dca46709b3a91d466761cc9b94d1c94a4c0e64dd1c57e13439495112558aa28326e767f4fc0c1038e90372ad4949ca10248cbe3b094d8e5296729fc968a130a448553b4c9691b263094b5064a5262765313b29a348793b849da6fc641c47f5a9da11a3893c7f849096fd0d3e2a29da3446a33231021c47f438711fd3e54484ced1b4334d4ebb)
(br 145
(k 8 11 0x2bd361ed7f2715e2fd3e5184ed1a48aecdf538a5abd274dc244895e29da616a53abcd3908a714e911da9f8d83f8ceed0b54d8bf26d22af15d16b473a876a2e7748a8c5787f0fee95a8a69d4244a1b4ca5da9f9383dabc4a5da5aa7e1eef13684839aaab1a443fb9426d22a31222442dd0cfe51a7e4e10648a8c24612a714f8488993a7dbefb1be1fc9da7df64bc7f27694a7d362842f63a55dca425229b0d611a6b5da7d7f03)
(k 9 17 0x42495bfc4d947270414eea38f9277d8a1abd7e1da1cca350df7274d89b20aaf95a4469a1e8d81fdf6bf0753fa4c1d4913957e2fcef57d0c26d221dc164f22d55e9b3aa8c77b4e4ea12861ccbb126af9591f1be49cadfe34ca777c841f64dc9d39289050ea1ecab27caa51b88b52445a946a24e43389b27cfe29d762770923f391ee849a727518a49e50526a40c6fc9e921be699d6725148dc487853b34857b9a64949f818a727dbe5d8bb19c26e722ec9fa18a72d6767f093c5d3b288ef5aa8d021e47b9766f91d819452351226518df23e97ce5ee2ac9f2ec37d3677a8c2ed6ad393893a8c9f81c46b6891560fb3fa0d3e1fd3617e1cc834f884c64d355984959365f8d349c76aee32b14a877a1eab27ca70ee5f93e539fc26e56d30a738abcbb4689f2ac579ee9b16e4f8532fd5634ca1a5ef72127bb7d3651069bdd4e7dcb45f87d9cd3e578d329e52e56f7538298e6f70b776c9d368d4890f3dc7bc6c878a6a5f2b7b8a8a56ed3be369305abde562fd2b8d826def2b0932ac9f24636ef1befb398f737cbb41d8c7681d526ef17e4d87da4c9b7289b489fe4e24c7f8d811a7748a9c9596a9f256af075578fe49ccd48a6dee2549b1428315e3ed5650936916f97743048a9c5aa6dee15717136b577b4cbe0914d97f2709b93abd1b1468d94789c2434e969584da1327a18d337e26ff21e27ca78d887a34a15789b45d270ee8cc6d461471769bbc0fee5508734f89f1229b6f82464e9b51becf60d31cdde7d9ee911a63dc2a9cb1b3f976a70fe9f0fe1d4e69b1ee29cef8d8fb26e4ea308da9c93a6c87a4e9f3f9760fbb1c2477c6d2751c645393e5da3487976498e52ed4e1ccf734c339eedf4d8ff26c72becef51ad51331)))))
(br 130
(br 131
(k 8 12 0x731250633ea4a7f50adc5b9520e67f3e83e9cc5bb364a126284e6a95aa7c8989f718e53194941a9c5a81fce649ad552126b55984ed133fa0c3f95258d42732cd6f0f073509362a4a09fc3f9cc9296a3ea4d3e4fc9144c4f922931424ac48cb44fc6e86832362465a8c88590b954e2d44f9cc9086f9fa1e851caa959bac4484b58295598bd4949688d90ad5362a45489fbad0b2b16a5490b1d0613f9415490ae51290bb2d5ba454ed311f143299fc50cbe46ad55227f19243251524851ab54f89dc6c74b8cb303fced020ff1b4fd0e1fd3e4851b4334d4ebb)
(k 9 18 0x2bcbb095268958bb5fcccaea562457f273e90f17e4dc9d1ae911f5d85dc7e668791f272a12328f8bb27e87210fb418db8c27e4e26d1951bec3f8a15787d29c9f5d92b26617653a1a9c4f87f50afc34e3e85a069b7492b5b45394640ccd4fc650b125424a73fd0c2a5032ed3e5f1765193f6304fadd0b51d3c4fa3a90a32ff0b51be16496069b7189338d03272a78a925b0b718cd4d84f9ca7d2f441b3632a37dcfc819033f89f266a75d82464e7f1562f5364cd3953b4e2608dc76873913f92a73610ce3de862eca33e8cd1f45b9524dc7e7e1f69b4115d3ec45c619c27e4e7f0939fd9aa30a727dee338cd3f92710640922cd51cfc336834d7da24424a18e89390b47a8c2a4a18eabc4ab4e2e15e2849539d3c2a5022bd4234d0b3d1279e849aa4959697b2b8780858e9be7f0b26627e7f1f152bb1093aabc54c3dc61bc5b9530f06f4d92a214a947b4c4250238909479274d8e55752a2568c93681b4abe262843e9029f152286162f5338c8969bc465029f93a8df6b31552853615283142e52454e2dd662cc50ade1e0a130aac9b272afa9cfe234339ca43da73d1232d0911855653b351e11a2dc4891ed330d745ea7aa903aa6d020d6bd4889b23ca146ce55eeb1432e885558814f88eb954223693a073d4a9170734fc251a1fc469ccb712ab313d2c88bc65ca49c47b4eba2d50946aac4891a1224acb45aa36c284abe2609f939271954f51cb45591f445194fa35f6c1))
(br 132
(br 125
(k 8 12 0xdf081b7d1e1366d3faac1cc81c649b47866a6cfea30fe3348553894a4b3f8188faac234fea76f86fc649b19a7f2163f8b12059b5551a0c37d3640c29a735f94d3fc9c17d4393b7d56085aabdc8988d91b7d4e49c5348f859f429936bd51a4437c37e4a3e9feba1bf191223f8bf3991951c9c26dee1fc3d9ce4e48c4da9f27083b193f60c65be6da684dbdc29f2341e864d84a9033b8cb7c3fa461d5265983fd8ce651c9e5a0e38fa46f72470303048c944e74d3392312228d3448cd4a7272321fc739387591b7d1a9f09b5f94d4f891a869f2acfe13f5d2f6062327d2164d8858caf546e5)
(br 131
(k 9 15 0x1f497bb576630fe24cd325a1db1907a3acb69a7f5d843aecd359a5411a7709511251a691934d432635138e2e50ca497198a34811317694396a56767f1da24c3ea5ae33f871cc441ced1a50da6875d834c9d8a27347c3ce50e60a26d3fa0d6ea51d6698a5234fe044907433fb7cd38e8224fe42bacd37294b11a49bac3090ad308ed0cc646b7d222948e922811da8c889286e33f9a68723e57496a049dd2521a1877244319c69093b38cb27f98a3576a72066f83ed351d4b5762c4b514471c7ca69dae90bb7193f3fca6498cd25290c0c4b5fedf41d0cfe48443eba6690f3989348ce350d77311c637e872d469033ac819d647e1e732529d9d62449dba42891a146827d399fd6e1438ec0c2767d50cfedf0df40cfe39b34279d61d48d0ea30a56628f9662775f0a275514fabb8ca7c478e9338cd2f4ed141a1c74fe24292a3e94a7c8fa425b5319487392d1c1da7398a4ae57594d4b41469a1ee5249423ce72d3a903244855ed1c5057ae50e642a071d698a19fc94a3e9123e90a5a929252887b94896c65253ad1c8188ca82852444f8ea7fa1c75be9b)
(k 9 16 0x7293f2712341b7caf1173d89591aec5dbfc4d93e2831d448bd9188d06d8ea7d830308d608e552848cd448a4a15e539361074f55cd6aa14ed32dcfa1367521e48cd51b5d1228790f6fcb411a771fd56578e5538e54daf5d623c952629b029e8e7f75a0614a7f6fa0c20495b0aba27719aa83fc6447ade822acb39ac3c2c475a4f313f8952c48157b945854f29e8f578328afa7b0453d1eeb16e3f91e89558318eb16e6d226aadf5390337d369176c4c8d8bf938af28ca58e8519774d8f8a19fc49d365fabc93a8c5faee620da5ed0c91afc505213fc4e0628c8ba3659abd2740c5997ebb14a59c4c27cab8793f48cfe48c93d34e60ee4d9ec8ea95471f136518a34183ac8d1b4f8579948d9467724e9b488bf5dcc5dae9091938939fe3a0fb3f07d5dcec28e9a2bcbb28eab2724f438c8a6aec6087f16b274ce9aa38f84f922af085d2cfa2464ea314b4fc3c968514451abb988a51764fcd44f8fa27d9a4a4cd5dc94504fa0fea528c9b27e864449fb064b1d8186709da6cce1ae869f136534ab488734fadc5069a5551d52982a32469d9210ce9b0fa40cdab74f8af0fa9fa38c18ea1f2513e4d88d1376d546ae49d462443f96a48d1a9fa187d29a890939b69a1b65a912228d5bcc5eee3)))
(br 118
(k 9 16 0x75896a6cb76f8913944c53699c755e24498a8d1b43c8d93153c9b518bf26d5f1d7790f2fc41a8c5997ebb176af091a4459aee8a2bcbb98c445d946524f28d8b32fc9b57c75d21fc4191e59aa499859ccc59cfceaa310e2ce1e2623dbbc3dafc8f0e654a72b32729b3a93372abc4aaee330b0fe478396867f24a8f7589aa3d8229424652eb10647b056e11a0e71d50b057e4445f9465dc95d3030394fea10989d48cb94fe9b2261cb193faac50d233fa7e4e252e51273a9cb0b0952a69e4c53627e67110ea4193e20429c7f9daa5ca2727507b2e8aa30a629f0b33790e9da62e59988123e37936750de58a7e4f19518ab0659ca8c72c2c1fca9559392a54647d5d48d3626d3f117b91313e28c4fb05cb2514f519365f9234fc4606fb0732d53647448d5283538a926c955992323b434f8a9244a10e550883549fc1431d54883262916fa9c20e522f90e47c989d4870b1cf5427495798a3f2939a7e361114a5528325a91394136792a473959294b52272adc948a9959cab3096c44ea0f23f87554a0c54a4cb394a7dd64a447d523fa0c94896aa5198f843cf52d4a4fe7323a57450aa6529315223429a443c9ca8f398528e5509cc398b6a941adc25a94a3c21e7e96c7c8ca3a4ae5a16c6794a4d52b38785b8b726dcb25048a856e4d87f0fb4527ea1bac91a6d3f291513f8a950d3e29494a7c1d4633fa856e0fe7919c286a2a0b95371d81925464287110593fcc54e8d252969d221c96a354e91262232969fc96a1d524648c943969fd6221d66950a92f91b399d625aa93a8a99488ca9446e5217e5aa943a4c8c8a8a62b8c749ba8a98a5a4b531afc44ea40d0e2867f46410e3d97e86a994a7d7707)
(br 136
(k 9 16 0x47523304495365fa46e9136699d660c4c92a3a3e982e3176818d323646d3310e3ace55e16a9b6984388f26ceaaf6fcc46fb062626ca1a9c87a4e9992743c87a1eba29cb596cc5d22ec1465da9e5a23453a1d5f310fa51b05c6ff10392892abc9f29e46234cd5c427cfa469135d091538b750d3e29d366d09f20d4ea99889523a91234ab23a2dcfaa360bdc2bc2cc898ea8d6a1f434d36518c14fad42a63628e7ea77fbbc34c75cfeba4fd9a043919949f6060f23eca5d69f12a5393e0fa5aa7ca76689f29d1abba284d9525396aeb05aca5d61f43ead6069f0e23e8b54991a0fb632cc53d0dd62a421cfa9f81aec11ab51f53e1669527cb5948d3152b30fa47c7f5aa7d0f0f9e8df0b537d3e4d9d434e7a27e1e81a1e3a166b50929ccb54d94e45cb510648a9d52d31662d5362d53e2454eeb091966a1a7d6a204912868d53aec2566244d1e59b7e5b071356fa067b81c6f758d461fcef4fd14fa37d0314e559231bec14fd151a09120e7edf122f70df3de62ab07b9ca8d9a0e353936287314fbdc45d231524e59b3f3d81534f3ace49f599191df4f60a8c4d95226d2a53c9b368ab4688f1568d2629b9c84aacca71669b262ab95851967374aca78ab9594f8cccd234fb7e5afb)
(k 9 13 0x2868f8fa50cfc4f943234c4559254f87d10a3ec7542c10a78da1e3055e698d3294c1908a5156c10c1558c15fc660713176294a116a9b6987d136b50a18bd445b87f21d3e2d5374181849aecd327a494a7a6a2e5ebae422774145d25063a083ea7c3fa9e7610a69a9e2f3d22f2d11e2a2a19285bd045fa849f3ec0e33070859989f938a381827d8227c9b3fc9c1cd82a396903262a35ebec43e9a4cc9f89b27e9a6d2e23bce39f87d176531fe9a7b27aa6a95fe5752381854a7a9f13f030ea2d656d301e69a969ccd3a7c3c07da0a1d4a2a47d4f94ebb83826cfe45d464fc9c38d3e4d89b3689f26e4616e4d9a66d1f54b039285189157c5c1bd461f55f3314611b98a7eada1c3bd273ed368211e284f6af28e662ec5d9473f1431b0e336abd4eff0a92854e2a41fe82b787896952a75d89b1f450c5c2465a908a921542a769c1e3ae9)))))))
(br 95
(br 118
(br 93
(k 8 14 0x8d12b230f7190c186a330f12a14360a35561431172f288873da354f13095589412c626f512a22a7a893b061a8d558f523491983274fc0c3066e9394d5886d13749cc612d989b62eb14ac2c3c93b32839ac69d95f9398cfa1099899422e163fcb49688336c652a21c16a32c24418cb2da1a04525412474584a2a58c4588b10d272c8db1324f23988a8a4f23869510c629cec869b48b92d426764b50e8ba1a354e25a5f21c408ea10eb512643cb4e32703a90f27a1a471910343a353f07)
(br 87
(k 6 10 0x1234c515474989828bce49182867f1d89bd446440c4dcb09127509261263dd2ca3b7c49ce44d92626c933dc9c8890249c54eb0b2268c8874687b305de48c43a4e170f)
(k 9 15 0x711f621c49b960ea111519c877da0e9f0f62358612740d348711a21d2938c1ce60ef4990f0750c3c0f272c1d3648c43a6f1528a8ea224387194c1d3f0310787841c1d4e0751b50f0b40c1ee568e911545314b4eb074db7c3ed1a086a34ce205cafb09372c1d364341d52643c1d423ec43c1d3e23449c21c7b2ae4f3333a7ca187819c9cc3e1a8d0859e52624c92a528ea1cb62dc5050ee539a848e883c7449a8294b94f249c72c1ce621c8d33a6c9b96e21e4e21d1a4a5f649ca0a1c1cd432983a7e060731e449e726d86a348385b90f131394091b0d2568ec1cda23a96c2c2de3b0323b073c881a1a8920e2275586a34ce9b04a61a8787a85bec112d83858c1d260cb0750829a3eec66344a9c30cda9b254ce444c111541d029b24642d0d3d8438390760a84ea12a5387521d3654c3a8c74344d2350c1c9892a58c948ea714d87149963125286631343bedca1367545539246f5227090874d9430b106424439023aa6e3b076f84d9638a846aae7f3920e55923079a586da0c1d36043a5879a0875a8c1d431d09b24aa19189b8a89b15192a844a9255093643d060ee581895113449152471113986b051aab0ea9fa26918936081d65a28287729cc93941899199da4e0ea1879fc85a0e27cc213f078488bbed0b9c8ab11d839f6a71f69f8a84dceb0b1421f686a6cce2dd153a90d4fbbc3a9cb179980c1a3c355650c5c8ec4c1d4a3a1d3650c2c4a4a741896a826d1d4368faa78ec1dbe4753f0ee08d86b049f5bcbc44d823d64627ce58acdc22733559431724a918a124e52126504ff25728a1a8421cfe9b8ec1e0607b8ca542327d94883b0cea464ef2350e9f0c1868877d88d464ef2de26ab22644e46435136088d3bc56d61396271983a861e8b)))
(br 122
(br 131
(k 8 13 0x11f4197a4709142538db2905d48da624ca79388b424fb45ce72d246939059e86991f719692737d0394c349687f24c494fe45a844350a1fd0d48a9e3624491a530929639c844b522a70731d65a30e42a16983f922a129c96a1a9b6fd1c21448a42d324b271414594161c0c8f886545210e7414b4fedf4d88b21a8524686a454e48c731223f83d399d445ca74897453a0630ca78d916236c329da68550c748ea4a9088e86da0c0cdf8f8d3538df34c2163a34e7b1b0469cc7f9e951085a0a7ad38ec0d43010849f673938fb1438e9268b81a7c2ea1a12593cf50d216424df45cff2d4a8a19c48d4f86993e912354ebb)
(k 9 16 0x15e5dab64abfc99c2c8e94f85a0226b0d6f84690aa1176a77fc6c29d760cefb425a6424c329e3625457a1ca7998fb6fc7c48a021ce36123335791b0af80ccdbe266af13346a9d7717069a850a4a8952683ca4453aed1a29c3aa6c9f0a64f9369136c9c27ca13a89b2850a08142a6c9f0bb96a549a24f0515e47d132132715f174891342c4ac5d772d13e2bd4224f0545cdf488a142c74ba3ec318a143c4c93c2c5d85dc24a73ee4f0511657880a85be5dc5d1a10b3a8d344d0e50d138ba44273197d939272245019ad749c9396fc762622e1646421e6b5d1226586fa048f1d81a6c8d92f08742c762674889a2e918f889a2e917da9c7d82888b43cd48fd751d81a7cdb3f11706fa45564f943031018b8952064f059e89ca4e5dc2c49d231796881116a11052acba3aa44538d322d42858e8851272ed2a7494eb10af34cea4fa8499962848a19747594a461a27c710e64293ea1105a4a722061249d17a0a443993745e06284a742c051a22c4d93e810fe45a84868af1de5baaca71de1cd6e9f2ea44508bb26aa6c268214e84cd6028d288869360ff0d50a1458a542ed0a102854d93e176b14052a4d20a8b8d316e91508bb4f8bb4a97493a2e6f8829179aa1a91508af49d3622682ce50124280aed4e8d3d886c854123684c043bd021be832ec5dc051aa708fd36029508ca5a7540881a0893c4c9bc0e4214e40e6f5525e3d8cf1f80a6c7d90d77a065da7c45e122ba5126653c760242d1340caea3a519c85bc2c8b96f2d2070d9490944d0345e8226b014e486ca4898df84a074155a44db23))
(br 119
(br 128
(k 8 15 0x11d38c4563b230e63f86b24ce3085a6a1a8ea84ab4583f9c65350d474e6a18b8719fc4695523ae336a2ca7a7621c7b719268553c6c8d87f919c61cd4210e937d89316f2338c53e469f21aa145c3c49821e6b0f42c43c6dc607ba39de4646c52d968dc8e2e38c455024551b2353abc4a883a2cfb4d9073ec438f7175088d1b449c6c4288bd151b1553b4c4987334c39b050e085468f7170f687458670ce2356e439cc3a8b79d86d4550e8b4f88c8518aa347fa328ea2a872328a8898ea1ab726eabb4d3622e4388742b4c1fe43c551a21c6336a2d4e32c29d171cd1a11a5ea1a913050e5314e670ce2850e8b8a1539ed5f3311743d150b7559431b1074d9435339839a1c468f62850eaf10e31a9c4f6328aa1a8ea6e66df)
(br 134
(k 9 14 0xbd6fabc3eda65bd47899310d2288691451ac199a6c429154c51a13b98c4c40b4d12a711b129a7cccf61cc93286631f7134ce621be99a6e2a16a142fb1f4b53fc9c99a622f47b9189b8aabc558919cc99a467b5088aa63334db7e8e7510a48d124c50749890b7c91c9c3d9219186f9d663334d8838f6d327242c6c91c9c98a473350c7460a4629d178a885b045bc8c918e7171265564689a9e360fe57c5c2aec643bec438932da9e4e1824d9cc4be464be2a285828b087368f6918538a87b21d82af99843bec57c5ca70af8b94f1b0873592621d4f2725e24c870ce93aae6f1ee620de9b60ccda622c46a528989b3c8ab24689a4ec1aa94c919334e499ca58246c93c8d5644d334d9cdbe9113b99843a0eb50c1999f61d45121cc15ac9ce62476f246a724c4be468a93b4a48760ccd169f1168b8609ee662668987322e4660abd2a4c55314745c4c3f9161ac7f6fc8d564c43dccc252c128f313dc4c439163ed174ccf6d3246838951fd333d9cd4222c244c1358f62d8439851545ccc1ad167d9074c56a2de66734f8939ec55e261ee53310fb4ce531541d270f)
(k 8 14 0x1b4126afa6c2c34d3653891a52734fc1c458a126c8b4288b0f6af7f87f2151710a8b1239385d69a9e0f1d21e25afb9f88da4f4338c5893648b4c3e8a74692a5043e97b552348b92a5ecb5227b27e8d9a689988af37cfb9183e9be912ac4687dce43396f2b96a6c9f6086f8df96cac2d4a79389b29da626dbf1d13f0f83c443e97a22c3aa3ab515398b7d360fa7322c39926b54f8df286b1a2650e3a8b34d4e1be8b8b549abc5781d56e8b999316fa6e160ce22739475a69b1131233345a9c29d1a26c938e8933a89e97b391e51348abc2923a90f3345a7dfe2f40e69193a1e0e6916faac4ae4e4c5394386d27295860a82989468e8d2f4ce9b1025351a95851d3989a2d22a710e1834d9392787a7df715)))
(br 116
(br 131
(k 8 11 0x8ec242eccb2d0fa4750b410b55d839c7c930fa5aaee4e1ccc322d6e40c84a3681879939cc8193f8a9268b46a7c20d273f91d087a19fc8d2a6b191da1cfd162349fa528512f45dca8ea2c8da1252e5a2526f21a8793a45a648c4f90a4087148d0c4bd234581f46d45d0d0ed35da9c4f50d818b713e49c9ce640c39527430e649a041f7277298cfe1ca2163b4321e80a348ec2d1649d010871caa793c34458fea5891938c32b68b3987b1d48da1e93a1d0b1d69a8421642235018aa3a3ec9dc24b5043c263a41523729fe4e234bd1865acf448ec672c36062447510a3ac744a48742849e86c33ac344b4ea4383acbe9a49e0a8d0ea918871d63a4c51d949b5a69b)
(k 9 14 0xbb2727db4c4754e4cd5e5dbfc7f94e69872a02235233334d5f170672451a2be161225313ebb7f84d922d30da7f7dc9c234d324d5e2dd3e1343eda63f9d4699f48d50c3c8789b16aa185893a734329c4291638cfea18b84fc3c29ed35095f178084db4c8729d1711a69c9df634c9f09ca6a8d10246b4e2ea726c26e0243d2784bec94a4a2368fcd5254fc0cdb3f05393e512e853b4c9b36869c5c6995e3d21634cab2be2e4f21e8b9cd1a43caaa1e91061368fa4e51a8b07b48893d6c48a026d46abc42cfa49d0b48aedfe22c2353653a2ed311a859a70f0514689b3f827ca34d21d23277dcc44d89f26c8549cbb8888d21eb726c8ba9cab48887a4e7f1398ba1e8b508850ab27cb7879cc4888d53936509fc85842a9c2151aa18b842a350b13eb787a2c3f9174594e4db4c4faee024e5331054f89b414ff277d90d2124349ed7d35212b745a3416f3d434fe45c9aa350d45a848491f5ea1a22d6e4f64e9b09b4d537212b749e1a234b749e7a9f81c8c49caf27cfa1f48d21229e2e81b090f8882455653c5c8783f95e4d4b745aac5789ba2caf34e7ea78ba36021432030946aac3683c9b47d5b8c34251a9f08b5b897c263e9b81848c9cd31024d0698ff274d9274f9b4539274f9f46988b29e2e8789f93a35f715))
(br 114
(br 125
(k 8 11 0x23226d35137157fccc8b90a21c98c5d073989f454509fe6a0ce8390e9f21aa18cc3c4d91517b3f438ab8b9254351983c0c244c1131224cec34f88549833a6c2d8ce9f27e83a1e0641c83ac425e93a6aac1232f19ce29f0bd3893320a86c8e9a9b0e2873989b10d3aa4c3d9376320e1ed4e5b0c3539051b5367112230ce3538712053643542873fc9c0f6bd43493c547fc1d261ec5e99c5363e19c878abfc8aa62425151230da6c9c98a5a49e0b074d883cb445c3ea1e6245cff83c35422447d10e9f9b44be1a892871522e82c1d4ed3)
(k 9 14 0x99a2e4da1443d1b48eaa47a545ba261ec8b87a0e1cc9da26398fe204871eda6858ba848787f8b93e4c54e5d24629e2e9a93629da66d21e4d8a1117330754f9430f5b82dd424dc8c2254e1ed431769c3442823e1e8dadd2222a69a455e0fe891163fa154e34c69cdc48da7074daf48a915719098391d424459c7155792116253c5427ca18795e5db8c578af5098e6a1769f176930935798d0717623ac11271557b8e4e454989823062b1326260a2b0d115999430f6454eb338682047599c5626af4d82863b31087459871512249d214d933508b126cb5286620f29b8ac344a81ee9b1f48443a6f154d84362e7b50c044988b24f0924eb54d87d45c4590e49ad5430769bfc26d7a2449b2329f8e9051b48caf51d20a8c9198ea7c47e0a47d518e93d474bd8c93545e033f44850c944d93e5051d50c6426eab27c8ba867a2dc9b5ec0426eae5ba4e1375713630d6e9134e6f0d9182268f8096245c86add22ab2868c9371c68fa1a915ba7c504c38f848b0c5ea1a8b9ba6e2a49c939418ca1c39adc24f0d3088bc64b745aac53d2724f1d8c9272de1a9f0369054a61b374589321d6a9b60925424a124e9f27a2a33b8697b230438878ccf54317087504b70fa5a922714f8a8c94546770910eb517a43d0536075a8c94438b89d632b51263f87d318b50867d43d041cea31750c760f03))
(k 9 13 0x8b10e26283a1e1aa1046a122468d8688d8a9330cf238c9ce8e4250d2825ec65111222442cc051146c550e0e69103fa467348c2450833c8d220fe9160c364eab20e8492b40480a53478a89142501a6843c649ac2483c44959392461628e6728f012466b154682062a7522267969311313a8c112f9999d23270fe458ce26233cce8e4ce0287256a3c1e1a9b1024451a20488a3433a165621a8b44d2221a46c4e02a71162327d5d9434640f6bb8cc269a2122861e8b10b49d22af088a354e11b094653ebb988458fa468bb176912869384abd824e4cb23a9ca4ca1a32205392455e263270fb190f6534ce97a3576a723281843d0d194582890e8d25f195da7e2a454455ff330918bc0c5352229e2b2708ba2e6260843a7c3390e19e4eab8492727e2b0f7d8912169522a48eaa26e8b98a348c9173f8bb26e4c62e4c48191e5e8b10efb469035baac1b48e7d90326e43a2c21d1684aed1a5ba7c8d96e22a8d9a8ff27f1b08d5d91b42c8eaa2367f26abb2443f88da5f154594b4555e45c3da5e8dd7cb5aae97cd5768d9885e91a8b7da9c4588d4fd1b2163f88546c3cf62ba8d08d4396f333ec3f8e647442a35171760a8602e3))))))
(br 105
(br 119
(br 83
(k 8 14 0x43486962850f52e844cbc44cec44c5e1a8122a4ed178695f2633b27b1788a3445410a599ea5b07889eb2b08b2154a215420db317b92310a47942b38688745c5490b510fe5490aa12ba429524c62a8b83c7425a1d73d4750a11b3d47552f725a45c1e22225233ac47543077a896a364ecb1944ab93c8c43a2491a2e1c46d0e236ced29aa93b0bb2911b179cbac9691650d430786a4411731119224fa46c9e2a284f508d5488d1b517211414c4924bc5150e514974345c560ef31024394d0da879986d06d8ea1c819f87d2346d044c5d0e46ccc21cfa46c86ba08943843a24fe1567f1bc8748974a2921439f490a36245562774d409b446d073f9163695d41c909b47a8da5840922435125d0fb44a36722772341c46d0eb306d9d91d46d5620f1d16636c6d0f3f428851264c50e7d1173f91621c850a2af20e8ba2a362b01)
(br 87
(k 7 12 0x204509ec7aa32464f68f2022f62a4661a9314223cda47450c35015990f232758aa1c8ea2221ca6a7b331cca7a674b24648e4287d76020f519093a1e3b4f8688724e2a7d03ec05662cd4243421c7380952534682f6730127a4e4ef0d13d8094386c8c9e83bd5c358a63bce61aeb48855e1e0533f83d3bbac50ace730d08d988da46440cf567014ac5c4983e8f34d927157f8a32348a9d69311a3aa6e1ab5)
(br 71
(k 7 12 0x2948988995e1e7baac7a86728dfe80a0e8788ea1f11405ee14a3ccf7559346d4583de223ce2aa33ed047fa0228c9b869130758abfe8e26c8e8bd1d62aff9b82949b8e814d46758abfd0f4388e939475370d405ef3322286a323fc7fcdc464ea878a91121a80a2417a671d68f19599373dd1926e4c5ef1108b03c94d023fe0275a3867404759bc544566e305317bc3536fb)
(k 9 14 0x3d50103aa6e2afb089a55664e5364043fd462d4fb4dc568e6711d4a5424052a2f48b0eab54dc1c2d50d9792f44491c05462825a9f7112467dc043ee5f0d4dbdc58c8aa325361a759ca3a0891d8a62fd35218085091a4f52244c34225470155886a02a30466727586a844ec8c9d45c475a7a770f86840cee029559c5c3d52245479a351621a88a3486a22755a92303ac851b8092323b2786d3c8895f534f37f84ad34f7454bd80d044347fc552622aff1fe8ec34eab5044c55fe0ff394761a1feb1c5521809632870d405ef175189521e8521a405ee899573ce1e8b10f4761ab522a7b850bad1d06b8dc3e1a09ba26622548da2ddca1d8c358fe7bd3e0317559dc898958788694cf344d1621f0d3cd6a1d286ced4b06b80c6d4322a4553180bce2e484a0c5445511a08ff4450d3cd6b272024068222aff4356b1b04e4a7157f87bc751580850ce493cd42034d29bfd1d86ccc2970d3f8ff999ee4043e88a9f60286d2c7f91d86886a253180ccca61393a9393fc550d3dc4f465226663f9ef01a1c5c88889869274ce324e4f3089464fb018abed464751323a79c9d3327640498c547bc36664e50d89901474f383a2c868ff41d0d8e91579ad4888938f698ce61a11a3ace498bcc9bc062afb4d894c1cf512d7d81ea5450a22232a18b9d61b3907d1d64e4d899c5c8cc9d4244dea26c5aa860f1d13141e2a2624a51760c352a2368ca0f0d50c3c8da66465f64643d07f429193e912a320ea18bc056687))))
(br 123
(br 128
(k 8 12 0x1072464ad8283adc8fa3a1413bc7c8fbec17512475828fae84191e5d1121dc9560c34bd9c90aa30ee2573f2568fa2492a12c147aac53e1a368249b67e20f0518236bfe4220e858e88ecfc8ec1c618df1f20e1be3f233f88e91a22d255ec1c4957a1bc8b86a248688fc352146b043eca6a826f8fa424cd3b22ca59be3a21c6f929b51e9b1220ff5d3e9211fc3fce51a1f48d9188ba4681061514919fcfa46d748282ad362f0d4486115d514fa46a2c4390223e8ea463d14348d3f21cfa61ae9fe0e23b3f091d05434ec1e91b3f3fd74299564592523f3148cff4b36895a3f070be36c8c8fa2e918da17c2ae8221eaa6d8ecfd0aa7)
(k 9 14 0x835b91d47a949892d122bd0e31d3f848af42457a96ca4f3125a5c751e9b25626249c90cbcfa47d35257991f14130887a5a3e3aa717a30c54a9e7a11ea98785b91ea91224fc8f43a9c9891e9b8ec4420c8b5b91d22d254792123a7f11d45a4a8f4d91f4852510ab713d2363e23642f30912151e18481484fb1d53c14215275192b06f21cda5eca5361b41b652914ad4e18244a8c44a0ea711a5e836a733f96a6e22234bd28246d344ad3653c1cc182bec23c53d22a7298ee12f48a9c47a8e5625e47a353612b47aac23e56a711e9b36841547392b20a34911e23e0b39b8a4447dfe29e2f511222367311122519365591a43d6b3144895adc9387725672a30ee4ed09084a14b248d3d1eab23e16a85245399782891b093ec6f4783694f42c750e9b6089b2dc20b2b518ff105959bd360df1f55a3c47c37c9d22204891fc94a448fa0a8ba341be0a2865253e2e859c92145c1b5222c50b2995a9dd607d30d6ea125e9585365e4790f4b8ea6c9792f959694141226d31a0a43d2e3aa783c34509f6206849f6494fb839fd3641d1e2430542c47ca775c36721430d0ba36c941427f23e0f2112936a731f41841442c25d652a8cab08f928a384adca6a528488111aa92160a2161aa795829cdb071f683cb4a08fb2aca72e94146c1423ea72ae8229d1a08f4d86d53d2c559cc6196c2428882a52a783806f93a9e730508f5596e1b49c9754f2975c352229c53c8c8fa1623dfea50a0a3d4a2828f4d89110248c7c4895242828d4541a5a3d4e30c1fc855bca43f85d2167e871867550c1e3af5))
(br 91
(k 9 14 0x23e3a4650910e4751f41528929418bc750d50c1c519225083ea861e11541a8c27e7d8fa848a82f9f67ea78b89120a7d27a8515d3ea860f011222465e51e1e2a4a72442454f2708f55835d05530f82859a8c428a79bd22a714e7289489137a9e57170b323d5650c3e1a2841d4a747cac4784251f29529430f22250c8f29e0a11ea786a444250d488a929d1656c7f42c4ad4f0547b960eeb1ca48a564ae5e4ae1e07559c5c8b23c3891f22d4e1d74121e95c45528d22629e4612b579dc8f226226ad9be4ea775a460a0e69ca4439a3515039a344891b312f88fa84f65983ea8c1fd4e8d8ac5c22a8d5587b2cd430f8085093d52a0c7725e454a59ba3e8f81823c830f31d236123951d3e9fc8a915728b18ea2c2827f90a1a8e896a443964286a5a2972d8e9fe2e4748f91e9161a8444c8ed2d1e5090146846c048ba5ee545882cfc2535d2ecb48494f2928ba7f63969d74b0a5ab71d37c9d22a70ea9588b879172362a1223acb4a0aba8ba3622222a0a360a0759fa1e37a1c96a2e1754e9114e8f22e3aa983ba42be26424429bd660949be1a436269153859c2d0314eb08a70a28da087323c7f50836912a748c4e5e2a4a123aa525a29e4f5b15d84c8c478de23d8606d4898d4f3f152295862e34d84c2c848a561c0e3e1d51d1745063a94b0c4a50628296a2e3aa510e4590623e564880ea8720d42c322e3aa910a4852b153290c25490b1d4185d2348b216024752923a8f25a94a3ae90a25060a94817d27ae9746d31c7c4283698e4f0d48a9e0ef5)
(br 83
(br 131
(k 9 16 0x1052841b48b9754796a0a4b497c9e1a910a0a225122693c15024a54a50d2725b3f25a86ca50543aec2354d07fa7cf62e8294d4f6470101b682a53f89321c6d54905428499234348cbe06d84d3d160fa309fc912a43f8be93a15431d094a0a859582967fa09b4a8916810daa92143f95242a863a50448e9a2a26d174c72d4142e9294be1a9310d8ea1c18e1286a0a8d488409225d24690a348ea826d23a82a16021d247a1a870fe74a3ea523e82a3576f52128a86d1425d94a0a4a5052530d25217e0ab5106a995888a1b170da24cba4b61b291170548bac1b69a4b42ed0442a850e49d1324efb1154590d121454fa2ea1ae931d7c22a8b3690d49df74d9785f10d8cd44a8a44a10fe3ee5e8b08545ac43f8284513e9f72f25a909fd16a513f1fcfa1fc89cfdd208398cfdf6878b9274b4931225d9364395f50c47d3c5492242cfd265f22e0ae51312ba91a534384848a6c4890a930a687939234c42688d20a9131c9c3a53193d3cde53c3e9154851aa793c4091a50c8d90a2a5f14a17d0246a6c3e87d278854844296b15287272fa4c11b27489264d9be5e214449414c51b150a52353631c9c2ed1b218f885131a6a4a0811be5f4f8ec2454c842fa4a45c551ef3)
(k 8 12 0x48d1af50b58a9eaf31234545862b0574833a5f2315da0a028910a23ca140acc9c91d42976a57a82aeaa914452925225291848832529186bd5d61b48d0da4488558905409154654ae529a5291a14b2d41922f57d8a68893e9411c51b151274488128290a362b050da468aea048d9185da3662047cecda810af90a362b0179c7c8a96612995c34a390d4b4ab516af130b8a469e1234f4ae1a24445a048d89c15d62446d2ba91a7e8a9f453d3d9fa149c87f216460da539f93d14e2a8d22a4344087f439f512434a0d34dae5808a553c2169e57846c7c46abcc647c53d1aaf5dc05e6046d162af307f5890e4667e8a896c654a4c54d25f0d44b95f717))
(br 87
(k 8 13 0x1dc5aa6c4d88b9ee628ac4c1f4f62457a2548f0915e9233ed75158792107726cf71f1363ec55fe11391a629fa4436a562f01026cce3dd768e51e1e8b87751c19d2a48c5e0a0779ca130f0849de3e2d66eff055dca959843bce52a13daba9aa5a727748c5e1aeb22a4d9158b921454454c28f26e3ef30eb244d61ec7d07ba3c251e414a3bac82bcd361e731454eb3b913454b308d4d89b84bce4e1ec951d64890f1327a958f3299053ccfa4ae128f0f398a2a414f320b39455d6770874aace1e0eb488a7bad2a6b09108d80a56622362a47c96a049c8f6912568d759dc2572d21d2ab38bba412a3cd1a778f8ff44e4e2cc87167270f6498811ec8f9d51e2cd0e619989508759c9e4a26c4054740a540db4130976910779187775a3426e4659c9e12f5)
(k 9 13 0xe923af5394f31e60daf330916a90912161a4351d7488ea2c8ea15eaa12127a90521dca75875c9410e4d96bed524248ebd447682e91f618682e552acc495099588d4b446cf43ac7495c35d24b52120a3acac9140422cc396a071d7a8459d4bd40c7dc15ca45447c5736c948abec2f68e8b17a4688d5bcae235270979a6c262359eaa5899313d4504fa98b944c5ca83262a98387d434f526296886bd64e1e7278c8b094c894662afb5185ac55091338ea4241e2b01036cc5378691d4b4a5c848490d5ac9e0e1023c8da8b06d1a662b589b949988ea950745bd486a5a4b6322ab4d41d31395191074c5cb0d939414c48d202a092d43502e58abed360a27db948ca422154d8ebd48388b7aaa4838a541deaa123e47c8fa6f157282066f150c39bbae1a2321863aa57a91f4642268e9bc55f6a307ad5e6639472c34729e707848751b43686d9b95c268db070f38391d7aa948aa6e8391341dcabd4593914b1d4050722a4148ea5a7589a1ae561880a7284c7d114650d272435cb2d0ce3890e8387110e9ba05cb157da6d1eff))))))
(br 125
(br 111
(br 83
(k 9 16 0x25b2919a2048396c4c5352311641cfd1a2468d20d9a535291026d102b396c644fa5608d4fd14988bd91d55ee1199fa468d336720873697a8316a4650681083aa8838c92b91a0e8d96c444183e91a83458831847f19d6a2ac7d10e55b3491a35222cc4d52938822ca28d33682334bd98a0c5591a91a3840cb448b348887f22d3b409228d9c88d111469314456a8ccfc889224a5114c56a6711a409472d9588d16a4899c468ca4ee328b79c542148c8812965e8b7984090e1b45d31d752212f10f2779a1418cda915586d3352d246899fe7f12289a573512b47d253699a9b26a11731504da5e85d22d03194189f2561c481919231c66a247554ae22830f54664625e95a468142bcc9aa0e8a95d20f4d91a451b0911a2349b109919668528e5622c7f49c3facd3e4b5290ff839ea445314dcdc4dc4c96889546132311a8c838a148d9a8bd18dfe445314dcad0628431a663d48991aac3d64683a35230d09fa366a1f4cd0ab1fe6a8d8a94323eef235123bc9fa2a8d958798ca215571510a47d074d10b0d156cd1139f823a1a8522e2a8d4d9152773f08111345cd62a8d0ff2129fcecdb4d14d36b363301)
(br 79
(k 9 14 0x4442533f368b341e8b1916a4a53b277493cc5420e7f848ef8887116a3cc9cef8a84a5364ac93a6e6b0920e26def1114184bd43f88b1fca21c49b276939fcf209b9fcc56b1536d744a448c8c1acf327849273be2a22c7319c87030a0d16399293fc1c3587f598e651c9e32253274049a9361e49b1562ccf27f93c2416b872ad3641c1e6c3273fc54598e658d2333883439234550f4fe0e123848b3b19fcc193c64db4d079c9c60a6a20e83a0c8e1222484a4f23123a6a4ec141e32157234d6222c32310128cd499a1c206674d9fe406773741c0ff418c89109ac1b0c9c489334ae026093388db62a8d10e4ccf65992383841e47434d45998243a0f192464a52339855a527f5983788e9551c9e120ff4ed024d10258925a0a626d102a09828d8a9331469996737136f71233fc1e232d13693909918951e4489b66a26c4c5373741cf7039a366b27262849ee93883c2484c9e462366a26d1510651c65277fd34a21314d8a393a2493acc98909a88a89e55593c8c4da0e7ba9f1128628e32545439b8a39383fa0e0eff3a82ca132322a59cd4399334d99c48dea4d69e4cd3737222f726628d332ce6a4549191c9d5624e7b45493a66ff4450e22260a6c167073c96a3081fe0e8ccc484d3d27289f441cc11e8ef28835d3cf541cf20a2299d5369107f22c9b8393349d073d8939fd6653d2760a86530d)
(k 9 17 0x1011bc86a2a3ccbd19a5ea1a758c852a770106584a32868818a9d4fe9b95c0f69ca861a8aa1222a75057869638a85784a448489b8abccdf270379f43a9072d2f612808bd88a1af721684a2249e1a20c869d6324044fcbe43536752444fe1626ca98fa0cf6212cd26299a4f0d44841c25015289b4c53923247c98903474da0c910818c89b66bcc1de8166a1b018aa1c479360a38c9e4232953a9fd372b90f1d48fbcc21a0cb3b84a549b3a9fe4e2a49b1474d9528f1293a9294ee1e7f83884a02a5127319de548204cb3b0eb273fa5499933a390152a6cceb312986a224ee2a37886a2a8d21aef1163050a43471234f236c641319a99489848898a88986891c250d7a9031639a92386a0c869d6327f21a8a94f2073b888912c6ef37cdcae224425e68502bd8cc18aa1215c3c9833386a445988d26cea454a1a470d489fe4e0ff01123469361fe4f091363f81bc7f48b06530d1334d89b23e7e1fe464351243583117b888a2a8d1634ed5242515469945487358d3b46cac1223891b4784a1af511e4eca94a89faa27126a9fc0486b051b192024b62219b5f4d62a4ce1a26a81c048fc24818cd59a6260c64234cd798989b4809228d3366b1522a60a630da390142460c3443583117ba6c3050a4a9152467121286b051a09ba6c251543523273380ca4dcd63f010da535131921e9383348da3c9de61b430a96530909194c348f9459990320c92a267e47d330a999bde63110a3a36663ce4e4b4cd08e49ec28d3288d44939262f328f014d93150446bcc2366b018cc550eab)))
(br 83
(br 123
(k 8 14 0x84a02729944450d46a6c8488d88b8c2028d3290d18619e6627e87114d90925ea1c45c612b94c24a1846b8e027ac5ca18a1cb537119f9b47a85e8ca7190b551c64dce6224ac3d51a1fc9fa188193ce60a0379b50a2359b5509fa1cae122048d1840be8da6a14468854db3603231ea48c66851a6931515de46c5e022731719b2320325067a0c9e0a554a6d4480a0b250bd66c8c4fc9e1208d4188d4f892a46989fc8580d74bd125549319cbb622494244c651c9c80a2e959510a29193d3445ed25a87f46cc61a891ea28a10a8da6c5e024bc4050b4307f4fc9e12a52123b652889298689396c94a46939fc8691620cfe11a36c469620c4c65b115483896c16ce29393dc53e1298696a429529321282a1a5498ca18854d95283958a925f0d415cb07)
(k 9 15 0x9b2ac4d956430f64d9562d8871311941cf54687ad8d126330c2a30d44acc8ca2a84b8c1bd367a8c311576a1aab44915718b698e0e911362d95626c5b618f541d669f2328389b13176a262620a8911265618a6c25190814d92244c55c620b0759b94448612a66215331888e31e6698a844c34a29e63cd1232c544f93b3360279c65de45491912910ca8c81fe2a8cd8dc7391c7011ea8ba224e4a1c062a27d0120e32ff1097188948919424718289b507154fc1c88832a462a8c848d9b1980bbe7e8b07fb183fc55ca11e812465a0a943a0c54a4501087989c6495014c51217c408fa42a1e32e59f84890a22aed3351335105456563b5127aaa421d06798b30ca31a2a9893b9988121450902651f67e8772c6448d15408329ed0a44a6e3e4648c90d99cc4809ea88844a0c40c06333f101394fe8cc55fe21d191294c5368cc342232b409232d25a2567d3367e2056a21cff22e43b34cb157781ec1da513dad51216a894099c0ceef1be321be2a1db19a883e90a5ad3612f3109454ca4352321b1537a464ea3))
(br 79
(br 123
(k 9 15 0x2829b4a50f1365064e548438e67f2069b2a4b1c9e530713f948504fe54c9426e061fe4e4b5532983bd4234a6a6e3e13b779374d91c041f48929a506ba819b497a47433f87a9134d1032d0b5a6891969c4299fe4e09a51102a51230a23cca64a49447e96aeca52304f618e6338b529c9e9a4bd4310761a4727969b5364b444a0f4d3d496aba49e9b2346c24548a1a352229a912887d127a0a35122829ca35822828d14196aa4618e694c9e0f0524a609258387d25a50eba8d98843a549d90e6d0ab36a6c96bbcaf92d4395682a344c51a144daa9a089893113755a2bb4a1955918e32869b98a0f2d4889b234a91362a48d719b446b041e4833f9365c55d25e98a5a7340d1a4b496a355307b6c44a1a4e2d44bce6912522451e6d4d8144794164e911472b44927067af879246520798188d39db65e14c6711aab0a6234ce9193a6c468671cd3693cad8216c8b252a19067f25a8d12f13e963992981a6c29a9197a0a1fca1ac69194c9e0f0d)
(br 131
(k 8 14 0x4955d2332d12671aa40ae3fd8d06498368fb29718e379c541da46bcd260f272982f32ce3e10e389ea2d9ca9194c276b5b19cc4a5da7a9ca931054a6c6595232830572accff2724a21c88cec9d90f29ae92d06f426bb2939896c450d263154684ee9b4b4563224c4996c4996673126599fe4e11b15106619264a5c72d24a8888330c92bce8249d4f94bb5530f24a123494ff11464fa246f54551a25f4924751869254440ff4192a1dda2c67f22a792d4939375d04dd44f2545430d0fe285525151f9386d1c4134fe794dbb65303)
(k 9 16 0xe38c8e31124d8234a73771cce2a8b09fa1cfe54a8c47d0e10f190a39b90e26ccf0d0ff9b90e3fc9b137371368745c5666ef0893f8989128a9c66a24c7377861a5e1cb31455967f19640d1e8b1ce322d48d1159a91a89089305313fd153887345539599daa6c648c9525351ae333896c450d296818b58a8e340d1546cd4338f322516ef0b622a8d3b5164c53b4ac46a244c65a4551ae333aa66e1cc7f0a54551a19c8b7792511b15549670a194d3cfe53046c5525548b33fa243f88acb5524b479a6b1546b8c618e6718a50d671aa47f298a91c614c76ace8e7f3d88311a734788a9cca92668b79c650f0f14d396128aa1a829ea464f54988c9d460a83056192d2328a9f50d518a6ac6a30730b62fa8e9a79163545e62d69a671472d1613984da327f1663987d519e4519e65869a67b196196840934518feed23583150f60b7232992619cc1253150ba96a727b5987b0f7391832f39879304204de58c648951c35de0e67b26a79c24534c13dc3430460dae1a8489691b150f6369822056a3f8c146c26c2530a6bb4f65053b1db4d2cccf2b086a5b6b1674d948c329a7b768498feb397915234ed10260d35e719079a44792d879d554153460a34869e4ce1ac5340cb33fa261f27)))
(br 71
(k 8 13 0x2328b115799870f084cc4c18fa228c8295523fcb62e21a9b225198aa8c79a664050d10f1912b88a332d12b58e6e257379faae21d562f44061aff3cc554645c52a248991345aac9d83cc550d4489dc5e32b387bbc21aa1818498734ecff1919a46439d05da96aa56707085a95ea2a51214a215833314a47d2560c0c7aa0a22622a9256299ea4250d445034d90945d0d2b711448a69b4ed4441b69f0d60d44ef55848c2ca910d859532b26c8921642dea84a02a5222205da4ac9b86b0546f7)
(k 9 16 0x40d362a1ff15ab8a6cb458ceb392c7018ba8c32d1755889d1d3b135509354c52d4ac5d670f21a8c8b189138bb426cea48c35564348aa1a8c919b19d54613687c54338952845092b1926ceb0d59c9c22292a53510e70b1eaa949e0e21285a94809ea42501a69094151196898c2c98c45da24ec14c45acbe1a9b6190d11176a1b6320a20e1280a1b4d1829892d32a724194553dcb0b082d0672f551891234a512576a1a890b272c8c4490d94854a249fa6e4a4150d938ef2ba76a2476a6e476315149dc641509435274490512336c2497c35374d2464244c53644c368e224e38790d489c44894a25f474e54129254a4646f555bdc4b4134f59690543448c264e1e7278cd341fe2e8890b8ccfc8b9571232784854cb62286a33311ca548bd4353625b3923e98b94fe1e7278cc5546455331661e4e62ad222ade623286acccf270a6117157987f1e421aa13c9ecf3119222654a8792d54a6759c3c4d87f3287f3c886a22b345491969110eb190651fe88947989d67219a6548931798bd80c567e40498c34146620ca679c876995220ce3ca249b798651e60315022aedb0d1cea808ed79c66661391034d3a94d79c6414662195220cb3f1e5e7150a6c64890f29b0ce56e5b393a9230d93a8dde29472836cfc4acc4fe445074284352287c1d42106f50bd92a2496cc44b45b65292bb61f0754b0c20d3623e677184dc0c4da0e7e10f54c942a47e40d971f1ca4150d48c9d121df1743d094054aab1da868fa18d22549272a492a4e7f21aef29a1531176c7d1250441bb5093950152a8dee87)))))
(br 85
(br 119
(br 128
(k 8 13 0xf30f0a39b96f1b17a8e8892164648d1d36bdc9f9372dd5d4564638caec8dee26e933dc4996e48dee3dcdb418d8930f72988d4356f23262e387a2c3686311242acc2151546a1a10b4f3cd4336a2e362146d15d3f9162bb1d42c8deea71828a839a3458d1b15578579ac36a9c86a7a2f69a1b4bda09fe362953114aa32ba9cb8c16f3b4c69a9ec8dee2dc4593d53636658771bd6f230feb311665b8e1f171ee8d89aa2f5d10b3d474ca45c86c7d1d46d2223a8f95846d14429123cc762a1ef1f1ef170db1d1438b8af8fc54234b24a8959134d36c6e8228c515822362af310a14f3b36a3ab38c89dd8c4ecfe5bace1edf)
(k 9 15 0x2421e448cb4af938b38d896a45d6f51319696d4c5da2f491a62ed4b47589b3ae4646c2c8d723b1cf454ce3989827586f29c9eb7c4a85354bb647554889eb04eb282b1889519c73126223446d8e7a1b4ed1c68d873299be8daac8d3e4dd3f28254ce336cc44590a16e9b38d22244899e88b0da91152aea2663238ebdc2a47398847cf5d626271cf62e27b2338d161533d24d6a27a94a944a54a9323b237688b9171d1be2d44791b41898a0c9e3215f1737c5051a8b9886fa44b53045aabca59c689a2e7b1503bd1c48cf6262bc35a4457a1c93a789a87721e83138a88915f4f08b449233d8e941294b345632ed79c3c90a2a2d517759ee46448cfe51bb421caf2988951ad64e54459c8496a3331116284ff236f89b2241551b3dd463b517578893ad173704dbae22989432d236758a39fd665ea2b199c91b11b98a24b3059d44af93c6429e4f238e8a59ee75c7c3b90e7b844acd4f1b0952355e3051523260a2b63398b559898a548ca2547271d68d9d28a9156f87f11a44c564e1be8d9fc37cda8b53c8d3e14393a367bbb43ad47170c622546df07b94e9e45489bad4e1eaa313975c4e2f2d22a45ca7758a78d85463655622ed15518e36a793818d4f1b07f29eaa31c9dbf2348845cdf8c8ef3122444d4c2996a76a4c4396e2b64a9bc8723c479fe2eb311230453a788726a775a860ca5db131be37c89938a89be7f8b8912248b5b8731214c51a4a916533bc8e1f0d))
(br 123
(k 9 15 0x11f4dc6f87316e9b8fc8ca7923958a52aaeb16e95c8e3f0909b29c8f75c1491a826f94e23690b7c4788f849bf2b47c5288ba3e47e6f4d3683f8f536b3646a74693f43cdf10599a3c4686f964454190347c7c4291282a46a75b897a0b4f2428ecdc263418ea0b2b1be19c5b9cc1b682df9986fc760613fa09b4c110aa706da0b7de71f08f9cc36b34de085a88ce5bc7e123348553c8d370111e3b88d9589489147ccd3616e93dc42570f4dca35116e4dc0493887c5ea22dc9b80893c1428e4f3788d6c9b91a26d2737d6b31448418852344191e919e87340c3ca0c8f4488d49cef1f077938a5a3d6f2b1be97a3e37d2f958b582899a064ed1aed25eb50428f3114a51d99a06df9ba6d8208d41c7c4488f2992623506a7023e6f29444129489be9f0599a6dd70d08091f84a6eaa26d1e2064dc2499c441fd3647c941fd37019f846c043fa033113646884a0a80d4d033f93340d6f1f0a9309da8f448f543c47c8f4d96f0913613d8b8458ed056f0152b2c2dc9b236022f4aaaba8d2a62226c8b24e91127a4a3612404929ac4760249e2249cb784d5426cb784c7c4944889b4f89b3fc7e1226c469fe033f09123622111146aa8d29a9184831a3603313682dc7f4be3b014442360a8789f91925203233f9ac2441be7f418291d48d4d06da6d061288c7c53612888b516a9b0dab78ecc5123d48f86d21e7f98c245b92f246e53fc054a24a8bc0410b1d1b4df110939254c51f4dd34da1b44d9415bc7e3a46c2582e3)
(br 111
(k 8 12 0x10f0912251953c8c8fc5c9b91e07594cdd37031432ce2e47cb315148a9e468788fbac23dd6235834f16e89033b066e9b81bb42e8da2263a45c4788f8bcac4486092b458cc7cb1a9f3729a5062aa746819e3f4729c12a8d1b68f191824651d33cdd37010428f2a1598514a429e3694a8453c864626aa7286539672709194c7c5092317042c854f23758918711b5e74f50c528672dca791cac44a421e48558acca094a5991950dd619e471f8489b1671914a59c6c4263e47890cdca0a3d4a33411e6d84d05671780841d0c41c7c479175dd07371428688496e33a0e3f2303cc912ba3c33a0e6e45c8f0a8d1d0651d36678fbae06f5)
(br 91
(k 9 16 0x10a214b25ecfd471727e97c0c09fcf4ba27ee323d7a911828503f93fa7a167aa58b92b12252b2c42ace1e4dc509228490111f1930b2c20c7f9f89197b8e06e522a4ccaf89857917331223c91a5791545a46236833f0911528d8a967058b9152cc45a9459c161e1092fc7c4891acb26c22d1b151134251aa581ba42454e59a12818b387848a3c47c3c51cea04553c9d222b693d061f0512209aa34ef4787c26261226f122a70919c9cb17047a2d09899670f86bac44955488388869d52b39663198b849c73aac4e3e47d2b2529a96153c890eb2cce61b51355a0c4e1e0e947cdc435061128f116609de270f0584c248d062a09141994899f873435831f81bb42962e2128d22e84a455e0898e8892be5648c5c488913f95f1393845cbd1f142b3048d1d01918404fea159c5e3621245d04a14044263f238192f117509d45383fa3ca789a45d6f5)
(k 9 15 0xee42566eb1230c13bc0e3e9587f59bb4f3054c951979b2d010ee22a5316a774693d11e65d3d2b54ba4456061168d8088b1dc5491a4648d2f99c4688b54a1de6e31da46c52a46bb7a89106d8c90146aede62428da5a93a6a26b134cd2386bd42368e4f886a356a4287126ca5bd52221b4323577097587aa34749ea79846ba4e3202f51192fa26f3978f33d51e3a4a188d74c067e8b2268284689133b8c4690a72c6e0210159c6dea7f097a36621fe862323fa25ca48c9144dda14347c8f46c05e62028fa349123e47a244b5098fa95eabb135898892361a8c8378ff131cb198281fe528991e910678f91347aedea11a10a8f8cc25e6eb8ba9c489112451a0738ba34196a1c5d1b1507f8bb9425f154251ae38090f21f1f09b488bb43d1a3944da450f3689b17687a358313768ed2af090952349189c9c4052a2ed2b4051a32d23177a901087504b58a9830508c8989b49cb051a778988f2448d65854a2c4699c4251a7721dc70f089a3e8d3b8912028aa35961c47aa1e8c9b465c551f17084a33234553147d9611b150c146860a4c871de8624443a36630971876a123ba2a8d1314a8aa9eb4148531468f5489b4489092d4ed46b06272779899c5c9b232464ee2725da340da46d066a506328f8bc4c47889a34ee19d474d9e645c9cbb44dc4c2835d48977097ac7dd6af)))))
(br 90
(br 119
(k 9 14 0x8ec1c2fc3c83a8479a1ea5133458fe41d0d445ee9b14a4d9271273aa770f4981431b52cfe7511b8399cf310d195193cd07508339515063a96bb479c554b0f43acc8a890a1b4d14b178e82252645502ff11223e8940c34ce1d67712d4741f503153bbfcf711548c3fe6e8ba8eeb3bc34ea07fcdd130d098c56160fb157f8ed8889ba4eb34542d747a5cc61a750a0a24b627b1521ab33782a6631116346d6698c366f1d4391579a8c11d464748687d60966753cc8e83ac661a464f387982a143867071869d4f34683387fa1b190ff43487373aa1e0fb0f79c548790d444eaeb1373a89b9d61619c8787833a047979acd26af1121451a23f154088d075c66be818691513b46927119594d21c7ba0f7310d5194128c44a4cce435077b9bc18c8b9d94b238e88d88157921505171579a9c4f61e067a6a7b2743e0e14b3d0f3078e843acc505318da1e0e6a193c1e3226243d04598e64c54175cbc1e6831d07da09194c4ea52d3323e1e66e3ea8d0eff27a4f6828c8a0c6493cf61e43e0ef38a8a72ba9687d9ebdc3a60e4b5feaf9d44b475cf60e1372324def3b236939ee398c117c7d51966878892f24e97d2c519673743c939be87c8c91916438a5a468b3e8710a639873889444e4a2c1469344ee361be4e1d4879986f9ee182ff51a046fa37319b8530fe43acc304eea3a589387dac3f8e23e85394c87a9693cf453a4f19408673a44ee4e6fa9e460e2288fb11758aba4e9d9fe811be3990e8d60d544990e534873b893a04c13fd158c92f4ed334dc59d2c49e5f234d89d9cca689b9da4c3fa2a3ae8eb3839e61a9f)
(br 83
(br 131
(k 9 15 0x262ed1d276c6c4b50e94b7c54a2e9488d3fe0aeb28226c949ec836f88325282a4dee44c89a6cb30ed44450c167e4150d7fa4c4fe0a8375cac66a4e152939fc08738d0ca99fa2c1528343b7dda20d270308da8741926a912652a6def1d1218289fa4e8114f49e7e710da1673f38a1c46cdf22ce329768a90fa38c544ecfe8a93f54c6c2ccff277482c69da0e867121286a2282a349daa43ec9c339434c50d36841d0d2338ce29b7b87d102b30719488d9c43091938cfe0a8375a7c90a6208386a04829ec9f226415068d7589f21ca516648c45d2e1a8106d1666248e1a8d768a929438a7c54a1dd2bb0a19fc9b7b89b75882c64c227c8b08ba0a8324dd71926e961168127c4088fa049f21ce3190e3af9067f5d8414f6891668726c1be0a204ce2da4e4e1132cd0e7111976919a18ed8fa0552e5044c9c3d90e22d3e7110e24b2124a44c9cf6a922a0ce811c61222d4347e428d5d9052831528309038a7d66515518f943197592704597e434313e2f8dea106141c7deef3)
(k 8 14 0x49c435022ed1b1713e8c9364ec5dd351a10319226419768d8bbac3963e3962e152206324351346c5dd7050b3898bb46caf8f890a344996689a04719d28cc5e12f301f4ce8d88d579bf418a8a1a6f3126b217285d93193a244988294d4320ce20a6510a3312be8b94382c451a0a33120b114d89f2ec2ee2e82a0e32eb8691747c29c9c446868989b44c2ee2290cf4f73f0da3e93946cc45348dcf642a52361c612868bb88badd21ec45cf6e91419b8a59e8bb52e631d46450e56205431f63249c96a9abb98c2450e664cd1250c8ea32909ee7f05046cf68224f41485193e857bcc3f95f41a193998c55c6ff1278e83ce4f251e648d3f4308d958511c53f31849432260a1f495a3421c6fa06a220e2239472cde628924e26d2646841cac9b4fbae1af7))
(br 79
(br 131
(br 77
(k 8 11 0x559490eed2524a53f1e929769fc394ed3f93d4552d1fc87549343dd0e1d33f3f88722a40cf3439343a4a27f529b41d33128874bb4e223a394f786929769fc3ae5a729cd427522a2472737cce434e629a3cce2eb24288a1af721adfb58515287522a889b437a6e670ce40d15459c67e8d0be3387324e67498cd3b4fe23294b048ed06da0fe6d3364a1fd0326e40e52df20a8889394bac5255144696f7868f33aca58cd82a22f7282889114652db8bb44b682e51be819d67bc349a79)
(k 9 18 0x1ccf356c399671f3dc598f32f905282e53b4eebb10259894c35423943ca530d21aed3b8f33ea4c434f2508e53cc59bacfa05f3ca85160f38783acfc969e5d74b07575b34729e7031dadf418e516620e764bc96bfcea82bac59877a5a3e3abb4a285450f3eaed27a68bb9e89ec3d2776bcd0220c27e9375a066f9d4769e619a81a8516434869daa149866a2c8a99aeb21b03086df419e437c81a2d423cc2ee82e5309f436a1a3cdda3acf3528e5166eb1d6938ea50cb343bb67e8123c643ce2a1cc71a2e9643d1505747d074b758eb27af38183a90eed6f93b1d4719da8b21c3aa3e59bcd7623e8316c4b5290a6a7b192532d27c7d06eb09493d06f7252768ed7bb7c296ed3cd0ebb11540dc67b8749da7991d768ba18b33cc59cfc759da19de6bb0f6599761670f39a1e4e7119a8a97649c8c887a0c0dca21c41cec41d0c508ef277b88308cc8d027349c14253939d414363418a139a4f29166877681c61e730ea436774b0513e92338aec8da064ec875dd0c21e919f4a1298791c4a159c9dd27f074a1c0758cbb67e81298f710eed10e45bcc45ba439916e33888b09fa36e923ef7618e90b71f81a1c11ec23b5421cc2daee3e812f837cfd4347c10f3f08b29769c46691123a88cfcb6ca5da750ed3a48f9ef119f871949b506a91215d8a0a9b6d1f481a9693c340838fa1e7a52e1b117b94d28298c544eea298c34af90d3ac45d65348acc486a6290ae27110343d0e434a5a7f3d28c45d20be71304a088347c41d7e228776896d052112790a222a527a0bdc4b62249d43a0bac1cd27a08a988ba60a24f4107da2c24938e25258249e83151062f98240d272ece319127a1839a04a69c4fa74927504e99ec85e68d))
(k 8 11 0x136c11433b86d1e536ff1be28443a52c126ab387bb4599192363e37cff4d8df10546c3c24d47958a1a32758fbfcee256772cc6fa6e4eeb0eb8f8469d71f3b860a0c49c9c499068d95937286eb1051c451468979296fd2cf2c14dbdc49de608311b231cb033bc7caf95224e4f2b0feb38791f135908a53ac778f8a995a0c9587f98a3e2353d0db2d8890390893bae1a9b7fba48284de7e8ac0c2a5199bbce1e47498c25194148fa2a8c838d9c5f8799c51a064661e772628ea0a8c88120a9dc8450e0a58e7741277318acddfe475051365289b3694d24a6d3891f81891a053166c25eee3))
(k 9 14 0x116cb0c14da2683b9440d36528a50fb315188341d76e9112216939fc50a62a98390b52884952e3041a1e7183850a3f1d43c8354a1d862233f1b48e9e6728cf1f0a5c74e5988e5508e53ce3f0729e3963e7fc3484a0a2261a47c8fa240ca3aa8527072820eb1da5cc5967f4d89fc74e51fc474e54d8ff1f0c14c536262ff3fc348e9cae351bdc1078790741bb5423b50704c50f0776a95761d46f294464a91fd42ed3cd660ea5d90b419dc2571741bb4f7518ed3cc7b9194ac438eb1d76c1c107a59ec8d0f2339d41d6968776841844d2e3ac37bc3536df1c623e749e6b3438e3038a3317659ec658e544d8223a72a1eed24e87bcd6687508eb0ed3ce320cd1f626f393acc799ee08143e4ef35988d1f49ea330f1314de2aff21e84bdd82e3498ff22a3a4ed3ce4e21ac17ba4c42dda1d4df75875cac445d6757f84c4c186cadee2268fc548c9c48aa268fb0457d23a391f57d23939ef2179a3536af))))
(br 80
(br 135
(br 91
(k 8 12 0xb330c1fe7a928fb1308f44cb38283fc94c383c340fa7324a3ea0c2993d41b0e0e20f5d19630c909ce0f3d80841b043987361c1e1af70e61ce9a133399f49196639c5c4287b898e621566df86bbc8c88580892c1e5a40c1d64b078e8429bc758eb42c5e1a47c2447739c1c39a06cb0fe27a9d89fa0c1ce68309eabb3b80accfae510d394f6839d64951d4b55248d0314f91b2c92c4c80acc468fb073f829ccc8ec4ceb57ba411eeb3061a1e4c1899131cdde1fd6623a5452986a44438e63d91a166871ec94a5a8ea4a4b4e6833aaa4898e527a3964b0344ca61d41d275548b3634ed061d275065166c687599fe0eed)
(k 9 16 0x12741c86a0a719634ee0ef70de1e7194588ca2e2e7ba3c44c54929a3837aa6829dc1c609c612576aa60ef74391741c86a3283bb51ec320e21b073e894a76937687520496c6c7b8b90122f0d236277294b60eed0a0c6ec63c91b41dda734381d4feef152232496822047596a7694c1cfeed20f016facc728599fe1a749013a43facc9b8e91033fb964ecb2992721a54bde5611f2ccdf759da74c9c37e1a47ce68d1da599fcee40c6f9293bbaced3ce320f23f88739c3476cac0fe9329a733ccfa0e70d6f8933cc529cdda7707b1173312959b7e1a2cdda79c65de2a43b8c3439ee730598b3439ef413e9fc98a3a3d9014654a8b7186f9daef1418c8df3b5de790792ba434ab29938ed4743b5264ed314a4e70d77a4424a9ea82e53e81f67b413ccaa21aae9f5de0a67323286c0cdf0a238d751a8b21a828ef3a63a21aeb0a6e99483ed75161bc828534164249d5d24f1d729f68240d27129418a6f720aeb929314a5016f859bad2716359a1c9287b8c9d458d0618327298eb59ca5da7f1d211b4118646cf42ec960a1ec949cc8d2321ec5327e5f929d5daa983a7c1d2779ed960f6cb2991f32c434ed3dbbe463a4ed119768faef1017b90d58ddf312021eddf23398749de769ec93b0482bae261190f7273bc4c829d2234a949cf68cb2c8e8770f729465daef7990519b01116c1718ed1dd27079c9d3e951523a4e38087d0fa8bc6dde42dda33438d5277a326179a1d66af))
(br 130
(br 123
(k 8 16 0x2bc95a3eb72868fa569f08d3353ea714e1fe862bacd4d8468ff5d4753d5bc042a48b1cd3e11b455791729cfee306f129496be93a4cfe20c3fc9420c48b8cde1ca7f0fe833ed056e2341f4fe66953250fe3984d8a67f9388d54d053e0ba418fab723446b345c50d49c9c851ca4f91a8b0be499063348d318499064337aa43968628701394c6419fd4e4342464e174a754853906a0a14915bc7439c04468e65064e1748d54a7d8707143478419ca530856194627e86775389f1265193f270a353ade56094a44df334953604696e3fa1aa79ca829113645d1e7514e8312733656a1a7dea1e6a7186b709320d4e48527619279287d236829f83bac2ba42ade3a4851730d1a23441add2510127e7a2163ac3839211864193f2908bd0d1e15e8d2de564dce61ac1)
(k 9 14 0x247132cca71463f9234893ee9206e510a4689b3a853bd41fd4f0d14f134883e859a154f0d72861a9cb34fbac89a4627d6644c4facdd22cd132268c9f4a394759c9448d973316691a9de6af07f28c59c6c929873f7a92d0fe81cfdd22826f27e599f5ca232f34fc99c8c72837c9de6b31e6c1578f5166e511b8ca4e48d5ef353c7c16691c6cfe1bc599fe7e4b4518ff23236518feb3030a0d46234ff3f7a87914611b5d3fcfc518b33fcb5d21c73f1463fc8cc1729132cc3f9822a4851ce564b50d489ca8f758406362451b2328ecfd4648c476333f45bd41f67e11b3f4591b2029ccfcfee9394235060deb7235222330d0f71372bad4e2353f046b3603232022a4eab327e59ba49f98291b949c9372732b10b9cc4d224ac9cc349cc4dcaeb57c5c9ca5a4b55e10aa70ee8f88553bd63629c4f94ee328c29abe6629ca31caaf9389b44ce31ca518a9465162328b3950a50d1338cfea79f8af20286b958227aa714f170ee93a2e50d274654f0d75bfc47501538468f366c853e23ef5152336329f0a94654e1c7192a437a353e8b13d504e53d56e282e9252732a53e1f51d4f44290146bd454ba442b954e7f8d8e93943c8c31f6529f16e539414f81f6829f748a09f489966a7729fe4e42c0ff473a86f23c7f4883f9f5cab70851fca94186f23454a4e93489e62148c8fe7d07b42c35caa7066ca63692820d533f0c12a6569f93f3fd7c2a54e3fd0e42484336531b08d5499b3f8c8619cc5487d3c87d94a4c2ccfa7f07b548fea793a7dd707))
(br 145
(k 9 17 0x8b9da75405661d4f745c8bc0476a023b5170ea48c9e1a7751bbc668fe1de3646ceb2664a5db278689e8ef8e8f30e63fced9b017b8731d27688c9df4149494bb4e6549fc9493b3cd2945886ba49db94ed3fc0c18676d6ce63a47a9cb413b4ff2724a4953d4760230c474f34119b297a854a4af3073779524da4f2976bde0e9f13e729413f91d091475470d77897b8c8ea1aef20e8b94145dc67f099d35177291714f42d35dea380858cff1710b9fa5aa31018b8a361c6dea0852447f89bd427c9177c35d626c1233d0f30d7493f7a90d23e7d7297c838f58fa7c1eb1f41e4a1cb078b9fe0606392c1c152831fe4a20ca323a8561a2ef5083c948dae93b45e7a10a3fd763b017badc3cdd63ac8bc6d2723645875a2d3e28c3fbad22ef8691d1ea76894bd49ea1ae924e54bb6c610aa518e3b1b0a93f9de4fa2e0e4bc66c648ca7eef27e798374fddea320e53d3b77a2e434611de9da2e858d9fe0219b290fe54bb45191d4299a0cdaf97d3b3fc05eea70b325648a9c3a82cec66f94a7e0e27cb747c1dc7f5988d0ff2d5b890a5b2924445bcd4f1314e48490953294fc1dea0f53facc7682dceb557aa0c83946538ef5ba4475cac555210f245ca5ea7581cebe510f6489d43ad172977a7e1adf2528e92208d53ce5210f7277989ccb51d3b4ea11d3364af51228e91972bb61649c4cc48c9e520eadf90bd4398f60eb551bf290ea7b4f8758e87ac9d1b37d22ef8688d266e322ef321aa688b96f3346ce6436969cbbc9ea3af71179ea1ae508d8b88d0fab71ed217785bc748d7bd741e67b11a40cdca77788d196f30f6ef8b8aea34817bb3602af)
(br 155
(k 9 17 0x26e66af2862b6758c936a37788f20c949dc459463b4df48a6def0d1de136ef51899bbd5e3bc86a3a66a6dee6fc043956e3d5017b84dc05be4fc2167f0122e9090b8e87a9e7212731d4667e81bfc42dea80bdc4fbbc235ea23690a2e8d80b7d16a500c31d3950eed5784f86f2bcdf3a8af37e3237d36ef8684bdc6b71362374143bbc1f5ca7187d77abc4d89b77b7e02b311d7f9ee1bf137684fbfc8195e4a5beed16e5183cacd3eef07d4395e20d8611a4da1d3b1de4dca53ef786821d46ff1c681adc2dcfa71abc4ce9a45eba86bbc6191f4351d4d9def713b4d9de2428ca7de6df80b0476a3227aff74876a2e752528b927465e6a728e5490a48adc5bc0c77939578915bc2dea1ee7fa2e61a3c5988f29a8ba527761b7c395022451a23c769be9b1fe8b9dceaaf08525249a464e3fd17396323fc7fced1746a9c136a3256af3a9ca22e1d652772161be529b23ca748ade1aeb09e3b4c347925252ed1ca798e9619297696d3e15248b0c7793612786b0c2d936ed488c304f3ac941d486ed54a7c4351a474948c637c364e20d0a3b51d1ea7690d52a77b83d4ed4365626c8f72922b71ca79a524a61a8c92922e4786f94c352220c728ed799bd52a7759291dc46a328f2cc219ee9b2421e61a8ca2e136f7152f59489b2444a4eaa976a0dbe3943ad03479016fb0c8e9da3fcdf86810b17809e7211bf0d4694f23af754886a0d013cce58ca9c1de8cbb54a2066fa7e71468ef2065f27e3de9646529819be713ea7d1707)
(br 140
(k 9 15 0xa340423a72bb616809133ce4eaf0af1da97c6c89c9c44e5eeb7a9131ca5350b1b47e0227ce52664fd871f81adc4fc51b960225a9fa8dea27ef507f71996e5818e5758833cc1c73f458719cb3f51c054e474e5086bac1531d43acceaf519a72c0448602f357c5c40c29d07130ea20d2b8b88ba0e26b31294193e20e2eeb7a8cd808ed40c8d87d5989b2cc9f60c05e6df05ba2eeb1dab33a9e60eb8b91b1672d769d61606f5191b37c4d95f333d851c5dd606f4386f5bccced24e9687b9cc5c0f27ba3b7d66752662dca78d8931be3d9cc4be66539beb393a7e1a27ea745c5ba82534cd53c6c45935b68b3668853363b33266799354ccf36087d33566df80bbc15e3d4ef0833cd0aa78d8f3938619472b10af36fd3438d4e8b9be21453a34579748b94e4193ecd7acfcf613e7f27e81a2d4a38cf337d821bf2b1bf27096ced06a714622ca329d071775bfc27ca7939be4ec1fc7993ca5d60a741b7c5b854a9d071b24f1d1476f83a8a994cfdd61e41d52d499fc739388727a1526fb1ca466d1e369f7694d46c4fc0cdf8092779810f4127b178191775adc1f49e4764aa0a7c45841c5dd6a7054cfdd64ecb2d06360de44ebe7f93bb5cb07)
(k 9 13 0x15e6fc4c98bbddb0b098994a58e86094b1d7191723b4d3add2ff2961cc8b071a9ccaf78e8729fc72bac8b0c39385b994fe45c75d216e4f53e255076316639ae60bb3d255074724e978951be751021fd2a832a68e09f2e89f3aaa65649ca924e651513f9527572c942e87f3a84391e7314ba49fc8b268439cc52d5d396621ef4ba49fc77a2ccb1d76c1c8f9de53a3a53d2b8b8619d457975179f837d3e7f5282eabc45a941bd5eb33ac61ca43dd87398588b2bcdf10e3ace445906a50833f89c9d55e1d4836facc5794e1d47f2456e8bbae2630cdf0c37b9bea90e72b0ea282650de599d4fe14e6545c743f91629dd64ac1e8c33a8bb1d7b8a926d434adbe830f7a0aba53c469ccf7548a79eea953a443b5d61da794844aca59a276a1bdc1da7594c6d52286ed29c76a52399675f2526f93941106ff4a5be9f83bd4299362f8531dc9b117379072b7b86fa6dde15f1722e2a3173ab7c6f87a936df3abbd660de37d3eef608f73bcdf24e6f8a724e9f1d5de53c99bbd1f7bca4999862573b538756fbfc598a31667f9c853d2c6f488af29cb772857a34b79588f29cdf41c5dd63a48bbbcb19ca39c9c85a76458e54a54e2529161bdc61a169d8c32ce2e24430e4e9f94bac20cc37f8b38b89f94b7e0f0d))))))
(br 130
(br 70
(br 83
(k 8 14 0x3fc6ca1cfc90a7e50e37071214cd1650d5e0f7334b43ec55215dbfc8da3e4b51b4ce2e2ee4e242ff22e8f47e7e24e7f2ed1247e4647c2ee430d83bd480922283075492345480c1c4f90748c9cfe4549fce4ff2030745880c555ee914d7f88ac6c71855448e38abfd075d88ca0e4662aff4591f226a1a4e8fc552357bcc95911486aa485ea19a4297e0221b39404a0a22a94491f28727242246832b242f32468f88590c060ef7089c247492711657cde1a7ace4a6c647aa0e0ff2789826d3633614082f8fe57af49baa42ec45bce0e2ec8f50ce911657c4d199b91749dea81a092713ee94ad1317695c1c4ad0a7188888d0c1be6e8b95f133d446c2fcfe7a969179cba45c55920e5b8892724c57e66a197e730d4884dd434adee0a68ccec8b7fc344597620cf34651e2148b2ee1a20c9f3ccbba1c1e42eb)
(k 9 15 0xc31ea839c661a1c5da3c43dd2758e99f9ee24e87ba47aa0ef722647bacde20d0f3ac8fbdd2112371a0e759d3110f771a458621ecb1d275c4c48a1e3dd0674c1d16b71fe22c80b048f7b88f98703086a44deeb085245ea618c1244def70f73a67e8b5ba6c719d6282f5232e306f8f8405439ba2c232679baedc7153049592750e1aeb7f8eb282848cb45ba461887afb8e1e1214e5833304dce52160b0c458c12792b3999b0120222e426191f48612a0bd48f861a129191b8dee23e74cfc4989b17ce6790e68f090cfcfe49ce649c911cc90927485e6485c6bba09f43ae22869d22ee4643475d0e4246d211d271cb48ca433fa7871c6c719d2a1cb4a1c86828b21e758797b88b3a490bae2a3a4a0bde4e23e749bd5248490bd448602e35db0e0e9f22e8f91749c29c3dd243c65c9d1f798f5136e99f88f8cb8bbd44ce3e32d1393bcc11faea6e0250c554bf332aaa1c25c6f791893c4c24f4137c7c1f5fe0e6489f63ee30479c64d8f4899c67f4091754ba62a0df0d08b89a3ef36087b98cbb10f3de569b831cde2e8f13386899c35ee9b0ee4e4abaec8f8bc4dd6af))
(br 55
(br 91
(k 8 13 0x48e0f4f1073ed1427e365195e28e7ee325a8490b9f89157840a8c9f24636244a92bc868b1842c767e8159a8e2e14e1fd3f1b838a30e6a0a7c1fe0e8fa1a9193bd44595e2e286c2c8a8f64cd671751871a8cfa2ccbd10f5ec454154828e2e44e4e87c8c1947a1c6a32bca73ec5493a1f0748ba447a2623e5623dca0a79cc343b91e53ba52228c959ca19d129b0a726e1a29c9b74886a9e26911864d874d2d335983eaceb630cb395a7e4e256b33a411f4154c4e1e0e52ea3c72a9c48a6c1e4a5a7e7f5993f27f5b61a7e0eeb10a47d024892b29c9b808c32bc0fa7348a7c48a6dc61871f38c38d233f90aa713348d9a9b2a51211f2b039a466624f5b4cd4e28e570d7582f6829120242861c7d0d48a9c44922282733ea7c488831ce3e47aa60e23c9b2824dc1c42c3582f7)
(k 9 14 0xa30b349819dea728c147de6b34a90d1e635c7c3a62b1348abc30e1a748e2182f31e6778f8e93d5661861f682911227121a7484a8fb41599fe0e9f20e3cca349902226869ea7b9ca7f44967334a0a127bbcc40aec388fee54283eba50d21a891d24453986bad070ba0b67d838839f5d24cd2328e1a5f10d7ab3522a7075a3d46196598ee8124c0cf177591f0c159c9de61831749dca95578f349c939419bbfc8da4e1fccd14159c9c1fd6666cfdd7074f8ff20ee509357bcc288e2eb0fa308eb27247e7e93b94fe890aa2f4fe579468105db367e8d93f41cff718ff28cbb799ca17c205cb0d335d68553c6411ef512b60c3546196598ee810e338a029310f598b3809829511f3587b256a33b9c69157c2c89848c4dd22cce97987187b305ca17a66c9de624e33accc14a83d434bd48abe3e4fd3327e99ce4449834b11fa591338e7e47d1323ee399c5414f3386bac449d2057ce5233386c9dfe23ce9282749ca504e72710d3353e53bae0e1d660883cb52220f2d3a9074a8f4278e641e4e4483d3052a4d1374ac48ccdd6222eb25249e72c14ac3420f2740912434e341d22bd20e7592223c5ec7d0d44b35ee9b10f2bc47cb35791b49d4f13798a7758eb24459a5b2112222e939eceb2ce42cd7a81d6bd40dc47588f2ce1e4ac659670f9690f5ec44598bd75d05d20f33d63e175d29f1ca8d8cd3a5d6a70e9878e5335d68f83848a4266bd44f8418cd31a9c8eb0e3e47c1deea9))
(br 65
(k 8 13 0x3ad0f2a43ad023f85ea2cc354936ff1861d70b15287518c321a66a1d36f72064fc669871f7b866bd422d7ae908b66bdd520b37a8752f47d749c73f1c67f29e7a9c686bdc8ea023d4f710248b947b9862e3d612394e93dcfb1f51adc153259688b8689b1fd2a0f75ba04869fe4fe0e3aca1d5cffa787bbd6127566883c64839ee849867f051cfdea749ee43cf784986b72e84fe0e7f1d622c759fe0f1910f13f3fc1dd241c8aa8dc60ff077badcfa9f1d20fae9838cd1d2bd7f8478e9202f59fc5c38d198a9434667eff518f50e99fc1c749cb1f232ff5d85e9867f09f1fdca435ea2a47f74c1c748852a5e71f0fe1d2bd335528cbfe3621b1913e13e8b11e858c89f4d9524843ea7cff0711ba191b74a1a1f50d8cbfdd61fc9f27e66a1a8904fd0e1aeb0b748830adcfe0fa48add9a2dd0a47ccd54c1deea7)
(k 9 13 0x5ec64631fc71875cdd1e47ccb38cfe42c8f23e659c67f7b8809d31f1d2b327e3f9ee0bf3f1cb158fb8d6ea303aa2c4750d45a1dfe22c930a64599a52d03859268f1828723ac37b849e3a3aba483a1a41d9aeb14317e7e4248b47a3ef75ba6c598e3458bd1e71917a3aa030b478eb232879ee8f38cb3498b71eb4324e5bcac3a4eb849e7130f5848fb1f22ae34892d23260879c9d66931d63cd66bd4a83ad1c48def2b1213ac750d33536af24e5b8c34d893c1c7f2029b1077b9d2485c6b78e865a0e40d368b868c30b384987271869b4352a22483912759dc8f23e4799648dc70925ac32e8879ef014cc2dd034109b465c67ac2426ce37b8b726d1983a2d9a3dc90967071ee1fc486ba8b839c459877749960b33f8e74f243251432ccff4183c9c758e37f87992975d3c90c94729d74183c648390f0e70774852ce70775823ce7077b8f771adcfa9f))))
(br 135
(br 70
(k 9 16 0x23c1db076f843b8d073b5eec31c63b43cdda8f83aec23e0e11661c1dee58c9ec8c8b889cc517157792b53cef1bc7791520e0e8b74820c8f83c45dab708f61880b8c0ef5584a0e80b7d7641cf7262ef22a84ba43695260bb4958732167a1be8aa2dde2049e9178aa2dd3015ba9440646799013ac49ba4f33b51e3ac0ef418aa12f3102608f33bbb626404f711f4662af36593121b2322af307380a2245e1a24e2a7d1521273144c98bce2a8b246445418a982ed77824f1579d046085dc069a8a9f44c622808878aa2c9a89a95791c04f7a69314d5e70971abc74a3e658df7787b9d296c250d1166fd641b60341838459870721a4360ef71372987d22e0ee9111434e645bbcdf107398e23bc96a8248e630720ee345883bdce926ae38484c60ef738d86123358e6ef6fd7c1c6839df418a8ff18298bbcf786853dc68b0bb71b0cdf8087b9d30726ae384d34a22027bcaccb0eb3a4a69ce12454f761c1c80b8c24273336020e2e33a6128a94f3ac29e5341e4224662ef86c8c4347ba0274d36566588cd35c6ff2ba6f8ef1bf0729ee396c444898241e22ed3a8ed0c176c7c459ee4f52d4454176c1c40515298a54550739bbc45516465152993141d158882ce538ac066ae34388b20f190a69aa32232908912ee634d83c248f850633270c1a0cc5de26a21e8331719313b49d91f93a634183c55e69f)
(br 65
(k 9 15 0x1ee8f0ed83aec3b63224cbb1da79b7d0b2021d4df839fd2ab3045bcced1da55478289ee8ba3c87858f72ec3e9da6faccfea509365836a0ef7438799843f94f49bb44b5dabb13d749eecb47811ebb252a8895a0a5ab383bb5bea91077484c623077b87b9226d1d5da08bcf4fb0120e263078487d80bdc1b4fe2061fe0e7d45ba4458b33f9d21be8b2a6260e983a268b58982ed52adc41c791d64720625307759e6c10ed3cc769e6479b9311c67d1db0d83a2e320ff3a4eb849be769dc145c6f701f5cb1d9d8475314b525369454a2835d40cdf9487d3b476d743e9db0337cf239443652eb0ea58e52ed8cc1cfe4a483cec3ec04072d8e823c9f60e0fb0745ba4588309f6521c511304eaed11240656184528f2733360ef75b8810ed40a947fa0e26274c1e3a6688f9d307769d44add23cdc64b4e91db1f38c7f83941494e325a18682ed7b9b5529f)
(k 9 15 0x1e71937c74907405be7f20286926434933790714149c651e5049ab7c408f7173fbbc0ed8cc1d1e77886bbd96424f307d3fbbd66b11be38cb3438e320e71aec37d1777accfe22677a021cacb3beaa40c809f4ed74a2c7488fbb4e98387377966875ba941f5de2329ac35133bdd60fae3608eb11d1f4bd8cbcc3ebbd661de748ef768ed3be1b271133cdd28089abae1a71aec808e33cd963be1b15489011d679c64899263ddc6599fc59896c5ced40926ef4aabc928891d64adda77868e50fa8fbb4729da79c945452976c360e1dd2b2cc79b2c40cc33ccb35d9291f527071033b61a71cd4e2224819dc1de02b307774b2c49d26658e92761f682253094b525436a2eb59c1c43aba41e3a969019ab8cfe11e65a0f0320221dfee302ce5b3b1266192959d34a6d060eeb07121a47a4cc383bb4505153e8839ca478e823d05daf38c8890e6771868f1868190374b2cb30489ccee0f7588ea7330d1e0feeb3a567075b9014348ca52809278a94d4a48abce826f049967298693b2be3a4ece6456662bb1d0f38cc56827d091c1e1a398a0c1d198aa2c59859c1e2a2ccf38c859cd6021123b92983c8c9a9cc9aa52b386b7c86a32434a6a1b07918a545493c1d261dca3a83073993753d072831979bb5de9f)))
(br 140
(br 65
(k 9 13 0x849098dbd454946ed2130302c6ab3b13b86bd4f375a9c3b49fbd54623e47bd447c7f5194ae58181b626f510d7a8f59fa8c408e580884c7c96acd0d7aaec4b4f384847acd1f7aa1aeb53c5c46cbb1364789da831d4fc0dca2dca72523a9869f0e53f846d055221a8b23ea95388b25226329399fd3f1b08d3f825662102a7256770947aedda798a0b94c316254aec4488122e8d86847d033b08b2a50247d4b177283963e47a14a979a9ca5a7e1d496cecb8cfe2250ca9434869fc96dc46686d54cfe5211598a868f93de69f75c1c988fa5388f8fb094fd4645c51c243ea9d7642421e129f8184fe6e2951e8b236c320623d7651c5c1168f9f86d3351f8da9dea052ceca928c98a2d4f1b08f6593f03798952a4c328c8489ea5b7103fc26769f9d4f383a7c9f8895d915798811033b11611b3b3f99a5d94458e725dc5e1aa775bfc4adfe9b895a04a925640a8e2e29b230a29bbfd4e11aa71313a87588854d0e529f83840a2aa310e5ba6c22f51959179889b2be43902a789c245d91f2cc5991ebb5493610d45a048d152875382a67e8717196a6251e7e7514354ca53f077682048d45a9c4dd3e1f5462343e92b40a8c8b53c05e63fcbb226b7036ade8686a3e9b13f8f90e21a8521a895b94323c9b92d8bc345b8eb8bc7d02a325640c50e7eff4366e9f22648d1b3fc1b69e0da479fc4eaa8f92386a9c3cd2a4f854a248527c3cd46815396e0c280902a308184a5a958bacdeadf)
(br 121
(k 8 14 0x2895241d1e23dbebb26c0bb37d050922dfe1829b23c60bbdbe1d6818675dd04516068aa2c40d154584095515247455dc244f47175a4eed83a7c48eaa1ee3e0ff84a05d64245154d75a2a4d91f3da048ac05be3fc1ee0eeb1fedf5488f1eb511fe8fc6c0df1f23d028526241ea28daa4979133ad1e23e0e5543d9d7676f8979bcb3a635f4ddfe277018f99d763ad070b3c0636ef23675a96ff1438a9d691b7d16a71177593927220411d4e51a08a1a9dbf157f8a750c75a3ca28a76f8a4c564f1322a06336d3440c564ee38486fcad1747c1c8a2c122e8fc8c5387d778a78f859c8ea76fc5602af)
(k 9 13 0x2266598653bfc539be7f8b71daaf1fea74085b9361beff5391357d04a2f51333b4df4d90d37ced5788144489bfc99c354eef1be37dd67784dadca71d6a6a463ad238babdea1be75a9c499c6af7fcac3b498931a58ed8f9456e1ff033ac4c50d77a2c88b7d363b46f95286bac5e952511237a88aa2cdf779d6711fe77b055e7511b40c4fca2ccdde8b5b8b722c47d6edf4d8bd1de719fc4fdfe3fdc60479fa475577a2c77a8689b7d4e1fe8b91766cfc8fa2f231090a7a1c55fee3123454fa8b88ac8d4e304aac8d1599bbc50d139f89accddedf57c0420e54b8c8f7f84ee268f6f89ba2eeb22e7687fcdd1775a3ce35785791d0711238867484fa23bfc6fa2e7f861ced1783bac48ceb6f92350e2e4c48f12f446970d83bb436a46758ff1ac44cda8f47ca2246df47c8f91f173fce2242ff45c91c7e02f553aec19a8a9be791be6d8098238a8214e4269aff093b0dfe3fdbe1be7311f2db0e0eeb24e29e3e3ad236f8df1874d7fbd457941398e3283234591b38d4e30439c066615f86c8dbeef28891bd46fa3e4460eeb2224ae4699886c8dbeef0e2ed0849bec1a686fcdc84d4c6fcec2a5874d28a22ff3a824f1183bb44066646d0771bbc8190971bfd0e9f)))
(br 83
(k 8 14 0x2bc8537d2144426c539da2e49c8aa5e8dd8cdf31a442aa634ec31c35be22caf2c286aee2e2ec86a873b534bd256435771721adf75c24868a949c244c6df143848b198c9f98a1abb768a91232774c1c2765ecf5070bd9ece413f3d26e765e8a9215c755888853352b2570784bdc4091748891a08e98389aa44429be5564e8184917868832ed1790bd42bd077aa2a1d67ba1441e5e8b1c67aa0ebb24e3ddc67aabca2a6aa1941aa890d55eadf84bcc215de41c9f4bc4299a336362becd9fbbd161decd0e33d62e2160e4548577c6cfe52d5d14d4f6964f6ba7f0358b25f9e9631022497c59a6a14554daae87f0ff3d5eb35ee0da5327a7ace4719df150a194dee19c7f1eddecd5788bcd42427f8bb8c83a3e97bcd7701)
(k 9 16 0xf589a0edf1da839ea3d552bb26c8a881ba4f709145bbe221438bc85ea3d52b14d719d2145ea8322a0ff3b1163fc5e7a22a8b1c67b9fe9b01528f72f47b87ac0c5ebdceb2f8bd37c247bb0c759ee11143676910a3012228aa1a21b5d809d5de8b4dadc3b448bcc8f9179589176c34575097bc0420284c7d0d48bd4ee12b4062ef53cd96242f51231513d14c859dd2295c444c46fd64a7a7b1148c349ca2a668e6454fa574cd45517017787bc44a0a16f511522dde1cccd575ef010aaa626f79a3e245ef09718a0bd480bdc80bcc3cc4561a45602b7779017ba2c42ca2a831f49dea3d48ac7dd679837bcc48a56f52bb017bc2433a7621b113a87ac25e6ed4dabc485ea8a8ef86a123bcaebde0215d7b9df01a08839eeaec4501434445de3d4f783a2c3d60e405eec30f57b90d282f583c24445dedf15d809454cc7bd76223ae1a11580bbcf741d1620f0d20e7bc058638c3d5c6f728a869eb078490722a1ae22ef6fd7c3be1a11599a36ef0e6ae99af7808f71ef1f1eee31d2808f55dc1e134d289151217a890bddc61e4bb83c245d8bb4c4a240c8fbad0724e6f8a698bbd230d21a30c77a0e0f35d7b9cc3de6684b369a3be2b0120e3a69e3de6641ce384886bbdbe3bcf7177077687bccd5d20e8b20f0937e77113a90745477a0e57445cedef011ee1cc98b35c640c3ebdcbb83c25e69f))))))))))))
(br 118
(br 96
(br 82
(br 125
(k 8 11 0x1371539c2067228cc39488192bdc9fa664a5257ba1e3849b818ef8aa3c116e121e7f2725852b8aa3556234e14982b8ff0f21ef74db3c0c24cce681d063e4e45363e83d064e47c7ba061fe4f072da778831e5c21fe4f0f948879ef0b0737ba069b21e2967983b844da0f27928cf0e6ef1de4dcdc19c734693658c9b3fc1c3994647c9b3fc9e2a9f0878be8b0f29f23e1623c9f3f93921e7991e4fc551a43c33a0a8d23e43e5224e81a7d0f929e536c7)
(br 131
(k 9 16 0x9d90edf14379a7c50d3e5d936cf1864d931286df5d93f0910e0eeb73bce1458774991f3a472db4a4c552d23f254d85d6933d2a2a4a3e7491f1d089b3d3b24ef3a4c551a3848aadc1c25926d9e4f8cf6f97767115385274f89d4d8a596d6f1f2122de3a5262ae941c3c27e522ec51a869f0bb458bb4390f0ee9f4996450e4e8fb9682455272ec4ece42ed9e4552752d3f4323c49e5213685a0493a7ae5a0c7c2c8cf27d02e94186397620c734f94b47da34122e27ce923d033946c14518fe1e6a3778438fe9b6f883107311659e116ef116a1926e108dd0d16498e68d11f3988121d4616526770eb8f9d223494c9d0b386620d23aa8c9b8e1a0c0c0e4da5b4ea4f0da3ab7c939fe868315d394d24a4da21e931fcf29b4fad487a46525899684516431a7643c9f20d9e6da094182841a6c97883a0adc7792f3faec478835bb0c26c8a3a83fcb53d36a7e521b49b2967f23681977431264d93e1cd0e20c9b21cff2713e43a2f0b0e649e6e16c7f3a61eb78e81e4b22dc9b2167f36d464aa11de37ceb858859cd0e1fc73106eb829056184e90f43139419314b53947c2ca3bbd46149206134313e1be8343c2c829310cb4384a34ef5d8519fc1d50540ceb39a3c3990981a0d6ee7)
(k 9 16 0x1beab4dc0c26dbf0b11e6393e3852767c144151a415c211edf256c7858829bf0b1063390563c0c4dd4b948ab20e12504813960af74dc7c23b1f33d5610b0da33a6c8f2de6e830837bcac3cd571f8783de968185593a0c49d0b235ee2356f2b09f43d1b1f8285bc0c13e830a39ca068f92c2c4788f95a3f0573b445a893b3c959963bb7e460dfa1a4e49cdf5bc7dce11f4db7c9badce781821e46df23e4792737cbb95b9e1623e107272cadc468234839b9ce4e8bb3c49e6e13f279587313e95c9e3ee7829271070b12741adc42d274f8f340c835bc7c544fe27e4e27e1620d6f2b0fe6f8b723c5bdbc1969236d6491a6679a06678f86f9dc670ceb795a6e1ee910328246c14938e13bc3d26424e149c87a0684a35562127f20ae121279a35761e6eb0ff0f4d83b91ec3091c251a24e85893b3c91a828745d1b0941aec5aa6e1c27721c6787a6dbe1be8f1fc43d1a28693c24feab738df42c81cdca0a06ab10649cb2235a3050fe40d1e40cdf41b9c4dd060f67720e921164d906df2387f07f41b7e9e41525455c30f5bc4c26c79a7c79a84ab8784fad4525e70f8a839a7c3baec20546103154f8a314639a7e96b51e60df46aee5a24e3baee82ab0bb4cc55ca6aa1bf13968ab29240a367b0f1565191f27b1b49d3e0e68d5db9e12ef)))
(br 90
(br 79
(k 9 15 0x49c4ae36e705fc9dcf0909bc54469371f0e7275fc0c4acb8c1503136f393c3c43a4e73a2a17e73cd60b0b09b12b1eeaab6b845f8791ed372787893ca60a4ac7ba6e222fc9b05346937371365fc9e2afb0774aeaa1f67311b9ea4ef34686fa4eaba57553c92b21e7bcf50221c9b05319c55c9df621d2779a344ac772fe8a93a062a2bc959338fa3646dce73099d552b40c543a87528d0e2aa389cd1a14679cf41e73d399475540c9e12ef111456565064e37d271840928d176834b968388f3150f31198927286939fcb09e6e10f236a6e5208d49de62047f70cfce729217c7f20c9312641b3e62791273f88acc527388df49d37291a92f49c1d681958418ee7993c1428f4925ea3ce4348e28d9f9493cc54385023cd1a2fc931670f4dcea525412831f09b4997e72cc472d0cf21cc8773c7447c9b3c88f9f6e111f7dc9c59c8f4340ca6da0a4c55294b42f937313ca2ca4a349a252439749381fe7e9491e8608394c9ce18f87f3bca5b856681105388e92971fb59057388b1c479a0a839fa367b070eb9488b228da129418e426acfa8907949c4678774383b9fc71949a53a1371124e24d37290d617e49e565541851bbcee0dfa8ca536693c8f741c83a56256f741e867f27a2acdf958838397e15143eae3da56553bc9c45887a8c2c5f85f2aa1225f57a785f9cca393bbd021c4222f73bcbfaa9a4792bea2a73052563b84d38837e229b3caac95897ce63e43c93c8e121e4399ab3d1b0d)
(br 77
(k 8 12 0x252fb43433906878f642d0d25244c1cdedf0476b23bd13a0abd12ab093bec43e4f131ee1f72779874a1a45879e55e0fb44d123950f3cc9c448f3075fa4c19c8b87883c7447eae83b960624ef30891e68285c3dde067a0bcce52071d1313c91d43e53073bc47d2972883d3d1f8e92987c35ee20c89a0f1d3cc778c3839494d6270f11da58c387c35be870278cf1d43e1a3cd0f77841e0613e4e8310518e4e41c9cc35d6671c24390538489a1ccf0f5f893bed1d0da49ca4a1b1533c3c77a3e47e8e7b81bc8b1f21ee93ee4ef35787919c5563f110be217498991f83c743dd07a58874183195737338ab87c35be8d)
(k 9 16 0x3bd1f1de710ce6b10d6fa0c658af33e2610fb0b3df651d0f11143bcdde5321a6786b20cff2b0df4195e20cfe44c445e6ef4350e8908eabc81b3d0f898e774895bdccf2a29cc3e1a46cf743dde77093cacfe7d887a348e90946c4c43d1545d1afb678e93edce10f5fc343590b44c4c234a624f0f1c293b957e43cf31cb0b29679c9d12fb57a4c49cfe164556261a61a7767843e0e86a1c7db9c55626194838388386b7d86086b0dee7f37d664748311d3890f40c87c4cee103a19bf133a436c1c524930d41a348186513149d3581d562621665839de4250b40c6fa070f748339066d1a61a870739388e9d43a4ea83818939ac8988d869dc939fe1e935fa7422d860eb131e685b2c879e6ef0ef7b8839d4fe39d073bce6b3107435ee21a836f91341e1ec320637c7b22e1e474ea4350772afd0e33c0ea7393afc44d074387543d7f0b10f3ed1341cea7f49a8424e6f83a3e20e7da1b273f8cb0fe226171f10b49d12fb578b30878587520443b94ff070ce1fdcafb738890ca22a848e79399cf344a044d48a8659cc2ce73a888a134179a1ddea3)))
(br 70
(br 130
(k 9 15 0x2acb7156cf2868f93a50afc79a7aaf89a0e15e4fc442fd564f95f397d847e235522644e562bcbf3ec7993ee9938a1d8444e865fd563f4104f95f2349df674ce48b5d08f898f37d8938bf33ce7a1c4c7393749e8222f613ce72fb22e5f99e4e5cee9558cb19e63a2c8f95e41d9e911ee7591647c749397dc9d5ef324e8382be9f4124f3974c3d3649c46e7246e2a5da4e24f418f9152ed1f070f341d4f20ea1c9e8248d279cbec8185f8d93d4e52d87a124f49eaab39067b3a1f4193ba53e811277989f818f315415f27798a10e6b72be360732ed9e49d5ef31ce24d9e57c6e135515e40cbb5f91540cbb67a1f618983fadccf2fc40e3e40d7e6790373aac2fe4e63a6c26d134891347de6af2468d881d3e3e1a4491164e9f74cd47396e2fc89b3c489e71f2261e7278fc3e8211f5bc9c8fc0c282f38fbdc19e3e88c3d3646c30e962dcf74cce71f28630c33bcc2f9ce3e7d91f83c9c1ce3e43e562ab1f93c453ed10af2ec9f2aaba3acc709ef71364ec9c5b95623ef74d87726d5e9109e2a64f2464e9f17e83aee8a29e75cdccb41c4d5564ed4f4ec5ca79869d96e878eb17cb72bf4b4f9355588396eeb0cf0f4dcac6790f20d8e5b8835f895b3cbf55887976bf5792b41cbf0fb2feaa2fd07a99bcc70695fcd53e19c5f89d879ec878ce1352219cd2af4dc9e730d)
(br 138
(k 9 13 0x3bd0d0f389c3c43cf344bec44d7687afc33cf326e95c3c81afdd242d2343c87bcdde0878199c8b0f28f9d2479cc49e930f838a3a474908314c73a398e83b3c8394193bcdf643cbf1f6879355fb3ce186a7c4358e3cd9e22caf7788b1168319e40ce2384e640cf29f276778452be9dd250d839234dc4365e83a6f3b2735f8199d7e2bcaca4ec713349d7e6398c49d7e4dd275789119d8f3b15ef315e51d3b2772363b3df62773950489cd49ca4620e674e523af8671e50e6787922c2899de7492762be730d87a6c26c4c4cebf8188b9498fc246f9314d57f0374893abccf2aa5dafc1dd9e26f315fc0c3bc3e261772d17741113a3a835524e919394d54987bcdde43c8fb3c5859e77a1f471de6786757cdc81a1e43d63262f357c5c26d5e19d7ea1848e9219682af79c9df648c6f9274f849d17a1aaebf5d89b2fe1f491df3122e9dce61aab)
(k 9 14 0xc72dcbf1f6af1de31df69b1de7d8fb8f82dda3391be7ba4f5d79aaca18df31e561072343d7e246df39c46d9e5f8af6f887aacaf73d7c4d95657855a0cbb5fc9e260675fa6c79abc489e6ab12d4ad1b49d56bb77c243448fc4e063bce72fcfb22614c77778ab112af7d9b41f6f34f877bcc3ad2779c7d56d18892b0daa4c4cef849d489811e791253e50d260e41cfb15e7dbcc898f38f9073ce622bc9f7d914899de3cdf6123073ec579bef34d8f34f91311779bbc7b9399bbed56810515f841bdcf34d87d9d4779f6f34f8b7176ef3ed56d1888bf39c5b97e2bdce7319e45d7ebb0b72fd3a525424db7c738e7a594927c9b284e6524a125a9b27dbe292a15dc1c3aa5650e96798bf15e4fb9ce62acbf6f8a4a84286658baad76ef8489b1be938eb37d368322ebb05dc2e4e7599e9f15e33c57ced365453f230bf9388f7b98e24ec74d95e4fbec7b9373ee7216f173bcf7a589f136672469dcde4e3bd7645d236faae1b450df898e91965fc5c6fa266889f2fdd275859231553aafc5057e37e1e2dcbf2adcf138189b19e638ab48dbf2b0ce2ad064fafc2bc8db3d56142bb176af15edf91823b3caf14257aecaa92d5bd424db7e1e13ab70eb49cfe87aacaf7386fa0d0f15650aed7f1315e8da1e2ac9f23679abe4e09f1d6ae979e7271cf1b39893a2eab2270f2fdbe0ca229dc3f8e6bf2bc8d9e645e86ab0ea79a7d76ef8482569f9189d87b3c43d9e5589b2fea2391363b8ce2fc7797eab5d944818cf1beab2bc57aec4255167a7e462073924e7595126cab6f88fce6068314355d3737d56bb27d7e2fc6fa6c4191e57c5c4f936a8a72cf0775daae9c86b14c9b20dbeab879561b35)))
(br 78
(br 130
(k 8 13 0x1071314241cac2fcd23aba410e4ad135bd05392c8cf10389adeba46d030e62fcb781c4e6a31c858e742e4ebf13626e4ecf04590f412c88ab7749949396e24efb17f1317e5bc7c8a273432dc226870728310ebfa0a73272c85fc0c504419ed9e5f91b73c4e6b5512b43d0310e41c9e8221f031072718e679275fb2e6b251339583acee83a7e4e5f8a1bdc70c6d030c7618f64fc9d0617e7bccc5fc0c26e070f0de8787b30d0620cbf4fc9e521ec49e1e5d21630c9f1ee4e42c958ee4d9455760f274986323c47c2e2e6f10343c4393f2734afe730d)
(k 9 15 0x61a1c7b226689d421687328df1ec9313687288839a3271a30b3ac94899138185118643c4dbf3510d5b9de21e869ec876f8932dc45186678455bc3e4a33c4d5e630e1e87107489e60c343c961eb7328df33c43d6ee9081a4d9e207372070f5bc4c2cca343e12ef24696a3a43c8596e43e4f4992c1ceaa122e41a2212218f27419461a33cca30cc712787a7c688d1aac44ea0ca3ab0c87a0626dee8f1393788f3ab1c4e503a190f4db3c1ccfe85a4e9f92bec22677a1cb70b7899117d8a58e693c25de445a275aa84fb442de267d8a3778ee9591b3acdf839a2751de619075b9968a047c0d8611e3f8eea11956f13039adc9f84bbe6a1950308f2de071311340d27619274fbec4f8a31d69f85859d2c47c0d6f070f759903619070eb0b4fb464ae721a13e556270908ed044592643d5627031061a6aa50c366a40c85c3c1c61e93050a831d8190387adc3690b16f0310f27348e29f9290f10b41894c0cef217251be81cd61e873293343d271d66f92b4764e28439adc4bd1d27e9268c9e4b070b6a62a49fe4e2268b2e2876fa6a43ceb18f390933fc9c9ab7e4b0b1a243e923467242c83216873291d50a6a4d413d2643c9c399d2b7aac0ceabf))
(br 62
(k 8 13 0x3ec77b9c44dce1cb0b21e729fdf63ec8788aba48ac4d0d5dc2d7e9310b8a9ca3850b1fdee778799cb173dc79c9d5e187270ea72c2d8e216e902ee4a524eb2d858915bc1c49e8a41892a5b0b49ceafb17610e65213553abbc25b0b2de0ee573a8c8990977a8a10b2de1e10b5fa4d76459282882de3b074242dcaf8ec2cc3493a9271078eb9c3f8bb1cc7f93afc0a3a5c1e162be4e8710e8e885a925186addcaa1)
(br 58
(br 80
(k 8 12 0x5fd1616e90bb858bf81c4c2ecf7126438873fc9e921770b13e43c9c879762fc9f939fcb728646d033dd6f3172c1c2dccf2fc8d97681d866b050ef44e6a5141fcb73be8b49073d562621c770e743d3d2b77cd4a309126439de43d03091bdd272ee0f45a483f9035bc4c87bbcda40c47cbf81ba40bba1b9e12ef2aa2bcbf2dea616edf6191b43cdf17f0373c4e6b29085aa6a3c1ea23dc5fc0c7f206b72067d95383c9c3fab30ba486798c39a06b720640cbb85a3c2c88252d27289fcda08797f5936c2c3b97e5b83196e8f36c0e6a16e3ec5fc0c3f96f07a894481a2649df649c4393f0b20693a96b783d65cb25)
(k 9 14 0xbf414216897390b5fc4c4157e3f939396161cb0b70bec77a0a37cb323c55612ef7389322a939fc73bbc828d18ac2df6910898f88fb1dd22dd1f2cce90de8f83848e1285acc82c7c2dc8a11e7f0de0df3947c2d020519ca931d4953172c1c1032d10e9a9955584bbdce45477912450c761b9447847b1d8620e7ba3caf0a647b1e1650c83d1477d3c44c9dce817da8c2fce7839f62dc7d8817397f0b928425d277b9c4961e88a2afb0e681afeaa040c25de1fd0b3bc72a460ee710fa78c739e5642c41c9e0efb1de70a4e49cef8392585afe5a256455254d63ed113579bbc8a88323e4b07092c2ca2c45a277931253450eb8596f2583b9c22ae12dd06384e64d4758c79397725456161d30b2de06bf0e149e1e838f31cc3fd5622216a3c9e4a49c7f24eef8abecf2206939a3251c2939125f85bd15590e72768c7c948b71ca40c2d29272e1b0929b6870a4e813464b071234961641d399392525b1170bec1fc9ca8b0b07f38c9d02e982a7c5f9be7b86797e932464e0de9177884a456e226b73bc206d18f8cf2de267d935345de912b8878df2fe067bd552d2067b98c7b9fc898e944d22b78e9033ed0f3dc7dcb41d6cf47e87051f67f08fafe066890f455057dc9c8aa2284849e8b11454f249d0996bbd3e125818899fe0a40df7432267dc9c13f5584bbc0e657c9e267d9de8920a47c9ac15037488f899031fd277d8968454d4ca53eab0977a45ceab))
(k 7 13 0x16e434f20af31eaa2be1a2be4a96a05f624e21e064e54183a057e9b0bf868e714170afe0e3cc43d3621f554364f290f724f0f41e4a1e61ae17da7c136bf39e265049f39c2830f4d9ce49d3f257d8408f29b1035ba44879ee1e64e9f86aac20e9f4588f1fc86adca2a1)))))))
(br 116
(br 135
(br 103
(k 8 12 0x41c4ad4b090ee2560f131063ba567d887282778988b2728aa4e0e29489c36a28d1079d8c799911286a224b513d89d2727521243a0e63d7d5138a6c8a94111b15496268eaa44462a20cb323e9b41e3a257052961227438a34549bea11618aa4626b723e24c338a55d96e1fd3e83958235e69f11a50a4c4e9425d93e20aa12944454182a75265305dc15420f24ec15154f83fa854a838382dc2760a3c9ee662bde71f125a3a9214b0941525a0c4c47509528792832d2829d829118ac1d361d49f176a109b2360aa914182a757f27)
(k 9 14 0x81a0a947794124ab1739be37cef3facc23d520f3114e87f21292a2d4ab705493725414f627430a5566af226284b12944f926b58391313f2b14220d4a414389e484a5ab54fc1e4e14f2bd662cd1547cdc508775290949d3e25525415cf2b858439ceb315f1310573cac52a2a39e0a22238a1c9f5ac1d524fc73acc55c54284e73d9661e62a09f96a860e950f32cd3e2822769588c1d1549ad495a2a1ee3a20ea194a95debb0935787b41d3a4542760b074f857c544a9274e88abcd054fc1d1a2567b4542360a4ec1d6e24a82a2a8f22a8f8274f72795a0c8abec1272d2362a24c8d25a4e9419da0e0b07548b19d484a0c444ea7911f3380ea73aac25053dc8c3291a47c94a22933c87323f530f32324e9382c1c22c954191b154db1c5aa4a087a7aa48312736896a84ea25aa924e549f60a10e9b21624e4ea12a56b4d3d884a6ca127413aa1869d413a8785c9411a9b2849f2764e8589b28493aa4f70511154828a0a674d8338f69b216a12a50e1ed0949d3eb59189b2a48d2a277a4c439294452d49c9c4693b4992743c245b94154821d0458e832d2764f05838468ab27c9da6d02116751f4aaa3553110bb498ab46ac62abf))
(br 95
(k 9 16 0x49c2864e5dcfc5a84e93ec713adf2ee470924699a2a22b1d15631d4e5a93a838489d13a3f98e459d42c6a963a4e8382c5c1d64e09daac9d9e8a80ea9b284fe1cd3b27142df91867a2a4f977270fe275be5dcae12ef0c791923938750431427324ceb278b92b4ce2231c4c5114699c31d36549d493a7e2afb13661915498a88cbb1a6c91a849d3a865a6c9d4193745c4dd52750a98e8874fcfd1621c634c48bc555e2748aa6c21d254ec7445879495424c445c55364e9d45a91d495524ea0dbe49c3a96b311631510ea924e9f09393a7e91a85770b1862872d8e94309f40953159c84b5427520a8d13e49ad449886678875a8b17a8a133e0a9d13a2749b284ea0b13d5054e98e8626c9d09d7ac76462748296b2b142284714e9d5261d48d24c469629d419fe4e1f48aa3427618dea82ce51aa711a49a3a3d6722561c4ea9323a468e23d5628393a744788e98c7322a7aa0d1aa91395e91d4549ca4f054689d545152223891d40cb4ea9b1ea13b278282a65a9b0738f87949c9cea9f6388aa3458a748a8b54dcac4688b4d9523d53b1d1161c53a508a19872d4d9d44b4ea2d422cc643a354e25af55488ec453a836f8204754592343aa477a4ea185ac9e469f2129388ea2e8622e46a124e82896ac62a284ea24ea15aa4d770704e888dfd1a6713acb26edf91888a349d98883a2c36902a92620ff3f1315ba2e2a41458c54ce8d11a1c491916814d8a8a6c8aa2d52752624360e9d9c8752d449e0a3d49fc151a19cea5ac8c44531469313ac547a96a2d6522a30d445153ac1c5a85acc50e285313a9b53e24f0748c2c49f21cdb250cf051531512643ad441d52102a91c53e509d57703)
(br 115
(k 9 15 0x3ba8c41dbe4c6068f21228c869fe4e425354a53181a6c8689b8281fc8723e76a38390b137031294c52d51c1ceb3920e848a723e4e4a983a8e360a54e63ea3938a320e8f129839fe0648d3144d0b2c29ec2458d47076fa0c49ce63f9bf2b1f641439953078d8a511f4dc2494a0afb14a82c6cfe11d8fc2488bec8e91d9f8a98dc1d46286a523ea323e4d966910434252d4d953076f90711e4353641c3f8ce9b9c9d40fe9b918a72129b9889506fa6ceb4583a4606c309f0f64fd3d3616e37d37458f826e9b1f8289f2129b137238191724f052864d9529989f4c607117db1c4dd4a2d4a514b230ea13e5a9c686b38485a94aa78189f852c9cef2b0b0a1e7e5783a90e8ed3e12b3858a54c41d5261d4f61d54b272370d07798a5614a9fa62758ec2dde2d45a94a46c91c252d4a8df08ea950763038c6ebe9f8956f97caf9bf3b21e867f13b27e5fa084a94f3acb6225c4a58eaa44fd0d0eb1d4c6370b13e1d52658d2a4bd1d84891254730ea94a8c8ea52938dbbe0ebb)
(br 125
(k 8 13 0x24e819eaa71432a4478a99fc55461229ca9c2362a94a7e0614182a7e4f072268882454645d862aef2223ce3e8b9174149b08d3dbd64e3cc9f12721c4d5e71746a462aaf222156468cb618a9157a89b4445593715998999e713137110f69cc5c4d88ba049146c555ecf2624d4536564f9232733c9a95253e4f23828a794c49d472b12751994253272c72d3d99ef58b867a872b12b9f99ea9136235533340e2209f98c441e53f2909527ce626e569c90522ef554cb44a9ea2444fd060b2783893a7c7d09f2be4e54a5424f074acfa41cf526d2a8315e15f275183d9871f25acf2bd366507b33d364793e2a4245eaa727e7e13b7aa9c7aa7c444918fa6cce29c9f26d161ccf357a362ac7)
(br 130
(k 9 13 0x9d4fd1510650a94658489be268aabc799034541ce069fa5650a956e22af357c7c42c8d5b88d2455f171068b92b47e7e0a748cd49b136a90cb26e9e9bc9e46584b0c7c548a93e9274a89b46cae2ac7143282a92dc9f5189f26d634e44896388adc20d2b88aa58e2c69f2821d4b527e22a95d827e6f48a8c2a622bb2561527da284ac46764ed1ac78a94112624587392725d93f4328220c6f0e29f9cc2c46942254a289523523719c89ca9cbb0de41b1c2e90230a7e82a98d8f307b3faec07d37a45463fadc24c4189d379ec29cdec32728d488830794d9d49f92b96a548d11a3ccf69d8884ebccbb03daa51a47d2a4ea0e82c7252075b8ca479235220eabb4a54257450cf29fd344ed14b19772d88859d2a6125a3c9762ecbe8107f5da86829f93c1c54853b1e4613632c5ba6d5f338f9350c7a7aa6361a452d424acde419ec508399533d4d53948a362e48c4d9536345454aeca08bb5091a2854154c6e0e0e6157473f90754c6c8da7e0fa7b2344dadd22af0a0cd68e2860e54aee261ec2be728d0be1e60e9f14f1072b41e72256520de419ec83a7c20ca726e6a41e728db8a446593626d224193e1371327c234a93d936f3579075da842753613a539374b176799bc833d923136f30fe834fc445d80ce79498e641a7c50aee0e1e49b1427d15e2bcaa951075482db2c9b57a343790632d429d79d064ecf)
(k 9 15 0x57d4a3a89143b0c37d07488e21c50e79a7ca71be47e1249c96a12df8388aa2c7a8f583b7d4e21a8b4db3c29dbe29c53c25e60ee8aa9c8fa6e0610258a560ec70bb166af4961603baee3693b3e1a2ec7aaa40eabb7aaa29e842d7675a2c3419e9320d768686793ebb7ac9e0e4a4a541e062cc2395e6f976cf0958fa4e1beb315e939be5db3e2633e2f09094aec812a4ea27c226ef94aed2a28c54b7c9593e27dbecf09f548a949d2abb7ac1e5a40d270fe93aec5da9c86bbc839074749f9391624f075db3c96a0614637ca60e21e1627cbb2ea4eca44e92a10c79274eb51868a31353891a234fe83244a1a5683a7c538951d47183aee12df91a848da2a2665db3dea0bb8db3d1508a8ff1b37ddf23868236834747c8fa8616743a388d53b7c14aa78d89f8f8df2de562dc8a92b1f1771396bbc2359e2c49aa35be2c51d2c26fa365b17848468a5a0add17046b2e468a841d054adf81aac3887122e7e42ca0aa636222a9818a319c398cf3748c94cb64e1167521c4a929509fc88aa4439c57627c548e28753893bcd5e0eb0d12749c2449e22f3127839e61dd564450b44c988f34fc1d164dc52c9c8a9dc256222767f1de820ea779bc1d26bb778f513626d070310f0b04dcae2627e0626c2964e8313e7708391a1e1627c8d0a126e524b4ea830a12a50648d3e8783b0c20e9f2ad2a2362a65a2a6470743aedbeb5))))))
(br 136
(br 90
(br 134
(k 8 14 0x9b176a72069394b75a7c297073bd76a30834e8bb4a91d4d844a8c338ea2fd069d083a34ce21c8d41a6c9ba7c9e26c5f966559464d9d49f13e2ad1a4aaeeae2344091a6711a83075d2d1abb1369f53820c939fd869d18655a5437a969f13e539568d0e749d0761a6e56df1be7b883a6e3a22e839d46f9ee93a0c41ccf4ec749e20f2724ecf12719d2a4db7e56cb2ae4adce4ae2e3ae0e40c5f9ce8390c8b8bb73a0f4b0bf2bde31fa18df1d71f1d717177078c82fd0edf13975c1c4ad76e785875c7c81c1c75a06e7133a890739ceadf4d849abca326c5794e2557e2fce74d99c678a728c4e8f29b6fa0c8388d53aec6fa7e4e7b)
(k 9 15 0x3ad0f42c21e16df0df8594345ccf7992719e59c745992767bcdee155578bf15541a1dbf0b15333826cda2f96687a19198ebdc559666788ca4e9524e9b57bce3ecb19e2fc54a4ecf95a3a1524aafc4ab3d762fccf6589d176952629b14e4dc0dbe24eaf16653b7c37d4e2aa9309317758d67a09eeaaa793b3de7132621174aa056621cf76f92b23622a879f9be93927166df7bc759608cc9e3eaf2ec4489f4090eb309ba7c44916a78d9762329327e4ecf79bbc6785488b5d9ed7e2ed4e12a67296711d63f9367087f2ece22ee327b4f8c32fc9b3cc4f4953d8e2bb23a5da8c2ecce204955188b1164d4f4e21772d1d65dc644d0e233c7f40cf4979032ec7f9e8bb49e32953da7c8e0df4d9472b09d2e91a831174ec8746aec3c91a9f06720d4e10e71384ef5189d22c6f99cf74d8691064d9e4714f9141068710b6fb0d360ce41a340d51abb538e11c53e6d1364fe7237d39419760f72921c49dbecf1153cb853e959888301d73f9ea0d521cc75a4e87a72834aafc574a9388753d9967984e53d38c3d869b13d1ec93b7d0679a9c254ce22c549cc879ee758eb54cf4e21c30f49ceb3da7c73887418ce958aec653d39e3a798a91d62fa553ea38f83bd263fd743acf743eba8908c9943f9df3d5192948c70cac338e63f8d45da7f192963999a212759c5773d4fa041c419d263510f43936c2033c3d0e9b24c7ba1e899eaa46f89321e7b678bb24c87976813f84eccf0f2ed0e1766f90f39974859c24389b384f6690fe424e6464e133a053e9559c1c5385f90f0f4d9314f93319f030da40abc21d2f67a3e40e0e73a7c2be9e15554a0e20495a6afc96a9a25a87aab3dc30f3d88f8e74da566720c9f518af23e670f767a0d9623e8babc4661e57b3de6fb))
(br 74
(br 121
(k 8 14 0x11b04726e72a5952f713e27d9f2737c2cc93d060e8c8e11414fc649b13eef3cc3c578a3226af16d83a7caa27caf0eb7b8af93d76322746719e579544f9274559e794d8639651a289d059e6f54c1426caf6798e125a0aa4ef384a0aba548c722caf9cc661e31ccf15e9b11757bbe2afb1196798e7b88aabc4f95ecf9392737e2622eaf11657b3c54b1df6f11be778938f745d27455967dabcdf11259a2a194262af93c66ca55d3715e5da2b27a0bbcae37c1b4eb8c936af0bb22ceeef5880827533a6ce124e7bc644564e5dbbd3eab045bbcdf558a0a7adf10f2acee4dd1eef5d8339d6d121f07115779234c60ebb4f8548734f91947c1c47839d3d3efb6391749c4fd1210e898ac7c8b8aecc64f131318ca1e919318abbc4667298bed5e8d)
(br 101
(k 9 14 0x81b3c8aa06c71274fe16df1625591f37c7f4483a9fd6649d9ef71ee6f8ef41c7bc65f64ec8733de23dd561be93bdc3de764399ef10af4387f639514b4f140deefb1273dd62abaaa447891b42d076f850cf72d216779194b60f654164e18f0b1e24f61b0326e63bec8aa4eef1037d8504f3278291546c1ec614657bbcc726e85bc485b7c9b88acdd8f030bf858bf778bf81c9eaa9f1663c59e27477a32b31de8cb3d0711f3eeaa276678c9b6823ec93d5455cfc21cf78f8af11faabdcc77da245b5f7070fe6f95eb33288ba0e8b49c83c0c7897edf0e11fd3e4e91f41d36c73d85fbbc859defb11ab6c1e2a1ee6f99e4514f41cde554ca0fe6799af78cbec9d93e4399ef108fc9d3e49d173dd62ab48ce4778e619e2757f273f893c1cef5193709f33de25f86755c9d1741dbe45c7088ab85e249d7f0b10d47e0a49c3c8ce9b136735fc1d8f2b)
(br 111
(k 8 12 0x1ce9994f5d9070b127738e126ce726681afcf23ad1a4cc63ce467966f78c84aea29ec8cb31c220c9b93b3c2eea255ce79e9279cbade30d16639c2a57e4c53733d3659a0eaa15249d0b4eafc67a6cb3958bf22e4396259bc5771311a123412c445e2abb559234ad0f2ed7eef13f3d90d2cc93a5a9fa7ec62cd76246b329eadc7c59d967226cbb27d1a1872b0fe4fe169f21228c4fe17312ce5abb738c31cc968ea33a6c5493a830674d861c7c8f5493b3903fcc48f58aed7e13e709872b24a61c9c619764f53e7d27630e568f1064d88f20c9b61c7c8c95273ace1f07)
(k 9 17 0x46aec4d887a1c7d9fd525985f1fcef2cd76e720e7d8fb43c41e4e834e9761fc78bac7dc3d361fd0f2ed66cf23e206e74d8e11065dc6447d524ec144a48d1e5362a69b8fc3e0e2c487aa4a794367a3e52d394cca6d3e1e9b7db1c22f2b43cfe4583f45d76534858679c8591961e22a93d353943caa7f18e29ac7879e5361de24e75d0e0e8f8c77dce463cacaa833a0e7e3ed1f3acc34594f96c3c4b626464ef24f13aa9512ba8acfc93cb686bb54afc8c9de42d274645dbbe9a344ea207073ecef439191fe0a78905378e120f271c24eb1d06103639ce9b18f1f0a7a6cf140d8efb1ceef27ea1893a1e45a689b5c4939362f8e74d3a881bed0f679192472717743829c3073c853536709cc82882956321d61624f4377aed7e9f1de20dee2bc2c49f24632c77d8cd40dce244cd2ed03558c7156ef1ded18a8c72bcc3232779c29f23268976ab36877a7c5d8732a61ebf0734fb9c8594d8693f29b4f233317db1cf640c4e95270c3c87916c310f8185fc2d192356206941a4d52c71ee3358e42cf70e18fc3ce681a7c8797e4151a2fc8d548bf23562bb8390f227173dc42d0368986e709d619055dc1cab84b69ab12a49d8388fa1681d552b73afdd61e470c14f11d681afc959222ed7ea91de8f98e1c2c74197e9f2269ba8240d3eab678f739c8390739dd68d9070cf19878cd7ba0c334f14e90f21e67549bc77952ab59a3c7b89f73919123638b37bc14599d6f111f448f659b9e1a273172723853ef713ee70f640854a166f488f747d0642cea0eb0b4fb1df627c24e6f47d8e454bb20c466726f47820e86869718fc9ce14fc141bd1e1ec7523c859bd8e414e14fbec27ec61fd76e78391713ef713eab0b35db9ddea3))))
(br 130
(br 70
(k 8 14 0x671f6f721e21f1faaa1a9d2267d85b24e9e91fa299c5b9fda21522ed4e57845aed7f1315e70bec5f8fb638fb44d5e2ed4f193dcfc47d4e638fb5783f916bf1364fb1c4f92779abd9623e87a6c2ed0f54afc2ee2e22cbb5fa3ea722643e3e7da1aaf3dc8c15f1f45c5552b54936c77dc5416e47c5c95b9e26275173dce72fe1aeb0eba1a1a31c66bac3dc8b86ce4f30f647aed4e3ac4b65623e72c70f253cde8f91ef727b0f4d8a58f73acbba1cb45da1e52d4150d6d1773d0cf0d75cac43d4b9ec7ca297723141b687f68a1b274f92d2720d51f4e6bb190f793927a2db447e1e58d4344d6e47cf55307)
(br 78
(k 8 11 0x38447c79a5743ae8515365bbcd7a652ba0b79fc7c9fb3ce719e2bc41b3cf656c7b3ac26cde5fb3d6f2789859c7d230bf33e47037dd54a189fbcd0f1ed6e5564e0f3939bc8311295bec49d0fac893bcd0fa094b3034d505070713349e5687afd5325206708f7a18f61ee4e0f7619cf430c726cf683c9c2ce3e1367b3ae4eb74889ba66b73843d8a720ce74497e83c9d3e46c384b7a6ccc1864fc1ceb13ecf1ee9b27958e70f739d6667a0f431173797e4ad1b73adc1bc4db9cf61ed9e1ec3d9bcbf83c9e730d)
(br 62
(k 8 14 0xf324e23c939ee3244d6e9111621ab7488758eb5ba4430d6e7f958b714593abc8c9075ba2de61ec83a3d76a70b70fb579075b861add4e6f14e1ef075ba0d2214e5ba0c5d896c1e1ebf4581ed6e53976831135d87b2ca3ebf079b3cbb2a9bd1ea915e4ae2e3ce3e1967dd8c49e3ef37b89386f9f861cfd1e4fd6f2b2ec21c7b9bd529396ef3838b1a4483aedcea308a24f3729b331974b5161a464b723e28e0e65c9da225633545455278f966d132c7bbeca28a31fe968a8b71fd9a1ee7330c958439fa8d5251468cb64f07378d11cc8aa3241dc25ba2c39c83a3f273dc86a31968392752d458692b49da27f07b6888b24e87cb4458a321cfca5a5af783aa506464e12063acbb2066710e7e2ed0f96aa48fa0e384b787a2d7e9f)
(k 9 15 0x5b47990f4193f250fb49867aad1e5d2da8c8ab1f68fa8c8f966b732a4423ea393952051c1c9fa6a836d07b20e9fa68fb23e83252a8af20ea1a8c2bcf647d4641d969b32a0423caa22a7593d83a0c8a2fd0f10747bcc5b49fd553d2aa0cf641d0f2fc83a0d863ec4d9470717eeb1ee57acc539264d9190cf41caa9b0f743e0e67aa51e1eeb325623d1f49de70751d0422d4e3cc83518126c729cbf41955520af7990641e1e554d9ed022dc9c9e64ac833fa9c9b21e49cfb79abc879e62aaf31161ed7e5ba0c8aa9448f731c7d966af05567f1f3ac41b3cb35b8c73ddf623c9b28e0f4109b6791f3ec83aa433c8a9b6391749c2ac344dbed5e1668fa1a4521a555b9ec28dee1524dbec54c1d8ec348af451851a1d5221a9121aa30a2a5acf21cf22442bca6b3c8a79bba6c418a1a268b5faa4f615651bdc3ed074d90754b1c22d3654afc26e8fbee2a758f75990f4dcf719727448f6afa98758915baac3f8f248a6c9c9f686a8c24f4d4e6322574d516da2568f9f6899eeaaa9738a343449d5ed1107af8eb08b2bd363fd0c6587f83c9c5f87f28e4e75c66ee23ca320ecb17f5370a043c8de26df62dc83c9e1a910e79587b0b775afe320f679b463e5b48c9274a6db4328a9fc7e0e51463a0f4f20ee77daa53e75))))
(br 138
(k 9 14 0x93bcc1368b06548d5678abde71f17e8792b1273a8bb95afe16d113e4d89f26c95a361e49d1f1533a91b2b057c7d2b4c51a2c498a4f415ebcd562a731054c2d165d8cb57d0d7eef12d4f91f4d88f5052d54821cf32dce15b4d13ea7c9b3c91a22d0f2ec47a768ba34bd12b2ecfa1067f1c29ca2ca1aed1aa70fe2351643c96a56879d4f29b0a1cb516344f23a8e146a7c22d2d3a92d3e93725b6146aa57f0712229c9f4584fc1d461633b6388731c2bcf658c5c438a3b1c1cfe146638a33cd5f1f09f8198f071555b67619d6d66c3d3607527d470717ac78592b18e57bcc36c94679594ed8e87d54678af3784fc1d0627d7e7d1e647d3727ec7aa87b28de218f539d9d44ad0f9689b34682cd54881c1c1533945afc5f93f0f0f38f88f8790f3ce2eaf16d8787b0ea8ba768f95857a1d5f4eeaa15f3179b1d1a2c69fa8c91a3e9babc798d12f5462449f068b2e6e8b9d4f357cc5defb)
(br 146
(k 9 16 0x650ab3cd3e18cab13e3dbcd366d1364985547b447d95620e322ac1eca249d0f13ef78ca0cdaa91ce7d8f223ca093eab10f47a0ee72563cd36fb2a8cb2ccfb1ce7da8c7386f99f2d959e687a6cca810cf7d8891e4a29946d8190718efb9581b45b996821366d58aacfb798891f6930ca1ec8f224da9b0897daa61ebd1ce5f8bf5d8f3578205be8b0f123cff2b206384cf78c7478bcc1ed7e47aed4e067a9cf6438def1107539076f96e2dca72ed1e8311d25b0f2ed164ad0f2ec5547afd5237d3f0bb86bc453d075db9c419e6fb51828df6e13cc2332925ae120ecf3f8555193d25b0720e9ba1e33e7f194588ca5b0754a0c11641c1ccb368e73c61a7929681a1a1c30d5d90b3eca0a5b0754afd3e7d1665f9f63c51e7983c50347c74e7558f72f46d03d9670f6897a2acdaaf2066f9e28b0da233511bf2d1cef73f90317edf4595e81040d33639ed2b868e7688cb37d02794d87ba4eab15e7bb9cbf1ee93b4413d2b408bb52caac9da3191574ad032d0da19f37535455461af10e7868fb1be65c8ceb28a23ea3074085bd2d272eda2794f8ab39cfb1f6739233ade30d1037daf54637cf70b79fa5b0f23a4faacf118e27c7b67bec3ad076f86715487cb4f627e969ed3e40cfb25b0745afd527508327e4e758eb49c68a1b1d8384da1654a1c42dbebd0eb33e1a9f10e37e4652d418390d67c760641c3dc919d70349eab0d12b476966693f4760693b45ce3dc4fa5679d2ccd19e4fc0c4fd8e7b93e4ce5679aa5f62dcdf0f32716e93af4a08bf96aa44dbec819521667b85a4ed187927196b71f6a90eba586fb3e4e25727a68cf4dd331be8b99f2ba8c35e29d)
(br 58
(br 162
(k 9 13 0xab2c2f12fc16eab79b4432d5e11a8eadccf558eb1764db7c3aeaaaf7883d85ba5ea926e07555f84d9527b3acb373c4c2468d26e3de469f123aac75562ecdf5f9232cc549a27b73bbc31d36344914f8346729d2da26cf6a927d7e2dc9b2629f1314fbac549664d92d4c53edf262a32621f5462cd52bb73c1c1de7b32d5e0f6c7196af4d848b7d3e16667a471d166918f29f235560f61be9d839d691a3415e7b9192775d557e1367b2cc17e3da764eeb09e1ee4e5d9e49185f936df758eb37cbb838489273ca6cf68d73832e469123a7391aab17e488bf2171f3da7c8f996a30eb33eae5e9234889125e793da6de30d15e1e2af658af2ad1e42d4639ca31ed363dcf140c558f73c55ecb1de7b98e73a8c3bd1f439ce47c54cfd8e7baa8b333d1f166818cf2ce676d13683912679669104dc0cf20c7aaaa65a31de27b4f859a74af13ac72aa86a4485883a36da3295543522cb2461948926e6283a8c33e0613a9b2a58e3450d579ee72152cf19e63ccde6fb)
(k 9 15 0xa915e1ecb754c2c939e60ab2cd226d205ee26e3c67e93c2c78bdc28cf12adef5d8fb2c23c9f966b7879275f8a9274af738cf09b274a98fc3de68190f39c1e5362cd53197bb4439ccf8d91f1434e947277591b49c4189d24dce5f85fabd1259893afc8d95ee775ce61619ef119eab26e48ceb4db9c49d9e49dd6bf8191f49d5b03ba749f26de24dd56cf3ac73acdef0d1e211a55b2e4e0a99f9d6f12ad6e2342a444abe7ef16f99e0bd4e844add533f0af2a49d85c9c9f9d64bd9e98c0d7e3ad0373c4c9fa462a4af1a33113e37d2757c8d1a24659a44988919196667c7421da21b4d1988cb91a349199e59a7d5624e6fc8ccf13e4d93f2dd527b5f84fc6d0f0f6af28c1650d29ea9498b351aedceef098a731f4bd5e5f92f678cf196af9b859d3796abc5f99e23eaf78cfd030b3479394b4f70f439ce1533f48c4792d3db3ca9cec3697a81cc58e4c497a628925ecf2cc98a8c46a16346da4bd0b48b2deefb))
(k 9 17 0x45a9ca928c435e23ece733eaa911ce5f883bee522fd9e9f22677a0e3bc4fc1dce27c9320e8f5faec13ea978bcc67a0e24c9f1ec81b3d061a3074343d9d7557385b9448319e9f5fa7441d7e20e3eeaa810bf539467d418af26d132ac31cf633c7b4d8cf23e0efb4883beaa793c499bede6bd1f64c4eb8686345c75aada23ec4e9bebf39e0e3ec459364e953070a983cf45f8b737c7b4d8df1fc8b539570d11e3d8a95b8eb32c2fc9b75a46df1ce7b318a7708df55d5506197231368b9ec4ec4d94f7131a2f07488df11275a0ee14f90d0bf6fa26eb0e145d4e8991739dde7b048ee2a73188f9d847a9c47aa62f075d8f126237e7b133bc9ec1c63bec7589f11f3bccea7919f6d179a345b877abccb49840b7c7b206b75387da0473b45463ec419133ede68b0ce418ef878c724eaf79a4c1fcaf3d887abcf744a6c27ec73ddf6a35e8f31be5b923639233ad169b20643903709035b9133bdbe1de6fa2de6a7246758cb3f8ef2dcdf45aac3edc25b9be48d9612393b2de6af468df32cb72cc6596ecf0f139e264b5f66d0b77897e106bf39c73d0c2fce781adc5fc9e262fd0f7787bb2c9b27e9199f431ee87bbdf75d0df41927799de28c81a1e7b7daf479a5640c41bdd0f7d89399d0f21ef377b453a3bc91a62fb17e235f6275cf070ef3e9133bc29691a2d4e4dc1d1a3dc13adf85c4c9196667bbeaa1470768c742cdee2dc4d83d97b554eb7e2626ca708b53846a2c794d9394eafc4e8b751b9e0e0fe6399e9d18e7b0fe4da8df6831e21cedf166b7899de0cd519bee7838872ac46abc2053677a8df6910d147cef37d4e3bd5e3445b92757c4cef5586f91f1372349d5f137888fabcc718f337dbce8a65)))))))
(br 146
(br 131
(br 80
(br 114
(k 7 12 0x10ea9898a908fa88751b465b19cdc30f0e139bac127533f89f21ca99ecb739c9c1624fd7e9245c75a889b478871534ed41299fd6f032a28d8bf27cb7a58bf17e9b2de062fc8995f8c9f647449d4ca99ed7e7f93b2c24cb13f86d538931528ca4e7b5f881206799b48ca1675478919b44991e1cceb297273d9d49f85393bcd3ebb)
(k 9 17 0x1270f16243d2740d0d1b56e8312765a7c408b737cdaa52a240d27a48df23a2a34b0f2dfa3a56cb40851ea23d11e65891d46563dd161a27c4789f65d5cac893b2ea32b12d4d9ecda7517e4f91e25ab32fdbe49c6fd1c44dbe93cad969504f9c42953ecb3ce9612a13e7f36d460606da094ea509b42e5a26ce1369373ea7c44e324d9c30f6fa2c419e64a88737c939bec33aa8c7b92b8d92b4750f0f67521e9b42c86a3a0e6759fe56879e6b7a59231d50f1e61ec8f87a6c739e627f490f7515061eb78190f0f6739d43aa5633e1e9b2570b6f837cbf33ea22dc6f99e83a0cac6796f0f16e67bce4e9d2329383289b49c8b492550e08f1fe5679d4424e83539b43dc3f98d06879e749589291362cc9b28e568e9e751408eb0730b26c4a9fd3ecd10e4f88108f21e7b94a7cda19e53bcc1eea737d865ba0c40d0f4589bd44617b8538d87b20c389e68b9fa7cfa07347cac4990e3dc3c37d8683045c3d273dd9ef34e8b330c47cac37d86833cd2a49c6193f3f0b76193f1b087b0e92f72061869d878b733c94a7e362aec37bd8421f598d9492ae95d65eee119e8ea1643c5b90f37d3f43d1d861ef374fd3e09facd0e4f1fc4db7ca3ab83dc9f3f9c46193edf28c41ade5621eb725a7d8a3c4e1ecf1274fc86bf3dd44eaa90da25a758b143d1e6f9652a1b4df5283d93e73c6c2ca9651d2352dbe793a83a9133acdb5112f45ec689a772d0811edbe4793f1b14e2c4fe47836a3c8b9fe9e30d3f3f8c88b9e43a95f4f8afc4d7e11340c5c5652a4ad02756fcb41c53e415171d51e2b27545dbf1b858713cc1ecf34f8bf37ca33fa543899e5fa4c1d5be4b59e83938811e69f047974f6950a79ec2fa4d9e0be934f9d552bb))
(br 95
(k 9 15 0x7f1c2e529286aec46447b84e6465161131cc9370c3c47a0ca6b94fe0f7314348ca3d769511201a9a5067f1e46fa728b0fe38516e55e840b7d2b16e93c744588b70b94bb3ea9c8c9c22168f1c4415d6893a94b2828c8e13cc55033e83aa0b270e53983cc9ea649c73b1b858e46449c2c4b5193e9c5769f0b13190e43cc770847b941c48f729fc1b6722061e72a2d7a1bee111631d96435be1e449a067f1138a8536fa068b47a04ea1c30f1cb2707970b1c728e5818e54353163b2c20c678fa1adf4aa6c8c92d38881a8a8239505708950d1384ea8b10333a6c388fa9f25a4e47d2568219dc28307d25682e58f89393e72d045061ee104d9d6a2717d8728e240d1339502415c27d282709cabd0bb3950e9547aa421c5e9528f33832e971f23d062a449c9cb7728df4748695330d0b5ece4938a0c0d6ee5988fb4152d0691d65b5125a369395e9cb313887542c47aa48689f8fc9da231d0f282504794d88b141729fd6f032164784a99d36df126394fe1448198c4c63e7141c9d629d)
(br 115
(k 8 11 0x106a71d6879be9b25a8ca0a1d6831bf2340cf29f1d66f847c0c389630f0e258b7d360b139c3ca599aeb1620a28fa0c0d6e9d1368e8eb40cdf41903728eb1316fb353e22447906a51d69f10f8994181a756e7f2963ad3f27d9a13e3acb5be16e4dc0e3a2c50d0ea3ed9a8113b45c875293ad109b1fd4a338ea2c4d1106714eaf67216226c8f40ce50372a8c28c9f3e90b5981474b4ab7e6243459c640a6a36fc2d020fadf24c3ca7ce20fe9327d62bb)
(br 125
(k 8 15 0x87a748f9caa3093204b1659fc28e567988b28d0349dcaa70f35294e3942fcfd461cb1f43d36c70f743d3670b3c409411c53a4c54113b49d46813852a11f0b18e47b0cea09b67bdc47b1c6391e3aa8e56272b191ef749cb1a4e49ce12a5873f4f8c74fc5398f277983dcc6479634ee7ea313a539464fb1dca14154d652713e61b861e6f023e16f740c5393f274e88f1eea727d520812c4e247a9c464e265a7d1609f38b3c4fb2cfe1fc21cb19fa9c9f13b58e7e8f5189dac698837aa682bd24e33d367b13a54b0c49d2a49cfa9890538a7c4f927519364b55117b4154a04506be8b89d9389f23c958cac58e830e56587f5188aa06a34788f1caa321e9b638708a393cacf31412c64e70b954e0f398d2c51c544dc0c3a94143a0a31de7273853e79)
(k 9 16 0xa8902a0aa467a94378fe6fa8c4f470d1e36939639fa7c8ba8e9b872a8e1034f9cc6ea6102a32a4c71152ecfa52ac67e27e9da8cf3276c709db1e2a66976b1b3a3c24c9f1a258a9437dc218562953f83fcec51ce58d9ef4f246df28268881b09633f5195f1fc8f2c21b5a2a0cfcdf548df33d4b19e24ce237d03612c576b3152408b75888f045d654a54adda24dc1d5364f9524a9675291f397092926c23d535108f54b444d96eb1b4826dd7511526885d9eea323968b10fe45a7c4594a51c9f54d1d548a5255628f0d117ab13f8b15d95134552b38c837d3637dc29529430dbe9d0bb6faa46393e5b9f44f84e9ed3629452aa56f1f0fe5496eb30bb2385dac4fe27cbb0a2c7548a915236a956e254a52a5c28fa0852aec8c8e2295c2c7106344389e75110e79d064e2c4639622ede68f8c86fca49bd65511be47d05c29f08f1c283368a894ca4c7d4a24e81d041fca68691f514eadca48c3a69e637c8f436a2708639ecdf070b1cf65bc7c4ea3e829b3cc3c2967d3344e56e85a76923349b28c9d5e84fcb42ee369f8b39cc6496a730b40893964a32945b94ba4883858f393a743c94b42c8f907274eaf42248f4e906a915247d4a32d1f10637a5a8f4a82dd524fa0cfa610f723ca3af91b4fc5d91f398c89f2ee1612d63a6c5da9c8f94a3ea7ca3938bd1bd5281a085993e458f327d474b33442d2abb12a3a85292a8f0eab341aa447e8327688106b716e9fa5bdc20d4a1d4835194151c3cd2d3e0ea831074154c6cac84ad053f2712a1e53e52941292a0a0d530f1522054a2cc8f4ace5c305)))))
(br 101
(k 9 18 0xff39335ee26c47a8dbf0b067a6dee19aaf0b366bdc95a6f2703a94a36a6d0626d3e95a3228e8791b7e1627cb719f2381a845799e8683fb7ccf8185b8ff41435eeab24e6f91e8e89d13a4c542751273aabc1e4af274ea455274fb1c5088731d365784e4a2872c53adf8584aa6c1374142d0e9d0d12053619cab2c52a0c32168768a82510a2b14ece44d942142aaa83310d143c8c344fe49d0e0fea15bb3d3b1d0f24593a9f13120536141438a0cc56e514e81fd6f3148d42e581afc13b2b04ec9d7e51d27579bf1325e938cf6888eb3d3695bde1a21cab3cd2f0872acfe4dc744d93ec707514143a767213b274f83f916751b443a763abf1123a8329125fcfc3a9e65fcc53ab709f3f821cf78e9fc27d7f2709f99449cfe4391ebf8eadd3acf81bc4818a56384fc0d473ce3e4b52b0a570ce62e31c9f2bcbf0d14f97e27cf357a2431d3ea593840d04f115ed11a2106959cc3fb354278acc206834ae8268a95ee49d030a193a56f720670a2c0f6a124e9f3a8f327c4fcb52aaf12741841c9d422dc1e6651a47d166832778a759f050e11c2891e612a50b85cb171e6256321ca7f1e672b8513275791911e4c53f3fd1c9f91e579314fcff3908985a32e57b82555f1913e12b3957b84aba8e7b9fd9e10b28a7485902a323223de6b123e47a948c8f54664e9f63849cd29d093bc53a12778a76727512763a7c508c78c90331cfe27ca0a74a19392712aaf70b957efb)
(br 91
(k 9 13 0x5491e50c3c285be1d5d70b04ed0452b860a504e15595138475a757e27452c2c528da4ec0d42f521e21e6d0f120c81afd16755481d5cf0b106475415591d738549d57f030af2a4ea20c2a4a3a0bcc46d27a0a7d9b050add65362a57e0ea9f0ea5e94136a6e3e2f4579d51e2a5670f4481e68f2dc0c24e672a63e59c3c3fb9c1ce9ba3c8ec7e060d71f26c8f0feb387aac1d63693927858551527507fa78a947c2dee33c36a3e064ad370ea36a3c4e54b3c69e0ce8954ace1e8352b444c4e15e87915ed138422d364f91f51bc42fcfea13a84fc1458b9c2c6062c53ebf0df9597ea13e9050f258b9c58afc8ea568790f67881b3c1fceaeb5fa845390e479123dc3dc3d364e437c750f6793103ac760626e1ecf24e87bad7ef14ec3455882bac4ec9d7e13b2773845afde206f39cbf33a2475a3c46d1e49ce72fd3a33d3f3ad427f95823e9fd057e14a7f275cf0313a39cab1514fcdabf81bc63a20a78aaa73c6c3988fa94a13fc9c3c63e3c67e28b1f49c152bf44cfeab031124d9193c55252942df41867845d067e1d620d9f4193c15e60830898fafcea1c2bf3e905384a0b3470af51ea905122a5057a8b1a278abd129b0835495e2cc833ea845090e3c566478a0aa303106df3c5162248f0fe1551633a0d52a520a1e6a253c939e681a24819f44591e3eafe8233d42589334bc57e7f6113fa3a5f5120b49136448891ee0a7990f4178a761f13)
(br 111
(k 8 13 0x54b0c478b13ace14a8739d53648c73bad430b0b11374109b79a84206828eafe06f515e13ae71524ec9c50cad1d5f82c52abf24e49dc28ba8576166a926ca71365387b186750953fa9576a1058a54a15dafdea11d43d54e781893a85e62fc9b1661c293a8576f327a14ae121e923cce114a87a0bc61f130e72acbf26d0226c73a8c7d09b73a74a2051a78955fc8c26d02eb3c88926c288772249b3cb9c26cb4a74a2bf9889b7092b17f0b3841ed369d0fe70a547090b1fce1298bb3ba5613ae743d36545313ac7b5f9d54249ce116997a6c4d8678f75170a843f916538c3519274f8a728c8da7dc27d0fe27e4e4d8d221c2baac879ec75a7dc2951139888f21c8911e3fa732b11275afc288d2438ea9b6189f20ca70feb311746d2b9a8fe8f18c75a1e9b67a75e30d)
(br 121
(k 8 13 0x19ea115e6390313b4127e93a859f0508709d52a9c53b3de2166538a513654b353ef706f54b3e0a12710ea98fa7c3ad3e13a52a7d528f033a247b0ea4abaca54f89d67a6c4e952b387b445da4e153053c51715727176a3887549474da4f0f578a3a7e09d379074193c14275062a52750c3d9f131275390f15243dc31707b7a8a94c4f1385122247b4dc9d5e4642a62b3f23e9fabc8c887549370f6781e2a99f8af93c544fcaf27e57bc4f649d6317044d055293c3c2bca694a9f93c658efb)
(br 81
(k 8 13 0x23f0322f052369393e24e7591e59a7c4e5d693a0e1611e830a54dc7606e714a50d1f73a0a4f843c2c9510b59885a3e56a541bdc5095625717256f747e0af50e1829170f2384b18bb1c47d4326d1259bdde24e4eb1e2275a31f09d68912a711747de27b8f71a33985acc1eca2349624a9274e57a4c481a4f512633911f3dbc4ea72a6dcf0d09524e81579ee2948ca058e274a5738f70a99fb1e5611f0be7f61bdc20672e70de42d02a887111f4d9466230de2c73a87a9371f3dc7ba0693b9c39c8aac6be4141c57a409631928258c567e26c54a1ce71367b2c63ec7419172bc9c95281bdca890ba5a7281b9c4493fa59234fd319c84fd03412c5318ab1dca1e27097c4cd234adee2a4e7a39159f8a942cf58f82c61a226168cd350593b1d3efb)
(k 9 15 0x2c661a6675c3c2261e43d638a85dcdce775c2c1cec621cab998a5618a5598ab45dd62324d952b37b9170a573c6c2cd9a54bdc29536295530f8287bc141d67330cf227c5493ab341c3c2bcbb99a1e4ddd6bf21e4ae661669d13a3ac49944eaaf9cb9e162ec2954e20d9ef11628f91f67aad0f14e4db9c3f962549362f4874fc893ac4763ecf4eafe06d105d86395e758a9d6bf858bb1ee47e82ab2828a9d667afe060eb5f98f0b25a8dc5c33d769cc0c384d134a8285866c650b38452aa53ef782bd431caf2ec57c54eb19e13731156eb9bc0d7e2a2f746c4c42c53ab37b842d5e7575ce41e4e5989d703738a89fc599d63ae069b3861e274d11762ee1ee1828951b48d8cf819d69d0fa27c819d687b0c39a067b9d6cf4e9c44bd4f4ee0618675d46562c47525433e36819d69da19fc818eb879ee3dc75c3d3a9b07557917758cf8d875d461ee178c3481a0a78882aed033c62e3c43ae2eab57881976a117681aac75a3681881284e15dc159e2be3d6a2708e58fd5c58cbb8aa6622af59fd1c5786d33d7633e07175f8a115fa0a5ea3bc4a8867708b5d05513845dddd0e2c2449c33f4568ebf878cd2367589b87bc45393619ceb4e8a1b94a53acff0373c4c45c4fb3d062fe26119a3b3e66131739d44bce70fe1ed524fdc3175fb955e45c8aa2e85d5d3f1ca632722c62a16317b19cc8aa8645d19b1a0c4fe728a93778b0c85a32a8a62788e558ccd8e058ce4f1a195270c5c44878b3d370d13318c73639670b27219f514e466d1dea19b3fb1c65ee2c6548a54da7c4488fb3dea4d91f31ce745d7f391124d92f39c58c5d7ee5818b1162f10b38c8b31b537411363894258858b1d87591352af414384d96315a3c4c618f62a51252b861efb)))))))
(br 156
(br 131
(br 90
(k 9 14 0x728892347b54a522248fa343f9375d7a873a8c28cfea521a9d0df52a6c7397665a36625113f51867a4c871fc33a5a72a6d4a19e439a52a1069f21c3f90ea513f19d52891be2cd264a4771fd3e46c20e7f1f21e5dacd0e95a09843d94e4a53a17e9d2524a5be73a6d86394e727e73a8ca7086799164f5194a5664a5f64a6c2a94383eedb290f5348a7a1c8b94d842870d94a753e27c41a9c4d94e4fb9c50d9e7990d53aed1a711be778df29e9daecfe30cbf0be41aec33acd5211aa1aec6f86743acd4a2a53f166bb0be4fca1966bb4a99c1867725283a18678687f59b7c435768c905858953f94320d527b0672b8fe15c7f9f9ce50ca79d6b32970d5d9c53e3ac7f19c41966df019a7d66235510ff4b86aec2347f0bea93d9292ed3f38a2d4e21a8f8de434fee71769490b1fc8fc9cee4fd06166bb38a7ca1a32436a22a30d2a8831063547c8cace5adf22e4387f19c6f3cc87598e786bbd4681059916958a8a31f659a56320f54f53e51a0419d1b22eda37dea9eaa421e54d4333916bf16d2c9f687b3cf651a565211a439167113e43b7c42d1661926bf9f8a72cd4ae1)
(br 70
(k 9 16 0x143688655f88db45cf450df4ed1721ef34091f1fcdf43d6239d0f68a9423c589c27b11e5dd952a11249a7cbb31ca708f99c9f63b2c589a2b710e798c7709ec1fc730a230d02671b58e8f52c645893113ad109d689d4409224789f68bec26cb1338a78d93ae7a2c341a32d8f82a4c68150454b84939768189d2a696d18e8bb13ad11365386f88b67a054a1c57650d1f68cb64648c48ee32711e3464f0d7dbd4759c237e764fceb1168da7f3b8fa62176810eb40aa470962954796d11e5dac61a086d8d627f2a481a2c31e5a2a4ce8f0a73f89da54a4a9c9f45941385533f282408e20e7174ed62bb5f8e14756d28258867709033ccc39fc7c708f63852a8f4361e27e4c4cf0322e9d8c39f93b13b9fd04cec70cb33d4a58c872333b9fa2df71508f5488da1e9d136538a79fa2ce227c7f1f6a90a73daecab94e1d6a73da2c22df627e8b2c675a76bba1d8449df6a1d0479a868c8fe11746d1941b1cf354a3d021719e9eb6710b639278c9eafb13f0d4888b17e67aa41ed174307f93bec54839b1cfe4ea32274a98da3dc305)
(br 95
(k 8 14 0x14349d1922421acb1ec8f40a6c4391970a7c7291620a729fc196861950672a2d4e11ee508299ec696840dce7123dca7f0718aa0a1c48f72a2d36bd07311e23e5a23dca7f03f11d963891e8b408e11cc1c3158c8e182a2cbb4f9d411f154144d91f4591ee55e87b0eb31e863863e830f64652d414e29b0f5b48f5969158ca0a8b3aaa4819be384f61c27b94839902cb0da7b19d8e186cb4584188f39b848c88cb44f6bb4f837cfe5d99451d3ba18989fc8b85cb419c23cc2833f828e9d98e869199c834587f2867b2768f5dc6562464a0a3c11e9fc15c27b54a541a2751968a16265435ca2c32d5040e29321c9f93b45ea31d0f5060a9d)
(br 115
(k 7 11 0x51c3522236913284f9520ca914d99c479024f9531b3a8d11a28e9950d4ed14a8a62a08a91fc9dadda211eeb1fc4c48f47e36a310258aee32a5081518a515252a4c8ca7d76e519a7293a0bd44c668214e7f13ebb22e8c88f277438da8d021948dc6433a3628d7a4ec352305)
(k 9 15 0xfe45a6ca0aa4e109f5189b09b61ca429d866348c342169d3884d93e7f216a32a5022549d70acc2749b12aa9af848a549d8589da5451a044aa46320615195295275c28f18e0ab1541496bd59a2ccc311e9b0c723e1631c8f61a8c49c7acb50210244b0d293455220b0d3d5229f3a8d1414939ca82c3454a16709059392796bd53a24e8abd452d3f98823ede9fc2c27d47277acb485a4e70c143955249cce27e63cee2a31c519873f43d273d833a7c9b28c519628f48c652a126cb0ea72a8c42c52c65961bd1f51a1c5199aa713b42c7f5287f186715384f14a729164a9225f10b465026f5183d946810f633a9536c732bec47d0d4d84fa3dc215281344e14754a47d0d25aa9166346da86adc45b862a0750ba9510fa0a96da274951945292b417aca410ea51b4a2a08c732c544a53a24e9d28c34394a5329314a9512474349c1d53e43c2deb2d7d836848c357a13e51a04a93ac5428e7e31c5d916a71169f27e5d87547a8d0211ebd54b942f4e16389b17a3da8c5eacdbe1363ad66df3189f31c59b7e7e19f4319e4fbeda2166df5d8912ec9f0e13ad3b408811a57aa32a418f1530ac51e950655b91e2dcfe0d232adc9f0d28f51881345525da96322749391914f27a982aaa4f605593a8c8b2a53e23e1628c45946a1a6c75c6447c2ec28109b586ce43c7f33cb759867a55f606f8c90b464ba9547847af493a761a91216409ea204a51949d8fb93a56334116613acf3181531b63a551e33c9b1165952b860a83)))))
(br 134
(br 91
(k 8 12 0x68857b444595e51bc4ea8919632c75a6c75c14de2cc759bc544f74d945ce11459c74e75584d966f122a82a0c3acee4191f598144eb510ea37bdd3657b9c3a945228ef8a85516705166759d5ceab5ea442242c6aa4aca282acdce33c1bd362248bacccfa7cd4a7a2e93c15e220b274c42670f07597c0de2cf5fa74688ab1d517988b122c48a0a06f48c154ec3759353d5311365389d47bc426ca745b459e2acaf2449d9d65fa1e8bac62a8d)
(k 9 13 0x1ee2558f190b18caac3acea72b9c39e86858eb48c1433d3a19e9d8284f9ceab19e9d3a8cf4abc47398e106a72bdd604ed0e6af114f78c159e05158c662a8d1ee3bd5610620ce528a74639d5f63dc3adee8ba460a41482a747b93163a541dc833d912759d5e23ac2ccaa2ce0a910e2395054493b59a744d906244f14c5123dd6647c9b759d5ce3bc3ad0247d12e75aa8c3c58e3ec2d5022c52abf9383da34e505177ad662156750912c632952d47797e6395e48857aac57c5d628d8a88babc558815abbc1627f4187f55bdd6611657a7cb5262276b54092778a548d8ce3dd2727cfe40c9b458673c55e8d2623eda217f03136f749de29d67b2c3ad1a4a8bf11ba3c65ea0f69594e33d8c4f94f1b1de2fe1673abd6a204bd1d68d43c8791d8c91aab15b2cceb2a889232b33aceae74887ac64b51ee8ba1e22e91559ce2368ba056ab30955588bc650f4696acf0913a92a3d49597f35468815abaea22249b0ea4e92abf39d190694a8e210e9d28ad66219e22dd68d05f5985121eb3106cf4e90f45c53936eb46cd42be4e27e163ac75912ab286af468f71123d9d70b4d85fc6433d365fc9c448e749dd70baa84ecac9b2fc4f95e4d88f26c834eb3c4d85195e7726d22eb9a9d45992767a6247c5ec2c4693eaba8e93cd495c5dd6950f64ad9e1dc871ec679a52a21e26cce5109b879a47544832ca78da2ecf15e4d94eeb46ad5e2df))
(br 125
(k 9 14 0x68ca47b96163c1431e3e1d4952964e3dc52b1dea31c246ab2782c2c3854a14ad19496182c5c41883448f50c739eba68995225a88babc4f8ceef13e40986f71173d87b40b1d2a2bc43bbc3788732bdc598f6a8a6248902e73a8418d121ccaf707f32b9c348f64088132b1d4b190688d185abe2e4fc834c4a513f37a544091f72917578710912fc2e7e65638204ce1d50e3462ecd77c540a393c6451c55de1369fc55196782be8d2a5358f9df154651757893a7ccf16667c649dc561e58517135555530f13f394e24fcaf5488b2773f1eaaf46c54204b133c8f2a52a1954a21e6714e8ba1e8b0f647abd1b1963bcc5f93717f27828c747c3f98e1cc44a8d5e27d7f27858cf2066395e7b057a350b15ee1b0c162e3449dafc688d19ab3c1628d57c5c27cb19a8439473f394af8589f122af46b1c34546584bf12a144ead157bbe2a13e8b0ea33a8c23c952349157c5c5193e1fd7e1234fe829514148cce7993e3da347aa455f27040a8cea468b1224578753facccf4a88b5284095637962952e2f548bdc1029f368829e69f46879a34a32a29f27679ac52a1e64793e8d52b1e32cb)
(k 9 17 0x5bc3c8ac2c2dc2963af38782956ef108aa7f1d5baac1d62abf818b728c528e751c761604d9a3155584ea1c9b33d6a2d5e20ea7296a246654ec74344ea4a871156b146c557f0326a3a9314a8f115e78a469b344578654eafe3b0b65c7c3ac7bacc5f88a88b5297f3330e3e1d4a5478a90ea9159adcdf11e27dd613e4dc7d9e24566f38788d3ac286af9383dabe2e2a646a4e8111a4a903417bb2e0a4dcf739c8b852a0dee295cea317a368ca4689b166a93a81d51ee711612447944da832354ab71522343ad52754587522a1b56a4d4ea9b1164555e419315da55bebf16e5f83a92a48d1a5ac7c4dc953aafd17578af4fc8f8959889a9d49547d1c51c5dbe17e1b51a9f11546a44e56384a8eaf11228d1624c536102755188f52a0deecb85c64166b71193aa6a4a91946859aed195a89b585494662af38782dca37397e750af262a37386fa757e651ce48d316f857cdd172da8765ad42dd1a10e8ba366a122b31a2989c25f8a373d54ea32c6fafd2a1364f912df0813ab2d6b191be1fcaf6596e102e14c421d3e51936df32d6a0eaaf136df04d9d516b75fc5616ef0539bf1f14367a2a91a6e0b745d063eab0a732d9e2a48aa8343385beb50ea5b8a75044e96ea0b3c939bf238e826d02df11ab78aafe06048acd6e2cca5658a547bdc638f713ec728650e46af65848a1d6e8d08732ddeb51273f88d204a3a6e939d55e27e9f0eaaf2758e08aa2ceaa92756ebf858286af93bcc4ad6e0ea8165bdc2dc41b2dee2dc52b2e4f0b05389f29d022868d48b3de638457a06bf206cf65c8c4fc40a958e0b365a0459a44e17bc6e0af5))))
(br 56
(br 131
(br 90
(br 152
(k 5 7 0x4547511b2b0ea21d1abb2e27093d94a7ce50ea618f7394bb4388d82ed8e4f293853f4d)
(br 168
(k 8 12 0x8d29687a049593e50ca15dcb409e8727c8b5084590ea9348898c39f93d5da843967e5da8c93875acd769f0f32ee7a13e97aed667da9d031913e39c67d2e861774b1469fcf5424ed2f10243cf5671d02ed1d53a2d0220c8b61843d667d8a323b0d0e2365f9d6a12ccfb1763f896bd6ae24efb24f43b691d3e33ca7a4e9f13e4d0b3879f76d1be27d767dbd4f7292529589da56c387a9633c9f398c3939274dc39e3b2b26e9389b87ca5be2168119e7b29c52d0ea329a4ae8e19d4391887a470994a7d770d)
(k 9 15 0x1194a42f8832ee7625a2ee328d47516a707dcfcbb8c9274fd091ce5dcb6920bb3b22e52a3127a693d4b696798f35d86f29b1f9fa1223375424739772da491f23e79c647dc9c2ecf74394a7c6067a10f40c9e9a1ca7b1e69f21c7ba1e3ce4e9fa043a8651350e19e7b0de9fa7c518c327d1d9fa1c93ad63cd7621e7e819e89ba771b21e4f8754ed772d13e61cfc9fa5b27a6dc63230c679ec45a7c879437b91d9fa4e27e5a4352d474a2871132ee1e4351d7b91d9f94d84893cfd1322ebb96a069206f618f64fcb4b8b033d24f5d23213e37d8c87ced13a488314e33d065da045d906679ec22dd64da7c879edd48d97643f0230c9f21e4f4d94a848f96646c7293f3f5087b142870f29fa4e9f09f9fa069a23f3f21e93a7f190bf9fc76925d493d3449d0fc090fbad2491a1e4fe329e96621f6d7dd7652e111f9fa1e10e2ee2e47e9687a061204fa0657498a8456862048730c9f59cdca5a1f2f0e197cfc50cb39b8f343c9f26845cdd2f5d88730c9f9fd36320ea82a7c34a1c48d054f9768d0c317ebb50859aed4e2ed4625f3f39cbb4fa065a13a4d97e45b0c43d434e936459ec5385faeca928c5da9d16810ea4b50f549ce20c4d9530f2ed8687020cb39fbae3240d1b0f70f16715709154fd2d46c22e3eeb25a8dd3d5221caba2a4720648c3acb5767ba1a7e5361)))
(k 9 16 0x5e93e42c47ac5764a5314ede64dc4fca52d17b31a386513fa689f94c64b09365893f2d0e14f9e61e24f2d13f290b19d89f93c649fa5a32cc5f64ac549630f13e549d4878af9cd7625b615488cd94933854e0e7630ebb0cb4498e6794f9f57e2168bd844f8cf3cc9f3991614e5d9e4498bb479cc9da2d6349122638f32deaba9627e7f47458a727d773146c5425a9b2ec9f1be5d8bb4fd0c4e9770da491d1764eca523252ac845a7c0be9f94aeec20e6549bec30df27d1a05f4faa4eabba8cb5424545093b2924628650d46971d2862849d2a4ea49c50ea2df8e8eb31d3e13e8d06d46a85772d5f92745413e3ad46068aa4f2928e23d519582a652c7152f717194c9d3f2d7dbd45082ed4327a48e10438db3d17f23206e743d43518ea2a0f23293d50afc5463a9eb9e121ce7905dc6c5f97727a6a86621634958531968a5a8e0eb1da1dc452d3f49dc3491165393e519222fdc2204e11b5433d13b3a9c227f713845393e509b67a1cca90874197ebb09f3989f5d9b45482393f3f5d9d6a3750aea84b39b89fa96e105d9ee7d40d465e2f4393866217b2f1139fa9631cbb24ca3a7c5c5da5e73cee5b618cb949e84fc7c8fcfc9da462a6570f04f9fca334657150a927ec6898acbdceb1870f1d68999b715088343c9f6888994375cac89b94acabf0fb0cb69213f374544fa769ec6c72a763966f3f1ca5c43453f3aa7c3ebce9b278c84faa4436ba9e8549d4bdb8a44968ae9fca311bba94996abaa93a887d253aa113e22a939f54622c8da4e9f2927d54b44878a12f439d467d3085b93f1b4b446d0f5ba74e654c9f8ad865305))
(br 121
(k 9 13 0x1352d5e30324e7bc1427ef14a478cd61e3dc4fec29ea9249e531f82b442ecde1768d678b313546a9dbe24e75adc4a636143295249fd85d6cf8289aacc2756641515142b0cd5261513bbac3b9cd36cf23a828b33ac8e91acf9a9618aade1f1314e4f90e1a2424cb1d0cb2914246cd4b50b1a4c561eef1de678a1539039b8b0c544fca46f8a167c264631c276521432784b3e0af5063c9c27d8e2d59f0f94822e9222ec222e62ef1361368729d16cf13172832a8c7891a9f9fb1e2afb1be758a167a3633c67c6c63853c6d9f2719e758cf93bde0a31c21d9e63ccc4f94e29c4c5ca9f63c9df61465d9d4639131d67aa9c67bbd768d18ee51ee2cdde2ec77a7ca767ad61224ca126c33ceb459527513b425136788d75cd459b9421d66116a127d9eb58788fadc3ed365d91f75a364c64ecf0fb93b1c2929aa868d84b7c29b277d92f4d53184bbc4f9134584dadec672c3e2b19)
(br 111
(br 122
(k 8 13 0x11d434276127588d8aafc44e52266545eecf142106b5a8bae1a11b498acdc1437117761898bb22f09758acb85618acb446c96a56a1c5c8fac33b14929c9f469432f4d612454a1a66cf24e8ba6aeb868b511ebf09120e8647a6c2ed1a2349fa0c4ed354691eaa47a9c9a8b7369177589aa0c46aed9ea189c6424e53c34f7aa93f0832fc9f29d1b7124e8f8a327e872d142b8cd6120b5275c3550f610643a85862853f7194827ca746dd429cab46ac481b84709634313b0da48a125b1311b151558c8a128c46aac9fa1c26c323)
(k 9 14 0x2feaa5a9558a84eafcb58ec0c48d3196c2c1d4ab2feab0918675a2a7b87b9d51523735848eb12d3aa844c56a2a48b3aa6c2450e26b31455362d4409d5464fb2e17192768ea2a17e3adcf550a15b99f0f21e26dcf1d17e87c5606176eb26b3f0f19fc748e865136b5418549eceb3a83ba85772d29315858bb26294a7439e769b17e73a522348191a9c43ce74d94275052646a74697f150cf4694e5550f4e8bb176651d5433584c4c13f231462a53148cea48d319a89f5ac6455632a4a6315859312cc989667517e989673526aa39562357f1584bbc5584acde33ce141bc53a292f15448b956eb2a278b3d1a39cf1059a74a32aea32310f2aea214341a75e2cf1ce8792b13b4f918a139dd7291274ce8e3dd1b4268648d2f1463ad2333bac645582add7597889122d1a212bb28d4204fc8ccfa8a345999ea11230c395bac65936cfa8861bac41b3eb2f14ecd4ea42d0f12b4657aab23451eaa2868daca6223692f18a87bccd274a453eeb4910e678cf3ae323de52a111a9e839aa88794692454eb0834e8b1cd52b12b53d0d1acfacbc4288d22747ba6ceb310bb2aca327ca71464f94e7b918830f74fa056614e4da35d62ac8da9c2570f46e6a9f67d456b0d))
(br 101
(k 9 14 0xa184a0a46d3124e1cc7f55c54559eb3f89898a75271e282883939fe162848fa2b05262f181adc08d2c62a9fc4c8bbed160ea2850572895d3616395f67f9391d1553c63b3f11dabc8c5a89b27ca172cc423b1f4bd364fc5606bf0875a923464b58d851c8cb593845a34b58a8918cd96a2aa30875ac6e162164fa8c86a33331224fc9c489274fc55f60eb1911749d46ab09f4eafc5590eb584bbc455f64248ec5c11a874fbee6621a89a0a9d15384905899fe4e24e8aa7cf11225096b092329593f058d9353c5050899d63abf1e23c57eb71055b9135fa845a91a0ce8d48aac3ed1f9a8f547eae22c7f1f667a3882bd64e9f81b3c2fe124549d8289f4644e93f0513a4fafc1d522519051d53ef18584c5158fa0c910ea5f9e24560a9f8192d4a5310e58590258a8c86a0a8c87aa1a8ca0b4d93822d1a8725a72c9e2a9f7db1c848ab8e8ab8c83f90eb51195096a143197db96621e31d0fb3c4ea12f2791f430eb4d4d8489d55719043a6ca323aab5a9cb314491942421c9d1567d9fe96669d421d42465f6e514647c55cacfe30cb74ec141313ab0cab3f82790672a850eb55991741509127418f195c345a88b2d4ea235231904ec35e2284ab5ac759ef7)
(br 91
(k 9 17 0x23b0325b0b0cf8ea160cf8ec0e263be121d70b3de320e77b93d2740c7589d67bc61a751e23ac13f3f8c9d72d0759d63286bc61644cef142611decd848e723e4c5ce67c360735093b9e1ae508d28481afe7e3dc4ec0d9e28493aac93afdd6f52668fa4e49cf78c9352c270c648c9037aa267b9f88fa8c8fa1af759844e6a94c0c4651af767894a4f0d1ee93c6439d231375c148588338449d064fb460a1d681d4d1d1034352233cef45a355644c419230d788449fc476262a49f8591f81a2d7f150ea8b8a7678f51ee9bb3d4245498840d3a7567a2b0d0eb3aa2b137884357b35131869d4e5739273ac27e2a72c24116755ec2c949134c5151ea89b3e3a72c0d7e0c35f9671909b67a2a285670d0e1434ea33e6a3c49b8ac4e1f2f059c2e3223259c2e6a4a5191120eac31ed224facccf829198a8a14650520a7313af12569384fa1f3578bac5090f414f14eb3c8cc548e9cb318691d40c81a1a549d466a073508d559e31513d3d9668a88d21ee77590f2359f058990b16666919549d495a1e284c233ce666cd455c55de19a36c644d63294c1455c544694255badeb1b1d60fb15186758782367b9d6328ac2c3dd1f22b193e87bc64eb0568875425151669aa2b0f7782761ef11e287c54a5a4e3c53b0504eb9cab2849e13b554164e8a89bc6c4ec9d470c39bc3de27520a49dcee586885a0c418455597e25aeb509d5eb4d)
(k 8 14 0x2167a8cd1d63291bbc7b87b9d51586bc45393e27ddeb51de142788f1aa9d440ad4a5a06e586b9c3dce73a8a74893e14e738737bc65cafb0eb7b850bd4afa5e39e8648d31a7c354e1e30d3dd663ad310c34890672a9c82b1c4269a44a6227a9ac35d6e78f83ac652317aab176b50bd98a1a22612e77790f0f2e74b466c642b29899e9d86bc4679de2167bc65a233c67977198684ea345d99ea119e668cf5dc643ae1e1ceeb07f5592b4dd3acf86bc66a751de33cc7156ef8c8cf78c5487881cc5ce3dce78cb94449ce4f59e0e7759664ad9ef18685999f5923f29688f71d6e70ea4fb3e330525a18f3f3ae0a13f5dbbcf711ac78cbd51f1b))))))
(br 166
(br 46
(br 131
(k 9 16 0x2f5cf290a32745ba457b3117648873a8c9f3cc3473a1214639d2351868bf28c9f98931968a94248d85dc6d27a8a130d509d4938e149e1e176e70ef87976bf84861966519315db9c2ecdfa1a1693a0c49d3a2c4fe5d952bf9689127c59c3c5193e7989f2ce1e6f1274fafc3f887acd2227d4626268a7cb121f410fe91398b1a44504fe9f17a70a8dbe838c8eb25a27e362fe4e879cc9892254b7c1cd1e6fa8c46d27948ef848ef24ea996aed429509f4a64e0cd51c2c5194e4fc9e5a0bb96a557e46d270f393ca509146126ef06d2551f0b5dcb542f51232dc2549da0c9d7e0c2a0977432ddce2445fb84989c27986b9419e951de93958a15d8a12a2814f847d3e53a0428d027f0a34082ee832750a62ef8489512a28ca1a4e9f409fc4087b24c879e68750aa42fe1ee19485094653a0c6196649c3c24d9e53bcc988733ac0f24741b7d424b5271e5294fd029f8cad4284b73861e3ad4f1522856e85d8e5a2dc23ca149b852d27e2a42a4fab77b89dadce187c7c858255870f395c211e59c3ca1548d12a49d5bc6c27d02508c7176bf0bb2a8fe9f4a93a27ca90b74fcb45396e1e4bb4f954fb27a0852ca93368e11ea3ac6a91a2cd4fc6c6396e040d0cf228451a067f7107db1d044a8fa66b453e14e5053e791463453ef779c9e3305)
(br 134
(k 9 15 0x10f39ca121e8289f30dce7314287a0abb12b4e84fbac60d2661cdc7399f433aa0af10f7395f623293a44bb395ce1d5e20fe47a3e77b9c3be96106739564f1912b3abc636a318e24f193c5ee1e30b0a199a36ef0da1547f3d8bf859de2fc3dbecefb1c9d3e42c5fbbd1b156828a5a4632f713a2fd421ed06465051e4a11ed3e3ec47d2b1948c9ca28bf4e8f717f273abc68e49c78b1c2a293a563278bde563ed0507993afdcacb1338b8897b8e5878bf21e871a270a243dd0f59a44759123da5873a0a5fa741d653e37474ad0f3aa844c636758e54adce3d63282882ace1e91398bf41473a0b47262224918ccad0f13a4ad0548b964e46c5fc9c4e91b20c93b2cbf3ad1c5989d5fa0b0f78adc145224f97e73a1e3d4f213e518e72ad22750834088343dc20f759a0d22958c88321c5b8b74e90b54509a29d4858bb779c2952325d8b73bceaf55085992b2fd3b350eb32d224ac75afd3a32cbf0ff2ba29d5e2df)
(k 9 15 0x22e7ba4e0cd5bd063705212066cae82b71ee93bcc38666396120b77bcace524ef3a0b2e0b1f29e2564e1bebb11f4fa82ab2fc285464f976e712b0f0cf79ad612ef21645c3863e93c159624f0579bec32e5a28c488bf1f69f9399acb2de1645c3ce3f4182896a0a5fa872747c659bf232462843dd0e4e48d8c2856e2fdbf471236faec49d96a18b577bce12f50a93c4df859ee5396618f0b3dd9631c93bddf647cef1ee77a3c9f882cde36638fb93b2c1a32782adc20e4685b7c3be4e32e463be3649e0a2fc5b9beef18ecb858508eb277dd8d3e2d45ac2c7ba4efb0ea2450b7a8a1c9e0ab718e3361642de218e4fbee4e0ea950834aa45eecb0e7828a320c5bacc8f1663d522cb85c6c9a8bf20dea2542866a8f2449f26a8385b7e8e0ce3c997271226888fc9d96f7068b36eb1b12ab19ea262df968b728cdf9fc2cfb958284eab718659b7e1e1a31b09f07b57a859613ecf68c9c6389f29c5393ec709a2d4f53ca52af93bec45cc73dc5a8af50c9d96284b577c2418e57bed2a5ac3de719)))
(br 36
(br 91
(k 7 11 0x1528904544af4879563450623239e63073ca94878968e5989e60e20a4c5ca7986a7429487c55de39c93b945857f158391506b458f34787bb4506a58c83c942e5868a0aaca17a9b421f0714273879b450719528e110d70c3c3853ebf8a843cf38394483a1aa111b43d274560e43e1ae108da5693a0d4a08322d053ed1829f420e869466222abf39d05041a7e3627e4e20def19688bf435e275)
(br 111
(k 7 11 0x10f0754ac2c4b53e3ccb3878e116a5fc2e2a0b14a94aa1079528ea4aaac4aafe12ef0b107f3ccda4aa8612f528258898c8c5d97e27d43430a587c9c87bbe1221f412c2e18a8750a1438a120d3eb51413089f1ed42958cc1c46421ca2b59887b21e8727d420a327e2a7d2d40fe8395946757884653e7d275c30d)
(k 9 19 0x1cf0b1528f8f78cc14879ce828951d4bb456321f47578c3450a0a38632f517655909435ce16250c261eef1d633cb329c5384a9fd7f2714e5fbac5f8e182b1e561c2c71ce25475334a951d638c9413860b1b119384a941bac5a8ea3860a46505a98a0c143860b71a18b191850a54a5233152d4a0c16c7274f820c95758498b14a9fe4ebf216162bf939c2c7728a91059e8a186c9c5f966ef0a52568229543190fa8aa324be1ae187879262a1262b512784a2b4123684b9c93c3c254a186841c9e132328285a4693c143ac5092b099781e46d4aa864e1d49598c65760bb39e363bce187c3487c24384f243e83150a942e8247c4ecadc3050eb46ca096315a18734561643dde1eed15449da9f4154cb47ba361531b19af71c2c7152eb0f7399524598f634f8e118ea51429587843a54755dc651f0707b98f193be160b539d76ef84898ad45a8eaf117672b9e1a13e3a9cb0d0f13a9274fc65f623f0b2568fc14959763abd41d6328296a2d4757888f47dcf0d0e74f8b52ace75dbbe361c27928270c14b510e1f54a8314a5a8b570852a4ed124ee182a7c939418da12126a111984a36e73e89529477ad4f2bb10b384f2e51192d472946627583a8c8f87096b1528293c160e49c31e4f157d8a09c3150a793c25ea1c23ed073d683151415a8aa9432787c25de12f4590ea50a53c8ea930559868268a541f4de254752b8439f449a54bda08a514e83927779f69397a8c22a4aaf450a9475978bb1d7153dc559770f2ba3c2554130942788951f475a4e75689c29f0e18a92f25eef18e12aa15dc1e128d9351c27dcbe1e1e27513e5794eb507963a9433d4295939ee32f3)))
(br 26
(br 91
(k 8 12 0x1153d51e3c53a509b44356221f156682fe1a17f3183b953a10707529e4789a21e30d4e843d7e3854155c557a49c3463687cac54c7d31083c3e830912b43ebb1952a2412d83c3c20e5b1952870a7c20e834fc3c22d3ebf8a85125aa121e4552d4188ac1d0d4fb847993ed1829f417e73a325198899a4ebf21686b9c3dd1b49e330568865936479070b43c479365f8bf26d3b0d789050af65c64ef041cb61684bd43994627c7b25b2b3fc1d4275)
(br 101
(k 9 14 0x2fc82a0ea13c441d7e509e32f1be137075fb0c3f91e509e25fc2c6790b6f845562fb6387f33d1b47d0d42c5892740c65ee1194a5ee3dcc737e3642cb130e4f6d04ab1c4aafd631520e8598e7ba3a0c6fa0a2fc5fa2e93b7c529e25fb1e1633ca0b1c5193650b7c22a9b6f886a4e4ebf839411bc3abc449ad4869e213652d060a334a326ca58c8df85962832322561aab7bcac43616113277d88b8ab24e4efb5f8a52fc52bed8e4150d7b8296827db1c1533fc9d26bf83b94465ee22c8cbdd9e23f05424709ea47d37151ee1023aa564f19578f124f0515e52c658ef31e22fdde11957c9e0a52cf145537232c721a1b43f9d6321a29517e689f4758ac9df62bc8c9e2df167371be5fc9ca09c27d87d789150753c93b275fb1e162333f1198da5b4b23282a5acd0a196b7c2336368879589c3152822467f7d89320a7d26240cb5065f849a467f50c9e0e9f)
(br 111
(k 8 12 0x48d2abb03abc5870f03da55762049b4191739ceb0b1192fe16232bb176ab07b4aafe1211ebb29e93a7c2baac3dafe1eef055a945591748d427584bd48484fcdcaecae321274ac644fad6a22d6622ac4aafc5593f0f7081e66a9d0a38a8e14f9f44f9464d5370fe276172b4797e13b2b4d9d5e30d1294b54a42c4651650b0d0248d2d1364a94298c64f613661afc26e62e712d465233da84ea4b4e71c220d4a1444ab84f640ad446e52a195870a548a9d4408419e6a266ad4e7123948408f2b51d632a14f840a5448d62bf0b14ab9c27d02b512d48d273be1230ce79484b5313da544093f4c5273dad632a15d9234342ce771911940cb413e4d9e4a1949412856196a941fd4a40841903294f92d13e4dca4f6b51270f2e14f8e113b4ad04b14dc561f07)
(br 121
(k 8 13 0x93c7c5a91f49e0af523e1ee4e8ba1e0895794e4fc9c878af93a6e2afb05ac9e120f749d3e49d9eb53ec2d55270c3e5249c790b193bec70ad62a0a98f849b1ccf27e4f4182c1c07b93a7e1e26c49e8258becab0f27094140ad62a2d447c3e12ef02056b2f49852a2c41a4d8e1bc8aa4efb1f69326d5e4551b43c378f2255565ac9d3e24f070faaf098a0e0e107277db1d4624f0710f83883a7c9b93b3c8b89b93abc1e494a4e98a0e0e15f0f13f277db1cf620e97c245da0e63c547bc6ca78959b8a13ee5e9a8c79dc3d1f19)
(br 81
(k 7 12 0x1ce8caeddf090bb3dddf0b0757384fa24791f44d9d5e30d1ee39d2b3a88ca1af749d3e72bec5987bd0dea39ca7a9c7bace1a31c78bde5631c82bdce78f814e815a95673aeddf1b14e478e714273a3cea50486c9d1523f2d284b51c2a0c16562d4a731c2c4fee70758ca0a8f5d891c250d0f3314b4709f7157283f9063e984989e420d6a811f617d6ae11a2709030512d98883409d53f07)
(k 9 15 0x10b0739fca9958e78cc143860a345ce8a90543cab5d89d13e559d5e30d0f78c8a582bd4126bb559ce334bb2ce1eef02a506bf758cf29c6787f5384a8ce3a9fd7f2714e0f23aa6d7eeb13682882c9d2d5fb1e5658c8ca965499a8ab1c6691524641b3491906a92f8b519ae7284e71b12645494aa498a52cd41bac9691923ea0c16a607f82dc6862fc82a0c5f9cec62932d505294c4414f252dc647274f8455d61cc1d5267f93afc0f29b384a0c9d7e49c4ab860ac772873252a0929a8a6c8a8b6ad45aa8652a929e1868119ea19695314259d8ceb97c645fbbc142936783c96293638a0a6cb12857e414a9c650d12358e8250ca53f2721a4be324be2a18ea545426d1f5fad652e1878c72d45faa491a9c9182c8beb51e5029f0ea162bf3ea4c1fe1e5f9063c9a220d6298a542c3490ea36d465a50cef43d273d4368a7c3d1b549231633fcb68643ddf619491b4b54b48e6239c46d2da7a6214e4e9f212a7a4ecf1d693afe32a15d91b1430e71b54cb43de521d663c665a2a63625eeb46e2b6311961841c65ee30d05186a1186e78dd1c335057ba36334a996870c162b2b11b98a5a5448fa6ce1ae9523862ae518e619412846194ae13989b3bc52c648cb86ba668e5415520fa9dd0422e323cac424cc3339ca3cb862b0f085952812c50646440aa4b15f879184731b42127377a16426327550aed1f07))))))
(br 101
(k 9 14 0x22a82d253520a812120f67986837e1af12a8bf728791ee0a9d01bea126cf6142cf49914f24c5120f467a4c7791259a8d02b5047e0a8ca6ce144833c9f93c1485841a8cb5939df090679fa369388b7b98f19408f337c19d264db3c26e0a8cb1c49ce18290749c8b31e329f3ca9420f292630d41466c65ee0e18fc14948b598c36664a498c342a90766c64a090733ce7058d831cf748c6430c148f89f1ec50a463277c1c399be1ed9b0b9689f1024993e832844fafc13f41828fb8ca244f98ea510d3995e3f8bf24cab3390541d3ecf16a3ed9a508675f9ee4e2ac49d0739493bccc34109da4f1930b441f6839e73b15632b120e25707378c737d062bd5609f8c984839e57ee18aa5433d632be5e61878c348f98efb0fb3c61af741cfe4250d1234c65b074d9091f69121a17e4fc360ea11565fa0ad120e8485fa0ea11264dad61b3109f3ecf786bc64e25b0745449d4227e630d143097788babc27e0f3f09f83b7c27e0f1b0c36f8ab26d9e1427f5f92f1ed5e2445c64679abc7d922989e2a31de20ca1839f67f4fc9c49de6958b59789161bde3216b091bf191ee9115e2be4e6fa848cb444a8af3dcc73999a4652d6fa4f310a22f8af37cc73dbc61675)
(br 111
(k 8 13 0x16a0f6bb4a9313ac2c4a942418509d49561c3c0eb198583aaacbf8483dd54b52844a94abb11eab0f6bf0ceb387bbc1368107950a9424556509d612f513a8a9ea1e44db9c968f53ca854a1e4891297aa056a2fca10f25f96b150f60aa58d66832852211ec32ce1e0675991e8124e989ed7611e61166674fc652a1237aa84286c3292e2489431916a4acc4eb070ab1e251919559552213e791e2554e8989e4892056a2ac878558ca04a106f2ac2a9ed062853e87b845acc52a25719027c9b84a4f197391955a441ee4e49e3284a84a2893a367ba0c9b5acc45193a27c4ecad06237354cd372162849d61cad1e24e9d5f8488f72743c859ef2b4dbc4eb0d)
(br 121
(k 8 14 0x8393b3c2056a31c93b3c57c7e0af504aa0e32465412324652737a7e0a13f190a723293a4d9e2053f413856b0714a4a841cf540d051909f29d03095abbc49e0a87927282ef8a8c72770f15f278cbec45dea8c9058f8b5285de2d493c142d6128a8a193c660e49c4a64f0745c14a4ab1caf93c648c8c727c8cabe4e77c55f6a31e21df157d90746c7ba831f8284a55270c1c948793862aef8789dc542a51540a942ba6117655878a09c25506f63984798aa548a91543e5e3ad1b43cf74f9d6328f040ad467a3e19a4ad064f057a88c83ac65430f7788aa4f41213234145a8eb8a83ca94952d4752864f19050c9e128a85acbd278c82ec7350a54b594c3e0e21f2941429caf939df1525e8ba2a53e1e31caf93c65f67b)
(br 81
(k 8 14 0x2eddf090b577c2c5a8b506f479367578855254b52ece51e27573c3413f2796a2e4b4f70f54893f278c82a92a9127c789d4e586bec47e162560a1ef432cd2b16a3a919b8a571f7a839caa911053c4f22aa743863298a54b51ee6388cc7dce75868b539d2b0b5408e74352a2d4a139ceabb77c6c418e71f7153957a4343861b0510d3cb953a13e8139c73a328f89f7da6279529051844ee0a8108127cc220470a7caa830244ab19b88e52ed1f23c42e5a8a89f93bee8217a5511662414fb709e422902a14a85da4c77a04708e13c8b0ca5029f5a84fcb50913f191194196b611197d929465ce911ce2ed1ea112d7d945395425a82eec6ab91fa5c244acb45dc6ce573cc4eb07)
(k 9 15 0x549c30542c82c7c42c41bdd2a43c578e6e71e266bdceb1903c566912a82abc53a1768ac652a1fd0b4c495a9e30c98b9e8653e16f10aa5d9e28ac64eb0d1561d4a53860a14ac73de32f50755d8bb55909435ce166952961eef0c23c93a504bb38430d164aca93f8a924ee1339652a2949d13e5d9414c6164d9195055270ad48c86722c798a8cf31c39a7c8caee3631c1ce832b2ee4e950a15064e25632255de1193ca55c30f22850a944597e50a543852ab52685299a29c9393f4b5278c8f5a0a7d6a810c739d7a91122465622ed0f3d44197e7d84fbee1f27a085fc548c9f65f93f2743dc249d2d98a54aa2c3294642a61e758cf0f2969cabf9392d42477ca4a7a4e84c6576a111b8cb4496a8a13f0d5a89b49dcb313a83d692b120a811cabd20a42531435ca9d07328883408c2a502fcc67f152671ccb21cc58a0c43e324f952599bcc24b5191c30523270c3c8a90f28270c551b829414c65a0e187c7cc72ee32831414662a4c65a87afcaa1769f384f2950832fe5a1770b828f226d224a45fc550568877a16bb509091cf1b4b6621ee30e37472ba3999a3462b6312250c3c42542bb8c9d51f07))))))))
(br 46
(br 176
(br 131
(k 9 13 0x14148d8c4a96a508a146aec4b541738815a823deaa71ea91122398f55da851a2ec51896a0576b52fc8d851c5d76e743dde4b4245cb412856f0917e3bca9738a921e40d0f708f707b5dc3ddf5d50887bbc44ddebb1761ee1ea9969034b44e976bf25aa17a84f946810875084393e5317d02a917ee15aca420c599fc23d4230cb331d06911633dcebae89196a8c8d8f714259c3eba1236325e9dc3e5a73122a94a851bdc8d9ee75a7e9f0eb4f8b397a5b0f21e24c8321deef35a91b26e31e774b2620ca37a4453946811464ab865f5d06525e9d9bc8348851c5c58d472f4ed032d72c643dce57087089d5bc3c0e6b7385ee3861f1f1c24ae965dc6e8246c72a6f3f8c8eb1231b05aaee36879fc758a12761e2847399a9127636b7948a727c40a8c5393e51aec5d89d9d72b43c68942bbafa344e93e11f632c74b3354627c47a84a35dc2c688a3508b1b44bd10637b9487ac72948ade5b05)
(k 9 16 0x39cb584bbd190f78ca56465cafb20a20ab37a85dc25de1e3350ef849e2968732a4f18ca54e519e8f8e733ce189c142cceb828cd8cbd51f1b109a2820c9f0ca9107f28e7e57a36758cc2d039a9ca05999f1b95b44234a73f95e4ad0f4e820e368933c47bac334f18dacd231382857a8450a0c47d1b82a7c58e5a45d1f46e0a33ceb236b38ca45eab72162de26216b71f6c73de3246cfb0f14a9ea19b2d464f13a91f82c2c33dea0fe4ec163f034f8284b581ca40cd57c2c63bee6626b0b8d9657bc6448ccf819197b87b96e4facccf8dc168e18f2d22e2aca12d5de5b98f090cf8d98f051565a8b58c850c64f18582acfe5bacccf82bde562fd0520a5fc4c3fa162bdc2fb20a20e162bd1731df62cc48cc5ef1972b2c0eb5596b1f44cfb135384b7898b5385f64d5df0f9492319e8796f1316a87bbe1215f1f09ac8d1b67a1e29ccf1e2af8fa3423694b3ceb898274af67a345195e28d67418fade0a18f3320b1b18e4bd9e4c5df093dc25e9bc4d9e226cf9ac3e32f3))
(br 186
(br 131
(k 9 16 0x4ec858f743e772b21e728df11abb0f703a2c8c8189da04f54f56a1cb3b7385acf64627ab587c7439d0543c395c287c8e1a48c549464fc2c5496ea12c4d196d24958b528cc2142b73bce611e519064fd0cef6f8b5234a15d8bf1be285767b92381a347397ee511a49841b7ca3216a1c7c11c8340acca1438a93bde62348724dc2b58e8bb43c7584eade1f2b0e65d87d548bb4aedb1b13ba484f92254bdd0fb6895bddeb1f82d048e8a5d153d0b5a8c767647450ad49ec3e56176bf1465db9c5bc3e5e1be2c4a15d8b1286934316a12b0d46d46462c491837cbb91a35eb71968bd1ce5f8bf778b1469429507d2456ee51433bd0250ad49185393e8d2de3ef5a0c245f84a9845aa068239d222fda22047dbd4950b340ad6a20a2e712abf1020df1bb6837c6da305102b5276758bb89848976959ea85520955d9bebf12ae712a37cbb7aa85de15261152d10689eb4121e75b9e0a9110f4360a7aa856e4bca0a0d1d3cc5ac3dc329019aeb4fcfc27e831b82887a7ce114e3acdf0be352cc7ba369f9d6878bf1f4fa046f8e63cc37e7e9f438f34987b93ccd282df38506a15a8519bca110e399be830eb58ce6505be9f18e2834b7bbcc4887f3ce8223c2c4e1979ec911f6508911fd1e59d04e61673b6fc3d2a0fe9f28c2de969113e6113d4ed415193e732a5cb19)
(br 111
(k 8 15 0x4750b4244a61e84bbc9489512aa18484254e8d284952d67b1308d244a11d41e695923432851f918e775a56122d49a9d48312a23e6a9127e162cc50ad4679669587c646789592351919e21424acbf78a74146a22add6508ab21ecf0c627d9e20d56eb78a366a2fc91a8495bc417e95bade24652220c4fa1cb30ee5ba32cf50cd4ea10f70a84979513867a23695bae6af11e250a1e5465648ceb48c652b0d14148e3a1512dce14ed0450ca43bc29ca28d2de82275c250cb626284bf48e1a11f75cb40af2ec91a2a925bd53a0a368723848489e73b19e33ca779cbc3de832343420491538f350c4e32f5)
(k 9 15 0x3d4ef217191e21ce77a84f191c344a61a8cbec48e1a8ca56598b32822834f8c9e2eb8f8b348dde3d47ac148798f1921e3dcab8c8a0bde0a2330f3dde2b308d7b9ce5486893d5461ae7788f566bac9689ac35e226b2b8c8d14660acf47c6c4ac2348395c65ee3dc51878acdef054263e21a8eb9d2d414828835195220d231923e8cbc6160ea48abc48bae2619f1d1299f91d67c7e0644d0d2064cd033c61a078a759f0d1431387cd4898a13c61a14247966913863275232e510350848b3d1af5978f1212ef073a1e77a8850d133519e59cf5e30d21a4a42249159d060ad10cf46941488a5cd44f82459ab33ae574182858d2ba9885ace97353a9cb1920a33632f58dadc84a3a31cf78c9132321464fc659a4744ac65e30b0bf8ec0e7e42cfb1058dadc859f6ef23a284f1868a0c6d1f16f2b828a7cac48b951d8cbdd664643955e81afc998cd43636ef19a27de22fc4fc3606435197db1e4609f7dabc84a0a78c6c868509674f8ca3af70a4a761a3c66a9488d28478a763a1e27f4fc0d9ecb2827aa260b333d6f1316aef878f544c345df0f9488790f898f121ed18fd24959ea68ca48987aadc28d6e54ace3f41828cf27a5bc3c67bd4ef848ef2364ddd6cf31c84bdc75843bed9e3dcb72bcb559c3e32f3)))
(br 131
(k 9 17 0x26e9585fac447a84c64dc812450f0b48c3aca337d42418dfa38c737ceb959ca2c42c88d1ec93a5962a15dc5c2868a142739f7459590f9382749f3c8a32ed4227cbb46d16470d050c364673aca4b5ca296b3284a5b856a2ec50afc1774b50851d2d032d7ac747090f4bc469c287c8c177234694327868409e47aa3448d033de8aa11025094b4ddc2b58e83a96a18ea724e6f98e9f18ea37aa04519762ecca5a8bb43c879d65188d42d777182a84a3a4623439a0cbb8bac65b492562045da8491b886fd1cbb438f53945a8bf2d4a17a861245ca8709d7a8df14e49942bf5a9cae18e90f0b7758598a989adc47b861f2b17696859db42dedb632db5f95c6c3dc70c6e560c34f385ca87c7c1fd3e27450afca70a950a7cf62448327ca15190f146832baafa1eb1a449f8f268a7ce55bc9e0b410b52852f39c27c9114e5dac4a146c8e8a2c4a12d4e743e7a17ab12962468629c4aac491a3dc65a254e50bb50bd4729ea8711fa29cabda0c2428c518f6a0a7c9e885d8c1cd074796a452a2cc8f23615db1d064e9f82859a547d94b59a0451b8433c9fa5adf418f78e88724e1e25adf4fa856a0fa43a7c5193d1475da0a04a1883a5851966839e92717b5da0a4449d4e51b85cb1914246484a86ba27c50aee5a27428ca94085f1d46548b9c3abec5197628cbb32a7aa1a283868b0313f271274eafc519c21be5187b24d772d1be51977457796ea17a87d13e951465393e58e321667b3f823e7a6f54837af49f21ee7106379ed6e910bb43d3d5492d5155d5ba8443ed249c93cfc4abdebad182850e128109f3784aa7a7b21d52a11035390f498935fb856b29)
(br 111
(k 8 13 0x1565fc750b42485a12ef0a929e3a9490f84c4c282919d70942d2a0ab25475a3d622267599e8f4892333d430909f4a88f50ceb48866a1c7550c2e6a13e10e7b3ad430b43d6b190a89c28d09d42646a10a1224eaf1a285594f4acbf4ebc420d3a13a872cc5bb3ceaa19a919176a1176f1095976eb78cd52b0d11f489421c3238e82ccbb96a545d91948a9c33e6a959295da86262371904ea36468cb848ba6a37a524a59e919358ca861a283192fccf28aa08632ad6250d221768d50c8e12f5)
(k 9 15 0x1192465abd4ef0b3739e30d21a25ab38ca561c31972bec68a327a8f1414899de72a0b0f39cf620b41448ab19b19232505a270c149abc5663444167aa28d19a8a8cd5e30d3d5d64b41d73586bc49ac6468a330567905082cadd659bd44f535759670d1055989ac35d71f1ce39e1659a46ef51c6c788a0c7e0a207413c63a4cd273de32414ef44c27c918595d829cb199f83c62e20ce785a8c267194ac41c7e0af7598939e30d15f053dc78a0b0367893a570d24e48a5672c6448c4dd620b3d212ef1414f60ad126a72c6422496a4541559423d4e58c9292c689d060a4d5e2b308d23d273c61a26a917abac234a143d1921af19a889c3c5093a46cae0acf8d82462686d14284918c97e788b38788f22478a32915e82761af167cd486b94122cf508eb5fbd65eb71f67891f8287dc9cf78c83c6161e31f81c7481ca45a97f090da0a166c2c6698efb9a96a3dd0b3edcb199f821aab3f90b43546ef10e275033fafc5161a3ed0b42522233270f54350593c2cef4f84364e78c2d138e848984869197dc9dcaaf10d3ed5e434fb5190d42cfb4153ec791821de27da0a16b1d8babc3c5058dadc8590d2d4fb99a36ef2163c61a4ae0a1d4950eaa124632f7598435133fc9c788b584a0b1b091899f6af21a254a18c9223c50d426563c63af717e3c56e2fd421225ac75562347f4fc0d9ecb)))))
(br 176
(br 36
(br 140
(k 9 15 0x10742c6f89f4197e39cf7558e41be8385841c560e799a52a23c7ba24829ca7d1be3cd3e1771b3cc8aa7ecb37d0e28cf3196799beab0ee41a7c6f91f4c5e6872286790eb52fc7ba1e3dd966fa3679a0cd295105738875a8b732d56a5a09841064fadc549464fb7c27d2a2bceacb858b73cc44cb34ab7e1e19e8795e22a8d27645a958ef311acb7dbc442d0e1fd3e1dc7f9589f1be87114a5a087b9ca930f3519767b21c37d7672a2c3d87b4583db950e39176a5328b722c32cb7a0a94da2dc1ed2a728e43cd765ba94fa13e8790523d770715eb70fe4595ecb015cda9f15536aed2a43e6a33cbb7ab7c4586fb3d5e23c84a1eef29d075dbcd1aa10da1e65b9963ccb732d0e3cccb2dd061068b31d1e6d52857883519d455af45e9caa54488788ba5847b962b0718ef313e3dd053f916b737c8a9f6a33e90708f8790763bcc27d1620a9f6390557b2c8a90f4feaa96b7d1ae1)
(k 9 16 0xf5898b737c9f18e44dbf2b3961683a1f2d0bb8391b40d963cc2be3e67b2de22bcbb15e65bc40837b9ce8f6888f8612ee3741838f7659fe8613e44a3c6391f46c8d9ed9e3c51af322e6391b13f0367b2e6a3d41cb2d4acbba0c1ca29358d8a514a6133495bc65acb85881c4c52857a34e681c7c52b4433d1a89bc419b0f33d078d87f28c7314a519851314a51b46560d152a24206e55089f689f43991378a363f415b9130b789c6c8d91b4ace58b867c6c2759f038fb2c728a591b39cac394e71fa0c1dc305027d2b2d12a2ad4a37c5fb2e162956e156a517e46d1f55a55df4130877a2c7f23432e162956e0f695176a577833e263d5def31e6679ea77b7c7aadc43d0e37d9e799235dc1d1b4150c241e651bec77ad421d46548b737d563ec5a8b567a0b074f8df16e77c1e1e18efb12a5295307728ef2dc7da0ea979d04c221642d9614a4f9fc8b28d6f050a37dcc45b99e0cf45cc60e3ec58cfa4ac1d3e17f075d8b787d05a232d1f19e6389fb3d0f31de6fb1be43c538f320d0f52a2c87aa56f137886521643d6e8305d916bf8588bafcfe2fdde950cb4ad0f20ebb8b8cb37d5611ebb16e7322683a3e779f68b79a356240c32cdf3cd1af521eef0ab6790f798bf6588f294225565f906a910687a2d6e10ebb2dca76fc4c0fa5a887a2d1b2fa084f9cabf98c1dc315))
(br 91
(k 8 14 0x1662be870508d82a7c27e8b82bcc468fa94a5a9aa2b0f02cd158d9fca382cac1671b8297e4153e45c236067b8a16fc7c4566f1b4190579bd41d6128a852cb5354561eef0ab2fe2a9fa663c4a12ace78189aa2a8f8d845489458ff031454d515a39cf1b1e270b7d0646cdf9584595f0579852ca52d11a3ea5296c1482cd43a8fa46c561f130294c34184a521fc3968246a2c1f68246c3e2a0618f83e91a7f1cc294fe5198657410fa50ca60a11a52c3c4f94a2fc835498441656879caa196c1c1ce2a50669528a13687f22c20de2a90fea13a872a0a6113e5889f5fa2c2fcc28f284fa14a610d2f109f36b85120bf44c833f95ea12c51b19)
(br 111
(k 8 13 0x4ac4a94abb14a5aa6a2fd0f106b581ca49b8af19d3653c54284bf8b8bf079c8d028d5390f73c24878bf43e2a282ab1670f08d89afe12ef1ce28450a36469893b1026191b5f11a8bbbe5a1432b0ef52c3e8225aa1069549c22949f3f89f40ad65209fb3a04e108b539474dafc949c30f8ac1c5f8815a8811d47b14e9ac4d075081d54246aec7083da841eca770a357713968a0a84968f346a06121e658859205c28d8abd44d8835091e27ea18b84a984a10ce5962e638752edce8184870d553545457afc5f96525b355dc5c4db1c2a57e5d93e27f353ab9e163d5ee1ce7525ea0a5a51eaa9525aa3a2e33ad459cd4a3c561e10fa089f236bbb29171773b96a549f8b3878509ec8d5d94748c40ca53eb509f9489fa089fcc529a3c560f19)
(br 121
(k 8 14 0x232bb1194550325f0f83b3c7d90f778fb8babc4d494a6a5da84da2a4679094565e8fa34ef45a9c43d0528698c660e2a48aa344fc65f6c715e538226cf40ad4102cf5a9e31554883c55c247c8390787a7c7d88aa263eaf4d895a3e6891f78c1429e0f0919e19f237a8817d9414c60f154688aa1f072bc4ed31839ea2269dc3d1b3dd66cf09f7db1e32103152122ee2a8d1762ee322062ab57799c8f88cb1df64549b3843ed8f1983907425dea31033dcab3ec509c24d89d77c3e5243e123bc77a0f0f2aa1026d1f68246bec26ca9235f6f18a883a1e7ba6c4d4e657a360a2bcf713346d167bb3c8789ac3e6e11b0943e2e1b4752128d83aec27cde26e7d10f46d3e6d418672bc40aa46d46b1e328f)
(k 9 15 0x11a859c242c7a42cc3052124fccf2ce0a8ac7d1914e4161e233094159e0e654a94893adcf131422ecf7559ce4a52d4d61eef0c73dc9f2ee5a2948d828ef3dc52b1e32f51092d45db9dde4a50b45c3a93e72c65f642d052ed2b0f7a1841a7e3ef513e39d76ef8da8c5a91642cc243ce645c2edcf2f177231de5e8ef67d061216a2060b495042d4e543e832f8a91b43d3f13e425155da1e2fcc72f4e172cbe322845c5655d88baedcb1909b27df631cbb1628b5f96b1598843e3240c9faec2fcea36c3d421430f52919385030fe4d833d8d5233dc30f5ad74142bb8ca1e177198dc14878bf1765fad5525390f4d82eec6bf20d051c240ad53f1594854c6cc73ac4d93f4be32416162372933d536309f545d62058f2b17e63b941fc9b2a459bbe528292f5059f0f09f30895235a22a28c8bfa1d8c4fc2c5a906b3409174a48294f58e529f1233f9dea70ea8291327f638ba52bf29eb19291672f89b3d42bb9684ace543e83090a5a0881b9d371c30f295422fdeb291298789b5f8e5116bf0e570c3e8219cfb11f70c3d1b151c29b83dd0f46ce72ba08cd2ed1521e9b94c147ba3641466bdd1b4f91b5d8a525e9b9d61e184a92edca22c8dd1c58aec2065270c3c70902e58ac645490b22aeb1531b102c7b189f3dc31ebe77a167395844d162fcfe81184a97283f9de5494a2062b2912661966166a952ced058788108154afc464ef42ceaa11a2415028d5dcb51e23e2f4fe1a4752051e8312d5096a142b326d0b3860b2b0ea454e1232204a9969d5f6233297396a1a2455030b464e182a7c8c8a723d4206520ec6859fdce1a42ccfe77a056abb08182a2a968e125a818cb954707)))))
(br 121
(k 8 14 0xf11524696e87a362dcd1112688891123eb456f3f08da4b3c87c1cf58fd049e9a223f417aa260cfa89c2224cf2956f131a2ef87891a1f511ca1de46cf56b4183c743ecef0ab46bd68205dc4cf54694443d23778ef46ac495a3ef1a4c54504a16783ba84b78792f7a897c3d238384491a509574143ddf090732a49b94e43e0ebb5089ac3de220a7d1ee67a0e951ee558f743d06a56893343c9ac55c222c8f21c449c21b542b52968da6611e5dc1dca146513862a7d10e33c9f4190f3dd563bd0f3dc87c1c8da1e7bb3d4268a5455863c554e2248323d522a4bb5091570a368319)
(br 101
(k 8 13 0xf13850b0aac15c289216d1464788579e30b0f1448ab68c0e3eb722a3ed0b9f885cfd235793f2a2a0c8ca0c5606bf15e21a8ad1df64548f8a13c4e186a7c9189ec7cf5a09e31d81b3c2c427e2ae1469155f93f788bf3d44489f5fc7e0616278c55197db1c47519859234651b868614745bcae12144b13448cb862aef21a3963e141a1a17050aba0c245b99f0d9589f99f413c63a42ce5474789432b12b419cb418cbdc4de1a27aa1848ef2c4d112381b86922461ce570d08d284b5a5c76a24b51511b82cac828e18aa7c5a9431d2165b9c2e5a08a10a5708f750b943a98e4f5418d8e19fa7e3307)
(br 131
(k 8 12 0x9ba5f0d046d153d58c2482891c3441a1e48d3f2db8886a2a969e447d2331a35620fb2b03ea0c2896279a3cb5a212381a1f0d70d24978a1918bb11a85a772b256384f723868a32063dafc68b9c5093d3dc8c9ec3e3b510fb12abf8a841a942eca38595227d6e7d8288d3bc9593b8fc148793e8fc56921de5bc3c952d41427d5bb942a4e128d6a1c27d72c767a2071f0a3308c739cac40d3a5a8c7296f70a1368e12cc0d1b1d23a91aedeb410e514a4aa3c72a8c4b443cfe3a91a5e7b5084153e7d1d48793b41a9497a769568872cfc97c3c72cf5c22d47b9d64251d58cc26893f46d1570a7c44d4a4ac3c50a462949510e7d519052349547aec2ecfa3686d093518871ec8f5d9f4a22dc8f3086d29487a7ea5a2a7d70b968319)
(k 9 17 0x4148ea2a9abc450c2443ce784cf443ce784bbc26f057090f39ea24549ab3c4dd9f5178c341f60a858528fb058f9de436a2d110950a5a82bd4344e154e6a1c3533967a4bd3b5c4f113e558ded1aa8d1a88529b455942953944197687c4c829eed1a0c648594e6390d465ee1670d738e72f4e17787b93e72c65f621a5052b8cbdc86b9ca08d1506331f21a84a2aef8da8c3bc679eb038e84f8f74187bb44eb0b8c8234838cbde56206830f1458cf57a071d8984ce82689c305434f7424464f582a126119e5890568b344694a44d0d3abc43860a7883d63acfa0c0c898d1282bf81c563e22aef21278878a94a187c4c8e97ef51c25087578c342ce1e729513a91343e7643d9e3dd0f70c665e22a770a982a1289284f1052d04a184cf443ce728612ef105708cf50867a347578c347888909f829f47395641a9682d125a2360af50a59d48d9a8a53967a2346d3c49db46aa08368a94869a275a887d1428d08368a94e5a0c6636b7)))))))))))))
(br 94
(br 116
(br 130
(br 128
(k 9 14 0x14639d5e9519e639ce8519e45d5e1d6ff41d4e4fdce4fc739e230a54758b329e7e859a9fc29cfe458518f49c9550243d3f0c72a90733cc28b16673abc6795e1168720d8e2cdcf2d4a8758f66510f41cde694e891ce44958e4592575cfc639fe3ad7f3311639ceb92c3d0a9b1ce08341d169b67875a1475a757e274b333ceb57c2c28c8b99a5a22eba2bca3117a08f685a2e72294a33e88b4eadc1378dbad4e29cfe33c96a7242c1c878f19fadc2ddd6ab03f8d3390d2f12a86942a9d1646d0f1ec5f9414b46953bad3a10b43d363cd1b539f625a7314f3989b3c87829a9e361f65689bad5e8d17e45c8e43d1b16e5189d63d6c45dc67fa788ba1eaf106b78991f21eb729e3f8bec710b9fa1e27f4f3dafe4621ee726687add4a0fe30ee31b21e53e3741043ca63fa06f24fd430ff3b0ff4f06f39e9e81b485b67f4fa0cb414663c5c3fa168b236a740ce60e1264d99446d0a54dfe4b53f46e9e43e266f21e8dafc919fea795e0a68b8da1e8d678cf26ebf41c4591ab709d0bf358df378d8cf91a9dd6a9)
(br 120
(k 9 16 0x39c50459c5cfecf0c34db1c4f63616ecf4e89d9c89b2cc39b3e8215e45c7c8f845a9c8988b8fa6ef6a914e39d461179fa9cbf17ecf4591757d0c6797e57c2c31e260bf9fa2e162748d2962eb725c749a87fccc5fb0e86919370ee71d0e2e45cc30eea71ce9b2fe4e2671f46c4ce3e38e2eb71365fc9c47dce7f8679dc9fb8e2f438e8eb17e739fe71ccc7f9cec319e12ab3578b347c5e56672268f89fb9cc709d75afccfa08ff44c7fc6c67c7c8fc8c4f5414e96f27538e71d6ff6182fe17354b449d6f411434feb219e73a0c7449e269b8cf2fe873919e8d9d65198f2b8ba0c16f374ceb24dd33a4891a368b0854d8cf5484db3c5bacd3b339e89d15e1a53b1711aafa168b9c89d26c22d6ea517eeb12b9c84eafce6cf049d3a9b2dcdeb3a0c3c9396e6388dcdc93cac57c7d9e136cf146c711ab7998a31d6af3e84ce3e9bb3c2963eb731d164dc4dd9f1b0a7a359f2311b6793391c7c2be7291837a144d8f68da7c9d4ef3)
(br 136
(k 8 12 0x8da473f3fc2fd23538758f6bf61c9c46a865b8a317eeb136c742875adce62bc1bcc33fb1c67ccd1b16eeb548ada6b611875519e26d7e670c3868e68393cac579663ad521bc574d82153614c8354cfc2153641cbf17f4f54cf4f61cd3729f0709ba7a0e75a473d468bf41c9b2cce31525d206718b759d3c2ddd62fc9b679ce830f24e29dd649d663ad0710a939521e4852a48e2dca924e9b39b3e8227ec741c26d9e5787948d4f273d893c1c49d4eeb48d1af3)
(k 9 15 0x16ea32a423d5233ceb579462aca311ea915e9b37ccc42e6681a4efb02bde672cf63e9191b4ce3a1d6e59488da46a92375f23a89a468dd0e7211b3d4a4a99065f8af46ce43f8772fcce41cf319cbe5bc764ea721e43d230f6a1c6e7a26f0f0852a69eaecfc52a47338e94b40c9b2dd0b9493714f070bf87a2648e0eb724653e375f19e46dfe2fe0f4342e728b2564ae8b09256729ce26ea7272af46863c8c3950f1f4d88fa2e819ec48d179ca5a8d39d6e26c53a8c599ec10b3753a342354f530b7528519bd66e7938a320c5b95ee585d8429cfe33d1616e8b3c8cf2dc3f8b745a9c3ad26af206938e540d27a78e6a33e867a2ca7883ce4fe206f320e8bce516a7029bcc676788bce5d6af0ce75845c1c83c6ce33f8839c65fd8c79a1e96d3c9597e22e0f393d833b3ce6a946846e6ea720e2148b1ce1e0bf42a1e3e28c7f22c469ce5fa16be9b23e7397e6795e2fc8b29ce53fd0c8ba268790f2ce9643c4dabca30ca45caa8b9c9171370f47c4d8a58ba3f6d39839a945fbae06b7083458eb43c7f598bf1fc5ba2d362dc4fca63e9094fd06e75190f3955f0b0fe5295e1cc7f1bd361fcc72bc2ccdf3b10637add462bc7f10a579473715e3f9468710ab353c9c3e9163ed0f2fce72de16116b75292d1cb1b1170f0de1a86f22ccb391e672d3e0e116bf06f9ba9dd62270f0de14cb61cc8b9bbcd9ea9408a324a9b1162c6c71fc9f89587a2d3624ca7832adcbf9ca2d5223a7991c738f279d3c20cfe37ce547071ca8390f26d6e26d5e24e8592742a6d7eeb12a49cb753893548879070b17e4249ca2d06850c722d06954db3cc341))))
(br 114
(k 8 13 0x41d031fd4a404a0c1d52b710749450503094db1c20e8b1669d5b9e44861628c28e430747881c7c40e2ee3243075384ec9ca924e9b0a998966655782166aa324e9d1414b63e879657f93141c214bf2332a6d8efb20654a1e07f2a4a797a3aa53adfe27f4122f0908f38e2f030b3479370f5baac4d8a912727136505530f24e18f234dc25f624e9d2a426e12eb7f89b0a927683312824e88f99cb74dc8c4e840d0536eb26a276627589d9184ecc4eb13723a0c260629c9b01d667a3955ab98f234da142829b246b775a743d95519440d05d6a98088b23a8524e4e516a72423f820ca731d064e504a0a2d6e9d25a21f694b42767242d063a3ec4090b0991a6c48e82247418eaa60ebf)
(br 146
(k 9 14 0x126404274e645bcd36cf15240d36c71034591f4055b37c85a8303282809fd4a29552b710b5788b1669d5b9e4458fe0eb42a6e3e054c3d36eb578eb20675aa426ce3818819e4a987a956e0419967287c0dbeab1c628c8f27e9b1be9d9c89b878950a7a1a5627f0343dc67f14f5188f57c2c5793ab703f9eca54fe3e5793f21323638af2747f12a6121448e9e738786729e97c243fcfc9d81a6e02e7087c453a43d364c44dcae85bac539364ec8c20e829894129c8fa6c9d91893a6dd7390a926c58a766211641a742b96e9b75c3e062dc4590b32a6c40c879ce63c8ccf14e33bad368509fc5cb732853bad030ce43c3c81b1d3633d1ea90a0a5e9b282a90ca348693fadc20e8e9b96f0b75a7602bf0cf37caf9a8cf37caf858cf2bcc7548938a95585742d46df31c54abe5620693a9c5394628d52c7127858874fd52af718a72169399e9d11647aa57e2070124eaf2564bcaf09d97a7f0380afc57b3c8188fa7f015190157b9c4268e9593f12a81c7c8491f81c8e02c715e638bf33cc739c3d36fb)
(br 154
(br 120
(k 9 15 0x1464792b2b15ef317e3cd4e6192b6f8c31d64b69ea320c52ce447cacf38b8a7a9c50d169b0df3acc44d8a737c549368b428a91169b3ab3c618836f94f10e9b45a963aff155418a779a4613747cce41a9cbf758b753c39cca14f1f41a6d4b031464d851c7d431f755418282795195f1730c4794620c8f52b7c5ba2e9b8e326cea33c4dadd062157e8b8ec2c939273989b13642ca63fd874f2cc3a8a737d0acf8e8950fe26d8e2555e3ad474f1ce5618e57cfcb322e5b94eeb11e4588b23c9b29d0a18e57917414ab3de7111062be561d6ab28c618eb33d169b3a89b29c7797e6fbac19c8353936cf095c5cdf33906b34286fbac51d3c99a6c26e59d65698b8a31d6af106b36fcad2b0d10e4789b17e8b3a8eb1564fc9fa3eeb539fc27e9b5b93f53a2c47d167da2e47d172aabd1a30c1b54e619fc33a8c22e8fadcaa29cda8b528679ce63c8c578de28caf3093731d171f18e2c6ef518b357c5d2a48d1f2061bd47170b1b3d8e29dd6550a7818a77598f3f1f68b9233acb39999c9f9d622f3f538eb5f820d4f3f67867a469b63a2d0b01)
(k 9 14 0xb780aa46790963a6c848833ce0623f031d6819169fa1602a71e61fc79819035290140c9c9e64063eeb429091e680bad5e212f30eb46c043ad23469214054b035b875c3475c041d6851d6529ce8309778a51de45e6e2348553badfe1de95c2423a839bbfc47c9ecdd07036faac162858681cc91b7ca220c6f99d628d12b7588358a161249ca913345b3c20d4e215364e516eb7f88690aa70a775b7d39818a70eb5b9564e54e23e9b99c75ade068b03dccce3278e6af0f6478ea0f65bbac679d6478ce3946aa4aa99e22e8b31c26ca791c0e7e26c91a9dd68580afca0a1a49d1d848a726c84cc41e642a57f8868146629b849d448ca54354e2950d6f91350e12838186523c750719fe061d46551a942ce5a31caf2ccc21fe069513f5390320651c2682850a914f3f14f23818731ed5e8d80b9c26e4e18e6fa075519e638a36f9946399e9b1ce5398ee3418c719edf4cc2be4e26c8d63c26560a35399e1ec8d578a963c846794e578af9398f097984690aa7136cf2964281eceb3f54afc39d2a5493342453e833f42a8c1cd2a52ca926212451679cd1aaf0f641891a429b4288f1367521552c70a709b98a3dce26c8f63845a34855fc0e02fb))
(br 134
(k 9 14 0x156739e32b0a33e93a83047c2446b7c75a2d56103739e225ae7849fc8788d4b57e78a2d361d6f108fa129b91966212619be58a43454b60ee751838adc9b2666fc3c849be838df59b9c6f8df758aaac59ebf0b76f8df2dc20dbe42d16bf758b2ccc5fc5cdf67bc53a7504dd150210f37d66e71de6f8df236ef75aac26dd629d9ebfaa82cca2c1d4653b9c8894ebf2acf218684a6c80a9c4253653884afcc31cea758c1c37d561019ec8d4e2033d4e458d557eeb0834054e425360eb53c0453ac57e26e1ecf4687392b20dbe4753d515dea30e761a6ca19de3b936a7095a8dbe26d7e48d1753bac43dce2664b14e4d99dde43d1d1472b6facc22e6facc8bafd3a3bc48c83469de772fd4e29c87a2d36cf78a144d8af37cef55857a050107726d0746ac61e26c809ec80acc6f96307738b314657bbc5195637c8babdd6679dc6f8dfaa90ba2cac33cc799a6de295)
(br 142
(k 9 15 0x4fc77c6d271523c53b0f0935493a879ff331ce8589b28dfec30cf798a90b754bc61e19ef17f8f185a2c33cb34e843dde20d7e9d858cf7fb7c55873bbe122bcdf39c518f233d16f18589b1be9d116a9077d0546e783d1459822d9eff1bf075f885c6c83b0d33424df918a926c1e8f2a3275ce1be67bfc4598e5193128dbf070839dee751953019682a49b67bfc33cdf4ec2de23c4ff0ef39953010b742ce633cbf5487b0549370ba7b3de28b09b28dce859fec30cf4e87897e9d858ab7fb7eaa42c73c246f8a337dcf0719e0a96f99e8b85bc68a751de15585c0415519e668b7f853c6e02cf1264d90b50d37b29419cc1d7e136ff1470114184a02b314e29dbe1de6524279505470773859956ef10733d1684861a0a6c799df5587873c05070df0df73c6e0e5551b808e737e134349c28dce22cdf5fc2c26c80a8e662aa99c054e2aca36fbbe461169b2267789b7fa9c4e94e4d9ec778a36f89b63877c054f2310f7391723699c050f779beb308b9be45bfd0f17f0b4e88f116bf548549df011be45bfd4e1fe85a1e8b4db3de28513641d6e07f77acc83adcf208fa2e1eb716f01152ff14e84a1e505beef558df1866fbfc515df09137311524d8df16e7983c841ce121fc479de144fea3216df83d0411e77ccd0951c05ce1fce733c9f88b99adc8dbbc14f4b98a724ac47d3d52938ab28dde22d36ff0cf8d87d30cfe19483282a29f4c35189fa3eb74594f4ac4591ec311f41addbf0b15637d6637c47cee8b5b8b74dc3de2a5)
(k 8 12 0x2aafb0fb0721248e0f2b0679be838886720d13107117f8126ef88bee1e3fc33d524ecbc4e9532311a53d522a4ef7d9871180826d8e679befb41c84a0f2ba299439e0e48e5631d131177588dbc59eff1370726224258d2c55b7e570911631c8b4d88dbfc739df235191b54c06ca063c4c4bd370f459870104dbc516618ab6fbfc6f89b63a1e0cf54c3ca30a377b7c54936c788beeaa751021236fcac579670f2562bcb3879868231caf37d2728693cac5064f0f5886fbec1ccdf7dcac26df62cdde26caf10737ace4e2cdbf0f8891704db1ccf3be571106fa8c95abdd6107174459eff788f115e51b9c3ac7da26cf57a3422297bacb35788b67891bc4898c37fa0d8e1ecb373a6c444e75791148ce751bbe0295)))))))
(br 121
(br 130
(br 103
(k 8 12 0x9f9ef2b15f1f1525791f15f2ba09f45293623c9b5491f5788f2bc9b69c94a188f11e9b9b8d326f1b0b74dcfe3e8b023646eb4588f9bc48e728d578b71168d8da9c5b884a6e4e16f41878772129b2dc46909428f24ea9dd623a46a4c9aa328f2362764ea76388d23e599226f22a8da721bc7b93a4aa757c4c2cc9ba08938fa9329c58e428f6388f23a46a4c9b7b8879f48f458928fa9329e3ea4a8f11e8b09d2164a23d169b69c1c24b0328648e3e46e6e8b5387b9cca188d8fa2d36d101c632a799899a9d5e14f210f646cd44851ea911657c658e18e83c8422c8f63ccda6fb)
(br 87
(k 7 11 0x166f711e3ad4eff27e12b118a9671f0b7479273d83bc7c1ee4ea79188f29c53ce48ca3e22d4e718a9d60fa1ed4e282388f4df2759c4c4949b3396e22c9b59426c915bc741c4fa53a36461f453a66ff43c5b8e31f8a8244938c936f759b8c4568a53853c55fe11e459333dcfd8e49428ab38cd842244fd13651367b0be4553f3393f3da36c292c8411a44c544dacec292d064efb)
(k 9 15 0xfb0ce34c8b55a2422d5669a3aa50de9f842cfda2558d35291959bdc3dc37aa42b8a99bdef195192b13f7fc852511668a4b1d0de38a422164a9b69c1c4ed4f379194789d938549666f7587910a8d1d683851c8ceb41ebe6f2321be0e8f7b93b40c0c707548a511a9b2acb342bdc0bea7a76858c883ced523dc9d9388527536a30f608d429e33340e463de0e1e28544521226718aa2e3e2669c94a8da06671f67192783a8c9c9398e880a224523f211c67d9c62a83a2c93949908852a44e95542a3602eb7fa9c8390724a8cc9e9e1a32720f21073259f8d326695a3ef72270f10647889a2d561038fa2d3622c8f11e6f4ecfc1f485136909cc459a6898fc5443e26eb07ba9d0a488225d66f4e837c9c418df1f51acc4789d3b845a9ca33c88b28c54b4d0626c4fd278f8faa31224591247aa447c8b23ca248a74df07a08b30e645a2428c9b17c3ea3e7e1467913f45a0c4eb4e3e63101428d1c4871bc492c04d1bb830a1539b8871bc42acc292c04d1ac868c7cc6a51ee26c5f9f8f7479252068314e68916ab34e3e20c9b22d133461e8123e26c428faa32f89f9c6f743c399ee5c51528b3f45c7d1234c54a2c3dd272833f8fa8e0e0f12050142a8d666f8e8d32568fbdd0f15223d3b3f11644e1e378f723eab29cbf2321e1368b29e3f1510f89bac3793a5393647d170746adc2a5c649df605f7da8ca7a9e4622671a4c8f0e37da8c4288b2148d7fa9e2a24a9312527e93d3c2f9274ec4337d054649c8d539f4909272cb3f24e9fa9f41519273fd4efb1ee1ec8d4995f53a3e0e3eca72323eda68b0fb69a3c34d2634d1647c7454a4e699ed4ac7)))
(br 120
(k 9 14 0x214639c711136226855bc042bc57b8c63bee234514e37c52b4e3226cb319e5bc7e1e14e57acc4c58f0f718af33c578c7719a229cc70be22ccaafb0c5c5598e598c715f173d839a9f4167c442cdbe4cd9e2b68fabe2e33ca337c46abd4e11ea514f3da8c479be7fa9c3dabd8f197d8cf1232958e1a657d3d9e31c69b3dff190d32cd9e1f6671dd5e19e8b3456e10aa340caf11aeb53c7c206a71165391ec707b4ea9aafa7847cfca5235ff1780cd429c9b14633d5229cb733d3a8b0f65999e930af29dc66889b116a72bc579eccfa2a34ca2dc45a6c68a3c6f98e5b8b716e9b28c45e02af2fcc4639ec578d15b9bf2315e2dcf74d843d169b68b3cea3dcc747d0f16e63a4659c4c7b93663a4627ec73d84dbdd6623c4de7e7ba6c53e36a767c050a29cc72dce316ed10cf31c3aade034d08b8f9c62dcc789ce429c46516c737e2631cb716e5382fa7eb78ba0c5393f5baae028552c7447d5e2cc9b22d9e26626d171f5b98e16e579dc57cae2e1f457a348f9fe47dd68553838abc428a0c3d16b70a545b1c18eff4587157a9c459665b95e4f54edf8988fadc43d169fb1c8f90f4bd8e11a47d2a6f24e7da094eaf7191945c4ac33c648cc9d5651b7c2cccecf21e7fa3e4d4d34ae2e11a4dd344994d469c64eaf0f2232856f87fcccdf4587907b91a355ea71fe2a67e23da621e4edff194589523c8c9c68d57b1df715)
(br 105
(k 9 15 0x4651d0a584bdc4794652adc5b93111b155799e29e9f9fec733d0608933c5f9a8a32764a2aca38aadc928958aabe3e26a8aa4b1f1254545563af74250acf4d89bc847f99f1916e678de68c7c13d039f99e31c4db3d0b1d08ecfd8e23a1b6833f7b88527629f4142aa59f25256679337f8af15e45d1cb78fc551f0113a52845c54b594b254d82fa9437925a78757f89d3ba4c20cde262837f842d05311ee7d2fa8d8e53ca51d614d3a33c8352a2c378852f837c9c27f1d27e93d050a5f8fa8d6e26c3e94145a1285294384379274f4e6829089b25e8ed3c54937418c91928c90a6e12e50be7f897c653607d2fa8c548852048945a6e821464dcbe13150a52743e8daa90575197ec65a4791c2519531913b41a792f203690a93686942d040ae859b8e197c65372547c1c8ca6e729014c62a2129b23290a4ae528249438cc537158391f39424e4a72c5c3963229ae5496132712a4493619c7b8c8952249b929193882fa4c449023d91a38a6ec224c8914e2f155790944426e0e8090784c9454895a6e0f156785194a93c249994167c4428c8f99889808b149e132520e28e1211ea58cb94528955789daa4af4791911d471563bec216328b9273ec5195f17146d1888a30a6c668e8f08ba4e8da6abc49d36cf84828cde8513651b4423d0a21667011365194a4784db3c8f42c263a20ea910a47aac3ed1e3ed0a9b1178f911214fa2134741d1ea307d25709a38848fa19c7b7dd351114d7d9c64e0e63da34234ce950f2938babe2aef)
(br 125
(k 9 15 0x2bcdf31d331335395e6f8cf14ea30891ecca5351aaf232c7046a6d5e10b235398f33808af26ca72ac5398e892cc47e625982a58e4ccce6f678369133f2cc4d8c6cf2bd043299e2671f37d4e43d8e8b9ec6f9175794e2bca74c53f27f3363a362237c194ef19a8d57839abd9e6f99c57c9c5195e9388ca148ca35bea7095224ae464f629d1ac784cd44cd27538a3116a76f91749d5e29ccf0a93862eaf31c5198e3854edf19e47cdf53854cfd8f330c72bd524d9c30f8893333c8babc998a99fb1e0233caf24ec712f4088f58b7c67833d1ca30caa76f8939ecb16398c578af67a6e13251468488ca8e0e0e183a12277078ca8d4e0cb171554e89f99526195372721e93c248b8911c5230f64d92648ace4f195793514f2724f090892154e2829dc1d4652c658ee514677a1e28e2e232a38384a92327116234469231933833923192264eab1278ca8dbe166671264dc1d9e2351f156ff0fa4090a49d06247271278cbbcf2a30b15063220d46246236771945b7d4e126711fe2263e9b21e7f89aa8a7328a9b8fa3424d1224c730e29b46bbc2ae898f88fc64ef3c84d99c8f9ec7146a9c1e6865055223c2266279779454c4a0911a28ff5166a2aeb1c4662894ad1b171418c9565047b4686f12a4d9cc2251926e82585214699c1e44d8c9ee9a28c932a4a09569b928691c615d124daac9d88d2c69b1938c9d5e254a7071d064e595418ca8c23e7e57aa42144ecff8ca2d4e49c6f9ff195193f54a0c549092328b5387123c7b57a358f15)
(br 85
(k 9 15 0x3ae3ea709ac7d1adf23a5051d4491f46add0911f1d68b53847e7e8b3ac458226623b91e8b8aa130f5b82de4b1542451d1f3bc8c4862e93a121dc47a4e8fade2b4157c4c878ff131495c30f8e83b92724ae133c3e2a3dc2471f7badc0895bd04de45abe22e304c46fcfcaf410e6579be8d10a6894e2349b9d459a7e91a15bf1d889434c4b30a7acc46cc66b0f8485bb7ca714eb11465793d262896f88ba4f3d27a98ade13411318b9bf0f8abbc23e8d1de855388527e77d9414645cfcf78f9df1d23e77a356e13725113654bc2aa895bc749a91f8a8ce8d5783acce1d73545a9c2071f339254763628c6711e8b9fadcef0852a447b864af79b8eb23e70a2c3b8a98babc0892cd1e858e88510a9b0b19b51ea992bdc2366a1944fd1657a264a4fc57a3c2bd3622caf44c7e2a23c5391e59bdc7ba2a59c7d0ab708aade3608f8bc555eefa0c048791b4254645cd142487c7489a3e84c54ef0b34288b0daa52ce4af74783dd1f091bc4691ea928a9aa2a72a441c65f989de3463ea323e44d1e8b5b90308f4486b19d4a4bc8f59bdc29485455fe0d2a54551e46cf740d158fa2d4e4846f24aa2d347b927a1a3f2324e45a2e8490f72cc4a085bc4ce347d169294d84c555e2549111f50d4f2308f87a12ef11e4d522b311e4bd2784c55bf19)
(k 9 16 0x3acf78093184a6c808809556fa0d521a35511668d14429039ac0447d171520e3793167c2536b71be8b8a291f8ac45c609b5b8f74542626254aac741cd6e17e2f350ee38cef26cce26d6f1580abc1dedf40e2223e778ef44dbf11a283be2246d033de03554283ad0a33d1f81c066a37c2993da2abc77b8d130ce3ad0a33c4dc7d164bc9b1ed5f018aa9c4d94e424df57875aa85b86fa2d4e48c919955f11a288f2dc9b20e2067bd5646a7428b726c4258e47d3126ecf48d1610380c8d0aa711729e42889be84abe6a152c72dc849169b07142a066f98e296ff37d1f45a9c2da426f94129cdf9c86fbfd09a68e2af8a81ca8495c849ca9dc0e0ea31fe15142c7cff818ff23e7fc0d1653c53d3b47c1d2747c4262aff51a9c17e0e8d8a289b29dc21c63b1f818425466f47e4eb70a781b3c1f54614e6355441e26aad3cde21453cd5157f845a9d9e45489a06cf24a29e2a4561229ea772c1d1ec715b31d52425462145491b4289bcc51545c4d4edf41c642943860e27470a95c69320e8f6391d263073bc9d5b838c541ec939a895232938abbc24e6a3864a24e2ae35785ba749115e7b16e77a3c938cf2be32474a0c55de93598df23213a7146566424849cc8b4db3c24c41e4a8aa3e3224dc21c43960ee14e883a272523d52c71198a88aa2ce5838909c268d4c409a31d528689cc8ca6240d198fa2d36b74184ac444d857c44578ef38e2275216ab1d08589931778ef38e233510738d8e41d6e13b4c5135ba2d365041ce224c62eef0fa888e2e357c551b0f))))))
(br 111
(br 120
(br 134
(k 9 15 0x115514c645c8c4d5152234591915899ec8a863246539abac16cf6b30419fc4468a9a97c8521e2be57153ad1a2dd1528a286b19566a4d42ea23459194d8a97c778e75fbac8a85b91f739566a39d0ab348aac33d1148c3ae563ad07350a69fcaf95c551a0be45c8c29b3cb30cf3ac2c9ed1b2b13533c8ea468b3492b1a295baccf468f68342a9c12f38c552222c8f20c3dcee47842e6a8fabcf777a44ea18cd122cb29658e9e42c9164aca73c891904959e5067b07b22c9590ec71508b9a5062dd1d3c9eeb303dcd65645bad0aa311a236562fcc30de3face1e0ee5fbac619ecb3488cf3acbf2cc3d966c3418d12dc418eea5a3e16e5315f2b1dcd19a9ecaa85b9467720cbf9abac4d46f3b90647b3cea1dca720c2fe92257119e90f20e6aeb08353b3c93a3a18d065b834cd61eb342a7441916444c6257751d667c44226319ddd667ce55e4e43b9064ac832fc8c20dc3151de1ce7f41bad4617f1527a77857444e75fbad560e11fea64d5cf2b0419e95339e564443cc5ce78ca0c8ba4e0f27b39cbe9103fd644e9a66a73c3d6695)
(k 9 15 0xe18aa54244839aa3aa91319aa2b0f08f11d95aac8a8a58ea9dfe11e57cac2bca39a8a38ec7c4eafe162568faac4893ab387b4427b1d91848d0b1d5981d52a48d226312d4552a7309d43afc5283dc753a1cd22b724608723e8a7588f21e6275968af256798a898887a1c8e3aa3858528989ed3ab71154a931b1a46ab03fc753a4443786f1ecff354a91947ace1eef11a4792a14a8f0bf4e8b723d4b393a8a905fc2eaa9d25485a950642c5992357a452b0a4a154b0f8a88f17e5ba7442a9c5f9ec4e89d3acc422d6e2dd3a5155e53c8cb308353c542dcc79c86394e534ac7742a963b130b38790f0ca47e9e5fd545999f2b888b313f55966671565787551a1c23c835488351b1c3fd634fd06a78c851c641d50e536320f71107543c2eaa8314d9a88f13147a8caf858678cf3aa3c8d0ce63a56232b969334dd270ce8cc8c4650b41d545588558451d363214148aaca3688915fd1c5f8915985f9cd570f14e2cc4a91aab28c49d1aaf39cae2afb))
(br 125
(br 135
(k 6 10 0x4ea343daa50b13a52a2c4588b54886a2d3abf282244e628f35496062449599870953254494a49c9a9c4b1bbc90a8288a362aab088a1a9d3790747877a22952448892f86a74ceb3)
(br 149
(k 8 13 0x2bc939ee41a8c9290aa708f13a46d14a510bbaa565a106cf12348dd43394e859a8a30a340a6a949626392c2454a1628c33abca7708cf16667cce6a15325216559d442cea928e142d069d27e91a6a8d0a38388328d8e9596c441cd7e1ee73c6527384339111c65a9386725a939bdc29d5981e566910e159893b84e6950f69199e8d5792310a890ce47899a4e6748acd56166af0f641a749196649d0685538b3095244be539ec7090785a3c47aac386ca979bc28e53c9c939c41a54ee1b2a168351c345297e0f29512b2712258c656610a488e6571479aa32939354451a6755883222790712c6322772346a154e24f3542d230ae639cd461df3711a85c9c46a9d5f15)
(k 9 14 0x9690ea308cac4a6cc65a16651c666a11c28d0223d626392c2412947accbf4e88522d56247514c4e111f191c30751c345296610a8f1cc4c66a4c4b18ca2d564c43cd85471525a4a5191464e92a1d4e292cb4708a7448a3216322aca368c9e1a0d193c34839318c9a32d23268cd485a332584907464859638cc94858a3224e3311192344694348d638c9c54e234469c5561030b0f27151d842147151b462a24ea324aa70c79199e599121235194f278c838a8da30d046cdd5627e7b51889538a331c8ca6aa7818919ec53a3432c2e5b1103ca1e162ac3891aa744893a8da2079238c72a893d94e2a31fe10b4191a9e3315aaa0c31cf78c94f18f192fca09a28c89d246ab5f9271565196719a3c266a41c45afc24e7bc2cbe18e43c64f683a8c4481569b273dabc33849dcf4711b232f8e744aac5564e444e74be3225e670e268a3257127a3b9e6ab38688cacc19e4eab1a221e7ea30ce0a6519c50e1ecb328c7193abc5987951846a1c3895ca091a6755d1c41d1959887071a3a6e9395c939a250632675587148c3dacd5e21c68a325751d8e2a91)))
(k 9 16 0x22735495470a78c8a31474383c74106bf91a0e2555641d4620e8524a4c66a48d0a8353c34112ab8688a88d1e48522a8b41a9c3388541aac41c10cb18f25742e871541a8e320476871951c1c206559a92a53842aaca744812b2d8584acb686a383c35ceff1565fa222fd0f47c29d1b2b84829eaa8aafc538a72dc915f9ce2cc2cd4ab787c26260feb339c969524453a08d8a8e192a0d4ebf8382748b21506a709d59c3c1a2388ee9d5995e1dc4e4ee910aaa73438586f388a1c1cfe835183fa6a46a0d4ee710b29a9126a0fe83739354688385b45114e84e8339ed1b2b1c24448546a0d4ebf11a73891598215121a28b2151a835391f48d0f0fe5b91146c0d7eab86bac42491c654e245ce23aa78384794e058e3a858ca3c33a544bc23ceb1d8ca4566ab1565384e99c4e877519d40ba4298c719394d2a2854e5458c96e9159b9e1af707b4e89a93586a229d0f6a0a22955980f7550f74591c44556464b4f6a910d99a264545b829d55ef11119489c2516230d91abc898aa9552163a8ac450d91a9d1a0556268788aa41ce121128786a74244f6254918484d52326689ce4e69512344cf69186abc8ea2a18d1d8488d099aa32342c761aa75f8b308559842cf432d56471d232223313acb3232466c71548888a44a54544791b2d958b387847a8c454a5a0d0c4f49ed0448c650ab38ec24a98fe519514c68e232919d44656691a163a24659a161e0c6892a7150732bbac8b90e17c398c6895bc8c448fe4751e45e32b348c3556ef)))
(br 91
(br 120
(br 104
(k 8 12 0x4140a3398f939879053dd0f67a2ca2a6a82aac4066a82a9c07b8dc3486c0d0658c7bd3d1380840cf786ce481891965ef0121a9a91397c3d3611748e1b4f07b97e468a9670151a14415032f94d23e87a1a718a8ef1c6779398f97c8f9df155183d99e771de47dc65f1a68f5791f44d0308d4595f0b3dc4d515388673dd0b2f26a4350a09b1d434eb390758590d7bd353622e7b8798fa8c9383fc15a647e364e61eab59a4416c6523a9a90350e02206ab34e3e8f3f88e9070b3dd0f29f0121f1311d3a901b0a731f4590f16647935a7c04d310143e6a33d0f20a0d0aa5)
(br 83
(k 7 11 0x23f034144151a40cb342c3408d9fa2e2644e062060f74f8da161a8304e94a98c0c468b3428b38cbddc67789fa2c428f69894b038981645f9196640d9e8586c7426b394588ba0691cd49a9359c9953a4cd033ac48d139cc15154691748d631239989b19f43818ef12c77a6e878d923266b37bc749f9239993f294cf8d91d7bd3c3f83dcfd1545c4c8d8434d2cf21aef91bad0b01)
(k 9 16 0x47491454598914dc3c47e0ae31063ad2216675c151587c4c829050d45d4884d9251a46d2311f1324667a2b1f0eeb342c0410f247019f90343d01339017ba6c8ea2a8f915778ef47e02a3428e32168abbc5f88771aac89839c4d7e9b4888f10f4055238cb351a143bc47c4d528d20a2270517f0d8e9134361e23f354148580a7471a2622b0f988bf17c7713a33946415ee9b8f88ac0487bbc3da2b13478772fc5faac77a8c3de9a9ca229b86a44df33042c351938c3c8ef44d5e534688320b1322aef11580b8c87a3a4548580a3d521ec8f20c48dde41626af166474538987b94dde2028fc55315f9454d4b38c898c0cf7718834bd1d86aad2238c464778f84461b4521735455de4151571a448f8f71e5de718418df6b0ef8e9e566855191347433c5fa163b0d1d687903718519d6879664794c34ca32ccde772fe1a1a6328e3379ecb380cd4476260ca7b2ce022725311a4e4de772fe1b054e9131563c88fce4ca872148f20d4b1710310b0f4d887a22a79d48aa155213187a9458441d3d4a488a550c8ea6b4f3a9431074f33d0a8f2168186b4c5d6131a6c3c296472fa789fa5f0b40cf7a1a6c456c2a688f4893a136cf11b4bcd6eb42afc1039ab3ca5456c21559f93397c7453e5f354550a19e52cd6731f808679dc51a9e8315633d3a8f03b9d49ba1eeb4eafc3ad2247d0f468915f90f33ceba7a6e1a13a3aa3c0ab26e222ad0b1daa9b425f553885f8da759ccc46985163e9b638839fa1f2309cc5e1a4be0243486c15224161eeb0478e32f558854644bce2bf10197d855211d9fc7c3a9232f4dc5446d2f0cb3910a8da724b8e847a14505059c99602273051531d8787f47ca7a36b09059ccfd0f41a96268b)))
(br 119
(k 8 15 0x29c3994e29a7320e854dbdc444fa849098aabc29e0223b0d40480aa4e609b48c344d81ac6e5551533a7e8553c05d629c68a6c549553993626d0b017b886a02531f55f231464555e7594e1178aabceb22e455a253c6e022830124448bac1d72d3a9118aabc295158fa8e1214b011235052f46d0a29e22146a52ce131d117215670d7baac4e94e2aaa92129d3984cd3653c549994f0d1238a88aa6e660432aa6742c8d4f011014e886a6cab48c25d6bf0912bc4750a48d3557cce024744c48dd34eaaf1222831d4050aa384b9c4e8535784ed3c8aabe66424af8985323a6f1dd13558aaa2a88b451326a868af8a935215152fe9b334d8ab09b998fa445a355053666534253a444466134d4d88d24557351112fd5245cd1558d14dc544291e0613b8a679212aba6a94e622e1e6129d1358490948aad670f)
(br 123
(k 9 15 0x12b25687c948c94e69a1f1116626e3e1671f48834d1ea528c9196651a9c37a6e57050245a64851182a748190aab478e70de68c153639d05538d314346a6d9e0df0543ca1b9c95a9dd64750f146539a234522e722e17c8fce48551b4c3f9364489b0ce95a9d0a42522ab59c3422d2b4e8829ce69a74ab4483f8893990aab52855a142a5a622c8555c9499a861573b69c14cf0e655a951e1124ec94a7ce450c8fd56464453982a340e689579222830942aaca68d19c90a0e68112339a248592b9d3648c4e423a5faaa16463ac9c85f42c8e0a8d11a23d4a40d1223d1f4590323f2342aac51892c8ceb3f8a53ac3f89b2f8df2342b9d4e244489cc47a144890a45d3ad30893f8849d5221366142495a9d0aab59c0414f1d9188e90b2380829e3a224b392c4448955495121fd4a1fd670155814f552cd0a29485a682067f5d92c75ce2031147437956469ce283258ea2424b414063a4750173a9453d1f2ae82495398e91f73ace0ae307f29566116a514172a9c2f8fea314e26dc612b8fd0456e3e4ee9e2033b9fc75466f828a720671a461be0a9b4683aa028f21c4951e6f11e8b12547823d230549516a908eacd0e424d147916a5059ce4853f886ce4de43543202425418ea145050a2168a3460a912fa8da707)
(br 117
(k 9 14 0x43c4bc45c3e2abf1ce2fcd39584d967351565fc552210b354961f0908d4e8851cd363f8379163e8731bc7f59d061e267550714d8ef432521be928895e7d2cd230504dc25ce5f82157ea726c40d4e8d9c91709b2748ba36224cc93a9e4305958899671708584b9c4253642556bf48822d7eab17e59a7453e124164a9b87c3451873c95094d8bf538549a68d274fe27445a6c4464a86b4c49612e73a90910b0d11642537150a326cbe5f90d37943274b33fc152229c9d26c2cc9d26e42e72124e9221413ea631548516d30246827d6992107d3fd06861fc429bd670572892905234fa5290d4e9ec4155298a1a8b2069b136274feb387c1c41cf644c59c3c2147f59c1e821055493b1308b82c1c45499cd499d544569a42b3e4611598a1a8b4261e9b0cf4de260ce4d67e8591a9d1a24a9b089a0acc46891215362aaa0a149159cbd5628c9d1565493b1313ab3282929161bd3a53ca0a4b3f51c1da622c22e6e4c437d565e910de25e7b4686512532cc442e6e48e5e6b45aa40a253928e5216124950f24b2f12f35aa44d4cb0325e13591833c8eab2f35a1a8545a7449512267114892f10b35d5442e721948a9d6221d481a764b3121e4e5259bc35164944bc8f554350a9b02748533cdc35885aacfe46117378184d8f6851fc8b89a9d7e2bca3246244858990f246e54b4fb412462fc6f2be273325a52923728912248d9a84d54391d050b091039088528e4852daf9fe262141fd0b3591a9c29c9fa5ea342830abc246439f9ca84a15360691fd4e37a15034ec95cf01)
(br 115
(k 9 16 0x143494246631304f543a0a15258ec1c2453629ca0c745193a4dc9492a6248e830983b944d826e0f47848bf23ca31462fcce9b688839c4d10fe8353c3449d0f3f90343cce10648c4cd1698a19fc3ec0c28d035393647c69cad12d12364752581857c6c8ca4b0344b8e7e4e5610fe1fd0687d044fe722731d20e82e309da2693d0d254494643c20887d04b28342b454a13b251258fa8c2749189842c95a2d315b4e8a526c9d92c3d66122e314a54a0cafc4c419670f12247dca1a2869fc72c7e362cc419fc1f63a4893b729be7ea324228c9114f5193a6fa088528c9d92848a8da2d383c141372f53e4608ea0cfe10b1d4652537c1c4dc8c4dc7e7e12598b8c8492d4fe4a9c92d4e52571c8c96a123467313578a34fc54cb4152529f65b4127f250928c34f918529ce3e89c258e41d2329f1f13b251a292c84548912747da0882a45a292cb489a3e2764a28da33915651c25a611ea91133da744e8a547b1c2ce462ce3ea31c62631347abe6610b130e642acc4e869d0552283051673d42c1c72a661f45493a4d9be9e1cc42c1c2749b72c7e134d23e274d3479662cc8f99935295a339084a154a2cd3a21453e46a99cd3725878852762fc9b91b9444d438489fa0c7b246899fd4f3509d26cca4fc84cbc84a830742c7411e8552872cec855393f5189f93f9da12854d8a74ec960701)
(k 9 14 0x46c8198f5f2ab3f0a9456364fe064555e8d0a7891d3e2e7f8d84e906469fc37a8e7e07b4e9bd8e57c144555e28e2e22b2f24b3f81aac1234c4e69d2aa2a49d98a9e36089549224ecc606bf11e0ff4323c8aa2d524c54e24a45686850e2914d91747c5063f051194967e4be2a4fd2f98aac5593abf718a0c7c8f091b191d389fc20e8292c3c47821d05164e54e117414e898c7448d0536bf2329288ea3e82385310be4191f41529414eb4e0e46c4e682a7c1c4ed4142e3641c9ba3d1f8190b21681cd4548919050a48d067e11b5287f4fcc783d3e0a5047b07b42a6c22e9a22d0945d0aa587a0c29ce381852a332f27e40d1e11e8552d062e2628326c2154a8f122b387aac29c9b45883a9c1ee1e81a6d0a20e3da2d5229e9894f47d0448e1e8d88197e5eab26d2227281a2c50607074eafc41c42e0e8f54842c7c2173f3e90b075191748c7b2cc2834f54c1d22116bf23e7b21eb3069a788da72771be83074eb4e02e5))))))
(br 81
(br 115
(br 131
(k 9 13 0xef1fcc212b2d668d34664b4706152d0352a4a1de794654142c744b6966690a276912544252141a152524a52e121451e145253f9d68e40d2521290a163a244751a28ca15259cc344965a11ed18d868b34a79d72590811ed1669c71b06f51d7166cb5222831b216a18e24fd0d42c863a29cb314eff1a6599bc8ba4a4fca7a19fc37a4430ce21bca7409228f9cc145288ca8309428d309e1fe970913647b0c0ea8f212689fe965488c8fed19ca94378849fc59c7cc29596821cfa0934b8fcb42149250dc7218293940c8527f191d70b06f23c7f4e83f9852a3ad0ad392c049887fa0891277412361fc8f8bce60a1a629f2d3e89da873953c7c9886f1fc8f9cc5e020fa3aa1c1f4923aa3c23e2e2868153ce47d88f1fe8650616859082828532a6c23e978ff4142b4e120a2d06c2a90fe47c0c3794f390a79c93b9e93f11e57276a71fe82858c90321475c2ca79d6d301ea06721fe0642a6e4ae5)
(k 9 14 0x26a4d52d77c2426cf63ed670d0ef2333584837a6c771367b0757bace1a9103454a42bbe121367514e779ecb386c741668f14e858cb94969ca3ae6a23f4111e4a9233509512a9b9196626b1f75926ea0eab33ac1fc9b8fa32a5232e527e53e4675cd6c2051479d47d26a72a4429f1f96a3295a68a6d3c9b26a4263aa513b37acc8fbad0b0103ad06a7868eb3463e052b461684a1b1d7793140c1fe3aa523e47c419fd4b0571c6c26207f52b4616e3068c7616ef78842b45033fe322948bace0a11ea1967351d659c141a28f52967191365396677c8c9a9232968647a6241567170a7b454a274d34fcc73ae6a20cb326c4db0c428eb40a9dcb1f80868a6cef10aa710a34506236835390521442b4536eb23e2448520a771352c52234cf742c662e20223dee8568ace1b3911b0d359c9ceb23f3f828b311efb09b345d64649b7dc249396649e7e75c168e2cceb1c7059c8989a271c0c9f847a95a3058e87142c9b1671972847c754d9069d216698d3419197d842c64a19fd4e1fdc653c7da073f10a276072f06f0b2329fe960fe859fc7d367b10a31c2769e8f8590347c1d4e68f4d897a6c7bb8c1a47726e971f3fa948ba167b87d0e630a555e136fb9f8288de4aa6e3e4641d69642a6e5eb324685842a069b9788329ca592a565355050a770e652941408309fc9a9bd2a1fd0a9b8fbae0325))
(br 119
(k 9 14 0x4b495c2448c344b4df011ee4bc43c2c539ee5a4052b8ac4496a128a9394450d3ec23dee3b9154b657093a82fc24919d70d11e43c552245c213158b91b14a42c24ee7bcbc295154790a439a6021a32312d4062e68a13150f71a31b80a12a58eaac2673514b2d8c845d3b3511f52a461a31f75cb60226653c8c29e9e4da4e7b86842c8c93a664ce027b202a58e8751fc4057511f633799c85a1a42cfe798a88bc343a9c7151ff2b1234c4ea3fe2a528e316691d454142c743acea1a32d4f459d052a0a69fc8f68cb54a48d0d14a59c750a2b24be9b33344a6c5d418ac06363ac21e2e475a30b24628295968eb9ac044d4de2154e4648f8bc36720b2851d48e92a4e43ec768b230fb45d2229c6f8eacc3ea2e2154eeb0a78ea571588bc414b2d7f8651d49ccd62210a91075a166b2b849074ac8b895689177fce62a41d2f44424c673792f2c62f39869171f48ba54851239688bce62a4cd179a9a48893353ca7b46464d5158b9ee0245d0920223e0ed10919f62a1f4ca3dd075292745c88bdc84a83074297c2027bc8c49d0e8b87f7bacd0a10b0952d44809e223278c3501998a545480acd078b91120f19849d63ad3)
(br 125
(k 9 14 0x3c4ce72a94728e552bdc1ef0d9582cdef2d29678cd60245d014249f9ef1972abc3dc858688580842c85092625990b1972a9c9593f8085f385ca26e3e070b9434c04bf3f2031f06f8088759a9c95a0234d1926c7359a3dee51c4167f2b23e9fc043d93f47e464662ae5639153dc4a88cacd233ab844d9a61ee9570c04a58e68ab955f251fe38d8e415ee31c2f966f71157f88cac47b63a0eaa26e3c5158babc4cd3f20e3297a9c91a2a22b1f3db1e5622aff31c9798659bde03111fe20a5f20a6f6391e29c206758ca4a4a52570a3e8e10a5f1bc2f92737885495c2a720a5492570a3e564841bd1fa0c648aa4248616ff0be7f88121536549174ec2e9ef412772f8c87f9e49fa5f1970a9c09b20e434b2789b4ecff8a9154851942b1c28b1fa0a1216297a17610ea3cd3482a16424c62a45d4128296c2c25ad33de9f2f8c869cbd0b21697a7ee192a3dcb07)
(k 9 15 0xa54550741c644560222f1583b4c31e7e29dfe14a22f398abfd5618f170df0708bd0e72528a1a9e0eff82b8c415fe4142acd38babc8291f45da6c71398a91b26f2f55845cc39cc55a6ff80850d532b8d285a3c4751f0311f0a91fcd28fa78a908fa7c64de202a91168b94f437fc144c54f8f85f1be7e22c28325a7c2d1e2731d12f70c5423e3a96a424b51d484fb4f0be48531438ff1714b97c25fed383b944060a1231f12b8bc341ec68c2c4e9223ed063f0169849e566f1fe832228da87011ca1fc50cd2ff418b32730d37c1d4eeb222758b3688b37188e9ca47a142f91d3fc9e0e4049b4ac88c7c5393614f2b26e1aeb0e547501028d4d1f398c92b2831d0be91938e540491101244bf1f141474a28f54c1cde3ac8fa94549c2424858ca3ce35582730161c7c4e63eeb20a50c37c7c8fbae0286a6c82a3c929258283f90e8549c2c64a2c4878b9a33986892a3a8512570ce602b309529e9129e1d68a9fa149fa0286901a1a1cbe4e49fa3f0111f91c752b3792b4950540452a4b1d053928956891d4350530ce43a9058083ec65055063a853f88b2172534424a84c6448d063a404914760a8520a92aa51f0769bdc2564151d8fc2d5e7b858bac414fa4e8a7a4e345d68342c5c1f43b94eeba79273ada25351112b5391d599bcab0959589159b4e2eaf0f225ec385841b84d310719083389a72b8bb1c2165f4882fa163af786842c59b4d5f1708f52966f70c34151d478a775a2aff14e21469abe2e47d176388fc8dee08f2889aa3cd2a53adff3912a639ee23aa51d755455358f852bdc52b1d361ee55a9515478919948553cbe02405054541231568882acd158fabc1be2e45480a965e4c5158fb1c8287f8e821e231d1370559bddc6f1))))
(br 131
(br 71
(k 9 12 0x4062ad30851532587bec5391587843cdf1508ea95662967524446a153709345a6ef09298c8353986464ef30e1e11d68a74a921292a6c0a29b464cec321a8ea02a78189d2142760a2146f9289112280a16129b0ea829054294a21e9cc148290392c053ac369b9c2154e4d884a34b3878a1a232d25687c94539664dc35f618c8794342ca92c8572348cc74ce93216b38289321c475274f0a7cbe1222cd1829418ea941f48b1174f8291d53e4aa911d2469e43acc889111d4858688194a42c2440cea8b8e88b3ee0a0d341256444e13acbc23285809c21b485a0c764a9b69bdc496068e88b8288cc0df623a54a3303738506330f1197da4af75990f14e85937050a78c93685bed8e214415169d116232a0c76069b21e4588cc754181aa57e31c5050545882a83217d91d5064a9d0877d8fb7faa43ee5a425258e838ce490bee0a2043d8ae6d24a691524893a6fa0a6da6e5)
(br 66
(k 9 15 0xfb0a52fb4c2991d294bf0521a2fbbc43da6419051cad33ed3a3848cb94394bed3528d33dc829a6e521e82b8d26c708ea1ef710f7ba4d8e11a1bc2c97e0a43dcea943b0c39ceb418fb1a6ef22a90a12a0921495f6e54993f46cd3394759c272a0c23a65708708e1a090c404e1504c71f72a2d5220c86bbc80a0a2c4aca52d18690d45bac90a02424fb589270638fa0e82e54eafc73941385116987bc15861d6bf1d6e7222a0b4e122347b99ed3141415d64651d505cabf0a0c75ce4ace7282e55fc247bb0e8639c2074172afc2968273b4c38ce56391a3dce533da63ac8e84760663a0b957e8b1033957e282a5698d373c244148eb4dee73b0e3e0ef3de3218675c1652d310575afc75a1e3dd8618c9184a343ae12425a6e786832a8286c3ce52564461e28232c851972b1c46925444a2ca5a6cf21e48470c64496074172afdf69b0f22828ec3da621c611f452c24d13f821e0a791364151d202a0c950ed36785051d4392910143e83151371d3fb4dde464ef136858deeb09b8790e274ded373acc82850e2a86a0aeb5f875afcfb39c3fcbf1667f7587f7bc145f886a8627e6f59bae0a3ddf6679583bcf786c64465ef051debf206e78e88ab84fb03fc3606e70e15048d8a8e12361a11b0d73888c354382bad06464495d6bf0fa6388d8d841d0dd67bc144fe869292575b9e02232485014187147cb3379432ce8305242a09c238447632a0c0e3e116812427b1414660693a1afca18b321290d0dd623b4381b9c25f27a0897c9e421c4811ef418c91970bedcaa7)
(k 9 14 0x14a8ac3c1d61a1fe2a15c2549b8a9fd66d320669887c15521237290d2730561872a067f8486124280a764ad34d89b13ad359b9c21a9b1154aacda6cf09b41869a6dca3948792372a6df6c708b758879a6ef498fb115254a0a46e5848e5929fc44475d3612618c734df6914d88abbce71861f448a2e8234c8b929251228b82bac494fb4d8eb44d16e554afc1fe0a2a4cd454bf779f638c548ff0373845c552521a80b9c26c7f86a8705758bf1c2fb0fee71272e8bf2ce730572a9c4e846a5a9d0e7619f69b8683dcfb49aa4548fb708fb8ca9c3a8da34c7a444ca0f787c465a8ca6c1d5a6759f67390f3dcfb88a764a2fcc7098a2d7ea924a11ac77da6c385063bc23506eb5f9f6a78a8739f6bf1ee5fa2c759ee7da4c639865f87f59a7438c8eb4dee1a6f739e4a0a969b9c878def76192b1ee917da6c152837389da4f2b2431d7b8b350c549432ccff2b0fe45ce5d6a782882a743ca4a4588b7d8466e2466c20a31d98a2d524c5214947da4c82a2d3abf13ab31a623b1f5f8e72fe4a2430508b5f9234ed8f197da6c45896c858e7591d81897c85f63ad0373939287218293111d81c7cb313b4bd16fb8ca9dca71)))
(br 136
(br 71
(k 9 15 0x10f10b554b6ae8b45ca714e69c54126399672d57896bfda68181568540cae3d987351365495f2587bec87a2e4cd17678b30c745a0631e2ecf8691718e6d22eb38988592699c3c29a47ebb0f9a84a8ea85b1c639c236cd6ab3f2cc34cc7aa8d395b3c1373747d2baac55f6f110309ba09a27db4eaa09b8eb4c53d63809414663aab928af15b86aac4dc34eb70d55a142b640d195067eab34e021f699aacd387c945590f468912ac80a367f054484dbc44da02d30d396a0a80bed9e23a4661e791090ea42bed36708a70cd4890afb8caac8292f4750a1a32f42d1d3ab4d66f70b3226598cea7788a745d562124051d68aac52ca91ccb396bec3ecea59bc42c7172023ab4556256891cdf71557842a248b9f6cf1e223a8555acdee4d51526a5587dabe2a930858e898bed090ff179a8fb45e2ab3878678f6910f148cd4449095051d6792f47566850cf19eb3969ee33cb384889475a27510e136fb0851d5361e556d19bc55a6ef)
(br 61
(k 9 13 0x414ff1b40c186a926e1ec722e45d1646d4ebf101549a622e2250ea926e1e67892c7c80c5c92a6a4d449c95530f5793f27e67c0c80abd4e2fd1f1524dc3d8efb093c14d34d89b20a878a2c7da67725641627175790103c93acf4191786a03055388284dcbc9580d5d271278283fc7e02a75fbac1a7175993624c9b7d8435138b90d93a4c47c554eb0f45d16a90fbaba4e9b5f893c342463e1227d93c4c12646caca2a461b1725e43d0e4ad0f8bbed5e117579370d24630d524db8c919524a891891a7cfc4fe9f0f4dbed8e4343ed8e578fe13570bec42c34cf2b08586c7423f0d7590d3ed1f63a0d4ef11f66987f22a9110f7daa57e43d2721243da27db4d363ec84a2e1e50f0f2127d8a2c5d3ad35989124c49b440b232a1e5afb0f1a79f69c893afcd31a3238ed147d887a1c879394050f4e8f148c5ca60ea930879cdf61d5a69d68cd46985f8f31749845d2645cfb91afd2243d090fb172b6a2bed1b15578f12fd2b2467195e2fcf18dc7442a2a2157e4d5155788a90abf75c054eef)
(k 9 16 0x11d45438e3aab044b8cfb558ab34c2fc8c23e97b45a67f4d89b1e48ea1ed3212ab10d6189b699567f59bdc5052f235a2454eb21d093ec43cd38a9d66f5587d1a687c2443d631723a8759bbc3ed523bd362869327e698fb40516a91de7da6c7788e8fbaa8e13fe02871f63fe028b5488ea1c8b8ceff49d5624e69bbd36438a9150674595580b8c4d90f8bbec4d956ef4491f11a8b2ac47c80a1a2363e8b4e9562825063e6315d3647d4111a8b2acef57061c353a5592f5048d4dc9dd6bf1164993a44cbf186e310efb5491938c48d3f435a6f70ea43586f124a9188b4fcd38a87544bed36c708b0f13ed1649c8bbc5069d10b7d916a95f8ef06797bec34dde4ad2f7daa5261a6f722e45dde24df6f1598849d6bf1ee77b4ca28f797bec107454bdf6f14db3c778ab7b8f77885fa46ef3dc3ddde2ce2671bc42468d779e23ed8e3c482a468d11abf75cacb23dd190b3789fee317e78bbc17f0575855bac75965e30d0a6c34e3789f6455de1ff053c4bf75cac2ac55c65ee19f0d38de216671bc4bf48ddf1d3387ba0640c1be4aaabde5efb206758cebf2068d84beab234fc77acdee1ee77d05d6ab07bd56461c691bbce18a88d8cebf1337fc148f91577c8dd68d808455fee33ec8a96667bc44957e22f058995548c3fd1b0522ef18688a9fe8d80bad06a7)))
(br 141
(br 71
(k 9 14 0x1195f88b2fc99b4cc320aa77f863a0c2a4e17faacd313a1ed52bf80b948485f9866890d3954f3181854d0430cfe698e6d182b9c435ce494e54355615295aad4a06f54c159e464d112242da305232ab59bdc8a8b314b2d10a34d4b1d14a59c1429dff158989899e33d2a33c53986ff52cb45595e42cd35f99e528a7156bf294b322e53b3d0b1d22e538c35291742cd35988b67c14232a730dfe17e95aa4b0d0e2f15808ab22ea70a197f17579054554e7b11d7b830cfe70cac3fd3e2eb316207f5fc5d3a53b3e1a04ae6b17262e75794e7b14f1523a2141fe77358688522d4ecf22a2460a186a742acc968ffa191d1ff43958b38fa161ee42d363243c8fbfe6a186e769a95a2f1069aac42ace0243c5796669c04fa43cf139c8a90ad31e219d0f405666f9986712a739e28aabc78acc404a54552659aae2e12a59c3c43a2eab10f11557c069a5990ed323a55b9e120858eaac86b9c429fe958854ae3af10ff8a8a51668578957015392d15e5594b1d13587a3b090ab2963b010ff5395e3fc3aabd5669c55a2ef)
(k 9 13 0x202869154050d78bbc38dcec320214ae539e2614af74045494b0571b1c898a69d71f7b8eb047e127775c4dce404295158088986c5c1ce6b3f9152950e50d1f3bc25deab086bad063953f1e277c552621a11668c35e2cf0ea4251a434de0eb0b21a80a3516eb4e8809fe6731c82b9c20317494d63ea1c759137893f22a3969a92c7c4ecce43d56028b5483960624b5580cfc7291778917425df151017290d779ce8907f82905aa9de80a3e267532c48d39e1aeb55afc30cd11a2652acfe0ce45e0268bc59e2028499cd322e45da645de27f0a57890f404a569886a03171418ec25568777acc84a1a17eeb38e0a0fe71c14758ff0d788a1aa2f10cf78c341fde2e31ee5f90d919ce3dde2ef8e886a0aeb2323ae0af710d9197eef2568c84e526ff7783dd865fc15c619e77d8c678f64acd159c9cc31a233656eb86bc4ce20a4fc8cbfe06e7141236124360aeb23a28693c4ce38291314a8ac65fe53c4d5d6bf26b1f86bc5062fce70b3619ce40c14e30bf39e067bc65ca2fd053c47b8aa9bdd67187b0f6e31558286947e82eb5f9410f667c742268ba0c55e2a918e8f8e5979ee454f77fc647fa4697a821bc4996e3a24d7e1518ec8c75a76b32829355bbc9ba7aa6a4675891c76863ae1a1ec335df2333c91baeaa2be7b99e4f5feeb8291323e7fbacb3bbc3beaae38aa3602a7))
(k 9 13 0x282ac9c2d331cbf0c35fc5c558c742da61ec29d4d170e6709532f30d7f0f1566992f23e44a1c225319aa5f370a0a74fe54c5d7f03266345a613ab31365288559b461e16699abc8588594e8647d8699b1c2ce1613ac33f8b30fec34dc3c4e8a792ad157852cda42a6c618512cda29d8f842d3c26d135b4c44eace1ed3808bf31ca705163a6c34da21fc55a6e02a5136848a5699ca43ce53ccc606e714b4ce561374b4ce0251d2b2125793a42537016388c9364ec0606152d307580abc4295257c3dc218e69a15032a452d033688bafc4db1e2a2bd677b09b988c745e2a39d66731a685869212989466a40d3743d2f45eb28911757836a6cab2bca987b85cafb08ca16b319e6f828859c28925ea096238895c261670acc44901679bdf61caa72069b13639a9482884bec84b46165850914f2da16320daaf1cd36b37388cc0c22cc62bd364755209eaf2a52650606890852a4fb4988c9370181a9440482a82fb4d88ea1497a8a66bee3270acd5614d2cccf90c344db8441512145055289d4141d54b0959b44828b34ee8229a37a6cab2cdce26c54aaccf13ab38ec05a6f7)))))))))
(br 102
(br 130
(br 91
(br 115
(k 7 11 0x11b4952b435131e240c1f53a54c3e26149a1c951f0a38f8f726c99a7ca392d6c3dd1b9587f1cca38fd35a28908f21e9b929035387f0ea29d4f07927ccd228f09d9289b276830f89bac23c9f688152d1b19cc68c4e1e13b25226a77593f23a48a9c75a369fc949689f8d8839fb454707)
(br 117
(k 8 12 0x92bd495c0429e7e27e6f2ad9f13079d3c405673f37c1c8984050f92a6ca73c887c050712253891549014ec4cde7b091548a727447922a92e891228878b337a6cab408f30b322a4455a05ea256549148793744cde2cd4355a06034120e599070fe37acd3a20248c1d46092c050222cea790818088b3a9226f4dc2c2333348d0f24a444f753c344585d53840accf392c1cf21114652559c9c5989b2ce1a1670d87d3c29d662534f1673fb8c1cde9f13347891a6e8b4d933096d3d9f2353917206a77a853d0cf383935445410fe8b022e7301444d64051147aa4ab26c446564884de364fe72cf80a9e268d)
(br 120
(k 8 12 0x42c68d04a327247d1340682a712568a7c9108bce6022027b27e4a23691a273913f257a867a1e7b1129f86a7447d4627e3c9bca34484fa3c3d556b348843d1310f3facc8f9294c14679d6e3e1ee264350113e80bd5666f4e88f9273dd3747d3e8911e4d52d11f5190f47d574159a45a25d1433d50d91a2627e3e22421a9b85b3c7ba783dc051324667c366647c3dc4e2e0898e935536163da6c7aa1a13645906899ba3e9f689d4196539a32326717b39333cd1e1a291bdc5348553c5e8642d1b45d031a32322e68d0dea0fe39b444b6027a96168c8c4595e7ab3e3e14e68a248b94e68c8e268d)
(k 9 15 0x811d493a728da4442e5a42e7e5153f14659c2e370124659829e8b1b1a3271673f83a7c9393f83a061470719f033d8c719f03a081d67e8b13f45aa459a0e505098f9093467ea38585197492a061ccba81212689d53e8314167aac8ba0e33d1f41d0645d07a190927f1709f8db464627eaf31cb0a8268c9c83c6e264fc91c7ccf81a344042fb453e1069f17e3e49499a4b012562891146b4536202535a28d1395360213701035d34f2d14f9454e434a086b24b234fb445050d05d8e93f019991f919bc6888b40941345521754e405413453e8328228253d3453ce60206f19c731769b4168a35122868f2864ae022233350e1a9b6788f1f44fb442748fa6c9f928aec7d4e07d39a7da32313e3445346d0c9290b1a28d5481ce56d14f8791f51d1a28d53a0e0e445015043aa3c8484521f0b68a6c809018ea9c91a12282809754e2227523293975a29f03f9f42e8fe5052b39b453e27c346825d53a0c4094129d22ab59bdc808a988907908ab6883e9669123cba0de9d08322e26a9112d115e5190f1a2f728d665d1468a84dbdc8fa8d662a4a3454154834db3c51accae810a927480a6d9e22668c3c4dbdca3599168220440c7c11259a06831315292c1c2f9124cc40cfe4a20cab4588f966c4cfc44cccdf0106722cab2a4ea28cbad18e85d0e61ccba8107322da2752026888b839f487a4e5063e4cc4d91259bde020e67d22a8b8392b0ea2ea2447e1e4ac2ec95eeb31ef07689e4878f71ef5b68a0249dea3dc8a8d191d163e43d274fd5b47c6887d92bde0e6f4f87d2068b1414490967c4c49d1fa08cf84bd45791611f1b2bd9e33d237bc040a73f45c1c5153e47cbe10f39a6ca94488b3dc879ee9f83b451af3))))
(br 121
(k 9 15 0x3ad56ff3dc4eb3c8e9133ed9e2ae3e7babc28c714387b2250f47d5e44cfb54d41678a319e9d2858e4fcd41ecf50e2897d9ee28e0e32ca10871edf6a363887226931ea24c339ed669d678b311250502fb1ea7da8443a741f47189849437956719fc842286740d05f6935783cc944e502a0a42f503ec856a92c1c167254092544b453f2711d5048f7b83456a792447b8e645a0419e3e27e8b839ee754f844cfb939ee9323a4f95675266879ee1846f0f6fb93a055e24680a2692bac9ba1e7b9cc3a902af0fb41ca610285a2a2d9e9b05a93d663d50738cab7f8ab10307156f7478498f727196283277d8103417d9eb27599bc3da84ab579151f647c1c659c68388f7d9ed8e43caf12792a4c9b18e8f10e408f644d1f4dcdf011ee4d8f747917070875788f63bed9e2249398f250897f99e1072b6388f7bc048f8c747e665aa4af518e7b9565090f3dd6ae3125878897bb443a8fa2527da787d0a322e7e6911e6f0ba3ea864a284929f4409213e9433f5a839a7f0f49c41bdda3074faa4558719f6ab7f9032acbb3dd0747901345153ad0f22a1767d10f3385d24e675db45131f23e224d18094134484a92516232371bdc4585dce45dc445dc856a24ea2c445d8e606a6945c85a3074f9151524fb8cf53ec459f70763893bd501292a2c7c93bec809277d9ec43dc624e6f89a3e127277d8fb3dcfc898f7719115263e2425bec3277dc8c50626504b0c85110b5559c63e8089b21cff31ca0871206c3277dc555e47c47e827d23e8b04596b37909218fbd49b8a193857d04fa5a850cd613131165ac1c14c574cd3628490aa58e21cc757bed9e8d)
(br 101
(k 8 12 0x4cd414690b26d4f4fc3c27c9b286468a8a18bb1c9c8929e446a76d14fc1c41d460fb1541c54c3c8ac0d3e2428d07d4f828d051b1557bfc11b2b11b0111a344ea4fc9d5e3ed176392711ba6a25fe136c70b39292768a7e0ef508d2d891a34ce42c8d4e89d24a939e459b44fe2cc344ea3453f2709287d68a7e4659c3d5e49c578d14fa25fe27c9b08d5088d4d83ea4a794fc8d8ef115e11ad12053611aaf0d146a3d520de235c69b83847aac21e204d195d3c41abf273fa4c4048350a1d66f7)
(br 131
(k 9 15 0x121216bb0a73dc9c54891a3288bed36f71768d87f2a4bb7f8b30fe50ce23ecea1c4d28594342e02a310b51aedea50c5a9522168550acc2333f388d2434a14063aa77b842e5a46c1fe8685c863a1232d1427dcfc5a8a953c6e72a309fc647f51aedce87202478215eecf092a15ee7f598e75d81bd1eb3548e31427190b7db1c8f1fe8f91e4e53f4b4fe0df392236d54853cd13ee7e8713f9c9bc3ee7e7f85b9d463acf706f518cf3ace73dca61bc85a84e72141eca32c966653fc9425ae75192b13f85ce58e0fe42c2deefb4da049c88550841bed1e19e3f91f175d87bb3cb512b4e58efb4d90122623e3693ce449ea63ee472139c9c88ca848fb8a226888f80bdc479014662627295c448aa361ee5b012731908f39cf721a1bac8d9438e842c6cf780889cfcff5db8d4e8d14f464a98da1e53d259f9fe48d4331c68a4292cfc459a24e4aa50ca154c6c2857607f40ad65248d4390c9dea24a1430b5a94e837582a5d68327e2a636e30b55d9d74373820cfa0fa83348baa90757b88314eb375c645387368a351e344a7a326f242b50d240885a064a1294b6163f975a234468c2ca9378772163facd6af516194875204690fe8cd751692846527ad8fe4a6174f10b1fd032537850d524e616815abac9681be173f90919928909f4858ee815a8439133f07d859532d1531b68b9d469f)
(br 81
(k 8 12 0x10d405e2405ea7d93f19c91499230d2f58fa9c48c80ace2e20459c9c20603177a9c608193ce49088bc2d02889d5017dabc919ea11b2ab0b37cfd15719150a28115e1be7e7b7db1c29dea4cdf64cd3f71820e42fb1ea719197dd351222e5ad0c54902fb09fa1c462a29c53c4453c05d6ff21a4cd1b09b92cfdc62333912149527123199ccfdf61064fd0c8f13f1f2730d13f8d919494fa45c9fc6c33976216d14fc968627d3f8fb8c50493a441d67f211259fa0672fb448a1a3ca726dd6e7)
(k 9 15 0xbb0ce5d95e931ee9f0f18ba1e27caf739ec8ba1e1a3197bacc3fa062ac9ac0de227deecf15633cf6738a94fbac29caf27d1245d0f101548a968bdd664d4a91ce87a868c952ab27dd62ad192a59e69206879d621eeb39d362bc7f40ce7af8af0ab45b3ceb041ace824fbdce7a1a042858e6790b4647bb3d660f7598eecf5587b39c75875bfcf673c6468a321eeb33accf389a47f8809667e1ea8097e46405d612175c059e8d538cf1fe679ec419a47a9d6ab39c679a227e7b2cdea2ac9f758eb73cd4738cf2cc539eeeb80855b9da227c599d6697aaa414eff3d96629c2ea6ecf758679a454a7dee09f53badcf190739437ba7c5da9da2344a77a90139c2bdfef53d94344c53b4419d4e5d95e2bcc73dbd67e8a8a1bdd9e33c39e262a602a775a351f1b080a354e26c4050d4991aa7758eb102348935389b43bdd6650459a74a72829b6780d24fd0c2acba3a93f197bacc20241d0c4fc65eecf143053a1a32a77f899c6446907437b88ca9c13f338ca86f71571712b53b9e1a2348bb3c24c8d53b9e26eb47853c5c5395f130ff49d3e13f2b13b1324e9b678cf12b6792b107437fc341072b27296d0d337fc054eeb0469fc516034f5389f878a77fb8c0faaf958538751f53f2b1774371895abd337d849a32a1cac4cd5efb9f8a1a7c9b29d1375b9cf711))))))
(br 136
(br 125
(br 121
(k 7 9 0x8d8aaaca320e8f09322d5222d36cf08f5491a234b133d3615246aac9b3388d1a2a314167a6d0edf21e24d9e26c4da363e2354f1942a48d8fb8d0e4ae2eaf04eb3e6a5046554823e8a9d2a407b9fd14ca71abd1ac7)
(br 135
(k 7 11 0x29e753da6ca98d31907b3a90e37d9f0b0f683a34498df4dad45790e558874e8af4982cd5658c651e282872ac39b3ca08ab58d35372515657a165482551a21c67b190b54e5adf4dc54558e3578234958aaacb36f89d2549326c21d36df6782a6668f12a40c9546a6d8f35)
(k 9 15 0x4c439cc73acb41ed8e27ea32470314647ccdce2ccab26dee48c5395255c65be26c7b1370b6784db1ca70ab232a791b7d1b4507f8b8e737d3627ec7266e713f99b7e3335137137316fc54156f74288722ae326a1ec874a8ab42c64d2254b5147430caa9408af09fa9e3247d3683b1c48d07a2bdc39a2691b7d1a33c0ca87839cea309d23e9b318e34399ec713a10f194a8872a44aa2a9b408c726c48e32a7246ab46b7c2352a2548520491a368af7419192543f952408f737d1b451be7398e679360e7ada3f3f1beb333e33352165891b154888116aa90b323dee13683db50b083196fa5473a8637c7ba366220e650f683a36da1cedf22e73abc68bde3345073c667e37d6667cd428d8e5789ba6c4db45bf151ee73823e324dbdd661ec8f4646f8f69b67821dcea31ce9b83c34eb39058a9d4629c4a9264791b171023d91a6712324d3310b96a66267314fd26753db9d5e2045191eb108f4a8ff4c66a8aa358e20c4e92a578599e51e106c74d9d42a56657885c1cc75187f2be67b1ce74da0429c9b3c839cfe9b32ac42149153899cc5ceab0a7a6a4683933136c729e6a05755db46394f5f8aa35bf2b206147157f87b6384dc8c8cacc48d2f4db3c4d88cc94da26c2e8eb19598a926c97c659e8f11959b2dee166a90b37b93f4558e9b119579191955253889b1c97bdc639ee754db3c28e164548f9d5361253dcfccf8ca1c4be320759bd1525548f71ee754daac5388729e8a13953cac4394e9b8aa35bf01)))
(br 120
(k 8 13 0x4acd53d0959ec8c4a8955aacc43d663fcf7458af3dcb35ac6431c59bdc4eadde6274951f61f2505aa9cc72de7a2de4a2bc8ba9cb73d847d16b729cc711a4e9364aabe461e6b775879a2eaf2dd671321e28b1910a2352b3d28725918a71261e7253e92aaf24a0fe692c50af759b8c26d4626d8e13a4d9ed5e214459d56e26cc749d1f16ae74f855a152b27c42ac54e13eaf16e53c7c2c4af959225dc5c48842a9cb58e93ef75984acb18ba9c2462eb724a2ae2e26c9f5a91753b9dd623e830834e92a4facc8193750dee162bb8ba3c428858e93ea707322cea9b0fa53842aae2e126855acad9f0d)
(br 115
(k 8 14 0x49427cfa26dbe2324d9e54e5a88d1d50f688df1571d89826cea29d1a4f9edc7311365385aa6c4d9458ca9e1b2306fa9caf95853cad4371821632a79fbfc14f23a289b8786fc8d3e143478df4d9d61a29dc6f713627d4e8f88309320e6aa7958df898a70ea22ea742ce453a3e9f2ec344df4f88553cac539364ad0b26d3eb586bac4fd0e4688f4192220c912c48d6f88d7592529c9294eeb5b8849199294e0ff435ac0c9296a1ccd12d4eaeb1524d8929453a90d062d54e4ac9ea63233f858e7e8348e16df4f8968775a9d42565a5a93d16b450ea45ca748cb5d7631be42a8a27a1de1a815ace41028732919428875a88cb7cb53ac75460969f50e5aa8c84a4a42c8d5aa7c4f8a1ad48546a9d7707)
(br 121
(k 8 13 0x31c41e8a8a93a1bca2c7d36b737c47d9628b1f4d9273ddc6af12a38d0720e19e3ed1a291f8aa7c26cb73284dc945b89b7bb4454936e3a081be9b2de3e83c544d881136d15bc942563e71cd4f226c7d0eb9ab449a89f262af8ab8c4aa2b0746c3c1bf1d0d154a7cea0a926e46af1524db7cb2891c05133463ab7328711be25437e6e754f925344df58a6c3488aa04689d63ab73c91737cd11a331135688d171c3c47d6e4248b5793e28ab7689bf234689527c24a817b82cdef012c5be9b032c951540aa42bcf744c4791357c5ca645875a7da222b0113568c7dbe8d10a1152cccb1d4088ac051326ad146ade82ab0b37b89526d5e2cd1f23e5193659b7c5992795833936eb2ce3e9f68824e9359a46af1614dd26cf898a326ccf041d0c5868a7d4f51a115b085d929f5524da7e0eb5)
(k 9 14 0x10383a348aaac1e64a29a3ac1d966395f0f2328389f09f9b94127e3e13e4ab448d65aae2aff0b5868bb89853c5ccf13edf8ca1e08f5593e2d441cd54f190855384fc65560ea28cab25a753ba7c4193ea75ac35fe0df4f89292a3aa7c4db3e1e3fd56771fe8f99e37d1a2348c91a8555a9c4d9be136215672f37d5624a9b0798aa4ab387ade0210aa709d9f64a4a87b514ea9f12a2ec3aa7c2ee2ea7a2a34519362ec835385d234750758c92f4fe16469372d0a23a9465353b1e43ea1a756fd2d3eb50b1598df079235bf154943dad53e4956f0f83bac4990d5889b1d453936850eb0d09f3ab468a23aa72a4b108f36822adcfa9f928b327c27dbe754a868a6ca715e37d3e9506fa6c68a7ca7838a70ea9f75d1429d0937e0e29c9f688b780c8d1a26c32e5a4650732d1a9513f8c8cb23cb7a089327d0b26c2cd3e2c536b73cc961e11a54b7c5b9316fa6c4fceb42a9c7596e6fc7c26c4ac667e504a7ac7199288ca14952828cc95d667a3c9290a5b8855384ac643aa6dbeb30b333d360df4db3c37d2ab39689105d539be4cd4575a146f8d24fa56330d24a1946f9d46fa5566cb24646566e3559312cc4dc1c32d264dd370d20e24d970f09b59854d8d2726cb383a7d6af7)))))
(br 88
(br 122
(k 9 14 0x42434445c256e9b2122c879c2536af0dfaaa3ea71166f8cb2dc8f37ca6a46a7958cb2dc9a94edf4897633d091ef4d1fe7bb2c4d4c78494d53c6c7b91e2cd0b2541c648b8a320e8f929296f87bb3c63c6c2345d9683fb3e4707418cf37c46473478816f9753e33c59a471b0ba469294942351f179b87f27e47075d9251258399f21116137095793f2379a8412784bcd5e7b884a349132c81a9dbe046b2e2e49de6af11f50d46798d165bfc4d91e26d024889b23cea4acf346b7e2a29c47996f707924a8111e751e68584b7d663dc9b8674d94edf759033dc27c42cae127f851e328f29e06df67aac919d64cc578eb5351f171355350aa78d89a90a4fd2da6a2c42a9c53523175b91342d4d1df231eeb3658cf2ed1392bc437d560fedf4d89b26a8d1156faad1e45c29b171d55e5398ea311e5398e285470737e5633c7b98ecb18e1ee96d654d3f88f33ca7a3c1d061ee63b2c22a2adf1966fcd463a2e1760e1eedf8c8cb37e2b4d48857c9c6798f0920e679175788d41ccf63c84839be6781e48149c9d5e63c55e6fb)
(k 9 15 0xea1e643ddf1d388f33bcfba6d54779e621e5dc1dce4650738c284da2cc9387bbe3a850e37384fa842267b5b9be24d962dc1fd3edf32d670f13e5189f5bb9dde32c2cc2faaca32568f26ceadf7dcd448c32d074d0559b6331d2468eb8c879a3297b851dce67851a6ce3a6a6a837d85799e9b2dc49956475365bc3c8398efb79c9439d6e1e5963dc41cb7759df0f1467baac83bec3ad46345233ad6e16e2dcbb106a396d960ee73a8fb2aca10a183b9e4a0ab7bacc7db3ceb10f3bd66679d62ccb7106a7839e41294188f55bdd66839072373575c64779d612983bdc83bad063ac83bbd76a142c34b2a3a44cfb474baa730d3a88cc0c485de08b90bbd6e0f67565c2c1231722d6e65c368a2cc7599eff1d70d12221a7dc8c45ddeeb3aa8c4883ad5543458b38788b9d426ceb3ace61ab70c7859fe18f33878ff4588cbbcaf1223ab1df6cb9a8ff43c5bbcc81d1443dde7d9033ed0f71cd4879f621f3329d1718efb9ac64778a7718b38c8b338c7fa1eef908ab236a736c747398e1174f45d6e45d4e32c7794f1b22eb75987394f1b14eb7758a714eb767c350a29c53a2c40d969f0f76596e9b10f9a8b738cfb8b8af31de60fa799c67dc3e9a7b14e578a728c9f8c8fb21e63b2cfe1b473a753623a79a1e9b214659369d5bc8c28e2e45d6e0fecb3cc45d3ab78785b91f1715186c75eeb309aa3cb7428833cdf6cf92bc45b90f6f90d465fe5346fc3e0e4d54d48c08d57cccb324d968382cd36796fc3dde24a0f2df89a0e22e6fd6c99a2e2669b6f9e5df0f15e2be26ab79848b2c4688d9a8468473ca6e1e4853523ca309c91e6a9b3a879246a6875236728b48b7c8399e1264dc9d5e63bcdf715))
(br 142
(br 120
(k 8 15 0x1fcb74f8458b768a8cca29c21a3d43a8d6a890ca0b2b719e33d6e4592a740deb7598b33bd9e1175bacd4627e3dd66b70ca87086c0d6e2025961aaac6ddecf5388f08ca3deeb316e117a196e8f86b3d56851e6464d165a7a45ccf13657b2cf33289b2ac80891c0636a709b13750e36a780b3d0a1139ebcc3dd5621e89cf55ecb5aa349aa1a2ad0a465010efa699f551965b91b67c34de04e947435bbbc32e3f0323228ddeff15e639435bc4c486aa1eccf42c04448f667c351643423e1acf1e647abc798915b99eab2624c61aa38b8519e665d54519970d5a8e74d4aabbc5590f4fbcc21e9b778ff1394e8cf0f4f84da255ecb08197c8f4885561e6722d365550f07320e37014353e57adda275)
(k 9 14 0x115075a688d8ab2c27a9f5ac1c2ad4611557bfcc7658232a72050aa183c041568112559a859623229d6b512860e2850f01556facd56913ac6429c9f26e0e26dbe28596b58686f9d41be8323cb355c94494cf2cd2342d4426d0a26c4dacd56b70df3a8468df559b50a156852a64b1980bdc4294d5ba0e1313aa6c4c4ea9f6f933202f71eecb202df41c1a3554544d8f746d4e8580c8c27f558d9be83a2b0f468650cb246a72ee02246a32cc83aed0285509554c4ff09b46b2c4db7c879a298c1c838aaa05462aa4995551a0597091264f86fa6c177319ba46a33a8abacd2313e51c1d030d5abbc22649dc74155848a3411aef98ccc13146abddf1703ca7ddedf8782bd3f87bbc87c1c57a267185793e51a05df415a887a56d113e918a12351711aff24659bdd564961ee31464f8a150e4626ca12de1f07042d550204fad535b7ab74913e3451b3d87bbe1215e7b96f5545433d36850aabbc67a350a2bc6526e4aa10af37e863dd360ea2e8af37cf7929b46facd521224697c505ee26dbeb35baae02f324a8f844a8dc6112a314328ceab777840a145393e0753fd0c43bbd464dad5258385456a81a8c3aadc689be28d6b3114e77c8c5b810c3baed428142840a7c0434288738d0d0b3bd02a326d6a1be5aa7c819be9b0a2426320ef5450e7126d6aa33ac1e1ae7))
(br 70
(br 154
(k 9 14 0x6fbac45d5e26c9f5b96750dbe7fbbc5aa463bc5a9bf130715a9bf1f4c61ef3047aaccf31c4c4a238abde607124632b0aac24656a7159388a71479c99d229b6fbec5594e45c53bfc4f9563adfed14790f0d14f899c661eef5b8e3798b5345030b534632ff098abd6a4c5a30f6587f95e63c6457c3cf37dbc412639a7cbb33c5399e857784f9ce5361eef5b887bbc38942289a2fb6f850a4648d310a19eb3e1f1309587bbc48d0f4f95e4a84c64eaf55b8c6f99e07133d5c3387149c9d5e63bede70918e2733f3ad23539090a74263278cfceb478eb19f4145c91b443ae868d8cf48c29dd6ab9cc4d03247095b9133fc283197fa2c7fb4495c5c2a58e31d2757bed9622f231175798efb050d34c733df633e470979919232fb01d6273913653a449f2268fa0e320838ca26c72bc4888ca267b14506a77dcfc1224fc0e32eb0ab8b91784841cb626286ff2868f93fb0c0c2be73138c86393953c4c22d4222d3f48c6479a73217db3c538a750a3e1ac9d142af155b091f9ca9e261a23892b27d42a78490924217d42424e2af0e2284ac9c45141922a77dc8dbef5)
(k 9 15 0x1fe879e68519679d144acb46f8cf3bce379c24534cf092f3089cb59e1e6cfa6b7d2a21e2ae36eb25e0ee1b51eab29e36cf10f5b91b6789b29dee236a777c8d0a0b72be7ecb37cf30df156b775ce419f5f3bde60fb57a240a6699c8fb24b3dbe950ab7591b67a168b0111f818cf2ae260da68a1c41b3e1640455d0d4d8b880cfd133448ca0284d544b6168b8f784a2668d0c2bc55a02f740d023dd0368c7e4642c6395f1308f3ee7f1912280c5c40d6e779013ed5f2365833e7241c4c41a732119e75a2e4f809fa0df739a69b4a233c451139ca667b8de27c42a9e7e6d48c6410228aad0648d3f091568986d0ff3de9a958c847aae2f016f8eb45c55c7c9cc8c558cf31cbb5085594355594af9cc8415efb4489398efb9f86b3ed9e0e326cfb93abcdf33c37cd6b791c25e6f508bc05de404288809229b27c8fa9e4640d1345d56f521627c9ca4454c064645e1eef5b84fa450116e638ff4f95ef529a8bbbd9613653957011061453e1ad1f489852548baae02f52024d9015393eef1225789153821b2d3927248c8d56fb6f88f9de9f19e7783557a6c899de71aa438d3e1ea44bbce35789f26ca2b516116e6fa6caf8989f2bdc607319ec69f0e633a6c28abddf0f11737e024059627caf718b78984f86757ad45ba2c7ab7e3eab19e6393624edf5582250228d34778a1a1ece63a2f3957bede715))
(k 9 14 0x3449a85bbac6fa0eef868ef3cd170794fb7cd18ac3c4d9e63dd2641d0d3453eb5065b8dfe44de63dc26c9f79b8e121a24db7c599d6f78683de664be2e197233ac4e4f786acdbe911be5b9d62dcdf91b45eaab1a298a0e1a2b7047aac95a7c9b75b7c245464e53e5bc1e1ae70b52e90a44c7b9cf073bec238d133bc85aa85a85bbccf73be1e41dce859e8858b54fc8c85c3c91a1e5bbcc91a0ee7928a3092accb583bac49d6a2dc9b878ff09b92c3dc683bcc6fbbe2a494519564ad3e21536df08790adf24a9f5089f5ac1c55adc255966f89b43e4a5a8df2dd9e2ddd604dc95064fa1ea12d60ef708550bbc6fa4a09b42b7c7bc95d608340e4a9f10a9287f5aa8c3ae4a9b83b9e1a16707166a3246df14628c3daa43da6dbe8324641d1e535252466d1de5d6fa7c67925838cf2bc49e0e9f91bcc24e5199723578a323dfe23ccb7b99e2828f32c2462eb310d47d066583fa442ea7d67272a4819ee9b6f9650489765b2f10640d134894d79d056eab1263fd0751952254ab2bc9328e5633c51b7d06284932aca30b349abca97990b2cb0724e85851c2c599fc50aa60f4d107548a385c947994d8f90947c96c1cfe23e59a8e165d4fad5ea81))))))
(br 114
(br 112
(br 131
(br 95
(k 7 11 0x22e45c14414a13dad427b0520a8f5494e5d0b5505362d53e404a0c65255087d96a2c6829b0939fcb192a8423ce69fa69b449eba29c9f7584527e421d6a71fe3ae829f8a84fcf64fabb492565864eb6d042e8e33d829f4498fb49536494fb4f86d1f74d49492a15421d64bda68553c345464a4e51608b9ca82a1368a91169b0de458d3a8a82a1142285a6a74289b27ca906d3da856b1d)
(br 105
(k 9 13 0x11546c7d8fb210fb506429b25e1be9e465217d88523a6d4d88ed1c9295c2747da09217d82e8faa392c2d0e4650522c485152ccfb4110590a32fb5288ec944853afb23290a3a4664a429418a9f5268f1171f5464d88510a215424a9394ea2d621418aa728b5284e9bc8b21622b4111f1d79927485fe7d49b1c416a627492a4e8508a2e9f68213a3e92742d3c1f50b3f0fa8f8e8a6a7a4788b82d4ca6a7a86cbc22d6a27e47ce50b1d4093f0854fc8f3ed043c9032151e0de2fa167f1d49882d4c4651542d04285194790b2f52847ca18ea1a8558a9c414fa1f516434a1a1a8505e214fe7d5186d27a868858ec5c2147f8ca7a1fe4a8691f10a3fc0e3a7d5084c48f36a2c1742e90b5d8ca2a829f54a0698fa3c97a3a41442c76827d25ea1a4253c77919418fa2c40cfe1d67f3bc5d3a10327f1d438831fca9479254bd167d0a0c6515494fa5aca09e451cfc8f8e9274be1a850ae20b1f486824865e0f249ce26311e3f9746f8ea754eb7)
(k 8 13 0x2d45aa547d96a9307d4788f22c4a9be0a21a8f7d8875aa8c116854d841c650552adc504da4361e8284ac35f606d4854a82cf4287414c4f31d5aa7c22d4a22d364e823a6f1e72539c3d0308ed04fa7f508a51160faf33cc3d05087a827d3f88ec0d16a127e4361e8181f6c27f93bed3ecb0fa4786d4d87d538479f53e22d2513a2c49d47d04476ba27c8ea6e4a2949f26c9313e4ebcd01a09e61e09d41c7c29cba126858e86f4ea3d0d085908a329c9f20e920f6a327c5193e839e89f085b6a3a93093d9d0f4ed264ed466f08f4fa0e827d82842a748ca3a6d13e499468e8832950a24ca32c2b711d5ba16827d2824655d0ca11f1d36d06722c4a542a2c4750a5748ca0b3d4767317119388a542a9c42a1a2af392029b23cb12b28badc79a7cda28c48cfeb724c798e69f3ec9542c7)))
(br 101
(k 8 16 0x45afc14b2f48d425f899a4aa185b1c4e84e94b05246a163891a855e214a92bd7f170a114a50adc9f3e8b731c5725ea09ecc31164793e5b42e5a25e0ea9b91c944da161a11e86a14558ab5793e29499a7d8e619b69a266a548c61cd40f2c3a6cc53b0f1560c74d87b54c4d7ef505bc751309f284da3e89f26cab2863b250ab2863b1987bcc4e8fa8aa3a8ca028689b21a82a74a0a2e832ac9ea2ea15bc0c4486d8c91933a6e0ff19938a910ea143486a544352a49d426d12745d0e9d579330e627cce8bc3c0f687508a09cc7f5593f2721a3690d4aabd7efb)
(k 9 17 0x1665d18e6d1a70b216186bf8b85d106699866d1f61f01036c5d5e698579747d1a6619b61efb23287bdc7b89d22669a9452a858e43486a4c3ae1aab2a44064621cf6534588f70d75a857e20a69bfcf705053a52c3c52c14d30da22d4aa180852a84d37ab1ca09868b9157a88b1f5177f8c314d80d5d3775afd1f1b061cdda68b9ee2d52145d1b13769c55fe26c416361345d1f632f726e0fb2b8dbfc508929f49d4188313aa769c5e024bc20d8e53c5c69bfe1a25e89112af21a90a2eff12f8ca4644bddf6a30a127cfa43d1714d4ec9c2fd868514e61c0e1a0c329da7037a891952c315191a5f250a192c34a514e45487bae1a8509f13e6f82891bdd0f4188550847e4aa122ea7699f447d178284ad1e4db0e1e2570f1671f0f71769a7602b716a13b0f6388cb1c0a569c7d4f0311329d565a845a3f1569bfdea2bd0f15f197dbcc2ac52b1c2adfebf89893a2e9509f2ac42a6d6f0313e829332155610aab10e1b48599a6c4aa7d7eff868f72fc599465fd74938b543dee82d345190f4f893a7d7e1cc32c151957cb429b0f1132721e93a553e09393a555e1269526c42a4eab24e9f5fc35f6c1)))
(br 88
(br 105
(k 9 16 0x7fcf51d1ce8182162aff5185fa1427a6d538a72857f035bc348b94e22b39638931ed172128aa9c8ab1de6fb22e45d4e5b89114e855f89b11641adcc718e26d5e49c5290b2f53c25e620c5291f22f4f434daa709b21aa124a9d36afe060f72722b1729c95a128ab1c3693a536128aafdf6e924a212214e9455214948fa4292976835f1165058e0bb4153bcc8a836c86ca10b0945521a0c5e7a0e9a09f69298c7da4a750da499165d8958a9d3179689d05f213651f7719798c4265e4945fbeeb2752a2988176759ca842fcb728cbb3acb6b317868a08b78b94e22c49942c729de614f49d3ac72fdf721022d4eeb36c540a775c5c3f94e5fbed420a749e5efb3cc3442853bac256bea0cc62e2fe4648d2743de60be9314a3c90aa70c72fe8295053a2cda86a865f09a68e913950a1479939282857fa8c3ba4c0fe8f9ce2e22c5293b1774823e6d50a0c8b79adc9289326e125351622c40ce9419169d10a938bafc388718b8a10daa5142a0a15d20f32f14b1f79a9e3b07)
(br 95
(k 9 13 0x2261d45d7d9ec10d42b9d0322a7588b9432342bd4fe22aff2468ac0c4750a4ebd4e31b08abecff968ff8e87f26e1a3d52345449e1aeb4285118c9127c429034251d1358198d163ed033fa8449d0943df67f8634a6069b36892beca0c0c49e1a51c9198e12eb4eba44350a3ec215430d3a8a692d7aa54ba2545da06a1368a694481c949dbec81c5c399d64752581d053a45c7522e17682f50a0a562a212a0a557658d3b282eb42d34819038b9f6504a0ce5169d050c267a969153d43c8c72ed43093ae9a2470929c3ca5a8b8e9c68625429b095053a83083389769f11d536120e9429749da0885275f6930c618e9342a9e4e08ea4b033f916319b4a091d08b8e9c67649ceba6a74476061cd037d9d5370708591a1e13b237485093a45c5c91a2b1b1234e92786badea2849d13a878e913b094964e7322c4be122747310a4e98e82eb83845c1c459430d1428523e25291749420a653917078e8912b2792861a6d092831c5e827f2990d61875a0f4145a7606b7)
(k 8 14 0x2dc41d6ec70f341d8e12579c1d6e790f3578a33a4475d279cddfe0c2494da7b15f96a12928ea710ea26e71a191d113494eb2d85a3e0e2dcff1d2799b4718f3212b77aa944242de12e344de72326293a4a9e92142485a4f254e90b2731743c536128bc8e1a10b2724a8bc2ca18838bade3a49c8ba168f28c369c4928838bade5b0763a842267f7faac4788f0a726dd659a8c59a0623dd6b786853442a870d3fc260ee7096a1af729ce75194d4349d21286a2a4e5094566a48d151ff3985a8c1b49d8b92d7a9434d41469b27848a325494a6a14e9a6d8aba44569a27c8f4e84ad349d93bcc86a5a58d3b53e9a214479cc9d9154b5ff433f8799cc8329e4e116479472d14647c3492a2a28c7396a4f4d85c1d8efb)))
(br 82
(br 96
(k 9 15 0x5aa0aff749c649c4793e63c2c4f86393f273fc15157d87390717106c30fefb18e8b9564cd17106c38787ba3c7ba7c9cb1df63ec639770b739b6034d087a8602504ab39e322ac8c96ee78285d98e0da7b5ba844bd6eab07f828a1809418cb9e2e31c80aac45d0f809038c9b5164148ca0af720a0da8f80b9d861fce71194160e9f5acf48985b93e73c160e16ee720e1e58e5ba2c87889a3e7f2ddcec38088b12b73b0c4d4c71cec32ecfe85c4c28d6b0738c30e1e509565aa6dfe41ce724e49d0785a3243c33c9c49e0b074da7c41d194f9164785094c8b22a1b4e68f3f81e9e536c77dcb4638e705191efba0b1e321ff2d1ce8f0fb96b1e163ece70fb7b9cec3119405cebb282739f6c73f9072025060e8ca0c4f60210707a0a8480b9d6e7d0f38c98e0a147d0e47c65ee39c43ce721e73d24fe858ab2d536ff89855c0c55bfc3f96e43e32f77184dadc30c8b5bc1450956ff748639fc799d2b707f2de762ecb743d042dcfa2dd060c7a1a6d1942d428b23231cb7508b74187f28dcf1707f5190b1071f126f34f86d4dad60f1d)
(br 116
(k 8 12 0x8ea847dc1452c7322c7d9091f82a3b4107d828835a91eff11b47d278289bc856a20a4dc9df60fb41045c7616a121223e1f64f4182a42b58383eaa61e9f07f7d82adfe83850e7b1f829fc408875a9094744e50b0550c9d764149b103a0942429413c881d051d40bd4424a0c169e40c21d03059ec5c8b83c9034d97893c2431c849794b90c5e8224f418288b17d39485311172ed04428f223cdaa18ec1da6a707d5051d4588b3c840a027d07da0915809e60a5594220c8f474284819ea57092130312b47cfa50d1f4ad03050c385845cbd1f84bd42631d3c91d82897c243fc754213d8b8fb214744747d40c1429cf20fa7340cff09a0c1da6b7)
(br 101
(k 8 12 0x50c748296b1f4d847e7b410b52167e2d63f1d8c8f516b193ee1611d2a632ab11d2828ec6516a10f585a32fb47bdc22e0a50885952a340d277d88eac2285368b2a61e9f07d22e3e4f880a149b1013ea2e1e2141f61e8b4183dd1e22e8f08f9ec061e85558207414be7a8ec5c474a0cf6070913d5060a8e9f542b713e2167d8f89322c551163eadc80a6e1e282a327df60fb1d0da3ed848388ba1e731b60249df74d1024b51d3ece623c8ca2cdb3907d82889cf6024f63238d1911ef38ea1542c7)
(br 91
(k 8 11 0x1070baa690b010474e68f8b94d8490711d42b8cfaa10fa53612e705d536023d48f85d7b85d87c050611e5d25a4ece43de3e23e1f4d73b0c1f62a45509a68a145c4c51722e3e53d4ef38e93d47491a1c854e44f6122628745e3a5d116284429f4fe4245118d1eeba0847ce453873d84fb21116538c20c28f1fd1f05d21c8b30d3cfb4182861c7c475295063ea711e5063e20c4b65250451a6a3d870b0b329a8f97894cf54d8fc2429e5a42542116511668ea4663246858fe87a0c1dead3)
(k 9 15 0xf739c38e0a40632739a644ce31c68b50b1c1c70539cfe14273cf63211d50bd5a6a720287a3273885896a6f0b7a91d41626a1639031cf053fc978c37f885b0d0963bd5a68f0b508f9ba3ed37f823da6ff3dc25a4d479fec7408c7718ff3dc90a32e711f45c989031513b217f9ee7389083d40b4d8f397d8ff3dc719f6c70778f9f65493d4b6323ec4651e4db0e72e780a8c20d6a0fb4129a82a848e8f55054b48e9a8288110b289027d51ad53e214b50b610aa193c148ea0a23aa142c654e4256116a8bc2c3eaa450e128f86d509fc466121fd6a202a0c2ca924280851a09fcfaa30a714e5f8c9055047d29a9ea84fe8573829e3e2830b12742e82853ec141cd464851942bec2732d3f87dc2d413988bce53d2174d368505179c9b63a5348ba0a48c8b9cca1a4663a0cf453a2f1d42a858e4248510aa326c849318e87d8287d4c442a6c484fa485f623a5198a8dfe8708e53430ce4be11c476725f429263fc449394590a5f51896a82ff475054db1c21c4f63317a088b8bb4122ea18ea0aa722a9092d8592f42d1512f42df7210a197c269a29e0db2da6a2c2e8a1a690ea74263a1ea5d1eb3910baf8a1184e62cd0b7596346dfe630413686d4086d4745d30885104810e6458eb1cd42613188a8c7399b4a34d1ce85939214309763a87a088e9f653ce45391525a734e5f7210ba1a49ea5a61a786139a734182a3da70716a1422a48ec656b074f84de4eb510793c148e91d9c90b19538fb49d191378ea4e23c9f47632a16391d262828a14c63b070f6fb11647d15485f6465052131d83a3c2e8ce41c7ac7e3a232fb12653d1e33c1e5ea714e2128f2129311e464792865ea78386911e7b7db1da6f3)))))
(br 130
(br 46
(br 96
(k 7 10 0x1bc3fbec8c9f6af1197b91949d7e4f50127b193edce44cfb2d55e931867d9195aa8c8c98616193cb5f62873d3ece910747e7b195aa7c8f90a2ce725d8c339c47cfba09ceaf06f4a61a1071f41cfb3fa7e4e0935785b4fd0c5193e61c7c7b9ceb30af27cde5fc36324e54512ba0d341871f44ec22be562827f21c7da829f83cb61695)
(br 131
(k 8 12 0xa327cfb2d4a70b529e731908edc56e539f623b3f13b86d148b95327d7124e8553cf632911464f93a49d1709f53cb5194884fad51940d845865a1f62e21c34e9e7fa05f60be875a8932dd3a24efb4f9190bf2734cb71a68153c844f5462473d4b53e1cf3d18e24da61ed6e9d23e3e90b47a8e2e17ea90fb192dc39cbe29e75b9d6ed353c044794e1fce351851c2c1fd4f270735faa451966b389fa8ca7a4ea72fa1ed3438a1aa4584eb968e98ec2c3087d28ace1f4954f4be87b4c8ec645993b53c9d2618e4713d2ac9c4a8eb49d1d3ec2c9c8a19f5760de95051749f64e7f06f3eaa53e0b337a8c8e9279ea9c3f91e12748b4d4e0f2c7079639cc419fd3e27ea71fd467d17e698d35391f0ca9e9448f91e9137a756f41)
(k 9 15 0x14f80a8c53e029f156518bf5b8e93ec6f16ebf4fa4457840586b74e89114f47d8701518a7c042fd6e79a442fd2253e02e94f944518718de87a3e9d5b97e2749157874c250f0bf7dc9d3e23a38c99a2f019ec6c809c6b71f671bcc23d7e2455e5393d18ee315293afd3e31ca71c6b74eba67e1fe93cac74a02bf122e30cb28df6275d2274a3809343fdc6275d280cf4a29fe1972193c34738bf8b9018f87197e40c7e122a5fe3a64e95a69ec45d1e71a1a2bcf73fc8ca42e77d91338d0d27aa6d852105faa47fb4e7a17f1729c47b0e9b018d8fb7984f9036115f2121e1fca97bc05968903eca52d8fa3243e7639e2632e4e3a49d196799f6823dce3093bdd96fb061bdd965bc364238d1b3cce9488f739c8f88fb0dee14d61c3e76b780acc5391e14e4f9f56e3ce2611ec329c23dfe7b94e26e8f5fc6c236b34890a50c8dacd3a46c61c3d1eb7808f739ca745c30c9f39a72518bf20248902a742c6c1f51e4853a14f012050a23c948a4c6e32a7286a6afd22b78684ae1e8babc8b9411a76193a9c47adc1525baac8da4ea7488b72a448c9d3e24eb74eafdd2eb)))
(br 78
(k 8 11 0x48943490bf50ce42dce78bc045b8b71c8e321226585f6285d2285218693522f3980893c8438ce60e7b11b4a45ba0e61c861a534858084fafdd2eb13e1f5095b87bb2c8693980add86b30e33ec598b33ae366593983c36425044f60e8513e32d863fce73d96622c6997e47c5e0f391a6e9809a48088fa36b33ac54c1e8243469a454108f6990b34e0e1fd965bc069a1968388f1ed6f4938893a170719642d2783a1cb722e839ed41091b0d353f86591ec718f078587d96683a8c8f6981be0e3dc6c858f717187235bc067251)
(br 62
(k 9 13 0x41c8c89f8384fc1e3a5113e51c8451a0e65828a7d6f0119641cf38c9415ba842dccb8aa0e455074f87f34c5f9c659a0eb7488b7508718c78c9a6a3232485a6f309f28e3228e1628da7071278a9d622ca383add03611d63ad7e718eb4f4758f759c351327ae38d91914e13f274658efb2329eb8de615e5f96ea128c49cf69f09f28ec31516e4adeeb36583ec8ea5b4f5754652c4f9cca34901fea793d46458e681b0c860e7115232ce341c8390743c05468518e4ace35b94e2857e17ea129c71a8c8e17e875a8e323e93afd3e08750afc5f9162071f20d4642c511ed42b7127658ee47c93b2e7a31dc625a40aa439916b75fa7e4603db4cb742c49d6e9f40d8429e269ec062a08bb4d02af27c47adc8b941938b734ceea7045a054e508b749d3ebf75850cf5491279ba7e0a337a493749e8a2dc93a7c6909f93a067b7105ba849f968698f61853f2d16e69cf503610b734e7a1ec6927e5b0109f13e7313ebb14f69a8c478bf3993ea9408bb2dc6996aa716a5d8e6a30bb3f96e1fe4e9f28d060ee9)
(br 134
(k 9 13 0x51a244389b137294653e24e9b17f3944b0443a845393e1d7390bb39e73075192341d962bc57a8c55d43948bf3dd078ca7d82811462bcc7748a31ec2fcff3d8a3758b534cbb13ea383ce48ba0ee924e2fc9fa1a1649c5f9ec0de5593a7c578bf0b9c8bf286af07b5a9077da7e32c140a543050720efb0bf60a1c31d82c34d8c310f0151869c044d89b7f943243275fb055626cb709b5f91728c9b5b94e7b16e2dd471564d96f335f85fd4c5f9ec8db9d4eeb08cd1c7f5f97634cbf3ed3623c39c8f9cc5cfb5182fe43430e79cb4d4f071ee5b899a2c93bed7e09b93a32bf2dd56c140a143fce74492b3dce7257177596617eab073aaca1a7dd659a3c6389bbadcea38d8eb0f675a2c75c5c5188f2fcb30b32d97f4353522c35b901042afd1950a0323202b365826dff330bf50c9c53d1730d6e2849b6389b22ea15fc8cb316e24e9b2857eeb74829f0b378a1c750b3ed363ed3f391361bce274a2e4b5277da4417ee93ee9246d458c9272ece70c785c5c63a4efb9ca8428da628c715a8c71a6639ee9b21673a8c9f7dc860e75)
(k 9 16 0x1d283a1c6922428e020f74111e3d9468bce44f91973a2e41ca0a2f1937b050295032d365397c69a4e1eea72fc1c34ce95397eeb156c1a08bf142b729aa73d9ce85083a7d1641d0e21d4241c838d342d4631d07575d30114675851a2f0b838cb0a334c9b071d642d463d8d383c069a1c67da8ccb22e5a9f7079c863a6c4fac2a0c9c3ad5ed374857c9c5f91f41cde7da6c504b5839f70b60a052a4846596f01202c1182e9044e168fb096174c5c08f40a6ca918e9f242a3839614059627dd249c4fc2d82fb0a33052ac31074e54241e423ec7d9ec618cb7dacc5a8fb858a373885a4efb4fc1ec232cb72163da2cfb146c309f838f67d8b361d84a7891a8df739808b713f2709f30d236111634df661c05d20e77da0e8fa7c3ecc37fa0e28c9f30cb5739fc48861c7d071073fbed3f27095bed5e41d3f0b22e41d1661add824d3acb413d60a24658538714fdb4a0a733d8391960a047a41c7496683d04459065f8e955b04538659e7191524d94ee92f8cb3a49fa73191464d94e535433d16e519432fd3653934f64644d07a24cca287394848f51863ce53d46543170c78c94f32eda2849b1a6a39e8a326c7a26c37a8c9b410de5f9a61523fa848f1a6e9466727ba9e0e04d47c6422eda5597e9b60a050a16ea1b8d131232cd6e1965bd0c8f9cc648c88f45d23072120a39cc5e0e1094f93522e911f7190945dd2464e99f919212e9918cb3a5662331783a84284b35ba8623d172d60f210bf49c4fc2c4f91747d0751942b7748aed145991e508f7398cb04eb1d)))))
(br 142
(br 64
(br 96
(k 7 10 0x41c818c342a6c3dcfa21eb731d362067bc6486927838f78c9b53e830928faa383b9c27c9b7f89b81afc2dc5f96e39d1747c66063a44dc35fe38c47c64a89178cc35eeab0fe1eee3578f73fc1fe7e73c1d461ee5fc34858e2868f3a1c1d3eb5)
(br 131
(k 9 16 0x27ca313e539b43cd8e7d08b2a45b9e53e1b4794dc3c1f5461093a94c7d4f89dd0d4ee708b3896e0da1b6a32520640cdb09147429031fcda8b4d88cc5c928bb40e2e464fb511362f8bb4945dba4fb415490d1f445d0c5496e52d2d5064e0ff41a1ba49caa21f632176830353afc498bf4591e22c8f1f6a223c7da087f9dc0a63fba62e849d44fdd27f9f43e83e8df4f424ea8f518f321c7990e8b11e799b436a12754d88b0ba4649a5f08f8cd440f6722e939174bf410e2175e648541749f44d91e11e835b874d65166d53b4c5d97e0f38fa86bb2868b1167f1163eaa4d35382a47f53aec3f89c9d5a6e75187103ea870947ce20fa4f6867179aed3eb514d153390a969ba62e22e7f1cea32a64a1bca70b73788f4586f1ec21da65f53aa416e479e6d3a88b7a082fb1d1626e69bcd4f431169290334cbb51e120be8b1ed4ebf031d068613945d0d0b9b85dcf5ce31c5fc0e321ec43946530bb5fa2c2fa9da7174283f99651ce4a8c9427d7665843cfce7518f56a1473d4844ecf78c93f28e7b512169396e1ec433cd5205d97c4f90d5251c0c5dbcea32518e5b8b727ed35191610c3d8874154ba4fa45d090fe539365f9964796f390c7858bf23cc74d9271367b32c8f3f87f29c7b23da6086c722e7f5bd0422f3d1774d90829e86bb117a1a4ebf9c9c429cb59c851ec73927679dd6831913f49da61fea0a2cb508f3f96ea711e5bc5e7213e5f94e8b22e7f14e8b9e6bb388458d353d0c15c7f8494ebf18e739035f88b29da71742829cbb3ebcd1792d44daa1)
(k 8 15 0x34cbf04dbfd7e17ea11e69b69871936f3879b43fdea29de6b521e5f89bbfccb1fe87bcd6a39d1916a73a8c818b57bb2c2a47bc65565abceb68917e24aa9879ce28c7bb2e3223e3ea8d6a44c71a2643dd2ff14e34d6e73c0c69bccf618e2ad7e3d4d353a8440e262fcd37aa3c545254e44fb8e0634c465415f9a629d1750c0deab717e216a17b85ba840ff41928b58caae06cb142558ab5b90f4d89b69bcc3fd0b9b89b8797e69ba4db3f009b36a1e82b785a261064dadc25f0d4944961a8f9b56ebf03fa84ab5b8509567f09f9f99d7ecb819ee074a85c6c711f5bc0d1309b749c689c3de7231c62fcd309b29cab2fd0b417a9d315)))
(br 58
(k 9 16 0x34c5997e899c67ac6c466067aadc2de067b917233035fb2c69a3234e130715641d7e22e84c1da6e9113699ce5f96a3dd0f15eb5206bf14351b9d122fcf73ce4643c619ce5abdd661771939c8ba4abf085518872dd524eb4c4d8e7518bb4fad60e2fc83b9c79a0ed30bf2cdea1a71783cb481a5e659e634cbf83c6523511e6898f7868d37a8d32fdd239cbf1174eb4c28c9f38ad60f2117e1365b883a7cb7465530f798ab20e26ca974afc83b9c11352d52bb83ad5fe05ac3d9683a6c83aa441e1e73adc2ad9679a0e9cc65ee0ab6596f0f19613671838915bafc898a926e0ee709f5493651854936bf65ad47999653e0e13f07288e73cc5ac1ce239cbf2d4610e72fd52519cc66073111e6584da3ccb4f9175656e1d286bfc859fe2fe2ef5045e3271adce7819fe495177acfcf62dca931c43d1965bdc79946ff2665a8e79c90f39e4b0398824ab765892add7f0310f5788fc0d0f5b98ef33de463cc879252d632f7599314844f869cfd6ee90cb28e720e786a1ce2b50d3544a3091035f9462fda610b63cb4bf39d191d2d3499030e99bb1c4e49fd65d2d35bc5c5b83f946873cca945c9302dd4e06bf0bf28d0e4987f34d1e51097d2da63de461fc69cbe1f59a8c960ea109f8c8a15b830e9228597197b8bf2d45da843faac45ca1a174f509565fba4499315a9461fd5624c93a1d42e37f8bf44c87b8c28e3e2ad1e7396e21cb7116ab5f84596abf4fc660611e3796e92a2ee70fe1fdceb50b31cea33e8b32fe4a464b50e7a1a4e85a327d24e85c952614b4e5d3175ba842b2a1928465279f9cf255aa7e0ec1)
(k 8 14 0x17e559072cc9b107699cea32ae32851033fd075f9a69d20e8c84e93f075f8f312d274a34392707699f4658af27de613a54976870f35da7e0eb50e908ca1e0e40e4a74a8c1fe0e929d29f3e879bd45fb2c4388b23e872ce722fcb3928bf24ad347c1d3a069a3e0e498e90c74196a73c1d3e7d106739076987bacd568530d0443de6898f7868bf34dea14187bccff748a0a1c69bcc2dd7e3a5a61d2d351c5e0e1eecb226f31391c50f075ac8432c55bce323cc5b97e20e79c651ea91ce07f43879a3d270769a8c46506738ff40d7e9f3e841ce97f8cb41cb781afc818f32dc28a1e0ed34e84649b2a5eecb17e8b85d9c53e4649b14b51b4c34c1eaece2a943c1d6b3113e5584950e24d8e5b9e47f883d0606bf0fe5b8ff3dd36ab4285ba8cfa20e8712742cfa932061570d7f88f8b34c60e86a1dee9b13683a7d6ac1)))
(br 148
(br 64
(k 9 15 0x9396f6149443d6ee90b75f9ee15ec17d89f454eb15ec179c642d5c69283dc95f6748bf14347e12d30f6fb19651ad5ea212f33fc4d9fee91a65590934d275387f1d30b29e5fc9d3e3cc29ba485b0536fb12742d3e538831e53627c74a6ca0add7e212a726da61a68f2dd565abd4db4d1ea748f78c8d339c84c3c175eab54646991749d6a79a1e2fcd323671ad5ff4d3d8f53dc1417aadd7e6582dd3e4dafdd303918a1adc4251e79c4c206b75f9096996af520687ba5d611f5793f1926cb73dc2dce727c4f9363ae82bf8cc0d833d0c115560b8ce97f83da32cb10b1cc31e1693c56c229693cbc578af28dce63a4f618cb0430cb0a7e4e69ba5f61f669ba48a9d6752d42bca327e46759745389f26cd374869c2d6e6d7acb4698b57f887c5d277d87f9f7218a881adc2be4e49df6156b72fe06cb1364f97ee9918bf39c286a7936757389bbfda629d6a2d64aa31a65fba469842a6c9f29d7eb77589b13655adc4cd254dafc8c93645d275790f45ca6c9d7efb09f2bc9b7d84fa6d561dd6a1169b5fbfc26e1e4649b5591908f49a869b7d8a30778f9f69f5abdd830d)
(k 8 13 0xf38ca9a232cb868f34954d1465bc34799965b87bb2d6a2a5f65fa74a3310a386a5a3a4f5434654e85b9d32d1ff0d30c841ee979e7193e87d9d29f1fe455f6a30cb7d9eaa996841a6c9f0ff3dcc77d919215ce69a8c4fad61a2fc34e1a436565f844d7eeb7a9447d96192aba651ce5f93eb54e9c4798e73ec698b37dbd53a17e698cb7dbd4455f6748d32fcfb7a9e69a3fc0e3190f759a2b6165bec32e668b8a6ac215e7b2ccbacb7dbd40ff157dba65a34c5987bb0cab206d32fe861ead339cbf1e69ab70f75597e5348b9ef1924ebf7db2c2dd7e698bf9693345cf2e986a442dcaf27d033de323fca1a4e27e16fba68ab156e33a4a185fa7e4e5861645c4bd434fc9c51a4ee78cbee5ac1))
(k 0 0 0x0)))))))
(br 122
(br 70
(br 116
(br 142
(k 9 15 0x20e9fc6d3320e4cc459a6c386ce450ca1c8e0e4dc85cfcc745cdf0bf2455208f85926c350854b0cdf4f93d34d4f078d846c6734e0ea7246df93dc49185fc8e369690da5a2a6f9230a737d7f272471511793cb692b1050d166fc1d7e30c67a0e8b14e55b7e4644c618cf3cd4f076991723650d1669c1d4244cff45c8b8d379c1d032118e226b733c89b1c1ed8e67bfd161a7130f64cd9eff5385662ac70a73f82a69a7b63bfd8608b2bd9e9f93f29e9ba2cafa6da4538fe4589fa2d9e57847d2c67cdc45a5a44d439fa0d8f598b89594f4dd2b50e7e45d4a4dd2b50d9eff09194b439c8b710691d0eb3136fbc433de649c2cbc62e0af0dec734d9f3918ef11e2df898ad9b4ad88b9e6a136cfc6fa9429d8e14d3932d5e32c248a33929e20e8665bc51620c9592d4e68699aadbecf7f8bf2bccf0b7458b76995ef106f3f95e69c9e162fd0b143b7a42c7286df0f29693a58c5b539bf27142408a7938873cccf90b4e0f41)
(br 130
(k 8 15 0x53c6d2758493c267a23615e552164ea73ec29cc741e368b9c9274e65a810bf31e668191b4fc5fcccf667891a4ecf9c896a06c222f3d4d41d683c6c46c19eb6d32f95f27539f73924e29e2e49d9f09b8a444fac284a6a12b27d535924f6196833e5b1309ba0e8b67c8c14eeb5f98e29c4ab0e0f1b0811454e2bdf7279ca848b9038f85a96429c9f96cd64e3ad0349c2be4ef327d420e64f47a42cac95a6681c7c9e87f26ca72bcaa42c9c1ce8e95a7215f2b0f29f93cb5034110b93853b1caf8b88fa2eb729cc79f847d4e61a2eb7918a7272b727d4a45dd629c53c8c93c2c5794e45c7c29e8e31caf95c5d9ef1)
(k 9 15 0x698d3a684dd3e37e574d78c55210cf24ebf3c424e81afccfa4c8e1a26695c5c679bf231063ee575908b9f6919fcafa3858e2e3ed1737e47494887f31c8b8737dabe5615efb79d362a12a868fb0fe39c5d074707f0e6c72be2e6fcac48e0e53d490a4a0cfe2be93d2523470ff2b8bd365ab113f33d5593849d9e0da51205bf55919031bf231421b4a3274f91795867c8c838f629caf69895b4d9f277990724683839b3ceb41e2f4727e18e4d944ad96431d429519e8189ce4898ff838c737c4796e5595f4d8bcae5a2050720e3fd0796cac5f8ab6f92724e6fc4d0767881d7c872ac89b3dfe13b3d4b62e830fb6fa4e48ceb81a0e9f14e4f853a2cc72bdf6558cf41d0369847c1c9eb1c6395e4590acf50bce43411174894d7d891699e220684adc2070948a72bf17e5b9095589153b7e46089a9d6ed317142522bf759132724e5e30d0e62fe4e3edbf096788bafca7084a457e2fcab29dbf231bea5084a457eeb041a84b12d29cbc61a24444d17559f65fac612cf4289f13e711e6a0a847da46509232bca7a9d223ec9fafc939a67dd44b6d04a3090758a76986fa9e477148849da6cf23723508b723c8f9be9b18646dbe9f0cf758838ba9de30d3689cc4d171474ae2e44d179f9ec24f135b97e8b92b27dbf231e284a26eb1337f9be78a123ec589063c5234708f58a8224cab2bde32b8b92b0835383fb7c3fa0d43390a793a729189b3e5b35)))
(br 111
(br 166
(br 145
(k 7 11 0x27cbf939ee24f41292f107f17d5649d5e53ac62afb04f91f53a0450d3e53b445d94eb103997576a196c1c49d334551948942688107175da8428e5f659deab06d17648d166a9f12b2ee6aa7788bb176458ceab176af10633976a770c343ee923cc9f4087b29c7997741508ad97e83a3e7da87414889f29da206b1dd7e18d4e9114ef311f50cee35aed6309)
(k 9 17 0x23af71565fc5c96c1c838bb16e8b9ad7e2bc86aad971b21a1370d23cde435572b3ec8a92747d1b9a9154245fc34fb97847a3f0141c5f89b78c363b531073ed3e1ff1d46d17558ff45d0713627d17372ac27d2b8ca2afb6791b25a48a2b474757e0bfa39159bc6d2741c3b91e22a8f2be6e22c7f1b5155f884a2a8f55c5d762ec5d8e15faa45da94404913b91eaf16245478c35193ee5623f193ed22466024dd078ea6c8d8fb23e7d99e2a3fe5a23a5da031546e6e19c1d51d244be359fe4e0853597e7f2368aa128f8baacc74326a25b018d9373dd2f2aca1a6e9786729c6b2a268a3d56ff8e8475568f029a3ccb5587b5fc062e2fc9ba86ff1e248bee2a285490a29b9f751384339d695a2e8d89b29cab8e91b70bc61b3308ca5b018f8f13ad098d8f149d09465f629cab25a9bc0423e568fa1af71c22a5435fc1e3a49c256864b4b1d0e4f15143789431517ba4e52e5b2b55c7411ecb0fe55cad437892b41d4396c6c8693f11e31d432d95a361f7271ee538e163caec62249fb1c23e9645b3e87197f89a92d8ea034b46c3fd565bcac2850d95d8c8c8cf5095146d0926a93b3d15559414dc9aa2af152d0e2e830ee0a244bc4a1424528bf54c06364050d7b850cbfa0a5b1d8388da8447996137432a63a8abc4a0845a6d0250845a6ca12a4a3197f880aa40fe8f78a9423e568084dce636a3c8ca5a5066e775da862ec30a76889bb454155a2a4fd1746c8b9398f8893ae368aaae028484d63e95ce51546c4ad4393815245922408aaa7b39ac5da848f9ca2aff050a9e5e3bd4393c263218e84a4f1914358c55f6f3))
(br 142
(k 9 17 0x4ccf72ce8fc0c93c1e8223633d3b35789013c453c8c80b3c2068280c1e5a0ff96aac8fa26f125a3fd2b47c7fd0de2cf17e2065b07a88a1c8cf14b44e93f538b7529fe48d3f818a5d0ce183d04788f1464bf9f8f1678bf83d46ea5d05aa1cb74dd362dd3a464bf538a1d4447a86f12eaa1c65fe2fd1981921143acbc62a14f1317e385968fc0c55a32a48ab29e4229c90aaeb30d918f72425454340e96b52aaa1a92acc8c4ceea436a31912b7b8a88abacd0dfef16794b09ba1a6ebf23e546872d48e0e710e14d8cf152e153899a6f01242a487fa2ecba0c546591e06722e82a8d0dfe07947d060619695d0480cddeecf558e15044d94e8f9ec4d88753889c6cf701175a0c0c89a5e28741818e1539595044355c544189dd4606106438c75156686287599b843274a7a0c1d7e2835510335a3e7b8c87096355103294819eeab17ea7aac84456aa86a8749032e0775aaa0e2af0341d7ea1d0450d564093550d63599188323c899feaca6ca723e7b48c29caba089b2aeb3151064d9568f9172ad1ea51561370d7b88f13622d5954557437fb3de2850f3186cb1e633cf347cdc23283439e61fd155593711e68aad9f437f91f286b523e8aafc27ca72d4912a67f1948e06153192d44191e20c8f5486b0c7506b31f4d9195055e21d3b539b447d0e5b878a32873854e7b10e1074378a942fe8229dc315165564458ff57a1a3f23068cb54e11ea78c89129e4623e6ecf898b5345193c61a52ca08bba5a1c4f97627da2cf27ee10a5c7cea21847c8f9db453a344a5d0d1f0f68f5494ebf1764f8e18fc8e0f39)
(br 112
(k 8 13 0x45d1b17e8d96d8fce42ea52aec53bcc7897e29e473d89850d5627df6cf1f653c8e061172313941a46fb83c849f945678f308353d5646515751873f2664ee06cfb6c6438947116bb3ccaaac21e6aba0964814281650b45243551473397e9bce6da2567b152328b85da3c9ca6c5f94e5d9ee260cb7fc6c2853b5dc4c41c5d4a286ff1071708331d3619c83538a15dc4d9e227410e23fe726d272818a8438a15f8a92857620cbb53c4e472d242ac895c85f64563228ecf9682325166e96aed9ea18b829cab9593f152564fb3e5e2bc555562154e8314e4b55f2b096d654253aee470d)
(br 154
(k 9 16 0x9d23689cb47d8514f92d95878c34a1c25772317e5d95e4048ca47099d8bb2be2e122832ed0155bac4b4fba888327c918c9234ac96c4cfb8491709d41857c5d764fc35e24252d80b3c7889f3ccbb9082fcfb9fdc61248c4ade2cf16f1a35b91c253a5647da27711564253e9591342577231a289a12eb969c480936538f3107175084d94e8f94319226bf10e79becf611780aac80bc4fb52846e1244d1f80afcf11562acf353c65d644c4062e45e12ab22ef11e684bed9e29d131e70329e29cbfad9f7094f64629c849095da84689e2eb142689e2cf86a141432381875afc2bd7679c8e267d881cfc2edd624489aee7e851f7458c913023d9f4378c5c5f841b3de31f19e9fc660219f1327ca78d119ea11c626bb0738f8a53accf89c065b610a09e281c7d1b1868199e75c66da3fc3ae3f012de246a13a8c79d92327e7b1f6a5438ff404d115e1ecea31d065da859f13968d10af3aabef11a248aac2272d226fb508fb688fb78b3e1b39)
(k 9 14 0x44d1513d42a7301041adc2ed428fc1e5a3c62b230f1285768091542c5c1acfb50e465262a41d2b15620f4b4de2e1dc6b91aec2bca7919f6f3908bb0f2f31748a9c6320734d9234b4e32122a1c65b2b1fe91a5a4b5238aaeeb2b122aaa8246b14ac55767984ac5602242244f38cdd4ba0cf7fd542860ebb0a73d99e44dd6f325e9391f49e47091173ccf62ecf375c64156f390848cfb53956f340c550a0ab202cf84c7c79819e5545ce44ddd6f3818fb83c848087d97e29e026321e7e40cf30819cc059e12250a420d48f40bcdd71905594309b083ad57091e72142c5eda23e93c247995647a1248d171520e75a1245e025d22e06d8baae1240448d262a142cf2ac509fe8bd1ca19d72b10950aec212eb50bce42859e891c1d0109589a3e491010bba1c8e125d5010a72950ebb8992314e63176878385d8bb50c1e2e5d0a194323838a194477a86818a847936538a129d7619cc72ed2b3b1a2508957fa1ca984ad45fecf89ce65b41)))))
(br 121
(br 166
(k 9 13 0x28751047b448b9ccdc47ea223da2d30d15a8a126c8f16b27698578cf2755d0491829aed6a47ca169c1c23da677853aecaf11e5788953b4e3e11e7794ebb2be2e0cf459a2514d353c7dd6156ef2dca70a777c8c53b4e37010409a3417f829dd6cf918732ec34d4f018f88114ea13ec3456a59d3f14ed314540abe3f41938c7256ff47e370519e29e3e8b8af2d42855ea7035aed41538bb2be2e2bd6aff1512bd8efb938ef47c7fa02a72d637191a63863214e8bc8c53b4e0218e2ac8fa9da6811275592783d2491833bbcd62bc57ad48ba1822cb15d9a6678f91e95a08639274655eb118e69d05f715149678d3978126fb53d2cc78c8285a6ef8d94120297c662e15f17177070854554e7da0ecf9186d0c734cdaa10da5d85f33da66b18e57b8ca086b2863234541285a6ef1430706990eab779074f98e1a6ef22a3696ae357d0c4d55e276a1c649563bee4f09)
(br 142
(k 8 14 0x13315553c848c90769d4441ce60ef33e267fa0f215d8d32ae2a4fc5094ecf3fc6796e53c7c8f81d044790739869d447fa0f415d868d4423e0f4181974456922ec539a28b9b44ddfe89a86b5908a741c81a67190cf7fa0ed3a89c46986b5d8ab28682156bb202d37791741d1e45c8b5b84793a509bc5290750a2d8e47d073bcaaa92a8aa483a3c5090747b1c8a9495060ed35384cc53c1d0369d448294e5ac8450d044594f0167a1469a0a142c72ec8fb4c8fabe824fccf41d3309f8399e378a147e7f414590548cd310750aa46393a505373395e41da68f53838a7c8fa9c90b3c3fc9fc9e868fabd6a1fe40d9e27e0e55d047fa0f3711f81c8c7f88f83b4da339)
(k 9 16 0x2bdf71522e11653b3caf918af22ec77dc8431caf2e91538c6440c5094e47aee422ac958a83ed6315b09212428cd14ba18e7b3ac6397675a06cf1f70720e779211d72349d9f091de75c645594e4887799e9b2ac639a6a740c550a34c17467a164f0913340d270ce4595e22caf4092b39678cf26e19e3e47a05d71911f759032ee0e3ec9b88b8fc0c45c1e7231c81b3c67bac31df70742c86da22e93c245d8eb41c50b3e072116a48cab459a7152062ee0e48e0241e125d063b3c5b99eeb898eb33e060dea1839338090733e1214ed30437f86d7791eab8aa167b410d348e722d447d4e7fb4c57c8cfb18e23c8f91ea769c1e421165d98ea515f238c847a3ea714f2306b47d4eb515e6396a15290c7d4ed318e5391e124559650a2ae7b418ab843accf5047799e45d5f2389891c5c34e3ea7819213fc2dccf458a123c45c7d4f038c833dd71319f190af2dda6215166890348c2e90a69bad4f1f0bb2be471780867a467116e7792367a161234c9fa46af2428b85490b1310b179fb1c638af31e3221612cf7dcd44266a49d3741d1f4249398e8389bdc59efb90895b3c42cd51b067c0d274fe831f08b529d640c38ccc425032767c64848737d96a0cebb19e839cc75a7eaf2e8b538863cfceb2830708b4d88fa4e9999c8b5394150b3d0b21b68eb19e5793f206cf84c9c57899ce5013459f2315e639013453f7fc6c67a6681c7e7b05)))
(br 101
(br 125
(k 7 12 0x3446399ef13844b51547ac4678829fd2d465217b8a963a0c968c73de3222eaf8a899a4e81afcc71e2af33e6a3dc5f99e9d1155f88199d9e7baac8c893d362aafa0a4441c244fe33c9d7e14a8b157036783f91e67c15ee20e9d2958e4349f9ee4ce4f194544dd9f132ae9b8530b6871ee4f2357ce451e328a878a2acf99891a2b3757826b194568ecf41e0619c29853839fc4cca6af9392741d1540d8e9f)
(br 134
(k 7 12 0xef31c8a99e97abcf71035f87090a27d4d78c8dde7b8f767a2c639162fc8b4e8679ccf7558711155893348d234d57c5c8191b40d7e116bf8b9fe2fc9f40e0e7bb0c91a0e2427899c836795119f2115e67bc63ab50bf9189d24e9f83841a3a9c8f14e4ff2708582bdc55c0d9ed1)
(br 71
(k 6 8 0x1173dc4ce1689858a830b45e2ac70e63f8ff22abf81b0c42d1741414b0533bfe361414854a53553057b8a0a0b210399e29d67c7606d1)
(br 161
(k 8 13 0xff3bccf0b7a6a0af717ec711d4164e54a2aaf236107197fa0689877c0513919132273522681c7467c16660f18abfc2bde313232f722a67c0e82242a940d1513a528bf54a068ac7457c062e8b19e1feab3f95e11945682ff0f15797e3c53967c14ce2fc7ba06cf41855bbc4d952bf1fe3fd1681b3ca8881a0915909e2af8ead4033cfe268b2468ac6d7e46dfe1fdeec317e3fd3e3fc898cf82c9cfe48d133fd162fc82845a74244ceab8eb3e06294cf08b1169b67c15eed1)
(k 9 14 0x8d87bcac4fc9e8209f52c6d239cc148b81fcafa0ad495b464e4048bb855233c6891345c8de248c63941578a0abd9f139ccb445e9a4e51770849ec680d349c88b2be032da0c5493a0652441e9678d44e25450a26678a2a81d04a59e351ba93f2a480aa28d82d6575106f95d05ef4b283151515056a545a32715e458935a98633da2f1a68ff1565f8d167c0c5aa8240da30718e578d167c4c789c3059cc7424f0b415154f87b98ef122a25ad10b2b59387fd3de34d07bd3e163dcbf33e0a33e26858e91345c2fe2f33091c5cb7a7c6c2a69a4150af7808b731cef24e63bfc33e0af719e63c4e720c78591b49e0a8aa7c8da2a31cff33e27390c74589d1a2a95b8cf49891a747093968aa57e1ff1b17e19d9f031fe206b567bdd5618f0b18668bfd3f1d246898ef9985b9fe48dde8b1de10b235bb449993d91c5e36504cf8191d46def01b39ac7b91d8d8f71517ba152714b1b7f8a949d398588e8f6bf29449d5f2333e262465059f212462d59e49d3f2eacf5fc76061ee4f88b7fa945fc8c81890b45ee3dd0345b3e0a47461ac445986e10ef4598e2174d57d062a3fd134cc40515778d17f8d15bc6c17f0b415a32713e55868917234557e2ac97a7d9f0322a44cff45b1c10655d06322d4ab8e8a533e0af7359150798aabcf710a9c8c73bc70bfe2a7b897afc9f81a2c7b98e33cf75790312f89b1c8ea9a91bbcf745ccc20e823fc55bbc4d952bf2bccf8ead446d035f9037f9eec311d8d9ee8291b7f8f749e1648c47556cf81b448f55)))))
(br 91
(br 104
(k 8 13 0x1e250e728f87125b4d2153991c2c23f398ea0b071e242878c76731314342d074184b6c6ab8990b11f85d350739c9c9aa3aa683f8e71d8391d26a8ea9430e6ea19df4d7888e90b1ae9aa9157459229f13b45a9e460fe39d35235587f1cc47d527b2262a5873f17e53c8c548a1c5d1f3f90aa528a23d1f39886a0cff0782c6c80a1a2c447e7242d049588b1ce0e2a49ca1602216134d91883a7c91149489c491a8683a143991f618506872714142cad0623e912a545216474d82bdc589392468fc06822469fcf543828788cf55d44a88cf459c4a091654dd48f91f9190748d7e5599f398ec0c9f89191905a6849d0b058390b47483c1411f1f85a0f4d549392134d4741660e8f90b0552897c4c52a46a6c7d56d3)
(br 97
(k 9 14 0x4e50111f9c963231194fa029cd0423f399a90345507246850bf48cd389a0f398e9154350111341e5b3911397a0e20e81a7eea20e89cb6734128cec2072f2071f919031c4f10a189a07399f8bf7589cbc49ca8441d0a4e9c63a13b0310391a0e8ad844791d4d54285589d49ca0247c8fc8c85a0631d0b40e733f9a88f9ef23454284f1898f12861647e073f1237ba0623c1655242a85a7078ea1c2032f758e31a72b1d66988f1e28aa829f63cdc1fc9bb1d3e0e3592c4eb2f23627254cb58e69c7e1647c91c6ceb0a996b1c52952d383829e5f1914e71a0f1d14171a0e53c8c58839a7251a08a980c7def4d25a9a90711e3f87f52a6b1b4191b0fe47bae5627561808712324549b951566873f7891b5fa163a3ac368e6c71ee2c4813c5013fa9c3f8a12869bbc63a95a02a514278a02a9a6c5c8da260a980bac4fb1e6e4fd014ac3f917432025089f9c4289fd4e3c50154d362e236143239ca9c8d8a6c0419c73aba7e46e37b863a06a11032cd044fa572111b3dd53018f8a1242850a142847b4cf731d3a45ce49094d80aa60f05)
(br 139
(k 8 12 0x4063681c8ceb20623a82c9c41bc45593b03a1b3c31d06399414051d81c1c27516419222bc41b1c7395881a2a8b15e27606cf8e9c450e829a9350a13d956910cf9a850d0e824d50d58a0e8e4d5051d67bd06564145b607412073580845a06719073f11b39c5481a2622e86cf2361ce07078ea149aa0a4d541509054d686415351454f60aa0a6a912068d91619ea163a0e8e2bd1b0a7276830380d84406367b8a963852a8437a3c638f731d1e83b19273dc459ee3c4a963a0e861622953f4184d4fd234715f2b2362167e8ac06464fc7894252b1dc74d)
(k 9 15 0x286171d40434e16142c734e27391a70722649c69c7cf7a69d6096a858e8344cd383c14638857b9a615e9b2869a22644e3eaf1229d20e809062bcc73ae26a19cb3c2032323220e369cc2d7e23a8689fa1603237786b48cd319e52a0e3e20d2320a5494ad38389f9029096280a1482a3aa93c43acd39a87b41ca58e90782ce62608585a063dd0383c8d1322a7b93945616819154e6275507bc0646106854e616899ac77867ce441c56164560e157153c4579df398992f33e0620b217bd0c809e28aa0623a80cb515a6883404921e31d2067bc050a24669d34872ac9190669a06cf9cc7e828b033a0aa0ce51f898a0a0b13938831053da0e8ac4ce38d89cc150110d82c4dd64d50508b19e3f418182160224626eb11f4666a49e0a2140f6678fce6830367915484436064e62680cd4808f721a47c1d0e22b2f22a80c7d5620248c1d9f1d075ce46b9392b0eb86ce5ee4360e4054f8fc14415ee81a261b48f83849e0f7f1074b8fd05a6a717e33e4649c399a72f20219e3f916832456323a688733c938872c242b3e0e14249caba7f1f3deaa9127d01a6c8c399a617e7334ebe1ccd3a689120701558851428fa4439a070167cbe8248ceb202cf0e6819c4778919d6ab9792334d9e850e634e362c50191869afc58b8e4f4d9a84ad139ac9c7b9414864f430eb3de465053f10a39dc63e47d4393d360b09))))
(br 131
(br 71
(k 8 14 0x4858e5dc748ba3a272c73ac7340cbb90d04618fe5481ce2f2b4e42a54e61c758e1cc44d4e61c749c8e636d05772d18e0bb1d81896ac5763ad862ee1225abb15240d3a9b858aee5b1d6893942447e029cbac2a3134551f80a7213ad18ec0c8489f68aee82bf11d4858e152c7142bb8b883089b1dc3390ce41a1470a429ca26a9226bb538731213991b236e142e72c73ac4853e1cd42bb618a910a54bdc908c31cca90e73b96aeda30509cc859e18645d05504e72b20b396391548470ce606fb2423467285915a692106796a433910a9ccacbb23f01a09212428acac538ff5064339405c247c70a02688f7a08c33ed419ccac2a502a08c329e0268cb4539525d87543673218289d2821bcc7b2843cfd2f1074f1023dd4f36d0696a7176c3885b8a5e10e70d0606c32a2388a72a69a2a49d9cb463ad3)
(br 66
(k 8 12 0x2728ea02870759c91f2863ac307777aec3ed0d709a220a69964fb52858a9445a12a15d87bc05093ed36cf1168b88ea2c4e449c75c2c369841c5c709428b10d47dc22ed42c3828a0cad397db1c435065d9012022876d90c1469821965164ed391868bd0d06e1549394042427145c749ca3e3461a834e921474811f6912130118e5052f69b8536212631cc10e3a7da12d324261a129b27a10e3a8b14184905242368e74145aed42bf10613f8b9c2835f92130e0a3dd0391901025cfe3ae1415a6384486833d2134d11b49e9b05186484a9419175d8cf21da71d5093748c49e6e49e4633da71d2062a32b69b8490a7305869391949c9c49cb848b8a182921435c2830f734d6da0a45f6a7)
(k 9 15 0xa940c63cac29cc390aa21651519f03a0c748ea468294347c829211ce3a91a8682bb19e82891c84699f6a0c5505a386199f430a940d4f1f8092d17f232474114e50c15776109fa857e5388eafca7938cf1f6a7819011a291ac4505518fa9c6794ea15d97433cc73ad2634d3633c80a3abf31ce62031b474404d15f98e53cb55210940541978912c50196afcfb1c280b4e2a136cf1f6c71f6284b58eafc41a9e4e404a5246b124686a9c4259e4257e48d4ea15dd3423ed34d94233d0517663b4c4e889a7ebf19ebb50d05162fccf17ee15a8bb2868fafda20758fa0ac723e47c9b2848649afd8633c1ce4e2a49b69afc2968249e0ac77d9234342a5038090650523153055da8449d0333bed4f3917e5394b4550345a5617e45a857614ebb18648577371762ed861769f68c8c1cd0312150aee2e081a2d3a2ed3f432071f6891b40d86bf067a2d7e4d8d12ed3e52ca8c7d4eb519e30d3630d425c5212b237c34b88cfa89a31f53b4e3a5245ac751516a5393e7dc8429da648c29d3ad36189b29c69cfd6a1167fdb5f73970826c7da9e97494845388b21a9d6193f7d82ce593ed7e9b29c9f5ace60a71)))
(k 9 14 0x89aecf70ee45c2c4e12854a775dbbc3855238c6d17e7e2c62a22c3bb0d4ac70e122f01345521058baed42384872842031d38463a2e43c15521a687509ee7e20a23880d362e4048eb850ea913f0fe5f439175da848ba12ab918a49175661ab1061ce55255b862a1d484aac2ae6f0575afc52a028a8eb48e1a2032f0818ca02ff2025092b86c5e9a23e2ed425d20689ce484c8c5f9de2fcef9191775c366a405151429ca03231de2ec915fa1c2029ca92ef8a8ff52aac61a56869e29bc5e3a47435a447bc04809a2226718e3a6a466740817e452eaed427b1a22025f102ff358d14063e50a948b88ca72914057eeb82a9c26eeb5f89dbbcff5d91563895a2ac714d54942bb1de3bc82d0e9a3c62a0bb2a69a7b1c3155f94e2e17e69d34638ef6993f3ad7f3505dafe2e63c16124642854b051e23c63a828ff3bc1b4f683a6a2abb23a8285dcd5058f85dcd4406771d77b4d4e4d50512b78a0a9bc5c1ee7e8a93775afc4d6be19c5da9e9a2fc95a6af18b89d2244e90aa582bfc1c31934d059f8d34154a2c4e18ab1d8618d3b45c3fcfeab1fed309e8f4ba548a742c149a9178e85da7c7fa9e0b3f0a91867f2ecbf8b89f29c5daacd37782ec7f8ebc442c14d37f882a9def4d2168b90142d17a68426ae9bafd179abada28f)))))))
(br 78
(br 112
(k 9 15 0x41c61c6c41da634e4240c9085a9866d81c1e831d12334e064148396ed354c042a469c0e3a40cfb90bcc2d4d31e66fbee521d49f4065a25a833cc3cd1b41da70124d84859f623d8621b2d4a5be41c61b2c61b7d0612783a373d1bf291be8dcb446d0722edfa8a530d95859c6c53903618deb732cdf28211f41ae8aeb4ea30714e20e8f6183dd86f13381bcc339a0707418836fdd63a32d0746c23681c1d866fa845b88da06c383b4e0220616f2183b4de65d0df868cb2dcf39089f0fb4fa427b16e3ed3e6d9f8c323a79ade4623a86d2424efba4a1b291a64193f21838a71e31711d81a4e2d4fb90c1c45929485f6cb16a7d8f186a3adf679c42dcdf8ea0a7d8b7698c737c1bde269add1211d7894229da6b721adf9187920cd35291d23b0d28a90a1afb1e6868a14363ad3242525418ec160e1f66fc35211423794e7d90d699bf2b10d6fa0c65890c14d3839bf1d67a146794e41d86216939fe7b41c4ad0b44d1ecf11b83accde3fcdf0b37b9232cdbec3206659becf789071165396e41c2e87b3ac4dbecf1032cc8fc8d6e247136f91b2ba8ecdc3dcde6fc8e0ec350821e2683b7c3d87181820d6713475becf5a8295fe6fb2c14f136fb3c5b4651a4a14a9528287522e43077d8af23ec72dc22cc329d6f231e6479ee3cd8e5396ea50a75bacc818a789b3c34a921d45391f1d0f65b91f055485097442df6619d48f90e6791e694a834a2ca0adc619f67590c1da739)
(br 88
(k 9 14 0x5bbac0c72dcbb4195a3b0737c5b875748756fb3c8196e6f9414a4f34758e2ddd626c8322cdf67cdc6f89b22c93ba445bcc1dcb33fadcdf67c8c1df2345859c4dbe29459bdc89b7c47842cec7545e3ab76191711d81a1acb23a859331071786ba465c9426e3adf67bc427caf938af8b92742d17638af038b7ca29f9187b9be7f31c9f528129859fd96f737d6624f251e72111e3f84b5252e9fd0648820e4f3b4f84fc9de7410857b98e27e061fd49345be12d145069f3ce4f29838929bec725296c1c92c5c23c8b20683949254b5211be2449f81ca4ff43039a3d223dd064f92d496830b20e7b92520f296fa6c63a0645d9613ec76fcd59efb067818831fe4e1227f22d6e1fc8ea2dbe425410ba749365b9bf2924e39a7c4287319c689fe364b5296fd1c52d8e3bd0b1a27f8da4e494d148c909a3418183f964d16fc760e41cb73a494b7c749096f8e95bd54252a0a160e5b9d2425bf4720e22d6e2168b425d29f7583c63b03068c7607071038e92223b0345adc45e661a27f93893a7c688f145c7606cb22e2171d999097589f1178e9fc8393ba59ebf)
(br 82
(k 9 14 0x49d0341b2cb70a66194e4d8fe27ca194e45b3c46cfec341c84908c79a847b0d0701067a0c9f65892a6d2727292cd5be29ccf26c7f0a332cf36399e6514e4793e1970326d9e28ce941cfe839087f33c26a94accfedf09f3fccf659e624e214ff2983893a2735227296fa0da2fb04d9667f6f865b3c7f26cef90877a8c77885a0d9ecb0b36794e29d3677bcc419de4753613e8e91c8323b4b3ecfedf68ad420e4a5b8b74150720cf322623e0e11f059590540d2f79c9429de61fcff5194119e7f9ee83c151e1954114e61c156f3923a33d0310707a0ba43a63a3dc94c1cff1d2cf4188f31cb729de63190859c1c3fde683a1c12b92c2dee5052d83a3c08f8ec1de6a768b4c6891b14e61a2eb7908345465bc2e5a2264ae2f251173fd467489f5bc846f88ba8cdf68c06823fc23e5b1b1ee4f8d367c9467ba485a824e5864fade0a45c20d4e4fc6c77a8c3b91e23f0342e724f91780adc40461a0e2edf9a8a7117689a63dc81b3cd392a3c7b9fe778ef68a8c9799e30cb62cc8f29da6b711b45d0626cb7166d18984dd0c8f7fb7c26dfe858a769ba63af1)
(br 130
(br 40
(k 8 11 0x16f015048091730de240469d060e41c85a6b01186f1659e62450120284c2c9f06f2cd0480b0d6e5d08f1ed6e839e63ac30d3eb724667b2de27114e6196631c93b3de60c37bacd231f648d16cf65867a468b0f6a707194f237bb0d6e23a858f63dc4191ec761a84aec0493d060f390a96187b88f69a4f0711ecf1072dd1da5a07491e681cd68210747c2c47a7eb711ed34d43f91f4d87b23da63acf74fd6f5d809011ec80b0c9f0b3938b37b99ecb1173dd6675875c5d0367a3de325)
(k 9 15 0x12108b5b95c46d275f917143255bc2c92a7c4e5424e6022dcd390b0c30e3e4f95e3ecc31f6af27cb708e7491e22cc38f9217db1e7e28454c0493838a2cfb6998721839ec24307217255b90b27d7e2fc23e030761bac1d707142b713e5bbdd86b3059929039a8e94889ac242c859379f7395091732c9191d42e664b62ee90a61cc95e24d43d93f4334ca1a4e1ec7169c1c6995927ce2f323a28483a3e92b4cf6b790b3c5f92116a4962ef16793e3fc75966f7618418f61fcaf49b3c5fb0c33e722d6069f388931d74118e7b1d63fa7c8b97e225fe63b0c78a063c481a7d9679b3e6a2241bd8e5f9d659a4c5990e3c5218eb3c20c916388332c839e6b324250a9d9e7b0f174996244aa584449d667a7f7119f2938a7e4e2247bacceb1225853950939808a114295a0c1c50850ce60e1fceb166af748f165b3e1618e7b17e53c1c758914043dc8490d060e931e20f7218384b5f653a44f17487da3ea1c85e6cf0f67589cc0490d060ec36984fafc485a633c67a3d425f8cf2fe12284bf8b94c509e253e029089184848a030b1e290c762e20e7b22450bacb3a09bc5f89147490d05a6a7039a3dd60f7789fd6611e50cfd1f3d8809bcd344b0d6e5d1d63d939678b324e54c1ccf2d465afc3fccf41d1e33de6d328627cbf758a731c37a7cf649cd31a68f16b43679c4338cf7993e89908c729cc310754883b1e166f23e75afc928c729e3631de61bc8b29c3d93947b0e0ed3808658ff3dd8632d3e893ac30c9f7bacc40d1f698ff42c5fc5dd224ab51ee8b65b3de269))
(br 142
(k 9 14 0x1074dd231d29ca4acf20e59a4624ee949539679bc598a906f6391f3783881ade46c310b4f8df6196e3bc9f2bc41b7c2dadcf6196ef1a2af226df0ef45986b791885a2e81adc3fca1c0d163fc9cc2d0368b2c22dfe4cc99a2e16e9139106b8d0dfedf67bc48186591e5a472f1929d237ce92726f946461be8b92537e97512ba54c048b98721236939be4e646a5b460e24a8b8cb68c9c748ff42e668b1257885bbc51641c78a72cb68c0d9ebf10341ccf508f741e0233de233c41cf7809e3253787b17e5bc8c808e990c1c908e978b3d163c45b9ec5bc8c5454240e0290c1d863cc47d7e40d1f0768b4c67a82196cf909211966f88f92c04819be90a032325aa0881c7c8d9be81a3e023a54316aa0ca51790c1caa8cba088f116cb08b29e06b711793ba642cf5f90721acf07fa3de74119e19e59d04b59c9130b75394145c1dd321123798a72e90a41c59bde4b016982dc29e068f11f5b91340cd347c942dda6e9368b737cd33dcfc4f88b22653b4d6f2314e6fa768bacca19a645d0b09ca4a8b5f94f035b83fd26b502cd0e063de1a8b65845bfc2dcde4cd3945c2dd21bd23286ff6fb3de269)
(k 8 12 0x1231522a50d1bf2da8c1c918f759a0e910f69196683c843da463dd66798436469f2cdbe2cc7bb0c37c515072728a7e0ed12168185ba44d11a2519194924aa94b427df661c8440df66fa4497a1640d8649d3ed183933494df10738b0c4fb45d6bf097ade26859394b4912732183a6616ea9928436a24889c9ee43077d9392467594725b39839c58640d1b3cc4e57e13938afc8f61c1da2d3246598fb515251bf65838eb2cc839d659ade5e08f7dc1c83a1c928deb785823e0efb3d875afcc70855f8d347a56059255a68f028a3da6bf1264193634d1ec79cc1c5997e09e9cc1d0e40c69c1ceb47adc41ce2153079c97e153079b88791b7d86a1))))))
(br 82
(br 142
(br 105
(k 8 14 0x10b070495e240c7cb351bdc59a0e13334468cdd36f31a250c1dfe16a999a2f31670777a1c5994220e2150ea17984860e8b74b3c1432fa2e0e2668fbfca09418f94b50543074db1c2cc36a860e4bcef10b5519e83a84544a142c7de60ce67c4c90a821e4851b5430774a9c0d641b0c17cfe35a9d0a28489bc483b442266b42a9d0e44c818ab89a9c419d3070d1204613588111336bc4d153c7d16b7040d8e6d509e22047518f1b3cc369e325309511d3211d28388533d043abc43c62640de628541839d25043de06f1929b516107909fc1ea0419d028514f818a09e2e949626284a7d060e6d53889850c0e3eb703acdd1f8586d1394967e7589b1ca3a6eff0ce284829d3213a863cb5413690b0761840e3eb73bcff0ea398da2ec1da28f)
(br 85
(k 8 13 0x749fc79c7c345e67499609abc4fe45b451e214f33a54eff3dc21636242bb49d1b798a316a68c6cf765bbc2162e49ca791e9788b77c6c3c65e2968b8fc0da2b708b819ee748f72067bad59640c1ae82f7047d0e068b5bb3c26d230fe5b9374181842a3c23e560f133a3e867f1963c51ea91339b933958428f23fd44438ff2d075689e267a1a6dfe04d96a04751e46d0b4bc47bd04db251de5b94b11f2d3f974aa8f240cf7a08b350cff136f778a1602df)
(k 9 16 0x1ee93c1ce910301287212821531b152f7808c31873914e61976420755b9fca314b5b8b751975a228c7fc9c4788f8b8b74594f03081167254e56e19eb323d96f78ca0c7b9de50c45c7d8e0ef47d463fa2463a1c9c91733e4a8b5b8f71ef4b146549233fa24918bb23a1c48c9cc4e3e4947fce6868b6f86fa1c26dbe678df5ba2dd21fe4f88f91c9b639dea316647cb33f9de286ff44d36df03f89f4dbfc67c2e82e93c87b845c7d8ea3040cdb2563a3c7f99ee914e4788f548599ef01286ff44cfedf0a7458e32cca7428a1c0d1eb72d889a067b86194eff3de368f28c176c322dfe2168b67ba4458b353dee0a31fe9b1768881a2d9eb70a1bfd9e45c4dbfc4dc4ca626cb71437fa264dd4347c858baa47a0c39594da1c5c3a65630ccfa1bfc8bc4cfedf41bc446cfe1fd1e3dc409fd6e176639e448e0629d7663cfc216c72dcef9ba471b14e0be8badd86f74287321c8f10b839de41aec2de0629d76638a725eb72ec5c5214e66ec78d8c329c20e2eb77ba14ba296bb17663bcc678cf458cf29cfee9041cf74da2d9e2969ba2d8e08bc6c967f3bd4e850f33dd3352d0345883a2d86236798cf81a1683d2c4da3246d1985cdd8e8f2064be3645dee3f84292d47b0c30d3747c5d8eb736a8433d0640840a7cef3dd4633c7ba1d9620c50cb31a31f3f8873dc9b99d3619d52892a22a6725055192a05be176ff19e53cfc286ffa8b7c409e2671be484f177c6c78a42f74289f21c33cbb33bcc1245dc7d0e0a27f0ced14db7c4d90ecb1ee21cbb7789b6f8509fcef538613c483a859e85368cf29c50dfe40e3e871471919e4fc2c79878a4ca329d0a4dc7b9be51c8d0eef2961ac90acd0a3c4d18f9fcbab5)))
(br 150
(br 46
(k 8 12 0x1a66faec6981848f1f2aceea311f2cdbe28df628da67f176638fe779a62acd30b534e0e1567777d0c4fbed4627cc765a4c1a29f518e328d6e04fbee6a7f2dc44d76e16fa0c658fb3bc899f6e16f8df0fb63ce4639bf0120e6faecf60feb716e51ce432d8e51c04bb858659470b3bc358df7d9fd3e870c31be3ee9a839cd4242d2b27295a0e73698689bf0111712f80c6da22cdbeab1e2282959c90928e83bec63b0cead322e22e85b45ee3fcf745e363dd175b8b18391722f356fa0cfe07b9fda26fa0c0ff01689beab10642cea20e7f20c759cb4d468f)
(k 9 16 0x9cb4d1b07569c9495a024187d9d52b6986945cc3346362044bda685becc3346721423c5a6286b2909d4788d39088baacd3689a47b95681929fc7b98e205a6a910e4788f21c30da6835481a5069f075419561d5a68f24224a8b94ca740a84feb71063ed8ecb0fb4d8e141d173c4fb39870a0c875d8872269194d7fa2e835484e626471371f1364aacc61a2e8f2422cc8baed2a2cc731665b40a84419361a51eab1629784ad052f3384ad05060c23a94d3efb3fb7c20d3e2828f80976106810df419563ecc3699d48b9866f8239c29f4adf679a6893c146f98efb18e6faec7ba0e48e7e3dcab97861c1468d063e6fc0431cdf13e6fbde861069f5989f7d869bdd0b21655c5d1f2b928839ef0542c4be0e85b44047c5740c1cc73aa3da6c337c194fe34885b84ea0653f90b47bdc34e0e3390eff37c19e82c727d02fb9ca8c11eab1169f2eec234c4bd56699d44065e28cb769a069a1a68f1a69a9528b0ab6f9f675069a3de2688a318ef113ed17d88d94189bc439aadbe9506fa8d561f6a369a06724d0a7508a121661c6c44c85b0d42c74794107b50c9d352269b0ab68aa48aa3618e8b21c830ae8f1ee26e16f85aa6c4191ea91f6e16583fa8452cfe3c4e145a0d6e3c41ec70bec43ad437cfe45aaccf390b70fb4db7cfe29ad347cac7fa2e1a68f8387ba3c85b3d9622e509fc618f185a2d6e1ec539367091f5b889a0ecf2dc693fd043fb0dbe832490720e93c2c49e17513c411f0ba8d1cbb06791f0ba8cac2ae5e85c040a134e0f47978bb2a4b78b8cb1a6b713e699068f85d64639a644c8bc9c9b6f84db7cc765841c2c95b4d1e20e85d1c85ce463cad6f4118e1a6cf10b69bdc42d1350895c2da6c7479135b90116e9d92b2ee8297c4d176fb864a6d))
(br 158
(k 9 14 0x40413ef75b9463dc7badd1b3fb44e11762ec63b0c3dcdf419e648d0550602b7428a718e8f19e207254784fa2dbe9b1bee1236b71763f87f8d9ee33cdf19e6fcd4e145c8cdaa117633916428679de7b9bf531c280cbe4622cd18284299c6fbdc42c04bba08e937c3be868f91ea32823460a2832111b2de0ad11e9fc2127bd06022dd42852e8df10280942851bebb16e8b1963dc8b5b88f94e65c0dbf232067b892c0cf71ef2b5b9031018bbdd960b73851640cf7424fe8307f8bc05be22d774136aac0f368d3490a0b394482ee832107f29e564bc7b79b450a33ca71fc77a2c3f94e3dc20e82676fa6c48cce5d9e62ee8220ebb2b86fb44e13da1c20e81d05be20684d05d29f368830f6870748f76fa0f41908a31668fa96df689fc8394184bbc2ecf343b84bab50d11ee5ba0f414289ca2468a14ce085a0c1ce95d8672144090b2f11e639ede61eca301ea3d2a730bb3084268261a547a7f2d40cf849034268735509410f795c14f368a14ba1074da147f18641e8222683d04ce8f19e33dd25056e3d9073fd86831d24a492d060ebb053c0d162dd065550e31ca723e5e23cc73dbccdad3)
(br 166
(k 9 17 0x4648ca543c6927907f2dde21e6d38393349c7094623e833fcfc38546505393fbdc3f9c27923ed382893a3f0523e93bec37d765b8ff230f397a463ce4e8fb4e123cc7f1564186169a8c3de561f7273dd960a770c9de6798cd747d8fb33859b4602384f11e2959e670becf2384689fc7083fc6ca0bdda305046d253fb45ee6790b203175b89ac05bef114e5b9ef19418f320cbb1c233cc7858df4256e46ee2591be1e71b638df1dea75dcd54240480c2437e024513580cbc3de02212df5dd055642479c6431cb721343508fb7087fb0cfb78cd441e8223f095060ad169a144a542a085970879c6437ccf709640ff254a6569c9e6d142ad43ad1b3dc659460233d021ee8b708f327edf41d171762669ca3d170b2160e192a7ca780c6c5b89cc6e0e46e020fecf37cb784c8c6391b4783daec4793ec779863c256f195089b11620f3748d366714e6781fe0f29455be830b34399e1ed4ef30cf37d063f8cf3bd0745883d04e143aec41d1542519798eb49dd224b07455be9f5a85dbbccf11f80a12df0cb37e02571fe1be53bce1211e53c6cf737e032f16e2124062ef765917077c5e0315425bf41558a1a168cc5442d9f3349c49519478a0c6596f71073cd42c7094b4493883a1d062a12f3fd0c6893e79907274d612df7d93946c1fc2cdbe30d1f018bc9425ef746d1e5bc648b8835b8b323c93bedbe19f0b7488523e371578850c1cb7061c6e5241cf1928f18a8ff3ed0b8ca3c8fa367fa0e23c83894d566e8fade168322a1ee31ca241a3e1623d414548aca60f2b1fe12750ca54183aec41e528487fd447fb8632214c729c8aa128ca3e5e23cc73dbcda66d)
(k 8 15 0x6fa0e8ba5e2d4d37985b9ef371be79ad50a0df4d96f0341cf79cc848b8a141e6e346461be7bc85f62572f11f81a0ef369c940f25abcc419f65aa16423dcf118e7b9ff199c811f2f69847b4d8e3ed2334d9e48dbf130f7ac89f5ac1c285be4793f3d8f73ce5f1792b840828b04fc0cdf7d9a6790f32dda71990811703419f62dda719708638f35d8b76989ca2d3f6fc4c748c729de66f93f5b8cf31c41adda70311e799064fc254231d173a4df3fc0d320e868f1a71f5b85dc7d1774c0de3350ab34d1e2ad0a2d4d374844d16f12acb516a7dc667240c48e12f71fe679eecb0d353884cacff07116344a13850a24e91d0d1f55484cacc33fb7c789a684ba441d167b8cb8cce5064ec87233391e284ba53e1e2ff1de509a7071273bce18ab7d7741)))))
(br 90
(br 112
(k 8 14 0x13f2783a3637cf38a8df28c678d27b9ca54518815083d96683a8cdf3cd2a1f61ee8685166810bb3d8cf418f34386fa0cf340a840f32783a36067cae4a42e53073cd029311b37c8d9be2ce0e679c8a319f070678cb7e5679a569a5d1765f89528443a6c7d8fb38a7e0e494559872b1062accf391065da8444d0341d869b22a1ff438ca7a9291b11ba1c64b3966a1c569a9f6f84da1c9f799b4103392ecba02ecf66197506a10da9b1fe8aa7dbf2d1361e53e548d309f3fc6c4fe730350843a6c9f11b19e4f97e8b102d39ca84e210769a9caf27de602867f072cd023d0f62860e21d665d51883a7c43a068382191340d073f9b4f29b6f88dbdc55bbcbf136df0df61837cf69b24ca15fc1c49b3d0b1d)
(br 130
(k 8 11 0x4fa3a1e69b24c9f689e4a084dc759629d4179a244a8d12565a067acc67d0e42850cb1a2a3448a1c850a3d8e8839c485146748bf33d96f1067cad0ad1869a4197190d383ce45397e85057b2d1227ca38389f24e9cabcf7598f63a2fca310a4f845c2c53b4e730719e4a946cb86a041a2b38e8b34088ebdc3f881345a6a74282ce3ad114e909e268a14518cf65a0e2bccf79a05261465920c42926bb053bacbb24eaf67bcd42256f72fc599e6af1ee6992b658af34de6cf4a88fa049528c2069af30a179c645d9a2508952054674c2c599d224268c9c9524e81839fc16ceb1cd42438398ff070cf3acaf93a86f3409c53e5d)
(k 9 13 0x1be830a953bcc389e63ed076fa7c6f81fcce47c8369c1e7233c65abc34e0ea737e562cc3ae721c47f2136393c1cdf4f9191be6795e5393f2719e5790753b4de65d0a10e29f8392714ed3798a327c499464f9fc4188fa13074f8af26e91a7de72709329e0e518cf2bca779b4cbb3d0df4187129adf4f8cf29d0737c539be42c6fc1d473910b1fc8fac247e7228c7fb1c9e0e6fa7cbb2d0a337cfe14f07698cb15e53a8cdf958539c4a332c30d42df4192724e819c43d9d65990b1fc7183a8c28551a68e2df4fc34a089f28c9b909512a32509f24e8224ea25d68819de61c47f19dbea70ab6fa6c2ede222883d0cb390a1a68a8d1220e8713e26c4dbccdf439b5522970733c36d042ed463cd363dca726eef2fd26455232cd5629d9f2110e3bcdf3dd5629d9ef1428bf29c38dfe778af29cf63bc670f51224f0b45cef3dd66a30f7498af1ee77acd46cb1de13f1ea247bacd4620ca73bcb34fb7c6f9fe3fdde2bca769bcc5983f926bf50869ca4689e6ef1293fb7c3b906508d14496687518bf52d272a4ef15122c419e6a1a6b4d4e2a44fce2bf07f9f8859de59cff398d87f19d3748d2d938ef50dbed14fc1d031d)))
(br 74
(br 112
(k 8 13 0x1be0676faad0b192461167db2c5088b34b7e333922e8386fc4c3dd864dd3f0750913788af32c8f057afcae8715e6f9eeab1ec7d9ee9f8cc94809e634c93a84f62328a95d562acbf07b93bec2866e7d8b350e32df4f87993e80d044fc64720a37dc647dc1441d42828fb1f71907b379570533cac8390720ec38d8ab23282a3ca37b9196fa0c6f9fe83bcc638d3598f755837b1c839eec3518ab236a114659957196fc04bb4d22a8283da84f114645c167234cf71572713e37c9f478f6a1226f19290537c5095641da62bc5991ea382cac1beb33f9468320e559a6f30fe11f051bea151c04bb3d1a628e4e32e6618ec38d855cac7da329f6f861c6c6395ecb37c8d9463c4a120ea36388bb2d5e284a6c64f16fcacba33d071871b37c6784194650c5cc36384d4f29b186a10ceab6fcad0b0d)
(br 88
(k 9 14 0xbf0cb1d65da4f075f8f341df7290bf838f72fe1618e832acbf84d0449e0e22e17f2792a36bb2be163ccc72bc2fcdf41e46bb84a840e6cf7b849d7e63c263633cb30cf7bbed960f74727c2ce4e7bbedbe24efb79c642ecaf938af0eb42bbc65b3c84b7d5610746e5241d41849757e44d1578cf41425fc2c419421cc7b1a2bb5fc1c5597e3dcc70e6af2763a9fdf6cb0bf319363f88cbed074f8ab95976dfa6a4a18efb2ac84a0e9f19e6395e2ccf120c37c8f3abecff4718e4d55e22f4d3fcac50956bb74885c1ccf13e2ac39bed9e20d8e5fa44758df11355b2d9eaf19618ee90cf42e8ecb29627e4f0737df6107470dfa0cade21be37e0f475f9fc8d8ff7485fc9c44d7e7f6f823e16730b1a268f47c689bf433fafe0ebb2ecb43dd1775919a6831c5dafe334d4282a2bb2eafc458fe22cf62134d4a484aed0aa1838949745999e2cd0a31d1b49c67bde9b190f6598fb22d9ef16586395e1fcc72be564f8cf4b5235da840fecf8bbc5d30d)
(br 130
(k 9 16 0x1a632cfe1bcd35189b2832723ea08f6d342a045993e939763ee7222e7bacc7ba2eeb0399770b0ead32a69a1f70b9cc1c699e240c951e2cd070c3808d316f83c2d2740d3440c94618d210785bed033951885b3c4ae8233d6116667d064a2cccf0b3859bc1ee4e19eaf85bee7281658f11a445ec220e67a6c6399e19e3d4fc9cd3a0a05d32d0f6618bf33caf17e7b15e2cca334a823d925505093453e55938cb23ea3186b310637a7cfe28d072cc83d047b08f83b0da62fc5fb0c1bcbf8b8f791a3e30e367f18e45dd6256cb7b851942c38dc6480901a59073de724e5095d8af28c6795e45d1f479cc638c75189157d2c47ce445d1f23707509075faee8a28c848c78da850b0b146558af5f8fb17f0948879c647dce509509a232c4f97e7b17e5187f1553f0715eb3a0c9c809a23d9011d2af2569ca02a385847c05863cc7b2cd07a0b4e9a1ecc31762ecc727c59abdd22bd96166af1a29f51c9c20f4119e7b30d6630d461a2830d1939bd3e7f15e2cc50b3d762ce3627c59a447f11730d42bb838599fcaf6589cbdcc706f6386f478939bd3f0751c2c59a360fefb1be0e33cc72bdd23fcf731c68925a09870751b4e5a5d15e5190a7492720e51ce5f631cf722e21717b8c6c46d0a9484fbee73071a645a2ee9488c73dc24e7bbae731b0c39cc1c4e4bae95089c90b1b19ecb22e42d1767ba5e30d)
(k 8 13 0x5f9a61b5f69117e699f6d110739946488c23a47b1766185db0da68f36a843a522273071a6e950c3407dafd3e32d565d03db2c4fc1df7391a6e948884aecc313921261aee0e8f0c730d769ca8c7f93e1870763ba5432d17e27295967073cda6127a8bee3228c730c779a1542084bce82d32867a20f4107ad1197470c2424fb93863a8ccb09f93c1ec632d07a397461941a3ba485a26838a3618a1a3f0b44d0768885b2c8aa8c27cfe7b847d664d9fda663837b1c9f51c1df739968b30eb50ce421543070f64656667b2c69ba61a81))))
(br 142
(br 105
(k 9 14 0x166f7143070e14d8839d542bf2ac3c4e14d93557480ab27550b3c7b99e42c59adcf71c3075195950823dfe77836d64a09a4e167a6c479fe6381e4ea50a1ddea39998449841e9e7bc04f122a83966813851e0ef59895bdd9e8f5585bc7c809eeef08fa0c1c77880d060eb3519bc168d2498c740879a04a12acda3bcbf3d8e14147ba8c1e505505029b2860e1c2789d4a10f71a47547aad9e8b0439d54207b9f817ceb3f85a06a15b84db850b1ec28dc31563863a84a37f89b7b826e828105f23d464bd1f282bf0f28f4db84054a865f1eee33927f513a85f50c8f2fdc2a183b0c435228090726a36d047b91533de61b4b38d94183c044950e2cd5640d9ef1348f32aa9fadc5ba5e79c5481b3c4794286c1dc246ca0a321fd4223ef32fc8d150a89431b77880addeeb31162fa1a5991e0f7a092733d44f24e52722c8697e0a50c1d02a7)
(br 95
(k 8 13 0x37c81996cf2822832740d43071524d94e41d4221ca709b6194eb714e58942a0c1e0629d7612555443d0e2683b85bf3f10b749032ec81a8461a6c63976a7838898813862a0e6813860e9b6f9e4479be246df10270a3d522045d53881b0c8aa0edf1be6903d95d8ac4d076fb8536670794dd2530e0e45cdf20478a3d520b13c62e23dbf15558555054090d58a454e22e539fc618bb3dcfc3f977230e61ecbb9294e10ca761c1d431b1524d94e3886d41ccf14f238084d94ecf7884d284ab0ef4149fc654e674090519e3dbc4a928467aac5587b5399c53956830ab8d9bebb7085bb3c78a0e3daa43c62a4160e67a6cea1133d8d2a720c751260c70750aed628b)
(k 9 15 0x14eff16f0337c0a95bc7d0d448da19692ac566f71fe6391942ce1478749013860ec707545b3d3623e7fa06f349c80a6c83b854e29c41e4246cf770b0c26ca33a8a72eadc4590353b3d063dc8f96e7b21a5050185a4e70c1cb31e67b8839e7212064e3dd6e16f3f41cf770a9c0f50223cb3909330d6479671b3de021ad1f23dc2a937c144988b37d6e24cf76386fb85860872ddee67c945b8691d59e8b18e7f87f9d5eec310e3d87bb3cd21eec32b2cf1ee3dd9e833ab7d36166871128ab1c1e53637cf76591547b0d461de40d6ecf0f75b9be40d9ee1538b333c678cb2cd262cd47211de29e465999f0d58bc413653cdcb724e4e5c23dd6e3dca72dc8d9ee90ac66f07639173fc4fc71a6e91cbe36b70e18db1c14e5f9192f23e9fa5eb759bdc50d0b386367b842eb31b152f79b8f791c1d862ec53c0c4d9174cd7641ca7819e420699c35628b2064060e45d6ef767a8416e48dbe75246691e65b9de7b91b3dd0d48dbee1448e12dc65bfc8d916ef1de708e10f147c6d96df8a8f711733878a328f7bb7d660f233c9cbb14f030266ff78a3cce26cf2df045cff47d0ce25b9c277a2c7088b167175b849a666f45d961c28f21a52e029b6fbdd9eab)))
(br 134
(k 9 15 0x1a69199e3c869a463237cb7509190ce4595122ca8b7e32bf34c7d8bf6f9e430c59a0f517d83ee16978f69169a8c5f9de5b9551e5be1ee69ace5eab17e5b9be34c69d360e3a5072de162ce5e34cb73d875a0e81b7c37d0383d446fc2483bdc2ddd683b4d86a13aca42cc8f07b61add4219eab0eb3dd9e33d8e3dd095ba86562363c56ea71f65f917788f746e32930c78da0e46cf74256ea10f72dd1b8c8a733de2424f746d432b196425d28d9093dc2de171ba6d55061eefb1d6bf07ba2ecb2dd0655829e9b1b5fc648d845d7f1b3de9af1488cf19e50c84c1e46a14648aa46246a174a0ebf5dac41bebf4d84d986df46d421863db7c8b8bf3fccf658fb838b72a6ab30dbe284ab8dd1d064cc83a8c41d4278b1c418fb3c4795183d9e5365584cd9e61d8c3dd4542df1571b16e2860ed3958a32aca107b50956df5db8446d073a68e3a50795a721273dd9ecb1a6919f7074d8909e33920d4e17e7d8b768a6c5b9fea316e2fe72236b741976a73d91b11b75afcff08f1fd6675bdc6889cb4d4f0724e49d337490349cf726d96cfa98cf20c6888345afc8d88f21dee639173456ea320e5663633c8b3ee72a1858bf18e7ba0c3acbb379a6a32363c67234cf746d0634ce15da9c13983c6c7fbdcea14f1b3dd0631d075da858705)
(k 9 14 0xab2fcd31061fe8b37d7e3cda62fcdf3ddf7194d9174d448cd389a0f251be5b8b79fc6542e108cafcd33c5365590925e3dc6d0742ccf11b34e1634e12b72164e60e2dcdf8486394d2f8db0d42136bf14e26e82d32ac23c9b29d7e699414bd57191a68487b30d0b8da0231c6396e41c5753b4de6a14087891b49cff3ecdf3de32ab1564557e699e234cf71e641b7e329b1766f8b72ee7e42d074587dc650b41da642c7b30e36a1708212b73d8b78585b9ec34d6f0b9aa8441da62563ade6d35192f1d74155869cbd0b4ac638fb29da6f350a048c83cdf71953883b4cf111f191e6fb5183da36ff1065dc2d0711f998858f72537e370150b84938f7419e62fca1859272fca1838a141c58dee3ce4efb94848976bf1e6fb1565b9065d9e6a1848b31befb0f759d1c7b9f72b3ce32b117646ceb2ed7e212bb678cf638c70f661bad6e3dc7ba3e93b3c3dd6645dd741559015c4d120ee1236799a68112734e0e23ed3798938f38fb4d6f4118e285d65d9ec91a361431b34e5638576c35388badcc724e187398dc1c1fdf61fd6622f412730b47bdc47927838f6ff282287419585bd05e634d1b0b7a0bde031f51c14bb4d282245015f87b30d410ba656982e98e42483a9da6f350829de631ccf5dc9c48de6b70df759665446722d0967aac4889328576bf26af1588a08f6d30839eeb31eda6a30f3699075fa6c678b33accfa0aac2fccf558a33d8a36182fd42539ec6397e53d064e0b38db4481106a30de53aacfe202a721241ceb2cdef4114650b0d6e3fccf1021671f41e8261a9c83907478f759a3ea3699760b3d))))))))
(br 90
(br 142
(br 121
(k 9 15 0x50967191111e3034dc7c70952518fa34d4247d0f59c1c285961ee182ab81b2e3e2ee2628c498fa50b4cbb83bfc0d63ec461e2668b65933425460e34327e6894a6b13356cfa50a8c0db55889429b69bbc8994a598304678fa3443bbd563bd460ce1826b22287c7d0ed14db7c8390745887529422944e9ec43cbb3dd4a87598b3127105445eea992927152f78cb2c4dd764661f130d3938d3438d333bbc68845508c13451a778339eeb328552304418bf43285a70749b3c4993623e89a3287274448891cd560b633a24cf89a328d1ee1e31f49cf746a6d9622a8d2ac4e94287136918446569326e2ad37788109b60a341d61287a4c26c9360bddc6af0a530487b3e6e14a60b7d3637c26e678cc3d661354650e93966235370f8f8ff3ddc64f455a2a5d8cf2ae4f0910e2ae4e8c927918cf9bc4452a2b0f7787126c9390e4dacc7ba4ea5a1e26d6617542930a192aa48184ddde5f10922d239e9c577432a2a0a2228c54c3c174e651c9da24eca0cfc1533f49c8f4b0f23391190cdc33a4f230e63d88717c794242f88e8b38c3d767d83a7c26b3d465fe234876f84693793a32ff7188d11a235126f11644aac8888184c65de0ce50d168127cef09f338349f516a9038a2c9b99cfa8fa360e2bc88b7c22e0707116ef678cf142a51279199f1102fa348324ca4a2c6a20c90941484e12c9029312fa1a2cfa234a58f8a521c9350c1da619ea6b7c5351a6719ea6a2c22e3f030812ce3241c50e0f27919551ff432ce970908b6788b7f86722c46b4e3f05091b7ccf35841d16ff1a6ef33e8637d66232919a7331a7278fc45a2a7)
(br 119
(br 111
(k 7 10 0xa511aab08d33a6c98a66919669f13e4d9669d15e14a77519361cc8a9dd3e26c3a87d91a8c4e936bf27d0f0b0a32ce22f70a55d94e0d1384fa734f889cc536205171d491a1ce15189f59c1c26cce4f95626ca32ac9f3a90748c9f29d0229d2314e4dc1d1b0d)
(k 9 15 0x2199e8b2ecb308767832a1d66a113d43976a50e13c59e3c566930e149832a7a4491cb33f90d4395543452d0ceeab06791a52bc5fe2948a96681848788f134b3c408d32386a9c4588b5d8cf4996610e1a7433ba343dd9e935590f43459a1ad34d84f5ee86b4c166d39d9c234d9e6711a70844a1b4355aed4f110a9285165d88759891a2c5d869c5469aed168d21d4e1c68b1a2731c659aed3e4c410f0d46b4d3614ab31662ca6e93113284a74593646d0f49afc5396610d53a06a22ce822cd0d88840c3542d308150886a354e528a92ccbf222cf49aed0b0726214b274561210a93c8c3a843a1445ed673ce502b386843642509d41cf0d3aa1c9390a8aa7e73a0443a960e29a810a22f96639d3f83a1cab16617c7baceaa2cd07869d62221c8922e43c54a514d529110fad38ac241a893a7cfa2062e4c41bd099fa4e7d43c1da22949b9ceb30eb070771f62a4254a10c73c260e9307f29d66204758394a85084a22e74093739d4a21ae721a7755a2576a310e49844a8c88a0e86a6c9c8cf4286f113373393123298cfd5545e1e9311246cf742aacd23dc5990e1fcaf21e4e9ca844367241c9199e4ea3055cf67eaaaa5022a422c7f2c8789a2cf33a4c225e2af22a43de28f8b6a62f12c8af86a6c59d0d8d8719fe1e3fd0d5789338deeab4693349caf3dc998b3939ef193c47190d4c5270f22a22a98cb4f1ab9234dcf18d88cc250d93893c6537262f17b98c4661246622465e33f119598bf465095088519e71a8a621ff3145445926cf7888da7e8722b370cf2cd3a47d462cccf499372709359bde235520e10b67bc53a5795611737067c9e23554988aa23554db44ea48443e428508528c939cd5687c254acb))
(br 123
(br 101
(k 8 14 0x8fc1410f3f4c4d246bc437d4b838499a46fa35830d13642840a4c9b09b8f89b92c441a4754991a1d5370da58a326d0d6f87fa8c930da494ea9b2628d13633d1b0d78d442249b28305a689b888af718ab4f4e34ac40a2278a0a7f26e4a14252acc3fa8c43a6c20cfe67a4e0e0d246a6c51927070a34089b4688d26d5649cae1b2724e819be1fccf37e0e2bc87274a324c6fa6e1b0b078867989d4a54d84d93f9ea63112cc4485d9890559c949ea622cc285272982c1cfe0f18287588a0e9367aa446902294a11bea38b8df24e78a8c3a8df46a6ca53381e288914ea40cfc9894286bfc1d61a50855a1e81599fc999273c6a628696cf4984c4ea9b08d4485d989312860e21e811a475599fc0ff4b19c889d52645b3d5319)
(k 9 16 0x8dacc28566cf26221d66a31314d89b5989f2cd9edf13e27d0246841aac3ba329f24e8c9a6a38f8af28c498a89dc8346aac5188d4989341a7e5614687204578fe9312b93a164ae329f5988706fdbc4ce3e55e6e674384accf5729f2f499a44f8afab8af9789f33851256676fa3536c102acce0ba3e9fc6751c9c40c944d95657b8582e309b0e11d697274990f2850e29449c9cae96d23f419391f81a1d462cc2f88d04fa5a06794d8b32850d93a4d3e0f228531436526f13654828cde41aa4fa17c9b20d4259cfc96a4641c7c4d971465530f0718c93615b379f5c28192d4dc60db43394741938384fa5f1c5529f0235069d439461dcb320d3e4dd361069d10ea307d9ba7c9ba6dc2df6184990aa308552a6c549090ea855084c4de42cfd4607170a845c56b5be970d4d842cfc529530f59a1c5085f4590513f8f8fae14692f27e6f499055283e96650cfd0ea7698384949c4fa8307f0ff2724ea5a071938452942d360a4c438e10fa949c53e4988552acd9f07))
(br 120
(k 9 12 0x70afce30ab29d9f0d12742c3eaaa93c3cf617e539ce7b89853b3c5f8871d54d7390b679ee1b1115e29cb326dce718a720a85abc81a16828e32171f52b9da2a313342d361571f2fc4f93ab3087999669b2623e89ba188d13e53a0c4ce9a9b95bfc19e9f2fc9b958bf2bca326e3f0b6881b4c370833a7ec33aa6c42ce161a744f5765793653a3421d765994e4ed36a5898872accf2565792b4f8c32fccf4e90b22685cc536750a1c2d3650d4e0e795a7cab14f50ea2a79184ad06ab2569f29d9e8d86b7c1169b9fa328f845c0d1b9894303aa74a1858509ec897fa1c50d238f89fc3dc68991386a355e1d4a127421a673aa6c458ff42d032253a1ed428721e13b0f3f916935f8af10e3fd0b434ea9b0869fcea2630b1233ac350e9d10d579434351f4d8a1bfd0d55a35be43433cfc399033f8ff33b4433916a90eaa10ea9f90b319a25990349c8b05d81a1d7e9d12733a320cea94351987a4d9ecb)
(k 9 14 0x14b49e9a9ca2446c555ecb0ab0ea3ea4ca6847d093bd55568d57b04235761c4a32ed3f07143718a5a8c9eaec4d90a28576d3838df47c2bcab60c4c4c5266f9435183e8eea326da7078883dc9c50d3698a8c4da8628ca726e62df10b4990b518c36f89310e3ba8c1d6969b69c1e1a29c9b2622ad831324a60b8c1f5a62ce4fcbf3d13e7d26275a185393e27ce2345413f937431265387f4db4e13070a79184fa6ca73d94613e4dcc5be10a1eca33a87b4693638d0c49887538871d536d383c360617f0d14253b8c4d9125985393659c95a21173fd1f3fd0d0b71a8c2a53e24c735f9862cc9b87850a82216427f2424f87350c2c484fa2850aa95d8a4a7a1c52146edaa910e4f8ce4d8ff27ce24849db44ff430fe4f8505493ecb52168c2d4621b3924a24c9b2ce1e40d041f48751b44599361d54610ea329ca1a6ce32169c1c9e8c327cb316d85a8c1dd4659b4e0e28c8591f50cfe9f0772fe8659a4c8d68b060ae7)))))
(br 130
(br 121
(br 103
(k 8 14 0x12a871061ee284a793c64d320ea943d4c838eb8c9262cc83aed2a7b075a4e478c9433ace254a7c2cd2a5094a232691c53e05b4388c96cf6a10675995e9524c254a1206321065b1cce29f2ecf410295152939278ca8422d02a72b8d324e54b44939a7251261c517192323465219725216836d0a72be4e3dcaf22e333d3489524e2bd278ca8443d1b0cf2759aa43395e3ed16a73d8d11d69395e49cce29a812ac6484839c9e0e13d39c9da271127839f6a94f9f4484f64f94113e719a83dabca08f72528221d5e282675987b53c4c1cd2a908e307939a69d09f958a2a1c3053f278f88fa2d4e4642aef112b278fabd9616733a4c872bc75a9e261458cbdd0f1ff2113948541498c14e521183414f94f27838d11a33f0a790b4c9c961465394098255ca790abdf68d)
(k 9 15 0x32c2859659c642ad5316741235971f23e47d961f5a61524f0ce34d05670720e41ccb1428fa6c839767a26cd34e883232fb2eccb3e8d323e7daacbb46bfc49da634cde1a468a34839bdee5148cd749d0bf3d07d4090e19c8b52852b4c9e2ecd337d4c839462e88520e5d43957410ba3e93a7b176698344ded30debb9d91541d1622c8da4e6706768b4cbe8d8f88ca4f3d20e41e4e8c9f4839c68fa342243da967a117430be2ec8ba688b9ec7d1ad17fa9c07b2ce4e8fa8632498e3166874a865a1c4a9742cca1659c6819e84ac9c24e8724c7b7db4cfa1f6d34e92747c0e240d864efb21e4cd0f8f8558b71f3ec7b93927918a2d5d0f1438ca3eff1364ac9e2acb24e7ba26099a4e734ab2c33a6e3e24ecb10f1bc5793a6dd20e64995d5144d9274d3384ad34af277db051aaf24e464aa21c16c7368a04e221c71a05521c468a544a9021668168868a54a10f768a063241c1672768a04e25d9e82e88387bd754d4f5667168c9c455210ab2783858e4f070b338bdda31908cbfdc624e670a73f22e0e3fca6a9487a4e7bc1da2a93e8714e8ff1c62e8a647e8224e538886727e5390c1c4adee4f47bc7d4e2327ba3f4d1ee399754a2ec90a830f3dc399450bf41339ef2783b44958f71cc1acce39c9e3e43d2710310727a0c7dd20338af5d0732b8cf4d57c9df611f939d647def5d14550e4247e836d23f3d83b051a9f))
(br 116
(k 9 17 0x28c9b13952886ce582cb0a983aec41e722947b24f3d0d343c1c4393552bfd76a714669883a8c9b3f850c34d326ac114a4d8f1469a641d82679c92719c49c9b619fc4d966d3958a52ac12a8769ace1e29ce3077439e250a9424c8787acc25b1b3fd261524acb51143c1d76e712a3c4710fb9389b89b051a254931113c62a7589323e73d0c899cf351272760a36562548713a4aa4c4462a7589b24d1360a361eaf0869d53626ca911b4b4c13aa841d5829d43843d829d20cbb0a18382ca7582754992b1530f1c44e8e749d361fd522a61f11086cac86a0d0f4db051abf0959389ba0e939165918475a0e93a84f13e894a4a93b053a23ef13061a14aff1c652b9c3d94a59c9ca18b347e767f87d2544ad04a193c1c7fa1e43d1f3edce12b4a974166691d4b29d4364e57487a550d2ba4aa1b2783b04fe17193c1c4e84fee27d27516bf0871fcba08b298683f9a53ac13883c8793ac3536044646bf41d0e5d2222e94a7d548eb0931ce4f071c48fa4e87a2a43c19d7f277590f3ad2783c44f1083d0449d07a09e52a12b8da3eff0bf8da3ee79a92786b051a9f)
(br 101
(k 8 11 0x10f21e2362aaf045c3c4ea25155f88fa34515158f9157f8d14364e7512338d1346c3d5e40c17f2786ce48d89d2543aa355f2b0469266727459abe4f0f67bc42ac41d2669234fe296819ff192868ca4b27678465824b529839fc59abc92a4e8cb3c43632ff3a9071564991ac1034a0d2655acc59abc435561567f216254a593a0d6611a591074321b1905f106693f8cf2749b3e562bc30cfe9b20e5999ea90a992c2e1ef7)
(br 96
(k 9 13 0x5fc4c27e82276730713f1f024e4e8d3388ba367211aab2bd9e13946a6d7e2428fa4b372c292c9c93c1d3efb0674d94249d3e43c3b942235562355ecf09da3942bf8984d9068d25a49e7a1dc8ca5293a0e864f5421033d24e9d59a7e0e234469ff3943c4cd190511a5373946afc4988d24e562ad065fb3c2bf39879432fc9ca3294a6dfe4ac46934791365fa8729938792164d89b93ca60e9f86bac27e5643c499372b0e28c93623f4110640cae4e9f9e8a189b8fa7d1a20c9b2828fa7c90869d7495c9e4a9d08d3f99e2cccf958d387893247432cc175668fd7452d430b363a0c9d3f3d8382364f1949529156cf13a4685f2ad9e57cac27490a328d2794324a9d14b49e32286b1c9e434d95a7df633c4a4d28592146cad0f0794d91a9394340ca1a8aa6c9e421e453656535472fa063209d9d7574dd76529f86bdc41e4217e9d928d31fcaf12650afc34d2650d4659c1c1fc46abe860af4699e4e2764afb9c87f0b2bf2ccab075498b0bed1aaf958b308d5595e59c4d078792b25a16651c9e7a1cd1b1f014e5aff3f8eb8591b0707b1ce160e32d2764e1463fca7430a7273f92740c732420671fe43434e64e5346bed3ee7)
(br 81
(k 8 13 0x5d68a94fef729c3dc90b9e0e751f63ed5e435fe1fe1bd66d338cfb0ff4490226c42e9eb30ff69c1ceb0d73ce416634cfe4a27670a14a949e0e0eb2c9fe935387557cac7590711983b8dfe1eca72cc4ee3e7f850d0cff4ecff07090ac69da0f4329b1f3fb8dcebb1273ddd659852966e712b47d4a24b2759bdda20f67bb45f604f4fb1b4954a59b9cf771854cb4ff24243a767f8e285888a36909f552e71111633ed05524ac8fa86495674193bdc8888890343434b38c82cc8392d0616548e2eb13f3dcfa27e7d7db860e9f)
(k 9 14 0x52b445397e295cee30a733da22fca771a347592b16653bdc53b9da22fc61bdc498bb53b9dc74d053942cf39c2a57ef1898bf29c19e935994ef714ee7688f70c3a68bb52b9dc73d17e2ccab29d9e12b53b3c2354ebf7582b32b59b3dee2acbf29c5fbadcf0d0fb928fb4a8fa1ce5fa6c95976a746833e26eb3dc59b9e7a17eeb33c26ccee717e678408ff46a9dd62cceb73cac2354e3acb373aee1a0a76797713092abe564fbec2fca75d86795e5f8a75dc5e1af114d938bf0fa4a94e4eb3e2633cbf24e9c90623576a724e9f86bac0e69f8f9432ce562cd39166758981f52557cac99a069f7d8af24e9b1274dce4499274ad367527c4f94353aee1ae73dc444597e699c634df64e52b2ec6189b21aa746afdd61fd3f3fc26e7e33bac2cd524dc3c38c875d9262ed4f1b1418d84993621d67418789ed0cb343672d373859b3c5987f1bd4e385272cd9f2b0a0b4d6626cd30fae161c3dee0bf8dcac8dce45f93d2cb4c48576e30e34fa4e275a6fb17e538a94f8b330e1e2da9e921444faa924250c2c90a3438d52ff5d84d967390b389c3c8f8be7faeda6e713653888a828d22270a6c8688ba1a9ca15f89fa0c1534b1532b49a86bb4fbacf61ee6197ea107bb3d665fa747b8ada8e8f8fed37388d39c2cbad7e9b1d638c69bece73ae721ec9da3656a7121465c638d277d9ce2a4486bae10cf419865954b59c9dee50cad9cc7ba164e4459beb6c375a7ce307))))))
(br 134
(br 136
(br 93
(k 7 10 0xbf41c83bfc5452d938a993ea714b4ed3f078c8a30ee9f85bac49c59c6c55b7d2a20e8b538df4f88b8e753acc8bc1ca5a5aeb51bbc20edf0771fe0e59b9c978759de16225ceef51885bc4ff29650d0b7388ca1638d2dd70714b839fe41dd2ef4f9d47fa0e2271715646c53ea32344d4edf788890e234d4f07778a58ef41dbe9f2461fe77d8c38d462e106df55848cce859da9dd68d)
(k 9 16 0x28c789bea71e2759de545ce9b136850cf789d677a544a98627473a6d0e41cf139c42bbd26451ce3bd6660877a4dd7350a72fc34d4f07758df7d89323693a5e41dcea329a97a9dde8115e34cdf4d95626e99b7df639caf0f6df7889b2bca710753936d377893a6634e3e9b2ac5f9a6a775a3434e7639ceba1834dce67a4c8a3acfb1be1ce9375bfe6a3ec4994e51bad020eb5f8ad9d683d7c30e4e99d35be9b1d6739f678abc1be511a71775a9c7faad1b2b1d62fcb34e8d3044b9d5e7b1decb498df12f69bbc3ae0ee7518819d65195ee711adf20e75bfc3ad7e739ec41dde1ecb33ac7f9d70773b4d3633cb31beab0eb6795e2fcaf73a4ca30eb5f8fb0eeff3ad076f87f9e2af34c428f6eb156df73a6e56751365388733c8a37ca79a8a329c5194eeb15637d4653bdd0219e3ad7e9d17e32dee11283d4d0b1edbe9b1ee6fa8cea20e1d5d6bf08fa1cab60bdc5f8750f793a3e874d94e304eb55b7d1a830a71c6be419566790e1ed364a83d88b38a1ccf3e88b0be45ca44189b3bcf33b08648cc14e63e37d36871de3ae3ecf228b3304eb1d6951829d9a88196683b9ca58ff23f078c91f52e4e0e79cca4cf53616eb1463fd824cd3716683d2dbef71271ccff609466fbbd023dceb40c839d6e928c838f7599077591942c7dcd59edf0fb6f8eb7f8f19388fbae0e1a30b1c47f1be81a6dce7b3a896bacf720640e0e19dd6e90a226c871d60e1dc6b26c752add6df052ceeff29707758733fdde0ef4b7b8abbdcff438ff0a6ef136f755b051a9f))
(k 9 14 0x33ce73fdd6d119e77895b3d4ef121e4e455c3c51cbe43cf6af0339c5561c55ecf78b2c256cf7d9de20c9b29cef40dd61364654eeb038a7d9efb688878e795a6ca70a726e9a8d95f1514e0e2d14f8a7a9d77231564e43bcad5e20cacbed3e0b32b27c8353b3c20d56067924ef2b4f92b4d86787155977331772319e8353bade2df04db7ca7256af27ce778ba44e5fe2fd06206ff4f8bf19e4e57e6f99c5f99e83081b3cee4e4ce1ddbe37e4e9f7589b043abe674d91355c3c938536f8df2e2791d691a3655ce993d54e69f77b044188351833da283ce525534c152d3e2cc59b7c5d93e3fcfe858ff69c1dce2bce71a6a717e49d3ec11191770b50893a32a74ad3edf0bb37cbf508df518739c4d353860c641ee7260c2c73a1ea69c53f07758eb19edf2561272b67b2c3f841b0d424992b5194e24e714fc1c8795e2566720d265194b1fc7fc650b29a7fc9d3ec17b8af1d659bdc272eb2ccee4db9c2324d9ec2ee5a2ee1e714f89b1a64d8a142b0ca312740ce29f7b8bb2742ee16931d63f881aece29f09f21ce23fa8c4393a498eb51b4c698851c6069b73c1c12f42d267f838872bca6c9c30cfe8559b2c1ee83618c32fd0e1f6759ee850ee1ee7183a1d4634421d4238b0d3a10e3f9dc830739f707858fb3fce4838f73fc9448df6759661fc6f839c53e10aff20e8aa6268beceb1868392b98bdd36df06fa8c9b1be9f838bf3fc4f8d34d89b27ce307908bf26c9d13eeb17e75c0c4f8df3ae16938fe37d0348d0f1bf2d4d90f2fda70750ba4eb29))
(br 138
(br 70
(k 9 15 0x27d82e93c474982ef1e26589da7ccf609213c4c16fbec7da0e6f9e61be65bbc24e83a7ca740bcce9908ef3ece978871bcc4d99e1353efb0674d8731fe49de6674fbbd834d0cb37dfe465e619e4f94e49d5ef32869697e5b6b2df7d85fa564f87da06bf38ba6623bc2daabce5f6df2860ab27e1e718f8717dbcce9908585197dbcc4fc4ad1938abdf6df1de21eab678fb4ad0f26dbe1c55ecb1f6e97884fba43aa1e48c531311ae16734fbbc3fcdf8c8d621c9b21eaf27e3e74bcd83350df22e28c1dd641c8389b2ae1edf32dde21e77b7c33caf87b2de221e19d2314c85a0e734fbbd821368cabc6f99e57857a36ff37d4f1327a24e9f29ca64293d28bbc49d5e3fd4ee30bb4f93d2ecd3538a3071de6f835bbcdf55887c7c33c4c116794a936ef06793b8d5e1acab99d2741d3ec179d0426a93abde62fca727c4f90350d4ebb087cf53e23ed353bce0e2a44dd542fe8669a0e6729a8b898aaa9b2aceb2b09365936579570f123262aa9cd829f1a64f869a9d0a58dbebb093aecd3a18a0c9d458f893a6d2baa9174ac8da3e45e474522e8d91b34e3eff9ebcdde43c3fe9a1366a34caf37e8af313e65cc457a1e7f84394c5f9a66732c95bcdde27e9bd153b6fd55f637c559be41d2f2a57e57cac8391b26a33bad035fa7c2ad335787dabda6484aa8a2a95fc3c4f92b4f49b5790720e8fcf54ef374c4478849b042ac9b10f33afd8226c2c2595da9dbf1315ee37f8bb1771b04d99d0b578a1c2d3e87b042869f26e16df778df27aa70a79e8a78c86b21e1ce4e9f2862549b8fabd82ef1275786753b8de634c8d9be26da7390a0a6293609be9f17e4d8df538b1a86c137d3e87bbc226164753ca6d7e4f91334d4eeb11f4f91f53bce0ee1)
(br 62
(k 9 15 0xe2a330483bac6089f6fbecbe98214ee341e9af3079b05261f6af1f6df5183fce21c5d7071f6df20ef30fe38a42e94f9d433c799be77accaf4a85d9e6875185da1d4e2ec4ad0769bcc79bbd2614c67c1cd120e33df677877a4f0779d953e4ac69c1c49d3ef30d379bec27c4994628d3f4daa90f2ec4994e51bcc799469f9ebbd023bc41e163dafc9315e6f90b77a8c3890b2170717eef408bf41d521beef68a7ceb1119e1fe7b41d7e0f6bf1e6b34a926257071de69bcd4e094a42757f8a779c1c43976ef518e31be4f5e6ef0eb94921534759e729459298d9411d679d94518a34d3ca7f074fb845d9960a6c2dd2bb2565da8c5d9d2609fc28d0f85a1dde0feb30fea31075da1dbe42c8b1a2659829367870a1470b7c3c576e9232779216987b70bcd4e41cdf3cce10ef788e341dc21dedf68d346f883aa4e179c9442e529094d78ba53ea5)
(k 9 15 0x3fcf33a44a9530713e27c8d916f343d0eef08399c0cf4d83a7cf34ab843acef3a4f3458a6bbcf3448d156477d050aa51a2548fb10eef4a84d8e954c44ea1464d8e34f952ff708519963bd828b21d4b2d1a210b6f90b2a59e5788777a545d93d79a9c958df4186faac6fa1e1e1073bda6874f5e69b0fe778e94d8ef4a8839ed529f068b7c7989bb4dde6fa1d363a426cceef083074f9d6220fb3be220ef9ec4434cef465174d79a9c2cc49ec2fb838f320efb29a53453aa833bce7aef88a7d021562fcf62adbe79a5421e69a1e0e30dbe79a6c798e32cc94c6c8b166a18eb3ce9a794fe0e9f708e1090a2c7b538709ed0e20e674fbcc7d9de0ee53c4d073bcfb438968ff33b4536df1163cd0ecb1f63cd4e3ec79c1d9e34475c1c33bedbe3c54138470db421ca74090fa0d55de3cc68beca09a270cfc5399e385de8b1c279b4eba1a2eb10fa0bbc9abce7a8505da9c9f4590e535299081de7f9f9174d78ba54a6d)))
(br 150
(br 136
(br 93
(k 7 11 0xe90df5388d10b288ea7d147432cd3e1464f9f49512a5d1214f89327d527574c1c4c4a789849a7c69a1695b9c3690b4ad524acc60e226a7152bf13e9392a1d5530774bfc53898a868b469310fb432cd3e20e59a7c4a8fa937488d13b59a7dbe41cb30344a3073acfa930671ddd61fc9f598692fa5546ef)
(k 9 16 0x12a6924c81131539368d0a746bac33e264dd07093a9bbc4a95313988c133ceb19e305cf131cf0726aefa1bfc408df468930ff9fa1c4e92a7b2366a1524a9a441da64fd076fa3536fb1be1f6ab1f628dde814a84cdfeab4d87f9de771f677a047daa4738cf77a543fd07738eb3ed9e33dde9d49893bbc4d89b7486fa9dd70709e29c74a4e4e549beff06993c739cd5e29c9b6fbed1b2b077152bf26e2683849acc3fce742d53310477fd55de1a66faa433caaa1d534b0f65999f3526df61fe7daac3b8fe9d0e72fcaf37d1a9b17e678cf7f9d2758eb33c748fb077787db05ce93959d43a9be09e5f9bf0775889cc4cf20eeb37c279522352b6fba5fe3fccf15621d4653936246ab29d1adf7d83a91acb1193ed023a8fb46b7dee830ef6591a3dc6797efb3bc69c1d3a3bcf741c9d20e8d4d8cb41c6992659bbc4e91a9a9074dbee7241c83ba45997e67bec749072cd96ef3981b5364aba48399633bbe4e1f67787f59a54619669d1f610e951869d348ea3ed0746a6dbe106df1561fd665d1071337d9ed7e262fb55a341ed075f99e8b1d2166f733d963bce73ece983a4c6f9c21ecea9b54c3c609d61bef7688a18b34087d2164997459a047e1f48d1668128685b44a23abac938710ba3ab7e62296df598a987bde0e2524c4eb5fbfc399be9388d1d5530774923262732cc839d6e924648e4e2832759859d5d2b39b049e89a4e92a21647073289f5a2a324659875a8c358fb2368b7dde43c39d07a5a8c1c47f2e8ea469c22ab3f43e6a13483a35369c873abc73a8cf7a593c3a66e28d337387f42d0f839cc7493343cf639cf741d46a907f20d9e13b3facc8c93770a1683a58439ec4a96341b3e6a1a46d1d48d4db7df69f))
(k 8 14 0x26c9f0ab6784ed2f93a355e2bd0f2726725f274fbec0e333a35561f4754984e51a674d8934fbfc21c9f2edde4bcf70eaaf3bc9f7d9390fb3a93ec112f3eaedfea31464f9ee29c9b7f8a71468708736a6c679063053653a344682d52d3567a7df6df1ee097bbceac10eb07a383edcec104bcffa1a32a5b8c1d3e11b074d6561074fb9c39cbf6089f83bac28c4fa824ae6b570a54fcbd82146a5838a565bbce610268a94a0a53070f74087fa56f73bd4acb04091a677183a93f297d9411574bd1b3577b064e1212054aef1c61c48d758a577c1d770921e26c4dcfcc17f90f27c5193e4db7c69aee0e20f4110f27cc1a0c251ae9))
(br 112
(k 8 13 0x30cbf1263ea9c0db4d87885acc879f6329f09330c21d6621d3630ce32cd3e6d1be6794a1475d3aa568786f49d4b28cdf4f9f60ef722629e0ef30df446567985595e5fa5479a4e1e37ccf1be79abc37d36bf28e9fa865fa7c4a8f74d90f27f073dd3f1109b959e62ac439be9b2bc3d90ebf879074cc2897e21ccf0f182f749c3d907958f350e32df4fd34da485334fc879ef4b276a3a7edf1be6797e25e7f37d46538a337cf34fd746f89f7b89fddc4fd8e1e3cc9f93d345194e1e63dc3cf7266df4fc44fafb03dd34e387861b7e2624c6797e851e62fc9fa7dbe6d17e6190f29b114f9f5f6f1)
(br 136
(k 9 14 0x5599e578cf5da545d88979a9c95a1e29c8779a6c4a9529f0bb27ce9819ee14f3526de73d0832ec465271ee9af35386f8b3759e74d0dfa6bed3e81069bdc978f6df39c6f92b73d35361ecfb1f674d353e75083bacfb0cf4fbdc579be6794f49d074fa7af3b2814ebb8984fcbb4fd360eeb3ec2a61e033d8e9b074fbdc15e5395c5794e7b014c7abb83a7e9af340839e0e39d02a320e0e30790a7c0f6f13ad7e37d463ecbf1e67bc1d3ea93a9f43ee561667d8a983a1de63acf13ec33c7b9fd66578a955c3c37ccf2fd07759e274aec6f83dacd9e21d5ef34a884becf120eeb0b33a459bae7a152cb3c4e93eceba6c3c759ce74aec1534f538a75785364e7b67bcd261d30313b75c1c9590f41ec6fb2ae53bdca19d63e8a741cf720f27389071eea754bcc819ee3ae0e41c7179cf48fa1e7892742ca98384c4b3b1c1dee1ef4b3c4df7d91921e9b94e7ba0e3464e7120e49cf753aa5e74d4f9749a88733c7dcd61e41cfb277354f867c9c9b34d35798d13ec75c1c759f72b0f15988b9fd860ff4d0bf858ff291063acf6cf4f8fb3a43dcfecb4987d97e7f34d0f0f0a745cf627ce219e9321c68a7e4e1f683a1da6f32e83ee163fa7c9b1e233de637cbf1becf7dcd43d966839033dd82166f310638bed9f2109327dd643c359669f7b8359669f79b44ea9d)
(k 8 13 0xa124c9f1426d1f4659be38942608f368a7437df627606e90eb3ccfba68da3e8a6bdc5db9e8639cf785a0427468bad9e275ce344879a634de634468b4def3d948e71ce34e0eeb2ce658d142869d1c9f93bdc1a668cbd4e29d9e344bb26c68c9d3ef3a69212844d89b36b0423ed381a9c1c6bb1370f1369f81b9c2169f6088329c9f282949824ea6e06df74881830c20c7b8bacdbf271be9b87a743ce0687826cb36fc3cfb4ecd48b8e987d35e2a5))))))))
(br 130
(br 78
(br 112
(k 9 14 0x21ecf08ec8d6e67a2c45c8b419554f606ff1392731d43d6e0a788b3c95a1eb775820d5567c4487a7267b2cc17fc4c8899627c4ccf70f5b88ba3c8ea1eb710a45b2d116784cd27a69eccb24e1ed0665b3c1bd3ec17f845d1ecf2568793eb71fe87b0493857c5cff16e16c6f24e833db3e560779594f274fc45d70d07b8894604fc7d86f75b881a1e45a2eff65b8c13ea99e85193f419389f4ad0d90831ccf8da841be368f9c8436430f0de8b94e29c0e6b3379069f09542a3d872b7592748c4ad27a08c39ca544868e47c8f91f21878509bca79591b48ca730e7229cc30ce6f1943890a7d8ed243785750447a34c341837c6d2747d3e187392a63b3d7bc1c618b38b83ad2a54a3c2958e858d844a1c8d27c4ad1f4fce3639ec879eec3888a51ec4491f5984ae1f4175b4c152892cdee75b0d6e3dc618fb0f21f2310b1d1113ea8a29b2ba08f7047976d31b9e8a12cc8f9caa46393e27c8f61a560e0f65787d4fc3c9691b459398bbfd97010ff294b390a4614ce38b88095f1713644bfc44966f70959d51e4e52b3d8819ed1f4ad3ecf88844a4eff11780858567274fabc9989f81b3d960759092147bdc53d2b49936cf10d485fe8fa4e4ad617ba7d8249c9387595c84136cf9184d1964293ce60efb)
(br 96
(br 125
(k 8 13 0xf755622a091712b4f97f239cd7439cf78085f9d48baac850d20e638349fc6f19dee9b083a7c99b3cbf45841cfee75185fb9e0614f619fc4d88324e9ecf13b3892146a7def432660e64a521a7a8dce44d8e2732b4a49cc8495c9494837d3e730d7bc2c5f90767875234f36386f25295a3e4e5294869e28c539d9fc485254db3c3a8909d69e236768f7bb4c13d414ac9149961504b0ce486a45862cca37398e1223aa4d7e0911fca62560e449bc256749d45d3f925434aa144e283139506ba0a7559090786a3419cc73584a99d0739afd3f27)
(br 116
(k 8 13 0xb769c3c85887a6da620e4ecf0eabf16e42cea31d062dd1a1fcc733da61a424cd21a682590d30d5f8b721c6988fa356e771a64cd2739926bf22c5c9e88352844d2b93a86833aa822875525620c49afe4e5bd0545b88c714659b9c9f4a9454945f93e5b91b4122c244e61a3fd0f41d3621e8bae25908b5d08d99c356e20e5fc6c4d97f331370f22e9ba0eeb85839cac4ce2ebf41c9b2674512b87a2e21f2b73a3e575395fcec2de2e83baca0a724e6e241d1f27695c5eba1d52a4e4234699cc3e1b4f698f320c26cce4f92b41c32c7de6450d29293d838b727c3aa4e561419e99475b89645993e0e4ea9511a33cc72fc9f348bf94c364e6f0ca25a92a72b896441da6953a840d0745e8641c9cc5e16bf19e638999595867ea094f9ca87175fb4cd247d1d0d218e699cc351a8b)
(k 9 15 0x8d1143fb0c33e4e1d6166190b0753fb0d072512aaea7a29f0b09327d072708f8eb4c519a65b9274f84fc9cd329f0b499be4a1428747c5b90f0f11d1064ace50f50a3e6f10659a7d87070d316e8d8b826e66b713683a3e4851f4752547b4cde32d0747c8fa429b13e4e4ff4309b2ce7247ce6b72868389b8fb4d870113e349391268312641966d310647a362e1274ed4f499a424ca33b895893a7c2d1e1a422a35373311f173787f0de4190721e8fa6d1a4f1278886f1368d9ca5291136ff0a350d3650e0ed361c346193e27c8b11ec346837bdccf43c9f2fcd216e5fa4493a7c17e5b9be4e11ab78bcae2222c33e6e27dee5ba4e6f24e27dee5bb0e5223ca0c3c939094d84694c455bb3c0e70922d6ebf8988b216b70b742c3c2fd0aff16e92986f78083aadc5bc5c4f8b711abf42a2c42d1e2fd1a283212035d4356e1cc4ad67274f9bc4f90b21e8547b0e0eeb1fe31e26838cf27c35ade3e09320e4ec7142cf848f731c8fadc242b734c2567b27a0c1cdef30935f8b321eb712641afe122dc87a1cb31a663a0c4e527359fc639358194f2241d66a4f4b33969a3d862cc28cb38b8bf2ce661d6bf858428bf2cce7335b91f112b3699bc2de3e47d0659812534b4c9f4f27a95ce4732251ec3808bf16629e92a8ceb8588f27ea5a9eb3699bc23f2147875a3e865b89caba9092a8f69b0e0ee7)))
(br 116
(br 82
(k 5 8 0x45c54bfc4f96f0f11747da642cd3a488b1f42cc9b14d9f2506567d0552f1)
(k 9 15 0xa9046d7e7223552c70549251a45cfb3a86f29d6ed30a963850d057e4f88d34c23602a953c6c2547d69c3c5089f3e89ca82bf7d850a3479adc9f53c9c0fe548fb38c9d3e2355e2071749c23479998f12a6470f5b88191440c81c461a8d11741c9e81adc43d33065a7c8c29cfd07888651d602a912553d1f4ad078888320e6f21a8d48c9d8e45c8fc3c4d9f7270fb2464e3ee2f3f15e4db9c8f9277db1c24e6b1de3e43c3a91f3f89adc4d91e4e43aaa51b29f0f49d8e2a454abaa0c3d275bc1da67b11a45d5e49d4e44c3fcac2454e95c9ca088d506270f0e60bb4195a5229e4f075b93314f272121cca98da4629e4f3d4b42a63695a4f410fe25249e4b0b3a881953232c288a832746adc46a1640d6e495522347320e4e9f5fbac1f7274f8424ff0f5b8879fc9107f8b871379d5a6b309eac29c98934d0b39d2422e8eadd2922d743aa5423c5bafcde538ea136b746dc52210f27adc579d70b1263cd0e3d8c729d07270f6a909caa5e621e93c35068d0852a6929cac21524accc93a172518e4e4ff17ac899a2f1d22e7dce6e275508418a714e83938f32bb0f69892bcd0f549ec1c64e54a7c4cc5fbae864b53f4cda625493c3438aa4f649ca94f9d469888b71173747c8fb4c1e7414943b97e4dccd6f0f26e4ad1f4de830b11e5997e2b6a1a2c7f256d3258b32fce61dd2b57c5c2469b9fa3647d5e2dca76987d27226c538ea2e162468b1cc59abc3d845afcead38bd3c998cb9b91b26679c7ebe0778babc8ba368ba1bfc8d94914f3d91853d1e5a1e6d350e4a4cd411a72545e56eb13d4d859c3cb7a08a0a9ecb29ea0afcfa2a614cf6394e427e9b11504699286707b95a9eb3106bf8b89ea1a5324a6953c9de2cf))
(br 121
(k 9 14 0x24eff0a57ba3c2a61e494fb41e4e9f1664f88b8f88b44d072832587adc4f91a12146c9df61f72747cf647c7dc9e4659abc809f64d441aa5c649d0126a54b8c548486de3ed852593becf624efb153015289caba90adc24c8f27c7b92aa40299be4a93509213e9f62854f2783b1c87a064449ebc64e27b3316f034587ba6c1f45388a43270af3de9e53d672cc54961319f64ef110e7b96e20c2da1c7b93a864a24b3f0c7282b737a4a2be6f53c6c2a437ade830f141496be9ac2459942504fa4d5414f6124454112a832824aa864a2822cca1b29bc46a0c929427b53c9e262468ea4292bdd0f166509413e94e25488851a0a426f07b2d92aa192c9e0e1373323e484a94394eaf26a54b1df6cf047a249592147badee7f8af29c23512b78f88b494a716e53c7c33cb724ea788851a08c72dca7909f443e528fa3a405414742a67eeb928a74052590a3e0e47c6793956cc77fa0f211072954e24a7b57c9df6d3)
(br 120
(k 9 15 0x7b2cc81b3ceb0cf7ba3ed321e759a7010eb5fabe14ae769c4c2cc3f86f1fdcee361871b0c75a34a553849cceb312b46a9d9e3ac6988b3a926cf5f87fd0c5fc2c7fb4c288e743d4f3d887b0d6645c4dd2b50d86e7758b1c5d0b34ceb21669d3d9f0d11aa18e769c4d1f1b0b3478f61864fa246193eb322e24a3aa3dceeb22e739ec938d20eb2745cf649d3ecf868b321e7b71c447b9ce39c9b29d8626aff39ca71fe9b0c353859c5dce224b37b9fe8fb4e0271a8c29d1f53c9b3d85d11e4d89f43e9e13ea7939451251c9f43dd61274f81fcdf4f87b0c43c37a2448d3d865d5994f24f3943c34d1e1a75b53d664d94f1d67869974116758eb3ca393e87bad7e123a79d6a71ee1be2eb31230f75ba7c7c176666991b75afc759ce48c9b2cdee50cb323c2eafe2e1d737266458eb5f9374f87b0e0256c5d25aa0a4aeb10d488759674f29dce0d659a1a2cce49cc0459c762e245014763ed31160a547b9c5fc9d3f69847cfe062068db9c8ecfd273f84795f53d667f27292cce1ec38991b40c0de5f93f711667f8d8449bc37a3691a7c2c91d53d667f7bb0dc6b7092d1c6194f92adcad84fcccc386c9e1e3dd0f38c7b87b27e1f2517e3fd0f49d1f4f9ee43d1f5bd6d1223e0f6c32268b87adc92abe4627c87adc49c3d889a9e5d3fade1e12593a1e7f7bb0d6613ea942c96a7b27434a190343e3e8b0752ddee1d5438e899c3c439064fc0c0695fc34a9aa92b40cc67d93c959ecb)
(br 117
(k 9 13 0x174714a438a9ab723640c9143d295ba846994785a4e34c5fa16362fc9f1a70f093a9c7ba4f3330e9a50d2792cad6f211ee33c46afe4e11ec324eb724ebf488bf17f274f8a714e61b9c4696e1fcaf33da717037b0d4e5b93e20d9e2dd7f2795c448b9ce878e72a467a163621e10b49494eaa110338884976c2911279282a4a32587923415b847b9c93adc9388d07f95b9d6ebf08f3a8549a71706f4d88353c9cf65043d9d56ecf88c4c1a70f478bf2a41a6a75fa16362fc7714eff3dc24a8f998a724c87a3c7b95b9e2244c95bdc95845aec3c2ea2292afc4ad237b92b87846a2c73a9d7e8511b9e8d3929434d53d27aa6caee24951ba0a2243d2346d110eb255faa56f011164354e1c4734f845c4ca098cada8e735b8b724a2a643470fe5397e1bca74951e45c48a9c2cd056f2b0a949e42888495528f15b379663eade830f0932de821ce5a29e422ba50552b792c05a62a423da617f432dcd3428509bc9f548434dea727cbf93cac5b9a6445215489f93c3c15b92a575d5b9a685937908732566f14e7b54c058707)
(br 115
(k 9 15 0x6194f3928623ec395c848d847d869b93c448fa4223ca71a71f9982de564db0e1f010c749d36fb039c7e361531187899a9e6b1f44ce22fb10a445531f63b8c4193653892a6c95943a7937117d8c328c30e368fa06b771cfc6190169847b0e364047da02c3518d327c5493534d272a4bac323428df73f0939fc869526761889a3da645d1f49d475b88893c444acc387828dc66701039afe361fe3ee3028dc48f9fd0371cfcb0913a090d1a7138890f4cc99b0e035b5ba2430d123ee4a38d4623c7f38d6e28e42216a311f11f0f61ade02a514607b8791ec38882570144ee30f256445218fa4e878910eb1189889a9c4ee1e2267e6f80b4d6eb31365b89316e732724e6861cd6e47c6754b0e3623c3d8de33aa4b7879390e69ca4448d049ca57110511a6ba23cb7548c34ac042de8229286add231b14f37986928599bc47b0cea0e68f1fd6f2129e2b6b7a08ad8feb73e8872dc2792a8f61c3da707)
(k 9 15 0x494135a69ed8f111212173963c1c10fa6a2290a2443a959683bfc878a963852b1d0a31e0e20f0b51852b1c87bfc5fc5c2a53e27d8f076582fc5f9fe371706f1fe370707f0a26f838a79bcf652b1d6f0113630c9f7d861a6c0e6914e439c0586e35b84064a46a3ca314e29c3f93efb51b0c34e4227e2226c54c7c1fc619bd4e47b4e020df0147dc6b704da0d014390143d6e23ec33ed1acb449251255bb8c9288354b2ca68c39284fa8ccb7dc8411e8d6595b10b71187215b847b2d53015288f1113fb0c1e60242c90c744963b0169adca7857e4a7dc9cfe42d4a1e492994691d58629f250eb0930c8f5bb2d662832742c498c64190b1374e617613aa844789b5b842cac9b6580df0b92a3c599434dadccb9088327e230d08f27e221619cc2d0910b41d3d96fb6790b146495c6b70ca24e4aa92021f70b90a944396e2de1e284b316f0f127289f446a2c9ca4efb3fb2c4751e23c37a4e4745063b25479450e1f653a3d1a4944951f21528a750446a174f0df270a79fd671d5bb4c90a8248d1148495c35f6059c96162cda7418e8459a721286a08a1c85a73925216e738da445ba1669c769e2827d12614b63418835987520da72593b3c5ba3a1534116f018f814286946be9fce4a0a431d08dd3d1f5bc04de2de1e08937adc37ab6714fb0e0ef7))))))))
(br 70
(br 116
(br 96
(k 9 18 0x2b32b49c34d3715650d5e3fd373322e27d8727acc74559361cc49d36679590713f57cad1f49de64fd0347c3c91f39c9d3f4104dc4d078e8eb31c8b2acaf8b849a449b1f6af27e4f390835b808b2b3bb4c338ff435587324d5e28695aac95a7c8ea6c4f92d4d887cb62627c9b1064fafe862bb414b65626caf27c558c74d95e4f97c93a3e3cc7395adc93c3e7a370739594322643e56b7558cf0e6b74d881a4f4321e93cad3e538484fc9c6386727d7f3b206998af27e4f4104dabc9f93ce417e67b4cc74d95e50d274fcb5f615e39a6c4de8211b47d27a0bcc7322a7cde20c5f96eab1965fabc8f8a631d1f4dd7e27f2d4560e9f032c7d6e455394b60e9b45a048f8c71fe9b23e12233c9e56af999271cf4329f1313e2dcbf2bc9f939ff2b848cf1968f0eeb70b72fcfe126b1afce620d8ea10d3298772fc8aab1969c92211f1580abe2e0eee72dc3991347c47cad8ea10ff63a6c639fe46d2740e3e9f619232468dafd1311b2bcc789bfc8aa37371134cd15809133fd4f79c7c0af3ba9f139c8bf17f1580c5d173511e4d9175791f45d03067248f327ae895abc5b63e99a367309b8fc0c4f92b3989f26cceb689b12b339e6af2ac9c4ae2e4ac79ccc4d9e7038f8cf31c1cdf6379e6af0f341d431f6678fa7e4f5da08579541a70f0cf2742e5618e57c9df6256af8b917aea067208b19d8e9b24e61a129f2569c8f2af8a8730c73ca6c1265649e1e80abc42493bed02504923ecc33ca7e5a95042c5e1e2155d99847ce68b30e5a31cbf1965fabc87a6c1ccc7b893324c3b915562bf3350ccb06f2aafd1323d5f1723643cff89a0e34d3550d5f42e2e8b05163819d8eff4d9273fd074fb0e730d)
(br 103
(k 9 17 0xa726c9f13e7f09b127ae94c8aaf11b45e728b15e20d3623f3542d274f9cc3ccf641c9f1e6533988b3faa47108789f8dbac418af878a74fc9e7a226af15237c5cfb0ce4295ea714f8da2e7227a96abc8b12b49e9a3eca196e93cac9fa6f0f969e445d099e8ab29cce85b09072131f1071720e8b89b2bccb27e572725a08519da72b8b8af1e6d38f86720c53bcc41cbf33a7e4f6723e27cf38da2c34e561cd0649de6b72265f9361bc534dd0744e720ee4d97f1f41c93c4ce641d2b14d3e49c37c4d970fa0a040779c955e644c8b9f73910620cab273f89f117419e7394591d4e463cb44992729a7c0a7412a88e94d16f3549494d53942426e7e8491d4353545a0d0aa125a0a32da48a99c88d9fe24eb717e538caa9accf445c91a368bb4c53a2f279ece7024d559077579fc5390a424fb45cce43c41c5c53c4d6eabb089fa570929e8b94e19666a911799a1e2a442a9e361bd1729e4f3d08b29c9a0aa8b14349e36a728693c5e7b3911744e6645ca78d8932bcbf26ca79392b84cd6e2911fe8a92b47cfb0a72de7f1313f89c555e1f653c4c8b8a789c55a60732a65b1387854cb44b552284a937d049b829d3e0e8b137a0a722bcab4de7b1714210b4f45a9e36256b74dc1532ba09f448d7e16ebf9ba2c4de264de364b496d3e46a775c045493623c8db2c3cd96af26e820e621e79abd9649d3f410734f83dc7ccb57d3cfa1a657c7c3f94a549a646cd355814d56d357cac1fcc795a3e2e2dc7fa9e3fd0650cff1e74f3bc7c87b2c29eb7859fe878f32de3e9b458939e415327759397fcf48b88dcddd67f9dc938579a6f38fa6c46c405d6b7919232364fe2e8b2bca62032346c29c5da647c579a7270a71b79d3d4ef1)
(br 131
(k 8 12 0xa71f67343c1fd421061fce7175494f1b14eeb0a9b589cc6dd68791d18c8ea2e839fa2c505718e9154f84342e72152bf27e4e2845c53e9113e8b14e4f9394f5224b53d5093d2da96d0602a98d8bf23c96a2a939274989ca832785a7c808a99ca9dd6c325a5048b2831b2972d09f29e77151263f92346d4f39af87322c8ab0c45a6c398fea15b88acfc44c839c8a10fe51a090f58e232d27a4f5420a36da0c6d5227ca113e498a127e827d11f4d93efb0a1499364fca09e53ec309fd6d223c8fe1e4e2428f6a793b1c6386f021cfd0e5f272835b83ea1c45e728322d7e0df413ed1e24eb71168152893bec48b0c8b4d8f325b0114f49d2339054a44809fe5a2447f9c89ca464eb71019692327ea78ff179ca2d4ed3)
(br 117
(k 7 11 0x27c959138babc30cfe10f559de261532b45d1e4dadc9fa724f9a60a629e4589a6f398b88ba37394048ba36939ddfea70b74592b849394ac54c6dfe1869f18685a3669aa4548833f93f0de3bb4ca199c7148a9e4e2ac19e4630e360d6619071b4291b2031545a9c1064054f239f92345a36a911631abe6ebf)
(br 82
(k 7 10 0x19c33a7cb708f93740d0280c3d6e2071f0e39bc3d3e8b10346d3e2c893add525087f1168eadc1fe728eb9c22e728ebfc9f7887fc6e02c30538b90f0ff2b5b82127f95adca7408c323eb7136a7a9de2d3)
(br 61
(k 8 14 0x30c818feb7084c9d1b3f824666878859fc5d16bf08738dce38d8e44d1f10f659038fcf48fa2649d0f65d3c8798e30cff2b26681a7ee35b8d343d1b0c322e3a04348b4e9f3f1a7271a69fa1e9394c9f941639a61f4d322e1e2729128469c464f5b0c39f88b878c39388b30e367f5faa45fa1e818e76987340c99a3e93a7e8a8bf91bec9f9fe2463ec363a6c99a1e9390f123272a8910435faa67e3fc122bf50d2b99c5c99a570f17e7d9e7271e6489e254cfd152988ba1287a4ebf21e9394c69a2644d533f1967d91e32c54feaf2064595e474456369fc04fe28278c74833cc9fb8d8ea7)
(k 9 17 0x2a4339969b084a6e1e12d61aa4feb71034d86b20c7f27a8ea2d52bf06727ab714c3c67ee33f83fc9c33aa49cc0d7ea7081c7cc714945a130fba91f31d0f96a7c4048094c9ca7e6747d4e11f53b4d6e10a1b8e633c6c33c0c272b1c6cff171f629d0a23a55a2c7f54a073f11754c3c849f626da626c7da7ce63eca129cff275f8fb38c9f23e9b272a717e538a971c6c53bcc4f936cb0fe38d3e27ee354936b76397c4796e3c90a29c9f93893a0433a3647d6f59057cae2e8f8a727caf93d85223ec63cdc639e71f0ab2be571718e9ba2f0f1361e67332d5e4f94f27888f343d3307357c5cc30e38e9e6a7788534fb5794f1f16e34d4e4e4699cccb57c5c8bc3e020fe9f89f26e3ea70798084f91349d4e4d9e5e222ce244c4fcdd1f4890238d52b70299a60245de21dcb74088bbc4e21a48bc04f11c596af16e27f0915e4f94e4dcec8fa6eb713ecb8889f2bc9b0ee20cc371936b748871c5d0f44c8f936718a989adc45b2de222c48a9c1e922af38b1c2ba45e6a54d65225660242487c9e22bf218c3186c72aa49d2b43eb2bf17e8798e9b0e665abc91a4e79a9c5663e87a4e9f10f30d3645d5e4f83fc8c9f53bc446d0f4f87f53865c7d0f45c7da2e7f57c04a315)))))))
(br 121
(br 125
(k 8 13 0xc11193051541d3e5388aa6d211371f11f485a24da333367a2c24e877f890c1c4063e90a6d9e0be4da771f23f2753b4c4850e4644cd4f210a799c55fe19e60d754d1c64394f211367194e145111c50f158f826a71b0c54486aa5052110315b0a334d282154a299e42155499bc73095a0a72909218c95c4088a4ad194a99e9a1267313347d3647ec259c751be32670caa79368c95ebac193abc608e342646584e327f2b41e2a14f3705793f6d9f8c17fcac9fb8c4feda7fc1e42424c12bca707b5799507939331159d853c8656ff2770702e955090d6c14f88a9827314e7b57c9e32c7)
(br 104
(k 9 14 0x8507922c854d8a51038fb0556ff10f46c67548429531f6991f5d88c89342a95ee83a3c23e912f91223295bdd0f1034590139c7d8247c8921e2069397e3ec155847e9a8910f47d1647c1d5252447cd74d22ca192743cd617e3ec10ee2e33d358a69ad028552adc9388ec7e1e4aca6a45ee43cf71c6174678faed125247bd348c9c65363e8b528a1bdd0124e1adef2b06b7b91b09b8cabe9dbdce61dd760eebb13635976671ce4f1f60845a829faec47e830f28252c8f9ce8af71761ce3e28b194842e983417bc9e0e9f1a61192328f42a94276a922d3f237b8bb22c8908cd35ee40c34a1516a57f834d0aa502fa2cd3998d3819457bc8c49d762eca51ee362a452a148b7b81e467a2a24a510a5f69d363e28ad349c4652147a3ef783a9c47ce649840adc34a4d0a41d1f45835a448f9cc8fa0e8b03bb051d8f92183aec1ad2241c358e71f60c9d3e244852268fa1e2469bc65ee732468c8a1ccd0f8fa2d3623f032329ba0e8fa2d4e4d490883a576da0a1447d075d859458b723ca78d883c85197bd3552cf)
(k 9 16 0x142f707357832912af54c7c3043b9374d5791f4ddfe0cb5793e4db05ef01039b1cbb4f91f2850157b8c19683a4d9e41d8e112835b889b3c8941d1e0b767a44c14d91918ee347c893ac8f91f0723ec14f8cb1d667c4c57e2ae31153059612b4d809531f5780aa93638a949def071134055e44d761555242b3c898f78cbac4291f3987313eeb83b05434116e1cd8e5d878b1cbb528e30a541adc18f19525412e85bc069a20ebb88a3d5232c638e63fd76e311963893c1ce74f044c7d767b9962ec87a3f15718791273c9cc485272e8cebb83d053e4cd2b23e8f1153accfa0c4c6792319451552898f8516674d454ff33cf780b2c2ee9a4051953e461c51116f418ab8d5e7d19e26ecf7b87bcddfe1157f91d48e9e2728ca428eb3e6e9b1fecb80843b3c60a7c4ccf78cadc8319e5b87b266c1579dc0854556f3360a6c1834f5785be069f2be7a2dc5bc0cf78c87ba2a3060678d0c999ef014db2e3e3046088ab061e32c3bb063eaf22a5298222ac18fadc22aff8cb1e2653c89a3eaf14a266878abfcf72462966e899338cb1dc628af713f3ea863dd431d19e4f9394f61f2313e4654228acf2829fa1c849093b879ee27e7f1f83a2c1829ec9d5e30447a958e26c63cac8ccd45093727035942c19a89b2864f3d67843bfc8a9194553e5094ac771c2448d377584288545cde3646c22cafa288910b199daeca2a4253c4ed7689a6b4e3e1171b29a9baec46453a692b9cabdfe47c9dc8c91a42eb7b89bbac44a7a46dfebb1157f90949c5490aa167b1c9c8e245527919d649c2aa859eaf898f117ca524245666ff2be52bddc61273cb1c9093b3caec8f88fd14ff909d68b14247bdc95a4e24e90b3e8647915485278fb4e0ea7)))
(br 131
(br 123
(k 9 13 0x48a4c245c6b718e1cd6e7d19e47bec639968b2724e516304c72dce60ea87a1d0ac320218e8f0e6b7a088f7d8cf32cb7458c1242939272ca1442b2c47ce6b768986a50fb2f98e0be876183ec7db44fe344fb67a4d961a27312350ca68b0e62f86f30e7e215a2835b8498e6cf18e699f4fb3451ea9067608b74886590f42b8c47d0ad324624285a1b3d162142c8ea8f12b2791ec712b4288524672cf7d87dcfd430c18ecec19d8248c9c459233913f2fa3e87a15869b050b045484ab04e68f0e67d22e821528f119a5a7220c9393890db50d39b05f61cc79153410e69111609f5d3c939489c42468a256829c8fb434731f679aeb058630c38e3f3b1829dd2c4ae8a9d88cb04afa3f3ba59cca91063881cdf68fd750d60c9da29f2564f91649d221f73f1199fa2e721194464e9ca4452d39699fc9ca2c418be37aa56e1267906f4990647d1d69aa51e3848f43423f419d96f2b21b39246908d3478d38fc045091e86a024348f9cc650aa7)
(k 9 15 0x9337a2ea91429399632d3e539fc938509bd1729e5645ca79cb1c2fc9ca428f54936d322a908a189350c6e728b0a72a539698a727e4efb0a91a27f14d5490aa7033aa5969f8d9214b61e1fc9f5d89f242bb7f84fb1df6e31522768353842a9c47d2139a7c3fd3b19c73a690aa96884ae42854e48f8d133aa58612d548969cd3ed113942843c7c9354b0e1e3444b52117c2f8a7c7cde8323d6ea926c4e5220ff4b202a94e51e42854cb454c8486ce56ea76987f0fe10b635faa4214c13fa8425a9fc7d0ec3071c850aa75db9c43d824f9521fcc1508a908354afc9f11ebb3e8a926ca19154868e216164dd215487325b1350afc1cd829f45850a3c2a5a6b78b850afc22d52b70e6429768f27e21ac10e68f4989fce460a1b27859769f618619a6b7122459c49ca5a0bb2d0bb41444713e901203150d3939012ee5b11a6a320be22cbb5f9ee434327214b90c05a620d768f08510b3d0c3a6ce63622c7f2ee5a27ebb908a90de38a448b214bb8ca8490a961e64e2432b4288522cd39c9435dc354eeb))
(br 101
(k 9 14 0x16321e63c4c27cfe21e8199c7f31d527d093639154e55f1713d8aa06436425748da2f1944e720a7011831396a2c33a6e6789cb3e060ab33afc9f9392d4cc8bce44fc9d5efb050a2d7e28e50a2c22e2a9f22aaf8784de2a8b0d1338fe1419ba7ca545c0c24337223418aabdfee30ce1e4c3344fe45848da245c7c549134358648da247c8aa7c9b45c3d6e08dc3d1ea908927cc329ad15499c27cfa6194d689fc8aa2dfe0e3a6893c8e9e7d22a203157f9150b7aec8e1e8b57891c3c2be2aa69f426cb0c8c27e2ae38f91589a2d8e43caf14f49d3e23d5253d5e7d21e8696113f3d26e3e8b0b72ac9f8da062ac9f26e1ed167bc406faa9a2b70ce39855a6a3d521bc7d3ed5e107193ed2b15242c041a22a6034d5b90143c7c47d6f0f11963bfc273197d94d0d22ca15a28f5280d2851cda28f0734391e3fa847daac998e66192b4050f68a6c4ccde7d90139abd821268501be829096526a926c3fe7a2acaf9588b4d81cc8b41a1f2168c34688ab1bcce1fc8b41c648c9199cbec2831b45e7229f1b96842a0c931074395c059ef7)
(br 96
(br 125
(k 9 12 0x484ce2066755936cf12755afc266733384999e4e2549384dd5666679cabc8189994d039b9610fe39a72b094c33d0e4e9f18e206bf31d420ea534ce345213fc9c4651f0355890a3241b1c33a872716d90893d0c93ce633034f849d393dc4c5312d12b3ac86961d67213e48a725f232536429c9d64e9313b90a4e4065a2df271430b9c88cc45392aa49e574d999cd5ee711e23d364055e17c91a769b232532828f4f92b504559361a75d9589b2be0321ab8cf23c2459e9b12224526af24ea08b6c2440cce9b90848e135d49e329fa188f11f33890a47016791e9b0ce49cfe47aac8c853488751bc95a667380abc8c92b14395d2c9e3451926c90a321c37f9594ca0a568f398848be4d99ca184917c4661275bf94e4e9fa682aceb2115e50c674dc8c34e2e26e4650cd390c0453c4f95f27298af0fe4f8735794c672568faec644d89124e9dcad3e24e53578a153d3b47c3672f7)
(k 9 13 0x2728da2c4b517130bb4f9368b921243334b5170d1fe2864e22e6e284ff1fe33cb79b96755cb7143375fa2c26e8f7fb0e0243c5b9375fa2c578bb4e51f178982453627d7f2717e578915bcdc2de263fd0f4d9233fc348d70f09cccccf375fa2c4f89f5bb0c23cb79c91323d5618cbb23d1357c5e1aeb15e4e4734d91f2868f8b89f13f1f067ae93990a6d862bc93a3e47a7c55cd33c8b7488ce39a6c50d5e47d562ad0642d4347c5c236a1c7d3e16e91286674db0e1a30c8f1024792b41adc0e68f9b873434278e68f95835b0c2dcb6918ee2f91e738fa7c4cd378089f2dc464e669a3e564cd2723280cdc0be9348501a6cae1a0735bd64428b739c0451646819a6678f89d93c3589e9f0c6349068519e5ba445b99e869b68bdc88a3657942039cd6cf1b0a142a4e19c918193b28577438488f07f2ee8647aac95a7248976a18b8abaec39a7caf0775091f50d5657857ccd7e286af47c5c478bb8f87723e7350b0e0224e8198ea108aab11eaf26a9690f9ec244dd1e31d42c3898398d28f0899fcd63b9061451eb71015f9014ad133583bbfc7f1273f86781afe8610f95b4d0347849cee47b4c34d6e8d9ce3eab286a58418838cd0d1f9393711f2b14d99a371f39a7da2e7))
(br 91
(br 113
(k 7 12 0x9f9ba26c318e89a87171a31f0284e650ca9294a13fc6e2f0126611947e8aa98d91f14e14e619a34554c6d039f91b12ba692b47e7e7f2bd1231c2141753e7f68c6d4ae725a9e868cf6220e69f14e7f2be9a554aa91f2a44d94e8568d344f6ab1150cbe0d64dd0c91c44539565791f54d351210ea91fc3fd0c68a14344a9214d623295a3ed139d354af7)
(br 117
(k 9 13 0x1fc50aa48b26e5588b4d99c399169f2822bb3f8892330e9a424399871b508aeb9c3f936458a93dcfe869111b9980d74f4dd16bf0859f8ce4588b2a49ca365767e8567a9e4623cbf14fa685b8d9ce2432b7ba9da60fea7bdc1ac7f5fc3c2a54f3761c04618d330d1e30c619169f2ad7e19e48d039ba1e8b4d92b1014ae229c8788a2c32468ba56d3a69fc8b93945de24de068b0e23c69a45caac9e220df273dce745e72911375f91926cbf4889bc8e020cec312288a02d395a154f0d071204919c9394565687a021f4a11ac9b22c53853c6d614457e46d391236167914358855391645c54a9c8b9ccdc559365395e45922719e87d1bc87a2c678a72fcaf8883394235b3e724514e4595e29d22788539365799c8ba8e9aa2291b09c43395e458a92447319c37abc8b9ccdeba11b42c045395e8584dabc8b3914e122a7738af8bc461b13)
(k 9 14 0xd350c4d91b9b91b34c1a34d8d95f370fe4595e17d3f33da7438b84558737878af46cd38fc048ba1e29cd32bd122231f21e9b29c698de8f93e87b46462bcab11687a6c53da64753981a9d9f0d045e73490caa99690343c4fcd68fb4c52b1eba2c31521e8f9ec54a267a4446995e898688ea954368c4c5554e106a533e8620c918855289b67d0c2a5120b2855288326d9f4d9591113e17d4e1cca2a15374d13e4454d54a24428698e72ba6a963e20ca726c2a48553888b45365f14e29cfe578a723c30cd1a6c7d528910a48c8323e73a688fd353961a9434c9b10a8395b3e0229c1874d539fcaf256117434db3e1af70fe29c9b688d3808a1c6d2723687a4f0d0bf99a1f011a229d0f61cac21ac334d0a398d32fc69b45531fa6847b44a729a20d3e34d0330c8da073b44d4e7f222898f723ed38094327f1106795a3f4d68aa4af448a13c47bc048fa26113a4ac65da1893d0d2b18669c7e9a1a639a3c95a3f4d5493d29a5942b454ae7)))
(k 9 16 0xd167c4c30dce63b8c21d1771881484d1739d6bf0e3439766385162ee339d3f48ceb5f8bf67a84898cf688c771a947b9ce14f86a267767850cce23a1a84bad7eab0ff34d9e8994d48c45b3da248c95a9e22da2cf868509a34d12b68a95ce049c052b68a95ee244a11431311957d7e7f8a7a6ea1a2c91a26a167c04466be1bc9cc5e9e40450cad9e2452111320e6f015fc35d631c50e031705f9f94ae714af771a9c80880aa4fa8b8bb23eaf30c50a9c44e1e34c6f7f92b50e2e6182ca854e24c14e2e53d0cd367c0430e1e53ca767c3417e2e2961e0893385f53cad1f7f92b47c7567b45e214e285870d07f2a512d11e24aca9215a2a573810aa768a94559424dd438089f68b3dee39d37090942a714eaf9c8af272a7788ab29d0b0d19e29dce4261f130a9379863fcf74dd4f0175a3c3ed7e1f6c72fd360fbaa99c8d9ef01538bf29c176aaa2cab5f98e11b80c5c5dbfd4ee31035f98efb8a9132ac9b08b55afc33976898f723699a86ff808bb0bee7083a7bdc699cebf11617f3b4cc99caccea1bfe1aa7758f13ec5791f698a987b9c549a6f70d38fa2e26619ec684aecd37fa1e19c7f1332a63ed37382a63ed37bd6cae9f64f5e234def3f1f71512b2662ed4eff3dd17868af2a4c329cf743c5396e0229d331d51789bad1e0838f91f7191ebb11f419f643dc623ee35db9c47d867db1c8088745c43d16ff7189fa1df67580eb1f3ed0f3f13f46e328091b71d35cebf087698eb5f9031cceb23ed3738c323e9fbed8e9b133739d64cceb266e78088bb9c8bbae1a07573bae2621c9fc5c99854cce7ee77dabc7fa023fdd631c7f119758fb9c99c39dd7012f878aec7f9d7014581fe37010bfa1aec53576e712b4cd76ff71a9cf711)))))))
(br 82
(br 62
(br 116
(k 7 10 0x34c69c3c3fa7c69aec5b883d15a6590a322e1622d6e548cf21641d16b729c22e9e8f69a042561643d334556e28a9ea828339d53010cf27e1649c8528aaea1242aecfe5ba846788faedce93867d261623c9533ca769847d3c4793f2b38d52f1)
(br 66
(k 8 13 0x39c39cf783b4c85a325b85dc1dcf211ce42cb720c8396ee7909530122671bc45d9e631ca71e6b716e8307f83aee42a10d38388b658b7116cb0593c9a61245941c1c4cc5b99f1b9b90790907ae8a93eccb2028790669c1e9a33a085db4c833d8f710790901a6b1c2ee92cf85b841a59e799072ddce3dce708f73adc83c3cf36988d9a64f5ee8f1ee45b3c8ca16698f741cfe6787bd056e492166999e5b96506d1)
(br 146
(k 7 13 0x28c7f3c50314679aec32e065dc8469823cd2f741aa45d9e2202f73c5531d0519770b2dd0216e9f16e69cac28d0213ea32cc9c759c6bb2a682176eb3ee4219e4fbedc238de242cb73842dcf741aa6032d24e5b8cb2dd4216e9f1a6eb186f720ee790831da68f38de220e63a1e7b041c1dee7da7dc35d)
(br 166
(k 8 14 0x1fc9f7b8837fc051f058d3ed173b8c7f854a168ca0dee1a71f738a920e028f18e152e75d9162ecc7698e11fca939c738eb87a3a0a91ce82f739ca0bae56d347875c04e120c475eed30d18d8d14065a1d642e751c1c688c73d868c9cf718e7b18e5d87928e4e9f8c87f9ee4fa0d523444798e7b69bcc175068f85493e839587bcac8fb4de61063fcac1fc8f69c7dce48487a3ad314f909271cca9a0a0c43da6eb11b68921345a6e70d36893ef3838e71a23cceb266e7909cd152a6021fca331c1fc8ca82a941bddc6b7023d46f78583cbdd6e09f51916ff24299a4efb70952cb)
(k 9 14 0xf637414a4799f62dd4b49c73aee0f211c609f2eebf211a681838e738d6e34c49d8e7b27de74511f49dce4ad290b794bdc8f8eb94c3c9489fa0c9c698b734dce54d0f27d477bc860e242d318e699ec9396e9f79d747191e49c17c7f08e9f5191f0b08f87976d383839e0f0f1a2759cf2b4056f2d05bc7e821a25bbcc3cd6e70b2c459ee5ba8670c1e421a29f2ec5dc1c53e669bbce3244ce34642a4b734de6282b741dced18e8fb32ca094175c1c51873c1cfe236e73dd5241da607f47b9d6ed1968a13cc50521a1a4e7f196e1242688d1485ce708d1a0adc41da650873adc28dce79b4da24555d70cf4518fe5b8fb70869c1c41cfe699c2a332c7b87f47ade560d169c1c39e0eb732e1f2db092440420dced13f8d138d4634d524a5411ce898f7808b771c74808b771d14859c25b95239ce13c6260a7a567f41bdc8fb9da271cb6365041cf1f31e7e505a6505ef5d059a08a980cb42871f31e4218f21a2921344eb3869218e689fc739a630a8c639a67321669aec2eda6a9a0dd423d8e1a661384aea5ad13f89f185012ba4053b96a4ed13854613eeb141859a6e75dd860e2a443d5da0a7a31e5ae110b51952f765869d148c9a75d4f48c95223cc7699ec5b9529f0a9a2c75e65d)))))
(br 142
(k 9 16 0xa91ef0111b34dcf071ee39e0e718e768a8c80879788791d5ce1fdc6b7146152ab7bb2c80a121e54e28cd368bcc39e0e7187b9a6818cce4409ee2a4f78084f91e2dd46f311b4795d51b9da2282a911f5191b34d1ed178c94107a0b9ca634d4e3dce7908e72367ba9e022a5e28510a47c8f308839e48520d8612633d06d1798870d34393e6b0855b9dc238b28498627da2830a3346165b8ae984c341cd169a3dcec11414088511e4da05821e2a90a0b4d0e79152788d360a1460a1e216c173893a16a1b9c95a86ff84869a1c53d0769adc8f8ba04a627c8f61840a4ebb07f23d02d353ba49088fa1c839fc515e68b68850c24c322c45b4479850d1f68a8cb7738a31fc8b08b5b946d155a24558d37b8ab1a2d379a069a16ee73cc699ee73c1ce307991ed33dc3fde67ba2d03199c869a2c4091ef711f41c51d0da2139576326130d1ee76087523c8596e69a2c2dca1a8c9396e39e867f11ed38494e2dc83b4d16817489090940b9c38d6e4d90911963a2ca7408e9212f3a489b41e42a1025bdd36318e32056e49c7bc64b78b8b74594eab182788a722e53c1ce940b4d0a4d0fe284c15b9a641ce90e61cf0151c2c3c90a8088721582b71d2283073a582d32c8e90fe5bb9c5b976286f342a869242c53d2b50e9ab718642c61adcd3738d379c1e423a4839d247b9c7488f89bc43ccd639d1e611123c50ac3548928fe699465343f91f33d056ef111e23eb723e8f3f8870fe93608438fee31dc3fa0cb323caea931f51b9c2dd465488f69bcda25d)
(br 150
(k 9 15 0xf13464ad320239cf768868b4ce7838734e4a19a685bdc39a72e713b7ba2e8fa26f1929fc688e783869bde4aa91866889f23ee7718d311ec313efb3443a89f40941345014ad360e10147b0c409c280bee721a27f27c20da271b9c4facc7590173834e9ed17ba3c939c24fbec39cf1a38e780c7e4aa31ce619523ac63bdc75c2c9f0a331e4a9cb9d021876110e4fc94f2b71c67d85195226cb73cd047d9a30b30deecb0a1b3c9f2165b861c1da68f75889a0e870c739a3c9f10e41cd147b4c4191eb773b04789c22168b30e02284eb0d35db9c4ac61c3ca0ce5a68f8388f1ce810e74049f409fc41d01759e28b5b8fb09cc049f50a2d961763dc68acc7b9e31f3ec7da3e5680d8468a02404ea49cb734d034d10738d162047fc04e17dce54613efb18623c8b11ecf898d383bac41da27d89f1767f34d2a0e70b2dc83b4d1ee7609341a2a320e719f6689fd3e15269b9cc720e17c9f7da8c44d07739f6c10a163b2d260e78ba121e2a93864a32c2a60270a8df67510929cfb3285dc2c7f2dc5da1ea0a42e1929e50e28c90a6a4eda27f156a91f621e92c860e1ef2568b4c34ca683878c2cd33854620f213f9d51e1e27f2a4788a9809a31b0c3808d368c1c54b2c71873aa50b809e2106f739c505ce9f68a8c0fb3fc045d93e44d07256879771f13e95becfe44c43c1da74173b052a5d)
(br 158
(k 9 15 0x4393e3051e7308f31c9f398cb3a5021d679c64e13da2c1ee0e5b98227c4fa05d27f0e62ec5b94eeb20ef7a08b73d85bc3cbb61a14406727498233cf7a991b3dc7bb043f96ee9a0aac838c128261c1dee2dcc114e43d2b47c1dd67988f0a641d1653a05d2d31a21a7072269a23c5191f1729e7224e14ca769a05d23444fa542dcd3464c261a3d8220ea111ec1404a0a03350879cca62ecc22ed4e8110f5ba36d142b9c4f89f24ebb23ea33b850b0441ce9939c2bb28c13e552a5ce699ed26494699ec5b942699cd1e1a641c69b05ce95438739ec79aec8088fb9da2a34485b8b74f9cc53aec23693b9c27e4ef768a8d0638c41e8641d014790759bac4a8479668368bdc608d1226c13588dcac95b447bc051e1531b41c30d2ac121ed18fb9c39d82e93f839e6ac11fe8b9ee538a7418a973c04938c3186595b8bb16ee33cc95a1e5da02e79aa8433ca72dde614b46d63238c68f49c4ae8649d667f1274ad0fa0addee127a0cacf36983f91ed31670f21f011465b91b479668373b450a5d)
(k 9 16 0x16e51874b0c93becd13fa7c20e71b1e1631d8628441cd18da4e8c8f1929453e3a4c114674945ce9310b1c674a0ee78ba121ce7b9a75d928a31fcd37d8f71fcd368a1c5ba166990b34d463c4208ab30c8446dce39deed13fa3c5b94e29d761ee2b8e93fb0ca74f8e941ca73ec3a54e4cd2149df76d242386bb2543861a0cb329c799197bb2c43e2e1de4e24a7795ba4999ee27e4efb2565064e5764a1f6e190c1d267916e7990f2031b24234d2768c1c808f139cf71ee73c9da2b73f8611fe7b9ce4fbec7d9ce78b0c7387f7b88fa4e7f1eb45463cd075d8d138ca0aac1fd8624e673dd1b68b9c959e639cf383b4d528908334da2242fb346164d521345ce464719e37161870c1d013ecd1a085bb4480a421465bc05a2e71a2d309e4386392b61c6d1e2ed4ea10fba08fb73aac9a3443dda3011e21fcf63ae163c501485ce391ee1ce7bb46025d8f73ae1f410cf298f7538f733df6e192a143a576186e90831067f27e32fb6089d8cf75a37251ce611197bbec608ff41ce38d9eec380851bcc518fef71523f946e712b739e6d3688c71763f9a6e903989f93b4506f70849ccbb8585dba47da8e4e1ed524ada62ec5dc943a5772b49cfee7a08759ef250a37bbedc295)))))
(br 134
(br 112
(k 7 12 0x46c4fc9d0f83820e9f2bcbf93bed974d107938a323dd627d0f78c9481a4e46d2719ef195873808af18e7fa0ea30fe5195e551d6838fa40df6794fc445f87b7f828eab8dafdd643e0e46c8b21e9b22243e4a0ef0f40636ab67a142fcc3759f63ad0624efb4f849cf631d872b0839be4e7f9037da7e22c1)
(k 9 17 0x1462859688acc8089b888a1405114792742c15f2b85a851165b3c3ec9f13e37b0d2242d294644fa1661ce5421229f88c1c0f311939118d9114487ba1f014456624a285871b43e0ee70d342e02465012027326e8b9ef3919e30c73aad7e858d89cc5c1a6c39ca4473a847fc054645c8b93e21669a3c9c9bc9f61a444797e4f91942d86a183867c5c61b9c3d9ce4f8e73dd867f22e46dce7ba0f1913e599072cd47270de45a6e22eb10127d9e42cd347848b4d6639ccf2bc45cc73d93e738c739d867f1d627c4fa859e2bc57b9d672715f0b1d61398bc059e39d66d3958d348c4f8d357bac2ec50a02af85855c05a6cf3b830d8f231ceb33ac0df2788a02cf4d8d322c4e5a71722249d4269b0e0ee91ce4f8b328cf6318b33f83797f330bf8d9d31785850e4b6922f39698938bf33cf7858e928da73307b8d8cf2bdd317b889f18c3d8e74f9fe22065a6d3f231ce5fbac859a61ee22658698ff2b1a74f1a63c9169b74b3cea33cb32bc9f19e2bd7e6310a659d21471722e730b0de45a6c23ca3929d22fd173dc8bb3e72d334bc417e69d4d0b498f64f8af27c4fbdc49d074fbacde49d191ee748e943c2c599d67b8b849cfe9f13983bac808939fd3e34e72f761857a4c49cfe9f7d89b34c41c9433a5a6f217171fe6789b24e4da7d7e19e87a0e9b13e5fc9c9cc2e4a42c85accaf8bbac4191934ea64961626c41c94999bd3ef7093ce54585894c9d194fbed02c1))
(br 62
(k 9 16 0x28d530114683a44176a98384195d0b67883284839e2d359a1c5d95e1cea30f393aed422bdd6678789fcaf2ed669310b5d8bb34d661bcc75182d9428723c2ccde2ed42cf176bf549ec42cc21427314230d2d0324a519961d6bb83c2c7893d6885dbcd4248c9caa20ee932c808c2789a2833fa7c579110f3579461d75d5d90a3cc4fc1e2b0115e39c3dd1e4fc1d46d18c8455d2f1202928bb838e31a23ae0307495472d85883b1c8f08ac05d279abc21e0e495e2b3698bf20219f0192873aee2243d011cebb839150de41d75e68718e378835fb0d526924a244839e761142e905fb3d2311a2848c462a4949134428cf38c82a4f64917e9188d146992268848c9ca988c569a28caf20e2bde651c645189f30d967f1014669a3ccf7404f19285f9eccf88aa42464e1ec69798f192b4eba146832fc5790739d46d320252473d8501838bf888a934dd29107b33ec234e4a38e221eccf6589f74bc4518a965814d3e7f2a5d2a1969d4518e939d5e3ed0715e51c442be2219ef3a0c945d87b39d4657ba4aa02aa7de6c711e79aec1bde6af14d4958e578550aa834f9073acb373a8e321ccbb17657a3ccb083b9ceb968eba6873c9ceb42475cb64aa30e7518cf4555ee9858e741c7dbcc5986f23e0e18ef33dc1d70b47c1e9aa312b379ce4791347ca68e796cad5ee969a04428cf6584ad9e8f0f64450743afc5fb0d523dc3f92541da6cf598216368ac1cf71c627e8ac060ec75192524a7f20e4569a41cf7888f73c4839ef5d92a8d3ee1)
(br 150
(br 46
(k 8 14 0x7b30c5791f5191f5db9c7da82738cb38c39e56e91831f3ed3e1cf1f51878c5d661eeaf3c41a3073dd3e832fc44d82106c14f946e7a19fc47d823062633c68bc5963ae0e41ca3a56c17d867acc7d8ee1666f20e5683a7c3799e3ec6f59abdd327092c05d60c375a44599fc45cc375aee0e15ef70d167bc59624e7f20e732ecb31f6af22683bad8239cfb38c8b986505497da4f070c383bad470b1d257873ba43fc1c41d826f20efb598b30e780c7cfb0c37b88fc05cf0751b4c10b3f91e1fc6f73a4c87838af20e7da9ef739cc35984069ef71e2cb15637ba59e2fc92a22f1083c051167837c05113c58ee9061c04d1839417489f96c87256a1d34b388b9cf6a9)
(k 9 14 0x3ac59c4434d664d953071d63ae17250e7344e31a307a18719cf078f8a4a7288a4b077d8e73ed66a30b31670b7bb2c2fe1642c9f83847caf398614fc2cd373b0449cd35789b34d8e6786798e9b11f5787dabcbb67d0c6795e33cb3a0c9cae25683c9c1846f19e7e2ccf29b4f8b3305ce61ba430e023ecc30d373d850183885859b9ceb69c04f192a2241c69a1634e0e8f20227ce730d0183c7c73a02b32721ff3980a22fb51867966f71ee7dc44f1658c71664db3c59b9c88911849f631d369f0a934e0e75966166e731e02c37485993ee72268484fc1dd70b06f7390731c83a3ee751b4d827513e5da7226e2220f0b20ed347869aac85a7d461764fc9c2acb320e87808b321de2d37490b2cc4f97675d34759f73924e4d96711059c1e1669a3c39e023ac88b9e0e7d89b42dc6a31eecb095a8c73aec3d966379f69f938599ec28e0f4139da6e90af0de9f939a634c5f95f1341dd61cd2b43c39aec85a7dcec140859c4cfb08b30e0288a3c59916405867d87d9870b34d1f07116619c67d850a22fb202c383a8c42cc37b9e2cb19e39cb0a2241d277da7cc33f87398691404f169ba47d9867384fba489b9c4fbec4fb0e4e858b369b04ea4d))
(br 158
(k 9 14 0x78b2ca311649de3390ab519161568b28cab111072cd463d8d332c44966a31662ce8285305ee23d0144d077590733c4f946f731caf1413789f68c9c5195e9b1a283b4de610a51c448797649c83a87194fb05ce81023d86a31869f8399645c67b2ca31ec65a0e9f9c8a315680a2c28e02c31869f888c30f737a7d82e10c15f8bf10ec327e0e1edc613e68cac6798279c4c27cf6e30cf549e64fb2cd630c67a4c8391b41d7e8728c17dce5f8cb67aac6099679abc738e71cf0319668a0f272a9073dc83b9cfe9fa185fa1c79abc2edce61a8c3dc57bcc5f946e74499eab182798f31e27386f345e7272a8fe9f8f8519bcd30e7549ec22e5755901738f64f869c1d86eb1a2698eb3dcde2ecd35593ecf478f305fd36362eca39f9ec7397e89bac8d8af79996cf0eb9290f49d863ace145c75b0e7e39c61bac51b86360dea327c4fb0def071130eb61c1e4e20241b0c9f133808734fb9c6193eeb0af27e82f38cb054241ce719f1b2bc3494f49e827393ef734c1a465915ee2bcd3305cf170f357857bcd9e49d3e4652720ed3739bc758c17387327c7f7bb0d665d)
(k 9 19 0x8f97e479666f30e3701344cb1470715e2be4efb08d9eccb5f837a3e7b6380de554fc6e0e7d887b2d077fb8c638c723e8ba16af9992524a84d4c9f0df412130b8791f45c506570f41da60915793f4f07f22e831bcd3678931bd5e4fcac4f95e770c7619a70793ba419e63c6e3224c92a82871ecd12aca98c7a09bd524ac37c7cb318e494ab57b2c50847e7f4137c1c639195055efb19ed1938cf41c6798e519ec63a0f4169bcc618c37f88323d9e33caf1dc2a59e4f95e69cadd22848f087c949bc6d1f015f86997e4fc944fc859c31b34d1ec383bac07f409264395e1f7391cd671915f27384a92b8fb346162cca36183ed82689fd3e2169330c7d92b659e6af1f6a9a828589140586a324e3ed1f3fa7cde30c8583bc7cfb61a8c479076790743acda633d4119e938a0b2d527095c9f55bdc47e4e8da1e92a9247d0f1d67b9a72580a121825bc8575cfd091a31b0b327d4714259cad83278c90142468875b4e032521228c55946859fa363064f191c85191f38c54cacf71b21e938a12a4f6e92328f9768787d96650a4c14c833fa7e56c111f28576958d387c1e822568f9cc7197e8faec38cfb4ad1f9a9fc75a7e8dc64998bb43e3e46ceb95aa44ada215eb374c9e22e7))))))))
(br 82
(br 142
(br 116
(br 105
(k 8 17 0x26c8f33c4187d47adc1fe2e29e8fc5d6e11f4f4ad9f0b19e0f236d3d4e21c6524e9b4aca10a39397721095d1c59c5cfe2154eb114f2993695d05df090cf0fea758884a2c9326c84a3d82087a975d479b4aea1e7d9887f081848938b83fadc5b8cecf45c8424cb78b8a92dc8ab3d1661cc46796eb13290907aa71020fe8724e2e459862ed2752d4e3eadb212ba948439f692c1176a5a2a1170faecc4f222cc329c3cd6e4dd3908f31c854e8119e1fd6e1fd4eb11173cd6e1265f2128326d9e4251ec1468b724c4859e8b019e7f97dee930911ec319e1cc909fd6f17048696633f90a174f249c90cf4a5d755936a9d424250f4a5172122154e43cfacf1391cd1e6793633ca78d85759e7d87c4c2ed0e4788323c870fa7f5b88745cb70daa1539768307)
(k 9 13 0x1071df1b1fe838cf859de8b20e7f84190745b3e1624c8b77aec5ba0e7788dc1c54a2a29e370125683c259e14e61c1dbe2dcef10742d9e77a2c27ca721327839fc1fc9f8390942c849170767aed43231335b854c6d9e29c45cfc8b94f1b778a0a9717065d055277c6dbe37c6fadc6f976ef848549de8b1533308354b7c4fd165188729d7646d2b4cc3f94f436fd05feab13e33d3654898a4258a2ca78ee418674db056e38c459136fa6c65a26a919671c2dfe27d0917659b7c67a122b2cf6fa6c6faa419e8d1e5161f612b783845bcca12ac4983ce0e794f88b1534ce9a4cde6792aceebb77c3c23d4626dbe0a27f152204fe757f84da8c84b7e024ace3404539bf070e39a8409422068307a1c245060ea90fa6fa1242479a687741d0f0b0932891b53855a1455a4e12ef5d842e96a32ec89a8627d1a858835bb7c28c61b7d1e1be8f1867f958ab0fec328cee212619fdc6ff084aecdf3f91737e165bc1d82e71ce0a679d3c9b0b3548a0a15df1b678cf152e713745bbd7647cef0a5c5e6a779dc3be3689d3c45e6a77cac39e269b6f81dd16ef30c4d4ee7390e26d2ba6b7c459134adbf1717623c7f8b87711e23ca74f1335ba6d164ac18e9616f4341a6dbecf858ab0fa7f136266533ce9e8b14318d4e4184e4ea4e507434db7c22c7f3b9171d69e1fc4d4ea9f95833a4e739d43a8db4d4db0c43a9e95aedfe22cdf21ca93bc494df598b78f82a5bf1f4db3e1ef1))
(br 120
(br 146
(k 8 13 0x79a9c29cab8b9ce3cd9e8f14e2ac5b34d6f1f09b5196ee3152678275513facc99a6dbe26c2acba36aa51e45c1746d59a3ea95b822c9363936f371c3c04e9b536e70b669b1d1e4fc55cbc34d571f5b91926ca90ab54ade1f1319e638c747861a068f37cfe1568f1eedf4d8679be85053d459e1c68b21d8e19e8b0f340cb6c74784dcfdbe6d2766a09b819462367f26dbe5bd043f8ea19e73a3cda2cc8b28c1fc7adf34d45a2116b71be9b05991f3f46d036798e6f96c478b347d6e0d236a3c9b6f88f26deeab1ee0ce5b90e7bc6c68a57176fa0d5301)
(k 9 12 0x153011a658bbc9b8ff39e8695a6ad11a650d2b0974f14f557787f71895c5d4f29e028511e30d368d83fb9c97b1dc60e347e1680b9da2266ff22e68c04859317fa02405a31b77a8c4cd1b459ee0c78bc2c8bc0dc631cd327e5565e8fc0c4e5161527561c3e261039a98ec30a714fa1c5d9e850ba4d8a7c6cf7428e363d3602143459d442c8fc0c519a72f27644d5667c6eea5d055bbe361066d0fe459a67585d341a67f8b99e065459a71f8191f23e8b87ce5a2b7045845c653146b1e1e464a708b87b1e264cc908daa70a96396f172668b9743196e11e632dd4222cb607ba6cb72a5174f67a160211f51916b7116cf0459a6a711669ade3f030ce40d3a698cf21ca5a9d3745bfc38d1f4f91f6796f0f68bcc4f87f2ad1e5393623c9b858b31470b8f891c2c8faaa98c3dde2164dce42165b2168342d5442d163f94e59b4626234790a191d3607ad1479d418f4f0b6469072b908a19e68f0feb33bda2350895991e2167bd3c54cae8a2165b9df2111ea90832188f548b34e94b47cfed1ba821e3e989dcb323e95a0c47d0ba7a568f9a974458b726cf247d434dc8911b29ca642d074f08f558893dd072b04720e1650dfe4adee9b67a1602df))
(br 128
(br 115
(k 8 14 0x7f23c3be426887554d3455a142a5032167640d561467b9714858f6f18e999eea9a6adc6895210f2d2a47fa590a2a4b7216064b446c248fa125d10e8ba0620612855dc1c212a33de964257620e479fc2ad1e9b2de07250ea5487f5596740c7516e469353fcec548feabc48689fc9b186598b39d8b320e561568f99aa44ad338fadc5165653c89b885da34a9106519fe0e8b8a97fd0c519434aca647d432432b3f91f50d2ba2c2e9a28c834cc20e2e5590e9d8bf432cc26cf2c7428c72ec7ba067f27642556b710750e069b92b7c5d89310337d069f1be1d5464658e8f1be6387d51836a0d7687858c308f5593f0308f55b7c4ccc38f87d4393e1dc95a86836faed1a23e30d8f6f22e8492b38d8668d2c90a12bb2564192b61a260a2c3106bb256aba1b7cfe48c7b88f819bf3b1094ccd1b788323e066f9d423e066faad6ec1)
(k 9 13 0x41cff14345d1f81bcc304da49552f716e2ed03839332edde4d53314583a3f0379854d3421d168522ec17b83f97707081c7d6e10f0320f0934442a9d9ef322a2dca742a66454a914e858dbbc5356e4250a30d82f791a3413ebb40e0e10acb09e3fb058e1fc9190ac740d6e2368513742aedde29633ca742a2c83a3e678a72de470310311f338c923267375bb1c27ca7469094ce3210b3777aede6040cdb194786d6596f2526e8cb044d94e17c7f136cf5b9de9b917053bfe96f35c632857ba844590e11abb538466071f5b89b26653addbe0f35dbfc51a06b771821da2a31e6bb0d1519761a2a92ecba4dc8b94e23c774587729d774142c6c50e2e958a1c5e369b839b449b4ac4790e5d96b7dde3bcb306d2a64a8f10a4ad4f8d84ad0a54d069a2a64ab70a9598854db7c2dcef1023bcff22c650a125479855223e9b10e21d0aef042a4b4147841a6ccea96fb2c46612464c26fb05eeab))
(k 9 16 0x32cab30437d0720eb1273311be5b9391bf494c51ac187898ded1729da6f301fdbf4d45c90a62f31551f4b34c5be7987898a8268bfd561438b94ef31a22c4d15069a0e74142c1da6ef18229c55a3e4a8f9191466fd0c5091e1832d3a90ed327a6885b9a741284d12e919428b710e47b4d821373f4ee4b038390f16eab2172508b589824088110e47b055611e459066d20543192462a6b1a4ab78785890260a345890220582832a2a08a09b59ea18c8cf29a96a826d14d97a5a8102ed06523059f3d2a32569c1dee43c879a6d1049d9f49468a1234b7879494f453d0c6390e33d6e4bd4ea111a50a1e8f69c1c4bd3b2142ae4a29c69a3d0b514086d10a8150897a4a42a0442a4a6d588ab28469a8650c1d8227cb70cf93a1e8316eab16ed321e83a2c24e0ea368c65e62ac49d0ecb0a323e27d42bb8cc1c9e841956b724e8fb2e3221e55d4455b064a14d21e3e5994150c660ef718e5b93e0a1a1e4eff8c85da349b11a9f0c146b1e1ef3040a160e07f83d043fb45461d4ab5b88d4fc5196ef7083aed0e41d433fbfd82e7718bb10a3cd76a11e6555be46879aed430f1158da1e5197628c225bebb2e823e8287d2451977190df468db5521e1b6833da690f0a3658479673d8d9be37cbba1d050aab1073f8e650d1f49d4628642c1c1f432d0cfe214eea35db9c50cb321c8a91646d2b39a3e0e22c3c9174bd16a729a2ea1c83a3de61443e8ba612861d69b272821f5a31551827aa7a04b129c6c4f555127a6c654e204a143bcc4654140962525430742b4ddf09))))
(br 70
(br 116
(k 8 12 0x20e6fcec7da46cf27295c5c3bccf45bcc41da620e4f99e8b226df878df27c60a1c7db3e1618240cce3f916fb1075b825507079c8cf2de56d31565b8c165c3e2e1befb061a06033d91d64918b733d391df2b16e538b760bcda60fecf37cb17d8958cf798df4fbede24fca73c45667b2319efb1e27db7e03350eb8b9863bd2b41cfb202789f6c33f819df687a0487ac4879f60eb29b3c2aade470105180bc5161f629de623cb7959361cd3983a0441d6e3ed2b2569cc1cfeb1256f1698679de6fc8cd31168b9bf0f09b679370cf274fbed834d)
(br 96
(k 8 12 0xa09bf555861e5dc4d0710f2edfee320e21ecb16ee3998e30cf899c73584871b1cb78b887c4dbef316e43d7627ca686b4faec398775daac5db4e1221eab2dc0fad343cfebb8b89992a16f339ac0467835cd56ef30d6339633fd133f96344d0f3baec338be43cd69f4592316170c3dbeef18e9d9566784fb7cc791a2e0cf6fa0c9c9970f27637d0767a7e821194accecf26e8787999e4e9f26e9389f9585f1e6674db7c4d9c679b1e9afb)
(k 9 16 0x90962ef3c4e126221e8fa096243dc30720e7790f78adc22dde7db2c988c70ca8b1a6a73ec879f7210d32767fb1df6f19a93110e63ccc5553d90a9dc2f31d611f072dccb37dde19edf7d8fb798b721e8988733df6df039916c77dbcde237c6f9f6cf1de7dc5c7dbcd6221f0711622dfecb37c5488c9f6baf370d842edde809f650c719d71f3ec34cfe186eb3ece68f8387191f83a2c17c6b45a9cfb19e43cd3838459a6bb77847d77190bb80c8cd353853b4cc77d99c63a3de61652b0cf1f1e2a723c50ca633bbd07067051479cd8efb6f8c709dc3de621ee17f879b3cef37e02465f68b65870bcc5b90f6f8e179bbc43e423cd6222c69a9cdf70c1c2c46791e53b4c465e258b1de63c4b121e959e6c76fbec934d0d383844e1e8b659be0cf80adc4dd1f23c9ac3e02df08f69c1dd647c5d923459a6a720231cb729e0f17226df79841c6767a2cd327e6991941d16c725a39881338fe5849b1ff0745b7df739023da687c1dd62ed41778df7d8fb798a723c47c1c5dbbc9590f8388b29e32f31e6fb5888f9bf0f2262928cd35357dbcde21de7746440a6ce30b20eebb2dd024d16e43e2e3c54e43dbe09b9ab7df76d1c6565418d881848b71decf458810eb679df235385943dbf3d808ff21f074650111b22cd32690f34cb36d1fe31de62bb1934d4e44c87bbd016fd55c285)))
(br 62
(k 9 13 0x8727d0b1d27f0df5d8cb4fb843a4c11fd763a53eef20e7488b778a99628b27de6b70e17f84fc1dd6799073cc74c2c839be749fc4faa483845ac4c179adc214839c68b65982e187a0c799be1e6c733cdf928cf748c7608df1e71913f0b1966f9d260bbc6f9d228d827f3c860947190e6459470b13ea90cf749fc18268ca493a7cfe3052b18307127a6b4616df41bec7d9de7190a1dce321e77d75d246d25a0831cef6f8e379d74851c72570901256e938c37e168c868b7cfefb0cf37df637ce9779e485a1e7f8f3256e9678859c32b24e49d2b85b45be83a6bc477949495e6748539f678867cbd1783ba42c4f174982ef12b5b94e7785190e47b1ca77d89090311e53cbcc198df60ef3ac8d121eeb10a0febb60bbe8208f87c1cf13ec95a0ee918274a0e41e56304a0c1cff5da1eef0ff78890a9e5e3bc8f31cf620ec708b83adc42a9d62f3a6860bfca09fe31c8fadc8f25ea779c1dc2d3)
(br 54
(k 9 16 0x3cc77adc799c2a6b2c22c9b2cc77cb6c2a6b7c758b779c948b89b6f89b2dd1609b6f917214069ae90cb385fe23c47c1dd61630929c7f99e8b798709beff06193e7f26d0b385beeb09f26283a26b7459bef316e33d0b2bab745a2e2dd0b6fba61e8308ca2cc779820e83616f8df4286f98ef3564639bf299286193f291624fcd5d2020cff4311663c2c80cd67210e67c2e4adf96813ec33fba4cb13e4db7c20e9f29d1618658ba4fe42c9b344689fdbe83a6bec3ede644c9abedbe3864a74841b7d259687da1c7da2c3465e3ce328f0fb458df3a536791fe7996e404fb6f849d9e6fd0d374add233cdf3ec70c3e4a83a6bc416620ca6e13ecef26c11d391fe7d883a0924fed16f8ef3cd6e6587d9a2671f6256fb6f92f21f411d7254e5a27f092c6602505254e5a28b4794120477840d36aa5363208dd8ddf3da0c04a088b8cb84779f695bc50aab0345e3474ac7dc951e2ec87a3c2c4d1a68d194a82850a0c3d1eeb09b4292547b860e10f47c1cf15b88729c4669a3850a4c48f92c1c5951e4287b2c69afb798f11f683ca4799773510eb08cf43d368391c27653679074792b5b9cc819312c6b33d0f220e4d9e6420b7458fe515892b78d35d2d3)
(k 8 13 0x3fcf31d233cef80c8c9ac3c918e93061e9a8c170994809de4250f799fe3fd01a69c355040bacf3a688b29dc3190339168db85fe4050712437e02857592758c4917687a14c177d0483870c1dd67483fd7687d3460a1f4177840cbc7b4d453b85e6d30fe21ed3479063a87dc94c13c8b224a13efb609e692494a33052968871bfc20cab92bac2ac47b4d82ef139495be4e52551877a7d82fb408ef1a7071e32532c789563c9013c4ef5d8a0a72a6becfedf1017590138dfe404d3779e23bcc728285b7c20cd1a6a7df6a30d37784db3cc723c9f7db052a28ccb10b0fe4ed1643cd672df0814d8c745b0437cea3ee9af105ba2c5bb449a9c2df808539bf2f1be60997417f847b04458d13fb7df6ab095a09c2146ef3ec6888175c1e9a0d15060eeb3ee721162549b3f91eef60b4c9b2d)))))
(br 134
(br 74
(br 112
(k 9 13 0xaf24a88982cf23688afc4f84f957358790f22285afe02df1be8c84f8a14ed1ec38790b698df1bf2b1869dc3c9f5fc1c306064648cc0c235830f458bf4550f8b842afca311a19d2f235366984d99d0f0ce30a7d7ec1998852bc7919c2bd9ea11634189b885a1a0e2a4de071909b2ad0a26c9ba5683a6846a6c8194946a7d830f6fbfc03391b39afd8333232df4f91b23615f336fafe0241c2ae6adf11737e4645666cb17e3d931468df4fb061eef030a7d82305de32cc15f8c1214a3a5667678754044466e9f15e870f67f9479599dbe17edf1be8318211ac1579bf2b07b6587b2c7076f8bf41e4a19c7337d829f93860a7c48d2f4a49f83b3c9aa5e91b7e0629a4943dd3419d0acf5fb2c3d92f5f89f10e9b67b7c30cd3978619ec9bb4e5210b2913e7992c1c24cbf19d3624d5e0ae83d2d2740cdf4fb061efb10f17efb659750eb571570f0a31fea23387557cadbe32c3ad7e67c6c4d50e21e95c8d2f55b7d0a48cb323657b3c5195e4fbac31c8b879ecd319e225be37d7e1be93bed1b4f85fb2c4fa3c4f9367b87cc433cbf7d8cf8788f37dd61970f918b117e3dc3c6798e19e8f58cae2f51928df0df1ee4ecf26e8f8dfab8c70bf99a4a2cdbf273da7c5f98e4d463a6b332a31b67cae22f1)
(br 88
(k 9 14 0xcf2fc22ebb5fbbcfb17e638bf8b8bf1768367bc45f8bf43c45e72d317e8788bd35a6bb77c1c758fb2adee3acf78c8bf25618d06cf7885fbac59a32f7033acd9e3accf5fbc42450f599562457e0eea129b195dbbe3607d9870f9492945d76d30a2b4d76e70bb739f6bf1de599063ac69966ef5da860e85236779197b8f13d8ef8a96646c116bb31e222354f8dbc47f8fb42c8da7a5622c7353cff8cbdd9e39d1717e7b85dc648ca56f18b9cf11758b31d6bf1cf0b13aa68eb3de1677a847b88b0eabb176a121e84afdd6245f646d0f1230373c641ce75c5c43e9b093ecfe19cef5da360e8f0428e7192327f598878932cdf67f838a112b55cb4fb1370f13357917196789199ebf08b3ee728d07f22e0ea10fe29b155786724517191154993345e4622f1959c3dde31cacc547787f7bacc5788b819ee15c7799cf79d85fc964ecf78b2c678cf478e7598d339c8d1762ed9ef17782ed8e4f9df231de78c545d8bb6990f7f90b13e34d774f78b3cee45c1fc8d67bfc8b87f236224cc6391557c5e6af1958ab0675591b0f06777b4c7799ef107f19da659b9d3639c8ba52d32162edde48d0f25b1729b093f83bccf5d9dc8ba127f69a8423d8e45a360ee9)
(br 136
(k 9 16 0x4dbdc3adde8b12f3bc9b3ab7c19e759589b8189b2164dca426d572f7bbec4087bc94fb136df3ab9c738c137dde758eb24675b7ceabf0e717eeb3ee5633c4daae022acfb37d3e22e6fbbc659be9b20e6f91737ddebf206939278b94d4c5514d5bee71ee6fa06fb3a8eb26cef1d677936df093c94df75afc929bee71077b89b81bed02791ee839073bc9b1e90726c3d9464dbbce62564d90b839d44da0e8713e858834ae6a1d42264ae674f3a9e463a6e89a0d36cf6f8751f72313651b0c4393e3ab7c7796627c5d0fa6f9d60ebb738b3116cf1fe77aec4ae4e2edde33d36df558872ac4c4f62ee0ee719e22cf627c5793e81608c15d913404bb6fbbc7790b2edce83a4e49d86204752adbeeb5fcb430cdf7f8bf37e4e8b8318eadf27cbf838af2ec9f37c244bb8b8912ec75a7dbeab7789127c2ad162cc698b90b27dbe2148bb7d86837b83ad77171225db0c958d2515023ab7dce39d4b31d3340c95a66df0ea419334f82f9747548bddf719166758bf2ad9e33cf6136cf418ab12731a164db3e5621cab0fa31df620c4726dbecf4f821d3e55c8c49d3e95976b30df55bac5f95642d062ccf62ccaf2ae562ad76176bf20cef15e63976471fd3ecf2e877b7c1be7939d3e31e5627caf2168cb7d77231ce2adbe1ec99b7d7eeb15614f4e9ec8e27432e56af3185f9ec939be85cacfe32c7d9ec9590b3aec699b7d36cf3abc47b98e20ecb3051619c33c1c8b1063390ec16f93310732d8efb0738390775b7c6f88941cfe5d891b7d82874f8cb0e62992b4ce9a8912b6fc8c8b84db9cab9ce6311f176fbac6fa2e10edf2022fd7717779ee45df6c1578bb3ec8b2b62ee4623ebb75b7d568d)
(k 9 13 0x5dbbceb4044ae2ef127215e8798efb78b2c48d1528633ab2cf7d923455de758bf1f7150a6abd7e4551f55bac26df6cf8085d8af679d65d095d64920ee95aedd73978b7c918f67599ea79363fe5648c9c9becf13e5586fb3d5e7708bc54cf578af6fcac699ce6fa6e0229e8b0679d6774ad5f170af3ae5633e9e4db7de2e92025793e33cc72bc91a7e9e27caf9590337c7934d3633cdf1be37d76af19e9f7586fc3c22eaf398bf6fc046fa7c2bcc66785f9a7712be2ebb77b041d67bc948ca8c2ce3277b2cc2534558b33ada7390f739e9a9cc1c1565fce5decb0c37395624675bbd0769ba52240cf71a6eb069c95d6534b30ef3977a8c3acf71095dbbc7db4cba3ee721ed0b1ee75b4e4b0717e83843987077bb2c919663bdd645c69b0e0ee9508f71ce2fe16eb0ef3d869942ef3dd660f761b4c26dcf2575a8c24f195999e1fecf7bb2c7d97e3adce28cbb4e65a17630e1e858c9093ec7b9a65da1e851d7253c83ae4a7f1de3bd1ebb1253f8dea3069b0e1e07f73bad768550c1c26cef3c8ef559ce3bd07698679dd2b41d42e911730dee26c7589b7b9de79878ef107779eeb31de7ba6c7bb0da626c859369f1094fbbd7e19c93a7c4fc3c34c6f4d897a869b2cb073c84fc9e32f77db050329))))
(br 58
(br 131
(k 8 12 0x7dac51121ee11f6a79d630eb2186b18e87dce62243dc28d1d63d9f66fa84888fb0b742e5243e3aa125ea693994a228eb4dee0c350c3d117586890350ca511475cf251d63ad7e91939698eb52d39739171d6bf48c97a2ed3ac82c52169bdc91bbc908a334d03509a2e78e8399bf2d22e3ddf639d236f88fafc9f34da28d8892334ca3a56fb70d14968e73a6521be8d888713843f9c27922258cb434496b7e228d4f92311b9ba4696dbca8a434b247031f6e1a3884a42791eea11d67b9a63dceb1d6d34285bbac63946ffa5a4eb111a3ac2347fa5b7e5b111f6e1958e93dc6f9df230df77afc748a177822c7d4788b67cddeed31a6284c38d9be3451181b9e3b65)
(br 103
(k 9 16 0x74c9c45dee77a6b391c2df092c75ee136e16fcdc20c9b75850ba5df231361bf35758cb2ddee099a6dbeff70c3c25a4dc45ee77899a2f1d74b4c4cd2758816f27aac45d61431d13645ac4aac45debf19618e819ef552732d888d112b4189b9683fd3d2b25a9b3cc44968b3958874db85befb127aa93b49e4a1d34f45eb21f72f1d317b284db7c7485f9a68f4588f1d2bf8b89b6f8df68d945f93646d0323e7bb4d1e0fe4dd45a32517e2fd4f344d34785fccd6e17f333459649c99a8f519288da1e8b11e1bcee1bc8b5f90f4dccdd21bca1a0dbf558e8fb37ca7a862f327a692b476a3252669ba861ee9f6525e9d8f740e4a40cd33ddf66f9431be7ba4e8340e9f55888fb37c299064788eb7d173b93765196475be37c81d3e23557089cb4d0311e3bd6e26c479965bafd173317e75849cb2d5ca6bf81c945796e3ad1e23c69add7f17047cec81d3e2265bec7d90632c6320cee1069f2be562670b3ec99c3d36df0a197e9ba3e3646d2726622e4641c3d9632c7728699a3c99a4e87a6c836fb466af1)
(k 9 17 0x3bc92bec0d2bf92bc4879355f8bf7d85fc94e14d5e2cb17e778e178adc1069f7d8c3385e24a478cd57edf0df4e5253be1e1a2968d126cf250b7df61a32552c9b384689be37ce243cdf92cd5e211a95b2c405be9b3bc142469dc9b77b4c8ba1e43c4dd2e3e43e56424d130c0514db0e56df7f87d77b9c31ca349dce1447928495a4e8d6fbec73a2e1cec39590f4d893b7c9aa3b0f65893abcdf7d8af49d4f26ddef1a69ec0f140d0f92a229b2fdce2fdde3c44dbbd9626d033bc34cd64dbc56e3ecef0e74f9f72b041cd5e24d5f6d12229a93522df677afdbe2fc3b936f13bc136b778b2c566062dde22dd271335fc0eaae917e2bc9f2fdf6262bf778c378b7cda206b714f23606c737c88a6a81b9c4f95e53cd16fbec298af958af37cee2169f2bda239d36f1088abca32148ba9ef137cee4dbbcf7230df445ce7787923a30e52a10df28a93c45a2e70fe49c58d3d6ed37b8b128c94b2c7394f26def111a2df7dacc2cd6e385be236e72dc478e72865270b7e561ce28dee7f1467712578abc4ce22929868f1664790f3b894bde56b7698e704fbc66b1b0f72bda62343d90347d55cf11129739e246b7da2202b714d80b7c2151b12778d356e22c536933374ac408f99ac5d21f48b21422cc3aac0d6e6fca439d6e6fa5678845a14df24e6fadeaa2dd271275bc945153573a4ed112b9a895a6d6edf3cc457eeb)))
(br 66
(k 9 16 0x3ecd30e737cbf619254ecbf1069367bc4699015f8f22768b99f2b788305ee77b4c33ddebf11283966e71661f48b05fc6c5fcbce9aaccd1737c17e632068ba3ea234e732567bc63a691de20d0f106a18382ddce879a650bdcef0f7618f73bcc60ff2b8bbc5662dc5bafc838fe39cf14783c98d7e8316e1a30794907166b7a69170f278ade6b0f758d311e2cc8b2dceef12aa23c3c9dc45afde2670f15b8f159c3c20ef73ad421f669bdeaa1a693acc928d38bafde28367ac45150f19f557d8cf41c43d9efb3ada645c0cf9aa6d0e5bb7c8390143dd6d320e40d0f67becf220c41a1f0710687b3c29d865bbad4221eb71be33899a6ab7879067b1beeb1be8b849cacce32c9b878df41b3de2e10a1404d17391137df6788f1256939befb43dc221e870ef878cb80c5c4db864654517087aca2ea12725647bd353b41a3a46e2eb126e73a762fcd343927958fb206e79cc446992b7da1ee18385f90143cd2872229ac5c4d90f21f2138b858211ec31112c911125062226fcd602bf088a9c69ade563c61f17069c1d4ee1758eb3dcfb13649bc445cf7509e31d0b1779d629e467d81ce3a774ac539d6d17899c3b9c28e8df2c91d386aa3ecf19ac3c425175f8fb65a0e49cd343c87bdcf18e90737ceb3ec41e427170868bc4345f649de2df9aa0d9e8d)
(br 146
(k 8 12 0x43b05a6f739c8b9234385fadcd326c5f98c8f67bc42cceb33dee24eeb5f8517384dbddf61eed33ece72dc739f69f05f93f037390b26df621c579ecb769914f20fb958e73dcdf809765a48ceb05fadc8acf1d68b99f2b166919d647cf79d90e67a7c6f9ee4990e5f99e1fd274f893b7ca6b9c61c5c7587f1ee4ecf95975e311107738a341df614269c1c7d8b723dce509a6b31f669942cf7b90f1ce4756f2309f23c7f9593627cb722acc4191e534fa1968322b3de2b1)
(k 9 16 0x3ece79d8d367d552d2844f9742fcd3246df779f630cfb37dce17e37d063453eeb1beef0836f9a2e70f691a0efbaf8ef39c47bae7608941df6f73bce71073aece3ed01a88eb48d16df31860bdc37d222fcd380bbceb8b99e8d1de40542698df20c448f611f0737d064fd2c37e5624e6fcae0e6f7db8433c6fbae5a5089da7cb730c3d93ecf345e23ece716e618c630e768bbc4d230caab7c37d06fb20241b4c5b986a11265b98624c4791653cf6b711ec38786f9ecc34186fa4e8dd34b8c453ef1708758d188a3c789de75adc7db2c5b97e77b042fdd630420c8b5fbac779f678c8e9adf0eb479962fcef608e73ec68923233045fbadbe631014e469c45de23cb7789236f8f12dd1137dd60ee47bbd831716e6f849c3cbf20c9f609397789c93968b7df629f390df24ecb9cb45e2cf468c13843ee223bd820eeef3ad623ec60b4dc3551ce7da063859621ee15b82fce7759cc73c9c7dc0e221ce7dc4441843a6e1ee16f9e41fe77a1e7b49c3d96e67c0cdf70a847d91724f4d3adce22293a06eb091444e6ef5b88b9f673658cf0e681afc34d0f4d9270ee809cd7e4fbbd820a741986e70a728bec488fba89a3230ee4d8915fb041cc835f895afcc620e2eeb1f6cf6fa345b9be2de2e32ca7b7d0e32cdf6782fe36b71a2cb19e70b7eea3bca7a4e95986df12b93b2c5bac4e124e1df27658566565664e8d6fd6c6194e5b8cf6596270cbe9a49d4f2242dd62b312b65962cf9c87b0a32dd135b122419174ecb7adacc17f2747cdfaa846b7e56eb09f1e4ee27d1249d0337d06cf88bc48b35)))))
(k 0 0 0x0)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [92] [86, 98] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15

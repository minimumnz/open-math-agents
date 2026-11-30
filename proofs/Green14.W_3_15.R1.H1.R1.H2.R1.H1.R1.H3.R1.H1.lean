import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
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
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR111 : Nat := 0x2000000000000000000004000009000000000000000000000000000
def rootB111 : Nat := 0x6000000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([134] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 97
(br 95
(br 128
(br 124
(k 7 12 0x93c5c9682668f2d26b1f878cd132b50995acb4a99229d93bac117479694b14b516cf2d93c2c1c24c91e254cdaad1e5a52c47d3e6226c5493a4cadca687348acc498593f8e147c5c489de6f1b25a32439a846e2a488a559a2549932493a3687a85aa1253791e3f8e72707393a6e5bc6c2ea6a558a13a9332d26b0f4e839d3751d12afa1e63073d1503170925151e752656b2b)
(k 9 15 0x111a289b8eccc85cb43f6263a52d85cbc8e87ed151d444d58bcac54888993254153a23654667054ad2a6a84d9973319685a44e90f12168e9d53a444c94a8f1629ab2b4b88292b6ac3c18b1d99bdc1ef054a92f4ad8a6ac6cf74d192285c23a849616c94743f4a932c443f8654584c9952e324db354e845a6436a740dae7649c2a113207b4c996221163dbdc4cb9d92a962836953250caa58f7888f79a83d9955236a656a2163dd6a991eea107e94522195323f4629fa5d50a2daa385110ca96c2c22d1b2ac9b1ee22f713222e223251181a56e74acc446d0238d162268b7089aa2c9ac0c26516579c22866b2b739331c22848d9a9922bd0218a46d653551d172b04a9cc7f22c9a18ac93851f1b8bc5487a2e1cf2f8184dd7c2466e5165f6b1361fc9ba1e933dd17530fd7087ecd62e18a993563a27462a447b88d2e2615235512334c5489329bc741ed2a4b58a5ac4449e8a16f2f49e7a2466f05386361cf35092bc53a628995ac744953a6292d4a96b111426698ae135656b323e46893cd61643c8fa4f550a396b1422e8f0b708e12aa7524493a8e5b9ce1d4994885ba6a9932a744cd2b47d3749d1b4cad41ce9d4094d4894749c488cb3724ee74cb163a2664d533a9c9c8795f8dcde0a22d1b2971f26666854ccc9946d2d4a88290e9523620c7b1acaa995a8b31952b4ec9e22eb))
(br 72
(br 123
(k 8 14 0x459671126e93be499a173f3f4e7267290b3418f12864a65a4c6289bb16324cd1b789311731985892c2df227f0342c9bc6e0ad72528d8d5559164cc8ba534b0d5948f99ac2d061458bcfc5493a628628da8b6acc626275961eca90f965a16a3106ab4ab244d88b18a9a91126ace3609a73c6d0b0f6449662acb328859a74ca78d2e4a1524d93f55ccc838ab9fc2d062f48520e7506d4db557214583a759626ea5acc88cfca98b89d49924b5fa5cc6271d0f640d3620a4c4da3dccc8e8da1cd670355855936370e64d8f6495f24d262e78d855cc4f9414950964d8d6b904a8b2f98b8ab9fa0e1646466c744abe59763)
(br 124
(k 8 14 0x5147894335237052648da6b11222cd28a3862a4ca22bd09b1de36d507ea16af2ae2a828a92ac22a82ade1683a2d9a1e232cd5054e88baacaf6aa0c989422aa82a257a3c43f64675a3685a963ecc426ca5a36b778a24859561cc5d2dd662acdaa14ec948ba0e8db2c549c22753f8581ecab9186f95bf4d54948dc46aa1d42eaa48ba8c4fe16aaaacca47d1b10b2e8df273552582898c6c85a8c7191185aad921594c4ba51d1f92aa4438de0f63ad663e0f72b0f71b2bb8425cea4392729b3f37c2c49ca2c8ee298bf54295)
(k 9 16 0x83c6c95a36445561119ba24fe2cc62a2a59c4d262646293b1113662c94b935c0c20f1b9b88aa7e59ca5111530766ba43167e22c92abdc2125a3a7f5585870da4a38bd37d548d06f1ae6ec524e9fc663a1c2aaa333f4ce224749f873af6a2551259b8c542e7e8b12594a6a8587396f258e8438d73f88a76064a45ecd49288d5e89962c744dd252557a26f294d49fc8cb5a7e94d1d8ae1849270a9a756793cd424a4ad446b93d0d3324e739111526f83842c65114a899a1ce72de4b3f24693a0648ea21d24cd44fe252a89be673782bac4bd0b39d17458ab2a4958558599677147439471fe2e1fc9fa9f0b5b9ce8b91894a2caa9ceaf0e1b083864a5cd2c81b9e533f2b2274ab143252e65232ca3a2cab84c8c4c8b72adab313684a67ee71c30f25e556231312a22d0e3b8a95b925142952e5cf233d895c8c65c5c9583bd5616af4b864cad0f46495c5ca2ac612ae16594745c8ca891624e9fd6551aac2e0e22699232bd12a334ca0849ee469544d42e112a89c4566fd1192cc92abc2be2ec910a23737a68eb46e4ae112746e9a46d6192c141ed524ad4b579454fd161ecb38dc458a41c9fbacab2cc8b24e38e56af0af958af75849ace373708ecc53f3d92e1c23f9f567130eb55a3645d0b3f51145ae57a24ac94149fc4442e62415171730b9f9b4aca228293185c1c49d35859354963a4960a0d6bd22e22eb24a8e92549e0a4dd258883f8e71b9aacd3af1)))
(br 100
(k 9 14 0x1e28b1e2af27ea1a6e899e2a31111aa4090b70bb470bf55e454c5194899968151a34102af1ee8966898bddaa25c9b86589a2c2268b7ba8d8a99062db5164d48b495da495f226b2b0a2c8d137e8897b937494837ca2e2212e4dd257c822626b79f9354948bb16628b7890726a92be4495f218a5d265e32b40a7444d262dcfd3152e275f228c328f6f713a274faa2a122bd0970bb4257254e843d65aaf9408314af928769fa7b89d2c3f6861fa76d0e7e3b44bbde262be4b0b15e354c54bcacee4a53531410e8d8189389a16ed12585be49487c9f64a11b1765a26fd20646e6e3f59645d354a53189bdd16a10e11457896170bb4ea20a3abc53a1fae14689d2341c2ed929fa75508ed3c48bbe47ea6226e0e4c5f23b4f9384769fa3b5e32b4b8a125276b84f13d9d40f68b7693120ef10879f92b31be53b2508b2164fe26f17684cbc53b053e911252e103fb9d361fb231ef31262f945b34459073e62211641be5e226e929fc7b9257ca2c78a0e629d32888bf44b898c2d060d23a8cb3145898c4cf6f70878383acad2e39c82c4cf6f162aa44851138516212ed3e476cc47cc453a05d96a36f93dc7b87b76c8441c971edee7cc4422d3f76b8552216f93dca6956ed0e74253f7687b7bc847c8a2a62652267b7bc44425da7b9277ca0427f0b27f0776b854622c385463852e42d164c53a48c8d38612ed08b25c829ee7e8390b45e62f71460aaa38586f0ba8da1c7b54be54295)
(br 107
(k 9 15 0xfe45a641323c513134581ee22f74aa8c7e8e123661204fe2aae1458fd06598a2d321fb1322d2b4b88d25489083468f73f52a8555af426a652cd325e85999519768428ed929ea8b0ed32acc769fabd2890b3d484aa22891a20c5f8cbb4f94091d227053b44fe3a76a042663a44dda46e0ab312595be5e29d085a5c9b266222370504fe0b1b90a642a34b46e3a27652817a94b4ad0b28c9b09b4ac81a8a16952268590b40a75da13225d022749576d2c4cc6c495660f631c452a9b13644d2f0b7b84b9371122626e37050a327626ed12b4b92b4ea044de568d91189a65e2b50769ea7bccd0689832be64a1128cc7492bb4f92669bbd6a22f474c747bbb6423f47ac7432a167e88e995ea9906545a5abd1512f4ca42d2b4abe6621173741c41e669fbb45e92d4abe42629596bf44cd06236992acbd968ab46e6ef78882cd314ccd49f9ee4ea562247508b2fa66361d49989c741332b46d6a1a58b113e426dee83897a2e260ff4d41d1395bb5e21d525254f108b234ca2173125622e273f4292b083d1e5685a2d2afd2662a3338592b1171378bb48ba0e2ae4610a958dbd5c2a91075496a10a2632d4ac444291a217554ab85fa274b528ea6a630b16a4a957117b845b8425ca988ad445a75e248c28cf63dd171315622d524ecac3dc4ad45524b9164ec2ddab9)
(br 135
(k 9 14 0x117599733526eeb13a51d4d29a9d2e612ed28e9a9ea246870975495c919354a52575d1dda25a9d083256a620c9593ad5f351083a663a828a926e990b79bc15d62ac4aad4a976c8451d5251d320419963a99132d57a855a54997e818cc255a545b8b7458fe992747a8fd4aaa4224a90fe9925a4e51d1b30ad5f331135429fa76820df245a656e1fc4293215539d1d2a5703aea6854a916875587c857758f61ec9abad0f511324c5ea2349726dfb2d0957c88ba1ca9a2e7f1edeb1b1f2769ea48dfa4148d4b45bbf4fe8b54b842656a54855af4959364747ca3a654cad43b536a9a88bd2641fd32b50fe4daa63613255af4b90ea429fa3147cbf4fe26b1771aa51612b52d665ccd432d2e2f45496e9aa66620e71b599272dc194bd3fd1dd71d0b34991b4cceb5bab21666b05226959272a6a3c952b2da328755ccd5d6ed11b9ba56132b598a6af94ebc441d174592e13a931264c95240a5c41d1a2e90749a2cfa0fa5a91aa920e8b3d84ba2c94947708f18ba04e61024ca5c8d9969312f709da7b08e4ba2cda214971363ac9b4389d499f4254b34287c9c2954b87cc6d527b1561fad53e44392e49b852a3e51710ae14a50273078b84f98d82dd0aed1264bb86126d1e88525c9aa2c46926459b4558769f246ceb70a550e1f31b32d261c2ed4a44bcd445b547096e10a8b8a855384b795d3502731c2414f98d8972161251c70a5c3b4d52368e71a1d167b2c8758eb8da04b30b73989326cb736966b50989f27596d0e3daa49592a264d512afd96a5c16627d660a286a3bac47cadda174fd7ca74eaa1)
(br 142
(br 92
(k 7 13 0x46902ed3c4f710a3d48522d1aab17a0c6bd78845bc5c22067b9e2bd22cfa448d52f4b54087ab84f1112f71e28b3aa8c3a91a4c4f1384da1168d0dad520e8540a6c7b9e23b4e13c4ea222ed0eaf112e4dbdd6a1c28d1e24fd2341dc2857aaa41ee632f622174aca62752f5e29d)
(br 84
(k 8 14 0x6d23446ba446502c51134c83ba65164687bd4426525a8de4e9409945a847d3274bac459371b9b8994c62623e971ee9b658a5a2c7ba6e4a7d117a18b595878d34e94466e1c2415e25d446262dcf748c6d92a24918cb8c822e4a650e791a26621d33744e421d64bba474899989943ac7b459364dd134b9f489a4a4adda89789251ea991eb3125e4968a28b2176a25c27507aa14a20ed429d2519088529a74875bb50a517884690aab12e3d8f746af6220fa3aa5c768fa8b1e282a244d8b73b516850a8c15d676883d45ea8d709643dcf5a68f79289abacf74c9331134ccea19532f7988e73ad072bc46a0a8b22699bde423aced1d6f911999bde2216e73c4c2ae66f712e7583a8a285262999fc2c2dc81266962666a42c5de21070ee839ceeba8a344451aaf0f52164245c83cad23a2a2dc283)
(k 9 13 0x1ee75abc7b9d63dd071e275a5d5e3ac8f5587b25d073ad46bd216a5883c2c7b3ac8ba0e3accacb5194b0fa2cabc44e9685996f74bad416f2b3e9551eab5444f120895cdccb2eaa6a22838c85ea5c9394d9bbac7392e4ae0e7c8490b524a0ccb75d4425e6a42893bae9af1062cacc6558f13ad7b112ca74458f71d697598eb5793342d1326e92bad461e27cd2d0b216758b72348127e6395a5c1ecee44d02a3063484f1368739ee7559a6d6a3e4414ba175f2f109b52ceb11b2b31865495571118a2dd6a92a053a3dceb1eeb51020e68d888eb70abc7c90218c8d3e4318e635916f788a7423cfe4593a42aad7a8912f8292b4fde242d174bc5acae964ac22cca26c8b1fcda2bc368cab53bc6c3b8d63fa8e8fbae6e4845b936f1088d2d669f83e8b5274cb4b98bde262741dc8132ad5962cc4d53a6525e3fa06b51ce9791b3dd2b3a66e3de27211d2328895aa04759ea7cb842256af13a8653dcb70f759a14759e252deeb51663acc69d1164e9c23dd8a5b9214442dc9b44bc56b4508b5b9fc2cc814e8f745aad0699)))
(br 149
(br 58
(k 8 13 0x948a95eba42ddd207f5bca53573c0c4b4e712a4cb56624d4a889798b5498ca542fd08b5588b5c84696e85cfc9b5a95127e45c855249cb924e5aa32814e883a1485a5c42842aac7b5492f3f1364b91e9d50bb412a4c93a54cb44c90665ad6621525d35444a642a495b48a9329271fd6b614085d1ec8f2ac4c93b4513aed1317e9529550be4a38b53f62e09d23c97acc5c4b85cd1ee30b5e91525c8a92f171d6e79a84b9364926454af49aa4a9d7c8b90fe85936b520e113514b33f4b916a921625d52a113f25e1683885d8e4e9d76bc4458b94d9323e4fd2655e1dc7e8734aabd4219a4abe4a3bc40f12864b515160eed0a1255f2234a19490b51d3598bf552e1)
(k 9 14 0x222b512e54af4888af2a5c2eb073af45c92a4cb56622a44aa643d8b94b966452622dce7a797e222e4578c25ca549925aa970bf439d5611a9b5c8555a8918e11c351839548b54893c4441e6693a8a3ea12814ebb40d230af4e12acaf4a87f16e8b4c8550995e9943493270a55524442651196a053a25b310c634c44948eb31a040aaa2d85028894b98a656af9042bb552444e1629175a8a926a42a5d7a0552153554af4a3a2eb54c855bb45caf42ea045a90a9aa653af10bd7884696eed9f87cad4468f140af4709d60c681385f2955784a89746ae4768f17cad5360fe4291abd073d55f2955583c52ebd1194a8c5254ba5e84abaca7a7e57bf51b11242256222d41dd168578bb4235da25445a35fa1168578b85523b4f91d623284d8551769352d5f281040c5e9a3ac819a935769f2f1226759073ade24c5194a94d1f4b944c83c9c46baeaa29af1628eb3e66b114e878a044251b2915e45b546a85c9469a2e4234b742c265210ae755bb45a9aa4abe425552234955786b20e7396e7b212731dd0a51c7728ee745b854259))
(br 65
(k 9 14 0x22a7cc5c8b8cb7c91778b8c0b52a4f64f12e9898e2218d3f768a90e9889da9b32e0e32c8a8beab8bccc1da8b2accb9482652e5ba2c54b2c8baadfa73c8c3e49491ae1a584cb865a738e705754cfe46939110f176aa451552e183bac9689d2792116f2d4584ba2aed3e441c975e916f147845c8c989c32d09d25d7a4b5524c52d45bc5fa111a2c6488cb45ec856d24291a322a44baf5e3611528b9564c89d132a95ecc67f0b132549114e882a227cb8c2650970a22eb8f82f454a66424fe222a5c2eb919470ed4dccc3b4e199b2c4ce0a2d49d1e249dc2a976a22eb8391112eed12759888bf4f11524bbb6967b27e9b0995b9ce71a2e263ac99888a1dd64ba74152578f14ecce0e4f24e96927579dc5a8f93c5522f43acf925532b512a46932a92a84aa1c8f578769d71109996a4ef14ecfc0ea4cd1d2e0df3f838829da7caa4995ba2e1755)
(k 9 16 0x3a4b9948b92468abd63232c9d4fd1b26a65da43de5219aa97c9948d88dbe596b520e3b52a65c66c24cc49df31b23693bac7588cc1dda4a46acb5f36d0972cdeebda8a043b53a1fa9d5e8bd5a85abb45abe5120c73732c51a5532464838ed8ca54b912a8ca2c7ccb454a6e6592a22c9b5cbdcc239ca91f27bad4999d67bcdc54b2c22dda7bae4a3310e913f5ebde161732973937255db210fd8b8f53f4e70974c5ef0b9a8eb0fd3d55665c5e524c48ba36f512af76a84ec2c7588f859ee4f0b7758b6a2a9585cfc75acdda25b0b46d3710b76a8b252368b9dacb12e519317e829a1c7b54a55f2a11179a9171465493ab95e893bac27e8723c8b5cc2dda46c1f53a5093154c9446d6acb7cbc42a473a54b9458ed4d8f909550bf42a4af99c1d961728b12a28c8b5ccfc938a9354bd96be42f572f10572bd2a5e8955485192e9550bf616132549664d23d3f1425497af108f2bd2a4c8f50ca9554942f98d8224654d5523b54215265262a14a9745485c953554a8a350c94549428512e3fa65d6e1)))))))))
(br 89
(br 130
(br 72
(k 8 12 0x1d35b2527cc3c1af4b4e84d64ea2d6d0735bc450d179c91747c9ccbdee4950187b8c4d85bd2c9b76835a74af43c274d61169dadce5ce58539126af06ba59369d27e9b8fa8b78c4c07f9ea223bcdd1f76855c7c4953697cddee4bd25139a7a5f130ef3773c0c8c81dd424187773cfe0e0ff37879390fe39d27372b7358b87720c4c93e6b0ee9313d585354e8ab609fe4eeb08b7b89d3f8774981fc9338af49cb14b613d3dadc2dce69f075769dd420c6f747c1942ea248ba3e9b9c53a5e9fd571b)
(br 107
(k 7 13 0x4d53f2da4d5ea24dc2950972227f449321fc4f95685388892649560af41fc8d9c50a1f4890ab3486938dd2714b831a24839c67124e694a9372233f11f378ff1b1124d53f38b8d360ee71cd49b4cad48da269389ac6d2344c8da6c3fc9c991361fc6f9396e897894b3dc5ba32f5609030d671c8c44c4c24de27bc9ce240c3f95618244cf4df1b1120ca999ec4dc29d)
(br 128
(k 7 10 0x7793bac3b9371325ee314252e5a264c59a8a12d4e70995ab8e5f6d1ee0ab8896ef738d1f8d84ec9c56e4e55545978b522caf24e8fa7696e7899ec979598d93946e2e28a7508f2aa664e12f4dc4c9bc6c39c830e66f44c9d2ae9)
(k 9 16 0x41d1749d13113739ec8da2e898b52764e2ac559ece9ac8f73ad9b5115249d324a8ab39cf72122640d1367a4e1527d3b8b525dd23dce72dcf6a108ccfdd68fa468983057ae913ae70ee3785ea74fe274c149bae4e1529ba8652e2e0779a8df5b12a7f3064eeb0d63f88b738286b289748c77ac4e72830834e84b936b51ce23c7f1be4e48c8f8de651d7191d7074194348caf14b8ba6e52dce8f2dc8f9ce938eb83a6e6f25a74e22ad6d1e2609c32509375cdc709e31312e4856a7523e48c73a0e6f4e9268344883a4eeb156f7226a1b9c209123dce32113a2ebc4544ca3e8899752535512e1549270eb3de6f2112ee10cb4de421d751485c244d232ade24b242789c25593916e8960a0d331d1358d8cf76849a3f4b50dce0839e9fc54e6e1be0e9338dd6136b525450d2d46c8b20aa47aa64939373796e4b9ce89286a7953759ce719084d92e26c9738ad462a2424e3621516a91269907d1a64a32c2dcf7239e91346c498ff4b9c8719a8931967f9b8898e29338c9624c9ba2e939fd069d78893a544a9c43893a44bb41c4b7498feeb0834e85bcf535428994a841add12f5608971cc4ca2c26cfa93112429166f24e7396e7b0eb4987167a0c9ba8625ea624e4e3b4f539d9e7550c3cad8f7818cb46c8cbac50adc10b4375a3707236f7278628fa991e2609a44b8fe3ac6b1d6638881fe4eeb60a241acf7a583fad63645cf75593549ca1c1dd6715e8890c68515e711e24c91b38ad41c56a42a845e8852e88528849ea28534b05d29f))))
(br 115
(k 9 15 0x4ad1c8ea8e464a967cdc4f52a74825e12e93a884cbce948d6c47e1e3a4458f6953a88fa548b23e7b1dc6b48d2ca38c51eeb510270a74bd12f9aa8e242a8a622e632f78e9d47488b9784bcbdee9117a769354ac3e9e12a7b9d3470e988c0422d114a9d2359ee919bc0c9e8f19c85ac453580880cbc9aa728ed3c9aa7a4a5359c9110b52767b3580d6cf6212316020ea710ea80a3ac57ba5c2a56a4058a9326a2763a80877489ac9a89ace5222744c9524ebde3a1da9387935446027ba5843d0a3aaa41d55270a54328991d55211d3a9956e405c29d1ee70af4808bd385e21d4913c49aa3af732b15161ef351354a5da1e2c59ca44093a59d66a2a3354bddb0f0cf18ae19a895314b588c04a7abe458a7c0c76bc53a12f6f0ef5f0ef3707b2899e4c9692d4eb4f7bc7537131422f53a284c52f64213da3c7d1728f0712747d07a39d48ba8e88a6a9124e4d63f0109ea3335a1c3d2aeb132214b5508891c28326b014e83d8a145b3c3d9168fbf43848e9c3694ec0427542488911c27d818b4a74b5809ae5e2147510a3aa84bd1364b932c50ed4d92e4cad6421164e9ac1ed3acf096d6e6a474a8a97114b58a4d5115ac0462a3a7086b5ebc45092e48875549160f6cf3c53aed899290755089f935a8919459d552ed0ed3aad4429324baf5d23e488888a6a81222995a8f90f6e1508af25b110f6398af35be450b847b010fd70896c04fd888e1143019a9da554384baa11532d152174995089d2bdc33d7ca0c57917206ab88865285f246481aadda40c8f2bdc23e47cd55195ea441be46b88811166f0e71751d23709471adf21f280a74404d6af2032d9a854a8519769d52b2b)
(br 120
(k 8 12 0x11d2224ac246c6cb91c1c27e361c695c1c6bc6e2243c2dcd74296b1b8e8879ae4d4fe47210998ba2245d1b8e8718ef3523644834d4533115a88322e49d358ea644193e855eba452e5635d17708d72f4e17693f4dd274e49398e8bcaca28c59ca4a910994296ad788821552ed1ae8b8d74cad44c9c21fd6e0ff4b8b91716e99385ae9d2f63b1312715b55c5dc605b3ba0e2f66e9f13a1ea5ad2d374c9378889d2addad723a7689ba4aed42832a74bd9a93526f1162a46361af110b5214f5548a5a756e1335f4dc7626f7)
(br 90
(k 8 14 0x4748b847c95c9e0283c452a45c4490238840cae031d09f8cc459aeb0d7949130d7a58cb90a26998ebd4143073587525cd7899072464b89b9b87183a7c54b5d2aed24609b4fc6e6e46c5ebad23938349032b4049f8b8cf25d1708129a6f959d72787827e6f1b0614bc3c4095317047c5e568792b8083f87f51cc635cad3f27a591725a4b440a234b2162e4d61f2b09754c8c1564e24c9754bac26cea2a49b8088510a692053f1b66be4405325e937464d71279588375c1d01888d71373ac0c9593748e370776ba44762627c4fbb6061da8e9d44db5c26cc69f8d8ad9f2e344c405f226e9f132d788c6e5a103949d446e2276a7c27e3676b5d1d8c875093a2f713b8bd2368cbb4f99ba7c26299888391edf3012a29892989b5c92a5e4063e4dc638d89ed449ec0511132266bf3189c7696f7)
(br 80
(k 8 13 0xfd1fb23089bd4ad877a589717c7795bf41512acadfa998bcd4335061fa87a15323dcfd3d4eb2905ba0d0a48d174e89ba75ee27c87b3d35042aaf021bc71b5c9c6782b92f4b3dceaa920e8b9178790727b1791bf52af9106898914ad0105d7aa032f0979a9eb134e8758849ce561ce36f946422e83bf50648c8d2a20e48bf59ae124e9a8418eb2133517759230ea87cbc97a2e27c834ae473f24241ca48ba4687c4dea4a487cbc6696e9aa271721e4bc95252cd10745cc51395c8dfa4dd230831d5527090745dfa957cb54958b748874d5441d2a90894c0d1b749ef470ae5b8ee545094bcacea09b4ad6e70c0c679365b9c31b4f897a8f1b41c2449f8dbde3204895e6e3b92e839c41d3474acea2367548aa49794725d074aa26e1918cf41c898754aa5c89ade1eed)
(br 85
(k 8 14 0x17a132fd3e4f54ec5c8e88caa5da1eaa9265aa5ec847c83191ee33e61e3d456ce384bf646256ed236f91f30f1377c89149cc77ec8eaa3ac6bc8c6a9f276c3c6a9c2385da4dcd710a47c9d177ca234b32863bf47a8817ec5c4adfb111ae224811c53a35c6f5491710238c7d2ef9968d517b1738445dfb1123687bb632951da2a51181891206a9214445529512ebd918fd0819aa22950ada05fabd8bba43887ea5d0223311384709177c883889844b9233e4ea7110a26b1725b114ba052a404256027aa0418df2714e8418f9404f53fa7440e6e1d5018ba2c3550624e8bbe4ea950754062e2761e9754888cdcc7404fd0a20ff2332be522cd07f8d888c0ca21227f2a4ca2749504fa56231b968476069708588a3a8ba7e32f7)
(k 9 14 0x3f51322e50df2768d744deb4b0cd7c8c54d4fd50deacb1f276837c1cc72de3e3e4ed67cac0aa4e98266be64e474ed8387f8bbac8ba52256221c3177a9da41dd24a4ed7b87499a94a23070e14452a74c5dd7191f27e8fd3057a3f4ca2b6a1c25d223efd958cd3a51322a769d2ad955a3a0c5e9d20e2cd254e9aa8cd1da7ec4ca8ba4ca75458cd0654a89570bb4908ca3862af5152e920e95aaafd6585e8eb6a9234adf2952021c612cd44c97a2617a9d66944668eb3b475a4695be52b552628987e9d6d53b49891f9c8639ebe52a3e509669961e3047b9d6748fd95a043a506334e93aca4899ee6692b13f174a9013dd8b111363ac80a2238cac48d11329171d656a9668afcacb8a46751fb174abe44aa2a255c63f44abe6561358ba55d6d51d625ed73d50189b84899ee0e189bf5163e6561fcc5385d6bd9687ecbc7597a48c8bbd420696eb6a8eb709173ae223adda95252888d57a91775b34669114a9035eba456dc64452981bde3297)))))))
(br 101
(br 90
(br 59
(k 8 14 0x13745c28ea2550eb4c5fe7ccb474c6c7c9e2768997fabc20a66ca60e4b4af7f8f9286a5bfc60ba62e10e4a99b0715effaaa0c3b5363e4ed4b8444ed4a9a4811113052a8d18299418205f2cd0ed4bba4eb2b03da5c4cca5bdcf69b0fa93288ed3dc26c937bcc428e4e25c937bbc4ea296931f27593783a8c97a2e7ba5d023046b0a999a967fbdd1a2367bb1488aa244d2f789513c5ee652364d54b5789b4d54b7b9c5331d1f21d64bc14f93a87ba6ca91d297468a325d022ce98c447bbe43de3af11d27fc14828c13ad594c6223ae3a45df228cf77fd2d33010874c899c1c3fea296c8d461ef3112f7b9fec1267074d9334bc57e664a65ef74bb5c4a9460fa4abe65a216995784abe4ed608a68ca932629514d51460d0ec24c4c19a88eb0531a5a64a325deec9)
(k 9 17 0x28c439ee9b22e7b90e991ee4e91a2750e2233735d1e21c9093589bdd2e4749bc443de9a21cd760c14439313abb5363049310e669ee9719a992848391b6690e18dee9b7c9b4768a1305f2151535fe9907126469a8c143094260be61e0f77f8f79aa644c91a1354662e33e4eeb7f9ef111277fa0e182e93fe2e484c187c143089a9a62250982f920e49eaa3dceb3189d95bb5060f5919fe992a290983051362a72d7bc4442d1bacbb5ae3e4ed1ef211f3111ee710e37b9457cb05929514628c9311a48d06d72f875324f923a829922852b7ccdc7ca5254e0a54d261d4c951c1cd720a136752363a405f224d92f73793735c7f9ea6b9f32d1d24ac6c1d49aa3a94a64c99884cc059e38df2f73f8750fa3ac5c749e27ccac749ea54d1707566cadf32d2260e33a97c838b86491a6f137909fc949ee06f74baa43b59e21dd67c88ebd5078188ca1c7aa3e2e0cf7aca483c744b9d683bb46690f4abe6da45c64bdcd7267071f24199229687a5af98b9ae1da94cce0f6d27880c44ed3e42650e4bcbc21f357c939545da9519e839514b5f208f25ea31d405d6a322228c9723df2cd10e679823c4ed4bc4c498c133e2626a76b3ca1be4c651c4bd2d4394bdcca3341ad1378c9c66a5c7ab5c9492a66c1c3191952e5233e26f73d8cd3dc9524c3dcdea31274dd07398f741cf633431a54f741abc96a4e518f9668c189a3dfe2644bc4c7a911758eb7690b1fdf29504abe55e45c3fbe51e3acf94bb365681))
(br 84
(br 75
(k 8 12 0x514e10fd3c6267ba742063a949457c8fd70b347b9c21c7130652866af74e8f71ef1d4a49190196be487a5a4b4fd32b859a75089c04ca749013a4fa1b45d1c2389d487a5e91a267b2a270a0244e72889959a45c8b1fc830d250851388f1328a12e9ed3b0513a384ea4695120af1226e13291323af7334f61f2cd95878c750574bd47ea3a475111e27e9eec9a68751ee7ea26810817bb262e3d496bdc7ac4d3226466a044c9949699a75948809d42e929545393a9014c99494a267b82b1456487d452182847d2b378713f64675256489ae87975f235c910838ca0a691ae8d8884891789bdd921d50f3e51312287bf5c295)
(k 9 16 0xff27221eeb909c33721e4f8499170f27e4213f374cdc30723a80bdc7a8f91ea7e9f2e14a870cb470a759a3347e9d67ba2e951ee13b3133652752063207f9ddd73749c31c5c91a6627c91a2d9a1bcaf4ac1c3da3a80bdc839d63ae228090770a760a831f241e4622646dd27b9d43ae6ea39ee6ba643ae6e7ba0f05262918a34160ee17a822d331d444579373fc14e11ee49cf741e0a834e841c448793f0562bc43e6a235e363e4cf7b87f2441b53e265ee8307f7ba6d9a1ec66a0a7b9fc7ba6c334f79890591a0d3a1177cabc7c93735dc26f4aaac6790f1fa759ee759485122e7b87fce545839d4334a283a7e0a11b3dc41abcea957c9233e47592b7ccdc4fc9c7ec5c1bd2343d2a43d9a43c9f82c1dc2a10ff3b88ea03057b8e90e94fc9d1720a4a917459053a53e770e17ab5e4622caf1fc4fc9c3d5054fc5c74a2e3852a13f1124ef138501829ddd64ac9f2565793f271468295e4fc5c8e90580bdc415c24be023dde2776789f484f713e4a4e137a8c889c2950e18ea1e1bcaf418ff4fc160e8d1171de468383dceb311fa78c8c27e0b074e8ff3dc78889a2def311e245c777ec8c3dd0228cf7488fd49c1d8a26283bdc41d42b091b9891b3dcfe4b4f73bbe52ac9))
(br 85
(k 8 13 0xf724460a1410e7bb050a1ee916689710e66d1c23d597688d385eb370ca7a936f7819b448d195c942464a10e94b90e7bb050a12ee912ef715ea13051a1ea50a1c49487608836792ef74e90b4ad17097749ea4893a21d432312b3d532f966a048c9225091721c4dd428289721c414e3177ab050a25c45c874288757a8421dda74b051a09b7aa64384daa16688bbd4829648b8cf518ff829c53a9f2363e4e1298ed3e47cb86567191a26ef95090f4dd278290b236f9648e13d44790e85bb498bfc4f90ef90ff15c9f9b8ff93b3c85a1e97a189199ea10f767a04c912f051477e8d7325ee7fc4444502388a350be65a1ee7a9fa6d07ba066a3f62282b3c7a9ee47829a05117ea5c3fcc947a164aca17ebe62e95)
(k 9 15 0x4a8851da958c93e222709164fc653a1ae7b90e8b10e245ee87a6c7ea22909513047aa2dd218295878eb075438eb35a746ba2e43a2e329f468769d4850873dd168d12242876a467545a8c768fa2172d46c9110e83a2d1a9f083a46874688710743a353e9d78827e2a3dc9f7aa340f794a2f194091a70a14708f74091ac51174082ecb519889197690f70a5421cf7458874f8ed232e14aa752e49c4f916cf21c27c8b7ec5c7ea0443885315032912a27de227487a1487a55fae10489068b22870cad194a84652a9d28cea1b43e8da8b25cc14fbb542b907b8f7889c2c14a8814e89f1d6385828327499828389c2cd2228290b7c9c23e48bc44e166a54389c24f83f6572d1ee4ac65029d1053852a22e88a5270cb5194087bc6522c54b84bc4435a16e10f72569740a75e225c8310538a7c889c223a41d22f71feeb8c8f5918f54750127e0a27c43c444fc144ae16e178b144f8653b8f727d2a20c3bc047fa7e0ac14687c9fe3fc3e4fd70d1e2e2ce938753860f551c223673174189bbe48c8ea37b8522264e113739be656951f283919233478b9070e98cc5d0638e0220e7b1f2731c22559e830fd9a8cd949f29795a047091a4160241cf72047ba350620ee11c2ed1c67ba35228b20e3b63249e0a3e470c647ccdc80c149b8838b8df023fc7c8997fa54829c2cd0758cbb47c9c2255da3fe0b07aa9173e4e17ea7d422167d2843dd161f53e1d4ee20ea322b1320ef77ea348c8f78387e9f53e9d10742de27b8814e844d5991bf489a0e85bc41dd2e83bdd2209f1b67a89bf4f750b1592af))))
(br 107
(br 90
(k 9 16 0x8326c4e9324bc4c4a67e4fea22b73f90c1482a5a4089b60935416a2182c92f456e7f0590a544aa3a1ac85a6a9564a0b011364b85ca52c14684b5ff6d565321830b097a888d4ad0b27d82ff5e9372473313748e668184ac8ea25520e26e073f13f7f92383cb455a471b888a890388cfcb09120ef4b4b889c05c64455191cb44d93244491a0f514a95427e6d41d3e4fd074d95127e91d65331b01da6cd2c182ba44c9138e92b45d1388a0a45c88a0b071324fc8c41512445058384d5d2a92649f91d44aa25d050433b92e47553131d24394b11e41aed3252d3e38d57179f90748d2b14b4fd138b895c4e3a814e88b8b944e228711e27e22e91361f53f058dbc48b8711039887790a644387151a065225e41a6e6b1234c8919c502a38e95b4fc9f85bc7d83032b69b89f2a2953789f5bc6c2b6971214a6b6993b93e4ac8e0af511b38936226a340881226714e93f274a893b131394c53b0b10e4f8954dc6ede25c5c9513ba8c8da6c40a74a244c4c53b0b13e1b52b1bac891c44f10be2565f10e0e10e712552f512a2254839092b8388789cfc41d0e448874d838a1cab4ac6d52ed222898811294d626771138ea530312e60a7c3053e6ba589d28c71888cfc3bd2e26973d9050c69f8d8ed4444a9126b20c4fc6c99b8d5641494838932a94063a20c98cb5190c64fcde222a5db3313e4dcc71b0ea92a024ddfe8893718288cfe0b034d92f29e20e9a12f33a8c64a3cb425ea20a2ed32425cef2925289a666226c98a329f60d2e16f7)
(br 85
(k 9 12 0x42eb27123242d2b4652244ae44d874c8d723c52144aa47b9f2438e91f2f7418f93843c53e4854d4f4deed4491138572850e9918789c2f5448455da8727a95ba4f75ca34548e9468871f305488971d238a149ea0a91478fd12ee93dd7242c90bfc4b50ef90ea1c50ae93dc3de4e545398b90b96c1512bd0f97b8f745cff1e21c65af927f05718f720af9858f51ea87122708e305918204f927bdc63c1499a3685a1d363fc388f93b5e270a147c9c2f511b9e90b9ca6e1ff513c4e19fc15129d0ed192f938e1e3d6464ac9b3d6361277cb2505858ff46c7f9f30f237051357b92771a364c616c9808f53e43f4f95e9948d21671c148090b7cb262e3b5113e4235ff2b22276c6c7f9da4adf30f1fe385ea27488d444b90f3f7cc8c485fe7b8aaa7e717cb25521313de16262717faf47bb244fdc685a470513348d0b98a02f92629f90b4fcf99a895bf58e216974dc465a95)
(br 84
(k 9 14 0x1da7ca1e669b2264a8bd2565abb22c22507998ed20ee93de161db4b484e991c641c30f44885a0d0f838832543a90a4abb421e22a8ba428dc2f591a34628753852a4ae7e4e89b22e1e1d27b9da750f73a63a3a5234addaf517a216f740840bde22c58c8992f44dca45ec2c7a843cc5014abe44a8bd62c4444cca7ab865a970839f28b429350d646dee45c75266271d1274cdeef92568d86508b44a1626e14e87d045b84873e8f79a9547ca0e3e489ab72341c9e4952248513959d422cb644d064d91312295d3512857693509b7ba569188926e9b8dc7420e2e95a3628d3f11a41aee46e17a86d236919595462e13d2b2367ba469b1162bc43284d89f26caa459f4117253e88da7f61389d5da12e459d4809e32524a164ea44cf732a0c43a6d3a27290bfc48a4241dc2ed2968d889a5d1685bdc2e8a348a220d64dccd0b8087545c8738be52a20c9726c42e0e2452efd236a688da1e4614b439476129b312968da57598bbc489a968d8651c6974589785bdd8ac9)
(k 8 13 0x52d0b085a0e0e448e960825582e991a341f66e1d30b41818656306172d4aa5c3a4f99388371860a5b5b1824e9ac304d703a58f738c44a0e56cf7609be364e53585c14bb11a235821ad051c691a44649e282a258a1164291b4fd22c53053623422e0a22d1a46c9122d92c54c89f25e9ba7a8b1050e141517134491b4dbc491a0a3c523359054d887415128d2aa4064a404f98284f91345c151222c870df054d91742c40bfd2326c78a268962b253ab711622cc13dc74c8d1a246951fec522c465db2b1828c8e196c2d2e1ee7d26a8d08d889c2c57894b22c7e9da7bc64768fd70a5c7e891a0e91385da7ba341d63a10f1b2268b768216268b70bc53ab91da44d23414e16293a3151a254c510a6292a7b4b88d20a4da740f691224ee45b1592a3))))
(br 113
(br 74
(br 130
(k 8 14 0x10b1399fc4c9f92d7cc7c91a3648e5e3a5233e63e404eb87887a24f93aece8724611141aa4b510e2353ebb0bb43aad1224c5dc8c9c8911c68ac97c8878b52ad3e710ab5dc4455a441de7a96951998939ca85d71711b5486d9f8bb91b1c558c94044cd56911575b44855b267e47d170df1b7cbdc4e63614290cfc5163214d56d7711549113fd3733418579393256b3f4ccde8784d15e2bc8b54d5405f54d16b6a1aee470708f9ec694e90f968a2c7c75d0c4d9d733319114e6261fe90ce4910f648a42c99f92d4e53f25a9ca426d25a7ba7e1c53a404911c5933355880a349090642d3e690e2c95a923246ab246eb29e9fc2d5e97)
(k 9 17 0x454c120e75982d51fa85976548fd42ca943a2ef90bb8b9273dc60c5df23fcf90eb38a7cbb5ead41d61613e3abfdaa2168710b509d5f221642d064fa1e222a4750eb9aa7e2e972023dd277f874a362e1d6ff5e875c5daa204a99ee8b93920cbb93a8493c05f23fd473dd2713e5dc5e22ab1422ed821d7171ee8b92eff4090b055c9c57a34774488383982ff5e83062ef522eeb13e50883d1c3090250cfd064fd2b1d49f4bbfdaa1ee49cf74492728b338398224e871531775a0c95a8e217474cd2b54a5c12f1749dfe22e93d6dee75aae231918e3e52e242972422432b4babc40a42ab1aa7c89795a84ea3e450956fd12e4550944e2e63cac6a841daa7cabcea444f943932182af5e9271d68755d550625ca11fe555f2444d57eaad2222f2b16a2357b0b1423d4f95ac6c8b9173bbac438534ba2eab4f890a2213c870fd5e9dd5e20e731dc839ad3e8d09f4c9f2a109f4c8ff5e9f2b50f92f50eab5dc8c6092741c55a5e4615650982182d5a8bd43066b018b8eb176558bb2aca1bad1f271475466a27c8f1d73da6c5ca8982409aa977fc3c2ae1651484a5c5ab0455c562e23e938978baadee25c7b42c5352e9b1364e5172727b88b90d352ea908f93a0e27e2ebb22e7b838cf5114baadfe0f745e0218d82b507ba3693c06be12b4ba85013a87f24c45a5e2e47d232c67bccc4b5772746d0ea92ce23f111c52e1c62e23e4e7baadf2c9))
(br 80
(k 9 17 0xf7230cd4093e5d8e93dceb3512221ce93aca454a563fcf74fb54969eef906d1cc6f4f8b731d7705242828a9669057c86aaadeec912e608873345dba6461ea873dc3d6325955991ba6523dd923fceb12975a1c54632cd3ddaa25ad51aa871162d88755bddf24cd0f2470b1f221e471b12e4a53948a1e48d3eeb09f7b90eab8289f92f1723287bfc1d67e1fe8d12e759d65a87ca4c925e3ad9a4b5eed506d25d9227d0f75c1425ad57b91b82be6da3c4ff1821d52e5dc5c5dc8c3f4f5438754b45dc8dd32913e19b2b1fe9f8c8cd91b54919eef91fe5159a22c6aaadeec90ee2749763899ca48dce522048ce6375f1bcab48c974f92d3149cb359305ad9c4859fe4845aba6460ee1dcf7368994bbfc3a4da60c5e6a45c54956cd1ea66b147bad42d49722cc71de46991ea0eeff908bfa333f18e5acb5d27b9d43d6424383bbfc8bbd5d27ba36521532133462a2ef7648a945c9fc2c2de468bbd49190f42c83c8d9afd075144999099aff1339495b96bddaa45d271aab712d6a88f3f53a871aa4cd5b968ab45de2f77c84d545a9c7c9a94f968234ee5baecc7a2c8c13c5dc5d523dd073ac56ea2ff4f87f954f71d71913675977453b89b28abb63ccc858b73fc7f8df072167fc8517ad9352171f16e63c8c41eab21a28f7558971122892e9f20e8b31c48dea7f9d6778ccfe0a8322e468973a8bb91a1e077aa84c9dc8da8897a7bfe522a454982305168348d0f6a87725c3badc54916f7649334e496a5c2ee5a25e8b87c8c5d9d22dcc916ebbb08639233baeea210b37ae6419dc96a5e733f82c4c102b52366a174c15353522acd649274d52d2d5f225c8b1170f6a91303bbfe4289ccc8792d4e6bf1b0ab1f34599a6b1707ba6cbe0b01)
(br 98
(k 9 13 0x19a8107bb5529549d48ba169f13a44d5e1acbb242f54f8759fa8711154b3422d5e54c4d2f2309f7b8549d49f2452e3fc2a4bd7fc84cd111adbdd07191763f4eb3fc949aa9754c3c66890a271d7a84dca45463a94c4c4a50254532cd7f8ff475eeb50b79789b27c84a644d906a990a2627c4fad4af90622d2ea97bb242f672264971d68309754c3c9fa889f13f4f9c44d84bcfcbb4fa2499a7e9790627c7aaeeb69910f4b8ff3dd063fd92a99084bccc64906f78881775ba8ccc464448f64bd46662de7e494839cbdca186f9981bd5e772de7e06f83abcb79cbad230522e17717388873dd022443b90e41aa49f09321c835493f175e89d083a68bb43aa50b12f3dd3e2dd3a535350977bd841c4869ad65531764864aa49f2ec5b02a66689bdd128313a22e8b2269117687549595153f2313e2a59248a5e2227c4fa241c53e5ea745443a8d34d4f4a8cd61e1d4895d9135b438d6592a9048e367144e7a50c5bac33f92883495139ca460af1)
(k 9 16 0x19254485a32830fe4ea357a9f1322267ba5c7c93ef111318f01a2878cbd1392b244fc153ab709d33489a3646074a0dfe7baf6327882168d9bd3e9d0e227cbb46af60aaf1aa1febd356321eef90ff669eed54b8d514d51d4520e3291c451a20cf9788999554e67e831222748535424c878baf50646d4408da2ccd071108344d1af10ea2671146c060aa90f93d53a5ea42748a1c3d1f26623a64c2e7e9725a2234553442d46662f6729fc5e0a0c998a5b5347c0ff17adc9c474e241a4a829ab3f102548c64fd2511b013588d1aaa941ccdeeab048ceeaf0771ae461dc8141add321eebd2267ba0ab74e9053a499a7ef7558af2a52612d4e5d6ff10585c4c99a7ef720ae923a415d62869f9de16cd4bad410741a1e41cf98284450b4160e7178af53e083af5e282a341d3075e8bd78a0a8319a82a5d5e41d170ee4b92d2b2f18bc4c7a840badfe45e02cd11a4c88bbc57ae92268581bd3e71838710e29d0719ca6a998b90b2668bbad2f055a87ca03170f15ea1c5a9175eba44b83fd3536ad444512bd8bc143ad01879fe25aeb938759ea812443692e26491759c5018bb35568f08d64835632c12323e5e231e0a9d082a45aa21d1318f054eb256e27433502970f14b4d54049f99bdd563d5011ee43b54949fe751ee3ddaaab252888f53fdab1943c9a9f288bc45588fa1c8fb1c7fa3ef70ff99c1c839637b91363cfd061ee89a3f1122680a1eff4bc148990e18e4bc060a25d9a25aff6ab25522dd0710680bdc0eb351aa3abfc1ecfa388719fb252ea9236494829d28323a829c60e3e48ec1dee9f0f111d78c1626226f13a6163d489bc501202c1978f98f8f93a60e25f0125f1d7b8324b73f060b25012dcbc3265a4060b337f9dd6a9b))))
(br 92
(br 77
(k 9 15 0x1193b8954bbfc62a7e2559ee71d2115a7a1c4bba5e250cc10e996d45017f87490e97202cf73a348c956509ce226e7628558c5275425abfc818f798a0ee73a84b626f53dc7bc2c4ac912ecd64e5ee4b5d2ff1fa74a262573f41e06e746ca48c956629192ac7b9014eb9c6396e7b93af11074fdce0e4a6bfdeeb53a92119ef124216f13788cf739ac839826791919ef127860945017f922f71eee946c740c57bc652e12e9b9ee955589fa0e678d29512d949014386b3dc8728b15ce256c5788f718221e0e9f5a840e7ee72268dbc5070f1122f76285d9dc78a6e7ba0e9f5a9447f89f7b9334ae0f2d0f796a6e73c051b110a3509139691b8c9354bc4666a872561e11a4d53a4ac3dfa1114a9074ec0c25656fd73895a2d1b0de88a3495a1e43e6a11b2b8889f4ae16c5106878b74d4ea9d78b84284839ff2d23620cb725d037fc65ea25d0712b7fc65fa4bca891398c75290ee4fc448ebfc94a3a23a94ad494a86da4a511285220c64c4eaa6ad5ff37075a392f4fcb5eed512a20651235ee40c6ac4c60891929aaf7508b725c3d515468cf41c639ed153aa1c95878512849aa344e55167a0e4251b3de6275255ce11743274738a92748b4387739d467b9d42ad39a1a548388b8588b8db56321549aa2a8d11629f1b4390751915898a6a45ee757884ac1c4ad133d90f4b8951299990e0f5112a9d1d24452a1d4bb0da83a7d0f1b1074c63a41d3ef710e234ee4fb056aed)
(br 131
(k 8 14 0x11ae93dc95088a34754a90f244831ce48a1f1b1194b4f141c2c48d1a41aed0e1d278cac78c2c3d90c2f4d541cb4f74b8971225d90f2fa341d48d254de46470bc50a8345aa47688ca0e227090348c76c6c8b42d0e42c78a2dee9d1d27b885a3c85a1cea116e93dc859168746887a2c8592e1bd169521c85bddaa4953121f4d08b67cf55909145bdc4892e4ad0b419161dce75dba45647728eaca52a93da1645a1dda22d2b2b30f08b87a1dc2a10fd398ed48e361fa9fa5c709be165d839a34a12163a4e6b52667589585a5c3a646bb3b83988cbb4e15096a9516ae9478354e17a9e24a88b74cac3dde21d4e137c2c6a97a4652a74bad069f1161ee974b47e88b74c8c4f8eaf18592d0773a9da70a84889dab51c2889daf11daa393f4e522e77583b8775ac8c48d433bb9d76a3)
(br 137
(k 9 14 0x78a340919acea949ed1ab70bb5a9e20eae7176b5176f13ba1c0bd2a8e13b4ea429dde28b1161ad1a18f3f3dcda4fc95384f62f44697ac725a45b8512830f5458b708937a2de216e897396a3c4444e167b9d1e11478af44ae1e739e2e1256c722e7b98e8b41a741da91448510849d4a2969dcf64441f576e122a0f6773abb491a2abd788ff1121dcf71d404354ed43a2ebb5aa8c318c743c964b4f1858e112ab53d887b851623a853d44b622709229511a408f61d28d8089aa3a76d4656b53b870a543b4bd384f69d0f7408cf21ddab541a5c384ea384f61c26a9da7b176639d5063b4911d4949ab392ecd60f6d53867a3b480b846a9da70aa45b88139d1e3b4e14b8e13b4a92168da050e1fae163d3ca622c638a93046d5b8ed4ba0c4a62a6384eb9ced70a3e564a445cacbb0e19aa2e19e8acacbb94a3c33c818b9aa4d5da16a4ba048b31e520da4bcb495a748b70a0dea16acf08bd64da608bb67a3419e8d7aca44a8c122d063a8b516b291d4cf958f15dbb448cf6234b76099ed5116808f148d7627e6d27e852468b95b84eea1)
(br 71
(k 8 14 0xa11ff2706aa85ff3711a5a875a354255c5c5093ae72325a9ce46d0b508bd1ea6d559170f59a95976c6c275e30ba1a1c31e568885592f191094bcae2e1564d52f2b8591926b17232e1445d614b5652e810a1a894b8cb548cb85ea25ca12d46092f1920260a34bd08b50b544196a464b54b91725d569bc45fe38475ad43ad224592eab1d6489423aea270c3c8da1649d371229775c65da2b646e6267cac21e9592335769c20e14ecae22eb73a54205ea789fe2ac458d53851155cde064644bbc61609194840a462e7fcdc85a2e245cf1f75a8c4a65a738ab11645557030ab29c6ceb0f19a8eb46d1af59b860a3446860a356a9f0a88beff42d2e2d440a544692acf305158b8cf73aac1d65210acf30473ca51a564e776a8656e9)
(k 9 14 0x2341ad1ab707a90af146a2c769221cc9110b37a6af113d3a62e5bc8d1a1da955aa7c949ce19e8d1827599ed51593698267bb4e14f8d53b44a9d2214d68d45a841eb514f8d5508e72443b61675a7d2a21699a54768c146ad5d297091438b79193a1d6a37385da1c9d1124a8f740a8d6a1da6a902a31ea875089111a5d9031fb2348cf48b9cf2b1da7bc644451d7b8911d5da890a18bbd5563dc70a54b50e748c5369691ccd0e123235ba34245fa3b4bd75923202eb5aa8c4a9ee09512aed2f632915192b074cd47bc451a40c056a9714635484bb52239cd512ee180876a5e565da84ef1f1ee3fd173595608b35cf52108b9e9eae9918ff1ff212463d62e17a6acf467c65fe95054af67a45deae9758fd3d488a3a55bdc2a2951dd191113852a3bcf5fa7a8f574c8c9f8777e9d28cc2c45d2a284ee3b67a256323b5177abae3e3fd3713f1739c54942b70550be75a2d523d4ff3ad3e0e711b39535ff29508bd4bc848ba22102609ab17385ea246e142c163a897e46444814bc5dfa33d0112e812f41dd1622d094bb5431e5a235355a89722e67bae33117f951444e11c28d26284a8498a22b51163d8be4b897758459dcc725ecf19768ab156552229d73a548b9ce24675a342f9d68b54875a342dd1a8b10b46b053e1da952f4305dab54b86099e73a3422d1b291fe73a12ed50ba65683)))))
(br 98
(br 131
(k 9 17 0x25b4723a64a8e999bc50e0a42d9297206475478d8a3bacbba1b9c82c3c9189739ca2a9b234889b4a43acb68e3c4b52844a5cecd9590520a3c5053bc8c82b9d7628d2d077a1943592869590548e674d6486a97b2d1e2829cf390a1918870a1acc15cebb1528da46c92fd6c3d8a35d91625c4bb3487246a31d885a666f1d6972068db9d230cd3de623ad0b9c8eb48e8b734acee08773c6c21e8ea7c2c9f92d39e8e26294b9d0fa9bad2b2989fa66959bc2ee8b23256e73588d256b519251d334ade2471e2829bc9589f3265a78875d0e0a9723a82c3c20a975a94346d2b578cd41552e7b69454b482ce4828f12d4c923d7c7890b4a59209175a6739829bc45de24a49f212c9968c94e60a971113868a3d6524ac788d550a44aca7ac97e9594847fcf57723048d0ebb9e99a4e60ae7ad9c41ee9f24cee13e5ec151e16a222b53bb36562850509382bc466a0ae723af7458af11615e913b91e49c144b952cd28e51c938e8499dd22a375864926b511d758f128516a92b64151d45cff75a8c244c9ad91d20aaca45d6244a195abc4451748eb616af53c6569f358a3334f711248a370506f5493e4a5054451d324eeb54dcdc2449d091a8aa5d6415e213a48abdce122af28c449029d10578aa59229a5dc447bc74c90f13a8bb27cc9ad89326c9f34c156a21ecd146751eed51cec91d6e109127cc91cebbadc15432510b09f96a32d51aaa17e8c906f4f82452ebd8c9930b12242d93057b82466ea12d49712e5da330b16a2ee5a8cbfc1bd228797705758708eb2b20b0f22282a4454b248291148d0e57aedce95)
(br 77
(k 8 13 0xf11e28739c788c93d4ff3c450a0a789ff373b90f11382bd485bc50e10f111376aa84f1083a686f20e7f057b81d4da3790f3f0ea649130ca7f97d33317390f122d50c2c926a8e9aaa68cd9490e8120a7893919a4973851ca5fa3fdaa27305226a6c748eb55ee754baa4262998e8770ef3725e0a227112268dc15e225488c4cf112aff2728788ecfc7b8dc1498864cc5119fc0dce4449f223011014c4ea26e89cc5014cc75eeb5132428913d88506f48a253e25c92897075239946a8c98e9c2829be26335068945844d929d1ee910473287fb253a890cd488e742d17151c294a2242d0e4b59a47431c45ee9740881b9c207297390b44de311354879ce44d0f78b8443c3dce54243d3948c14dab7)
(br 137
(k 9 15 0x1935b2ec809925dd1496a6a25e7247473cd6634b0f645977512061925da1e7e3fd0b1ff034b8c925ca10bb50995174f1ce12354a2e1e07b9e2a98da1c4a9ec789177ba2d922dd773d0409169748e3a1169787976f520a2d50507ba5a3645b9e3a0e14152e73a2e1e25ca32bc8b648b75da242f478b8505379054ac78aec1950ec9368649b4739223c57622d933d4ae624dcc9216f111657b9e2a10e16efd45b247e917789eabb0e7459171e2e75788b5bcae461c2416728e976f50a32bc8b64bdc7089122ebb88845abd92f10875a88b5b88b4ad5ee7449ac488bd2d52e2dd324e87b27e9897c66a5d521927b9112f50578cfc4ba2e9e0be3692f4b17a39cf7549ec7e9e2bb1177b8da3dd2e8b9e873abc50adc445fa78a5e563fc85a2e70852e2eaf2a62222e0af10a98890b22d922a48b8ebdd122bc5b95e50a2c8b9ee22f054391d414994baa5ea830bd788ff9b885bc4f5438c91eabb4c4444adb25e2898b8f50f68587532516af2f52e11525d02404c94aad43c501ad9358aabdce8f)
(k 9 14 0x1925aa247093275a846491a4c8e73c5522bd2e27f0b202bb509094fc42513371e3252630135cbc648f14f8e7324b54c8c91d6d5202e726f2950885abd2f211194b440abd2e264e1508808ea971d6995ab344645ecb4a17e8a925cbb73850c5c0c68d2855eff75a543d55e39d7612b1923a3269b4b1ef0539cf62451d0f6c92565dbd4e74492b2ec949aa13248a8d92fd142e79186f45ce70913252aada027b19296c2c4a99a7a90173cad2e2442555e971194de522ee46a1202b539dd71f22e7a9fe11d18dff4b7b88b9186692ab512a2659a21e91a2c9fa4e0aa92428289cc162e2334d7fabdd65347ec8c24288d4e0a919ec26491a55fa2a5eabb0979687791c2c334955a887405520a196a468ca1c8ba555eeb8f87e9d71739c7f9d737111385e27a8b727c5da84a92bc57a5dfe4a4af2a5d7210f6325114b8af2edfe2f44c5094bb544bc45fa39d2345c234c63a9322bdaa5ebfdd6950eb8ea222742052ea9286524b4b72d53270b36568308b818cd4163642c8d976f539e3e3c54b192ff06d41a1ebb137829170c944c15e2415cf1b0f143a2e06d78a1d06255054bc2e8645c5a94337142e7097285fa4c51573a54509ce2656acd958829053ba2ea111f4388d102a109595a0e2e3fd054b85192b170918bc1450a0aff9b90545cff73abc335293b895468405ff3782901256954c89523acd40ad5d68f))))
(br 116
(br 77
(k 8 12 0x1293a9154cb9c888f748888b9d32ab0cd2366a0ee751fe831065da272d1fe8199ae79491b063b3c3bcfd7713113639168d8286d09f42aac83aeddaa11da2541231313989c756e8d82b043c63a889113c44b496cad2a8eb9d322a31f10e6392f1341c809014ca560a1564b9073dd067525420f51999079c9078dc1446eb644d9e0289d6731b4ae0ee776aa47f8f126444deeff202e79a820cbb4ae7e2ec838398277948bb4052b1fe819ef4d11316eff3dd073f25c11b3341c1e2249442e7f1320e8311b60a0e9f16e738872dce79fa0ebb03bcb6268d983018291341ca69518395473a0f1b1064fbdc4fb05dab5)
(br 71
(k 8 14 0x4bc44990e7b0919888eb4888b9ea75cdc88cb532ab04aa5d051014760a8d579053b48d55b044ad1a12b073050626a4acac4a8837888382c2d2e39c89a2c4bc2cbb51860a14831830508da160ef14f84753712a1d4bf2b40a5c828ea458fe42a24329124151a4dd1742b0556bd06792e95334f526e7a99a99101579828d9a8813348d949191224fa0241d763a85d95532950c741a024fa360a2ec8b46d093052710995a37192330b1374ae128d76a84859764f8154eea108dcdd132ed013b93f053a87a9c4f120f1112a3bc0483a7c416024fb051a3fc3fd448285d93f45336232712ba6a530b075cad2a4f89f404ef354c84691311107a89c44663646616a113ec176820e0e7112e83bc42adfe7690b418854fb057ab5)
(br 80
(k 9 13 0x9b906f50f505583aee469516e0aa8385ad410b4b88367abc67aed2a12b67a0d9a2ec959ac809dc4ad2a668775a9ea834c8ab0af959dc73a56488609de03131228492333dea8346cd40c755a14b5418cf2dc55b34bb4080c2af22cc77aa0d1a0a37aa0495a0e4b5eac71ea3d5761f4419556a773aca47f8ab9188baa48b19e499ddd615e6b1dc46cef011ce20d6e638419d4eebb8f851cfccf0a93da169711a1828d3ba44469ea19e859dc8926e63bd672830ca448ef0113f247273b87aaa58e1073f31c4bd5920e7e919dd6ebb898a9254c708b1de6e18f594aa4475a3649c37ce6169f0f64588d1cdd64e5451ce16830e7287234a8c741aee0f0510b304cf4f976424c15b83ba463e2a48b0ea949dc7392e45cac24f0548cee5baee261528725c54cac38a6e4aa4485a560d64d9183bc152b22c91a566b9ba7c7388b2129f1de46bb838f748c2c28ccfe171f0f6459235d94585c1c8493722dea105939dd771312ea88b7b08f5455161f4f5608b784cad06ed)
(k 8 12 0x11a73a8caf2025dad488a2a42c42e9a2ee7f114499e244bb91aac2bd224144cad6025d857a5c45976e71233acc14f976b5959dc2bc76a22a94b880abc1ec8b9584c91b1180aa5ce088a5c57a36cf54c04bb828ed222ac959455330110ebb5ac4c549178c95623254aae460ee8cbfc60a0305758669cc852443b5118ca0aaf101829da23622a918280a1682875c04f7888f576ad63e39c08db09eb3560c14469324fc7b224f582aa45562280982b5898102cf889191fee75eabc409358887b212895eaac0fb114688d76888c8d32a91325e86176844af48d2644d54d7f9a62260ad656830ed4455e548ed4442ab1154c8d1a2324cd3948e16bd4b895abc2ed2b88aa5ce25b110c748891a66bb88aa45d8eb2ed0b4fb060a091c2c5dbfe4260af45450b4f977053b48592d95aaa3ad0b4f8266a2555dc456b07))))
(br 80
(k 9 15 0x20a5d863a2e8f87d0c879055dc7c45e3287a4266cac18f1b4d90548e0e22f2f253211aacd16e4b929909d65623e91adcc70fd91c1d775b22e335058d9058787ba8f1b43d3611f0f22e3b98ebb8f8bb0e18d9057594c2bca39692e46d214b53e5d84593e3baee475b8392925e5d0ff63a0e8b9ac2adaacd959c41ad5e465234f91748d7610e5586b9f9237e9d50f0eebb8f91728e8bc6c45d770f28e2ae1e45d771f0f93868e4b98e13ed51fa9aa647fa6aac9d45792e81234e18bcad1e152f92364fc1470c8c47c3c4161e1d4fd50e46bb83a54458b7335361accd3b88d1f2769aa469c2951aacd4788f25246df241c638ef1b40e0a15251a6dff3903b95f294bcd60ff3855e8f4acacea0ab4aa3e1e4bc952473f22a9591648d6b4acd70716a428da1ff059fa6c254cd958cd416368f4fcdc3fcf745e864144e652f720b1711a4a552558f74dbfe6e4145458e7bcd5178f9554e4549ec768ed94a0a9b08bd460abb8387c9191de531f1da4852982c1c82a528c8bb4a5531775827e7eaa50e3b96e7b2327e9c3150aaaadff3713e252a9384fd3d9163f577079192345c54cdc2a8e636adc2edda20f3720f2394c8422e63aed1a3e43abb49fb555218e8bcd48b98e8392ed57e88f3f5c29525220f233fdaacd95a0c5b92320b3f548ff12e60a6c5b9ecee4598e3548a99f29097ad99e27e7b12e5b98eff41c167211b2912954bb454b8467a46d516e19e6b578ed4b9d433e6e5b8ff63a2e83958cf21c9731c4dade1e4147092382a52b712d67a527089fb3e0ac70893069622482b3cc14182ba0c7791c5d7713)
(k 8 12 0x3fbdd569912b4752e87887a3a718291d788ff46c3b52a63cac4b98e3e5023e5c31f10a2069720ac738cdd569d08523e8ea760a5d895a864aeb631d063de6e851ee82a7556c10f9438ed29ae163a0e242ff3de32474f73fc9492b7c92b6acb4255f276c3c87b852e46cff47c4b91f43c3cf70e14a8f96690327def375593f3e444cde769fe972528dc1c9c9769f897071256366f83c8431d378d88ec6e0e89b860a46c89cbc265ee1dc9789c740ef378d91b8393f25e270578aa420cbb9482dcf79fa0e71262448f72dce2998e85d91b9f95f54cff83c844767e43cb723a87bfd2e46cff839c47ba0e41d378d8971de26f10778ea1e24cb714356e66ff4fb060a20e879378dcc412b1b82b05f210a44a62510838ee9521e3627dee6110346cf79890f4160e711f2474ee4dd3e1b53a44b05dab5))))))))))
(br 85
(br 145
(br 107
(br 74
(k 8 15 0x3e482840b25f3351f21e2c919664976f99a9c427ee3828bd7ca3417d0f4947164838b25f2ef1f30b1de789eaa991a8587124abd7cb84414b9a89053e64e0f93fea271192f19a8ac87b98b246497af9778ef262f93fe172d1ea3d53e7c8788cd7a9c69f9a93113d48b241cc43a993ebd27af9778f11c7110b92fd441c57af946c5c469da7ca166693d2b57218cfb1de4f5613290b23512830f99391a85b8d7aeb07b3e50220a691922ee0a769ec71be64e4451a262ed3e48709a5d9313c9ec4c5da7ca0e1642cf524afb15af970afc649c20f578b8443b24d244487aa2e1468709bc70a1ce309e77a0e16193312741c66a9eabc9ecfc78a232d06565832a0c875d8995fd45f2a9)
(br 70
(k 8 15 0xe14a42f4b92d4a73f0ad7ccd42f495ae4f64b8cb0efa7ae50e0b538dd5611a27ad35074b14e65870bec56a2242be488bbd7a3fcf92d4f5688ef16ef15c8a932c2162270af43fd6a7ab449f93e544857f9deb94385e96a593444456a891f24296aad10ab93ccf44184e9948926e778bead6389a9eaf9689193d4651c4968f93cab596a318e2d5a2152c722e54ae5da12d5ab456e23696c44a8a5aff26b095eba4205d218c9f31cbd3893f0db1b68887a373d1f73f4489a8489a25fa8a7e830d19ea262e14e44506bd7595b2b27a9c28332e5b0525a998f91c2f59e905222f99f8f9414f5688af0f9489a29d0f570cb47ccfc9fc26fe102688f95e95a7321275a0e6e1c2fb3b572bf)
(br 78
(k 8 15 0x1f2a326a968699fc147cb348e87c9dac751884bb5d23fcbd26af9668b30f63e506c71123ac6f1ed06bd82d44425558ca6a3a434a16719484164f290f993cd47a9f33320a7d9da748c9778bf7ccfec2334a72fc8911d32c3da3b3f8289fc159a71a8a04748e23bcff1d2ed42eaa1f3297a90b29b2727e9bc660a3e4ef42e4a414f919b1917f0b0ad43946ef0f96687cb1e0a719aa443e4c94182f4ed5fa1483083649f291328a3106bf2d51216a92af47d9dec907166be49a19a5f9cc389ec518f96690b5fa0c7a8ca1964a216c756a1e524947c8851f34b5e9c42cd257cadc3b4c93e69610af99ebbcf3310ef29c77a243cab592f11294b5de9e8779067cb1c41af4a928c7cd650a21cad43cf99a9ea1c43da167cd6463cb60ae11f62a5fe3d40a296b34e335495f2d1)
(k 9 15 0x24427cb33a52220475a7d46b923a7a966448a8ba44fa8d725faa47ca36112c7216bf769728509aa05fe0e2753d49f0da3aa0c389ea1c4b93aa1d523fd053e4938e249d3385888be56e7919282c6d2224e6896ea70632a431addea2dc7fa0a550b73c9d5a283031cace31f2d19a8d1828f97a9c532cd105399053c85d1e4690f27316e709ed0a0533aa0c3bd5e555528913d1d70533484ba5061d659538632a4ef44831c6c829d243cfc3e5518e875d2e62ac9e4e2854f84754e8122a82870c55052ea248c9c24fdde3bce153879564eb5ca152e0b91c67efb3e4ef1062e459973253cd2c3e62a46d0b3d10b7d9f2cd1f6495f2bf27e9a88926a9f9c482579350ebb0a232713575cfd070548af4889da192efac8829c4b73bdd61df531d677c754629c89214828d23da3a7123aef10e0ff38cfe3aa9196224815c9df0b4b885a047b23a859de8911d42d0254a0cb34c8ef102b910242a9c1e498c9592152ff3d59a22274bb57242cbd0f67522285a05a2831d2438ed5c9a23250592875a0c8720a3ae3ad10e976ae6a2415c6714fad43e5de1d515858ed384a99f30917a31dda859257c9e522384f91da709f2a30b9848f93867e42cf29727e3b4c23b4f92f4f21e47ca8ce29f42878b244fbb49b94ef917a64c6414f3d2fdf2b70e227d730b11b9e8649f33d3ca7eef1465f9eae1448c93845e871639df6509fa5aef70d4c639df0b2664c52da585d9c4e12129125ad19aa7a9f93529ccba8be47587934616779314b53f1a33538a7d0ead))))
(br 83
(br 106
(k 8 12 0xfb3d4ef13238dd630456b84234a12e95ab9779552e445ab41cd825da64a17ac847092720c45a7ee37588cb05eb050bb759ea17b0f2b5c231cc948a54305124a899304a17a83588334a147c9f6305de7f089284962fa2c10abd1dead4492a4ad4273708fb11d42bbc5090a4692136a2d720fd17cda8b1f27e88b3053f77a0c7d9fa304afc6dde7348afc8d8a1424e37e8991c445a84917a845a12832aa42448a2dfb471163d9073f0fe42923277d8bd2553f07f71a7c38e8e9b8e39fa2dd6cd)
(br 117
(k 8 15 0x871ec568e18f844af4ad7790c304d14f9761c4791b55a1dead11256a7cfe17a5ca24bf344608689c57b1d13a5e9729f0da474e2172ed3e4f2ad4585e92abf1f2ad3448795a0e2bd28aad8ea2c4e97a56a3a2fdf2ef1a23b4f9568d12685cc64ad1f2d138a7ce743066d7c828bb2b5c34739bec3448ba1870af49d234971026097a8b8e8bf3445f9825c99a4766e8b4885e9e421d1ad11f33f23a469f23e66e8b568e13e427e798eaf5de5305ecf4cdaf9210bdaac145d97b3d3367e2a3053868e2327091a812f4f98f88e9f2c11f246af44748d829f23e5c2bf9b866c7438be417e8d47466be6be11b552b68a8b0bd2e5128c8e933438cfc2a9e55a3e5a29fa187caf5de83077a7d7a13f434fdfe2449aa7a8713e5da54236ae2467ebf7c8546870f1514696f47266a2d5c3888eaf448aed1a5bcfe0ae3)
(br 95
(k 8 11 0x5eae4cd0d1176a124434b05eb051fa778ef4a89d254fd8487b07b8cd1d2712250bf59ac913126481304a17a8a894288a3572ed1fa7a88b1174749c262aad4e8e737d8419e47f10aba982731a4879ec45a35dee1046ae4e176864a4445b85de46440bb4e17ac744d582568993bcb72348dab63a09d398d43990e65122958484e9229926ac1262ad7a8951124aaf4194fe4589539ab5c222256a7456a447e9c29506d569a24aa659af9)
(k 9 15 0x49d225cbb48eb840d29d709721929d215220b576ae49a9925eb84f33d16a192693855b211fe7a92770c142b63a17c697a877d3d72174992045a9a5fee91922b4c90c934af6ca1eb0515a5eb86a60d13c9427b17a894f85690b3d7ca1c444f93850a0d2e14e8a9b84c95091116f052327eb24e115a42be5220f9418f2ad2845bb4532cd1ea494f570856b8477b24b291aed4388d2742f51a4eb843fcef46ae43253a56a4416aed5c9c2791fe70a1e7a2342ddea22dc2ad2d64211a2357a56d3d1d424f50aa4d55a11a555e8bd4288d27d6aff748648852b5c2fb3d4a284fcd51dbabfc1e55a345322dce14289d2a2ad2f4e2f966944769f23ee0a3e4e92a28cc163a3ec748e93989f2350eed3e6123f4e916a494b53c8ad154b59e8ad74bb57247449d7a455de2f4c94acf421495788ad77856dddf721415c2090b24e134bec7e82590e61244e1429322f4e256843ab471265a2f9668c727ac90bd8795a0ca9d334ad25593650c74890922d5a95a1e8d0d243a0a748b55c99a1a4609cccd4c93d3350536a7c2f5513c90e4a8ad1c4274e2568831cd32d166be48ca62085b2ba4cd8483ca0a66e0c66ddea31d7fd0c12ac91a27dc144e92a5690af91f27495a82c752212ac910a244874abe61210abd11a5a95acf5c84fcd51d0be8d0bb5bc144d57668be5ea3f43f53e4ca3acf4144ace312aad7db2413e612452a1e49156891688ad10a911ea82a74569929538be59a256cd2b44abbcf517a4a95af115a668389253cb252a571ea2f4cd419762f4779f695649ec5e87920d723d57622c9556a344a93a1c57a6687156be5c359))))
(br 95
(br 67
(k 8 17 0xfd1fa3cb347cab4a99f240c76a0b4749e169d09fa8f3db9848af4a93063ea1917bfa341fa2dc384f264a0a5d44af4414b0b84cacd1c27cab522222649a475d4ca3c2c56be53a414ed20a335c27ca4476c3c548f67cb243e58ead50c9488848bf4fb5e822d0afd0ad45bd5c242c45a35dab90f98b864d5e06244ad63b2c7697a1112a9c27aaa4c12167ca75063e4e18787ca743c8898caf52224e9d648c128449cf57ca44399164a4fee156bbc3e59238e1e384f922248d1c50dc27cc3c6691b70b249a414e13e477a0a709db471c23db2470ab67e1c25722256a34649da47d3370891889ec22ca622e22494e1445063acbd1de75b85114895b0b1d6849c28895af9aa8aac448f996f91554888b56a1ee17e87b22240bb4f93257695)
(k 9 15 0xfd3bc234857e8a17a850a344a4fe42922ad7789120c43cad4691b44521546a6734ab84232cd42446d0939b84f5048d4572fd4a84aae4419633f895284e6e1244244f6af77b54384f511ab9548b93d50910639b852a1ccb9106454fe39b84af77bb47a88d255722a498a55d612246d5aef70848bbd921722559a7ac0c5c95e46d22ef6a870c5425491234e62ccff1b1824c95aeb7ccdc42ce3418f94dccb2e4fe1dab94dce3378831228e9be7e20c7ca4566244e31c2489fc488e12463a6f778758d51edf74742c39aeccb0d57d9ea255dab91c60eaed384398f6c91824895ed52231da3bbc8f270af778c97e8ed7a8ed2b8913bc578917eb250534876abc76ae4254a2ae5db091a276bd51a544445516689184bf44888da4662ef0bb4c9822b5424c47e9df2948bd5aa1064a9964dc9539c245dabc98a8a879764c55af51523f9964ab35f31707ccdd1a2a2ed4a8354cb93bec649aa51d0b8ebbc8fa124de4e65be52217748996324d524e9fc2d2afb12a648956abf49b996f96696351d4342c4692a17c64a5616ed10620d325099a2457a32d1af910f4688311291264a16a841a34912257a0794fdab4727f0b4abbdc2c71254ddf24244de4efd23684a4ef94884c911324d548bf42749923e919bbe59a1aa5e92556be5c20be9921291122c108e922569ce37377a91b10f4e891568a1245aaf51aa3585f1aa73a3b85de17a21622708830be458da916abf42f86b17a444e1429ab4739bbc2850a284916abd572445052222f5121114ebbcb31d43c2f55322e8e17ae39f8731fe6e38d4777972911227c8e107348af4633f8f90fee145ab5d6b7))
(br 101
(k 9 14 0x4aae4cd1524292a11a7928ccd3fb844aabc28495708e13b57228ccd17266a7c7a95a7f1727099a57258819fc218a9358a950cfe9f7f8489bc1ea6b408cf468424fd7cd652a9f242ac95277a0d5f3710654c4e92a76992ef5785caa55320a708cd4e922b31724899213d4e99487bd451ab5c2ef3f8d13ecff3b4f50829ac569fdff373bccd4fc9c11a7cabd0620a690cd2561e568fd48be4de2e4cd1ea77c9c7c9fa7a9deaf2b671bfd3f1711a4153a28d5a4a817d3aa323a1fdfee9255221428d08382a743d8348aea941a55c251ce1041d6e6a2752da2821a0c8e9fe86ff02aa713fab53226a7948be59ac709570972244e133466ae43e522708e166ab4962e46695a408f53851b2d0b32059a9d056be59a195c21c256a34f97a9e4be3343c91727e0a669c44fa5648a555e971ea3d5da3d47abb44692a4eb848189d2358e13ae177d550619a50d2a7ab84778c746a16ed1a23bcc7aabe52249c4d554d11da7c89d68dfc939ea7cbbd3e42c608be8d08d6393e94bb42752977b844d531a8896a12a3a19173bd1fa58ff9ebe55a13e50a74b50da3fd3ead1de50a4a7c90971a559287)
(br 89
(k 9 15 0xa19aaed17a95063d0ddae90f15e89a9e4957c868bc4f982874bb44abe61206396ead2f4f2f93b476ba449c971c6b75ec163a9124e45c7cc9d0627af9242d577893be5a222e93a0c3f5324753a5f22e3564e95678f912241c145498250b556ef5063a64a12f449e7a8290563a74678a93558e9541882b1c2de7abd255223544b9ab210d51a52e67a555ae11422853e2f5220854baf48f9ea27dde1c2f53be7ad53c8bd1424b89727dded5908549165abb4bd7489727c2b93ecf0ea15d064f89f4bb552ab916e129489070508b549724a9291e542d57a854c44bd0c74188cd1d23050a12544e9164aab4912b8ad4bb8428e4fd8e835092728e57232c74a8712b52ed57d89f4444faf44895ae103aa2d5220c9f4a863a0d42d57e89d27c1cd6e1945b904be910ad6396e8313a489a256cdc1d48fab4914b9c487871569274f8488e31f4ba55f2cd)
(br 113
(k 8 13 0x2dc9d11a2b2874e9155650548af47595eb504faf50ecd176648af3ad7a1feb53245155b7faf6423fc9297aeb192970ff5ea1c3ae2e2bcff0beeb9fade0a1d6c10877f9d6bd74a24414877f8d55787caecc93883acaf82aecc1324579d6d5418c1325de03da1dfec966a8449df23e4ef6a8bd2dc5b9a44b88e9e56e5f7f8d520c5f3bdd612e1a56eff12e5b9deeb908bd0d12fbfdd23fc6093d5dbe4546b242c9ebe4ef758e97faf427dfec94387fb259aad15e15322cf70515af9438ff1617592257c9c449f245cef9394345dfe2aa551c4459768d302ef75a1d7a10f090914b8a943bfd92204d522e154713f50ebd0977fb259a95)
(br 119
(k 8 13 0x48441922a30af3d5da485aac10a303ca0d46d570b1c3e47b4ea42c90d515242eb26aa446aa0dc20d52f9f24452522e8597c298e2f9a2abc8596143c7517e8eeb24a7c863a4f551aa1e64b474184bcc44b9135987b857a2226a95c4d53d3d92554d0ba188720c9f9ed52e164a547c9296a87f5e9822f4a19d2c78e96148443b04244c17c8ac9e5e2bd759ea0654392ac910343b046a92e1fc9751896ca4214873f43af5c2ad1da3855a10bb1bc43dabc78ab51d24e3a5598b8892b519439d48b8f14392d4bc3c21d1a44a1e444aac2d223855a8eadd7a2dc609c227d1d8890f244ad464aac4696444e1ac9e443e622449f88a5488a624f95a49e3a4c4aac4522a30958793e2b27915a29c3e2a51cb714f5b9d49f3dc85aab9)
(k 9 14 0x4ac4aaec2ed2ae90cf3697a45c9721d2aad23a8499a11a545f317ad857a249119a8792b441c2ad7e959788849ea8d1ead58b8356a29721e06b91a217d4f5c8ff12af50f53fe7a17d2ab91355e8cf7a9fee98b8fd16aff0997cb342226ab35fab91fe53cd63559af512911abd475fee95b88499a17dfee96385d9831719a60a1c4151a6a95ab722e334bd4396e63ba44a846bb4bd27ad58b8f13b4e14382b33f18d7af11595e9aafd1c26abd56eb98f8c11aab70b766ab41ce127a99a0a22faf4b77f8bd75ba43d5d23b4acb847a8acbf4ae5bb560624274a345ea7c98a431d7f84a8cf74a345653db18709e68e42521aab55d6b91fa7c8e93e5057aa061647e9325bd6c2356ecf7f846b3dd6d19ba0c4b60a49e4231c6397eb617b2128c4f923059b8668b5334af3721619aaf829f2182f94fc9c6696a13f270eb2f99b475ea1c8293a1524cc1455532f966b1d06384cd0e11facd64cdc609766484ab253f2707c97ccd2b254a55928705f8284ab24f984846c14957f90507385b24244be4ad1941b559ac7508c9384cd0bd4192a3f864982474fc9c38582668399d67f9c2bd3352a970f95d99a0835dbac9712e4892570a257a12a6927cf964a1c10ec93e4d5849fe0d285b24a7906f929ed566b1c7a922759c23fceb1427cb867a324e19083fb24e13e4988c7a89c2d566cdd5a17a384971164717dab4701bd233751d276a86a99f3709f6ac9c3552256a5d2a176e143d640ff70ab52e3864e4466f2122205f438914bc2d7a22c2b5167f09522caf4749c1e522976ab3572fb))))))))
(br 133
(br 113
(k 8 15 0x81a0a4e45697e6497b3f7890119206f4ad35475fbec29b635f92a3c9552553af193a4435642324829e277a069fade3a9b17e6091f183472dd7a0d59fadc82a5e3a202f922a16ad12fdf3591e32193abc2f50e49c4395a4aaf493b254649c5e8ad255933f23296d1e422734351c5ecfdd2ff0829649144942569173a5a24658205f21c6951ab443a5459e8e0be439d4711e55a10f674abc445d2b055e91f4fd2715a4b44192af15e890c960b475fbac3a5055a858e9b2726b5353d475f890a4efb26aa3a632d14796a73055e82553a8a90196cd412b01968989e643470f94aa0b3964b5c90864a6cad192959c888c04ff968117394b68e93bee6225693bec94a4eff8a821d7b2d1394843ccb68f057584a97ceb464324de142477fc9d171026495a202c94aa5e7ecd)
(br 65
(br 107
(k 8 14 0x2a30513ef993a2a11d325ee7ea4f4b98845e96c91d67bc6427e4e8bc167219b272aeeb4e40b564bdcfd98a2a0993cc15d747262759f34b96dcc24af92228a9d747968fd27c27e4ef92c288baca3a9f159a83ee2a2f65b4749c928b0a9a6f16a5ea7e4f4b988f924b4724a668f93364e9f11966a0a8b2968ca0b179cd8c2fe4e9c92d44892c9c4a525b3bf4f73bcfb0ef4a96a3bd7b2d98892d2c4164f3522f391972d7cd4c486aa125768c97bd9c7bc647b8bd3decf2d19aa7aa64fbee621db67464fb4b62a1e54f08f64a544b592f712db3aaaa7b35f245c5a8edaaa32222bd96d9dd733)
(br 115
(k 8 17 0x105384579c2bb0955d99a5eab46797a454cf66ba41b51520682add9a4c51d1f6cd13528a86ff3ad7ad10d59c95313e81d3c17a429aa4ad44e61cea62eb4753e06222cdb1cacb3921a78a9254be2b25d3b6c61547981d0e62214d5254255c2811aa4292b1125a0ba81ac9d210395a059b35679395154713e254cd4847981d0dd64a466c74d519a40dab4f136428d5254a323288b366afb0d5508b20eacd2545f355362dd0b2b0a35b8889da750da951dad543c7e7eb9127516c6a988cc0d27a78f749c8b54c17d1763a38f11e52d58c8c8bd3cc0e8651449e6abaa4b4f122669c3478a8459314b6c74750dd60a687306a18474bb4357927222eb48888a86eb12a6d66875dd43ac4475d0d724f1722074f21d9a50dd6570eb3354f1db2bb19314a4accae065646aa0b2913a48921468d55cc744885d788912a66335a197e7ebf)
(br 123
(k 7 13 0xcd3c494a7e334852d4a6ca4ed3c52d95ae42bd924fccf6689fa56d55cbec59e66819198b857b3cf94647ccb656cb2628ebbc4d95e4cd2b5c848c9ccd7c92726c6aabcb9608ad3544ac9c0de9e93b340da95769aab9256a7a8e9b9894f0de27c9c4adf236b342336395857a7ae419a6d27466984b937a6e7ebf)
(k 9 16 0xd13a478afc7d85f789d25645fbf5aa12af14642fafddab91725f8518f24aae45ebbcbf8a9212fd82234a917ebd0b990a2c2fe2a3f47998a54bee12623ee2acd05eab5de1e53f0ea92bbd7eeb1726689112ae133466b44968c19984acd559b1ae5f61c25c99a9f6587ca663e6a69fddc19b2d274c1b38e1958914ac399f9bd7e1f63b4f13ed12b907dcfd2a182e12e4cd4fab425a95336562aa9f56b2c41596414cd7db448e12a4fab4d112acb25a4ade27dae4959967db34af2713f5f8bf449824146497af12f87c89fd854d78afe4e32cbb982bf0e960c755e25afd1d24541ccd57af112b29abf7885fcc632ed5c878ab476c64e928a9a8f1a3856af696ef75c5c3ac94bfe863fdf60914aab47db4576384aabac75ba41c5464c4f248ab449cff7db457a3a47cb44a7a8e2f4f9b3890d3ea620a7c97a88b44ad9fbed9a4fc790ea4a92d13f76bc62a3fced36913431faa68f14667f1f1152623562b2da389ad9c9f938b3cd51107b9aaf4d59fbed7217c708b5276626d2662be8e7b07919a7fcb55af96587cc9c1d255549223c8eb4ed9c8fc0cb391526a96bac79a3bbc99a2a7c8f9938f93b66317075a457a3ac759753a0f6754147c9da88a5552222fd0daed355721ec5d6685ea446d56cfd7e2342edda650f936b546897277ad413abf7c86951531079a3b85df2d13f12d70d1ddf190bf17eed938bf759c30560a1c3fccd748d5464f15c878d3c96cada21e23c4fd93a4460a629b04a57b274c5fa22abd788790da45cfddab91fa49caacfc4ccb5f2cd5f82fc79a9cc42bc9b9fc75deb7))))
(br 129
(k 8 13 0xe12326092eb90103435abada21d67bc648c99e17b4f3fe62758e93de56e75ca3c3accd7491919a405290f266c756ae7415a23dc759ef191d61aacd368793363a4c44b8bf3f9588ecc69ee75ca6c5c9d612ae109998a3a9b648c917a6aae498b84252b79fbac7bc7632ef0649c3571ee66d1e323860acb1da6483be9ef706a97e7ee723e5b889305ee2033f73a6e3a53caacfc21e7eb72629fbdc15a42a1e7ee75c835573294047b82457a4c895264ea5f73cc44d5ce39e7f1566880877c756e2031d73cfdd6bf)
(br 81
(k 9 14 0x2b468c9c245a2af1f2cd29a3f4ed9fae48e8d1579d656d3f1a2eb5c91727c8b1d6d11aa17af12e902465fe45c8b39c454eb9aa3f1976ae6868f1473dd923fc4fcbecd63837b1c484f94aa02ff17ae11f2cd56817d2327335a22428aa674f1223849aaf53f2725a12e3daf53e4c51545d1ca6897428d537845b542b52e73dd4439192b52f679acfd72fb05ebace14a8c72ed422f44b57ae11d71d5684c57af122427291262755e91d6ac6490a5a8e9e2ad5cbbc809de3c4be1f26f2aa7b23a446627cc047b9477da3b25938a397c405152033f73d3c4fcc7809510df3f1e52b27708911f69524f01093a8e5f7d89fbee03311270bf477dc544fcbe2564ef96683acfd4f16e123353543abb62e5f0f63c6624b62a4767f275c873cfc8ba4e3be7e8924e05f3c8eb43a3c544fe2e93be55e49c0d23ab9d174705c9fdcf4375afc3851dab92d25aff232678e13fe2a34496ab5f357a1866a5e3e096be59a98a1c516b6a1abe2e2b4639d42e4cd8c8e156a5c384f2578e196c568e122c7344ad13e57a5b151a256b3e4ecb)
(br 73
(k 9 16 0x2545790ed108eb05d233473c949fc05a23358e3a45b880cfdced1a7a6c6099266927335a21fe93c8470a545ebdc36916cd56bec2de664d52d4c68e13b3111ae10e72dd2264b34275cf1d9f848992cd4762e2ec5e8c14eb2451d36304f91366d5091524ef93287c9eed52f5121f74749ca5a87172fa4417d165eab64a1929b0ad326623262a7cb343c95ae14a83349193be44d4fb93b040be43b843cb34a398e9b328f9116d548cc4669673ecca1559ac9d1d2227c9ab3148cfe02bf2ae50c43ccc8a98243c9ece25af915ae14743862a6092f4719af70ed3c62a60c9ea6056cb5f2cd8b8ff1f2cd0c14dc743e59b0117e9163b2ca38b731cc99f89b254bf5789fafc2257eaf27e9b8e898a544b68e15a879fafc6495b2170856aec56af5d6ef25a0d17ccb6963e4a5c5c8a9f252d0125512c70e63e52d2b856c9501254df53939151f68ca0b3912a8297a224ad4b8bd75a2b2d0fb3bcf78c8ad254baaf65b31a391510ef91f21f325298f9aa8759f3572f65a24a3252b313e4bd7dd4c3e65a8cc5c5554b768cd7cb1e66d7)
(br 57
(k 9 14 0x1e3270ef7bd3c35e4e1ae66b1e3e172f10f966cb6561ef2b0953ddf63460b27a682e5ab1549e9f3508bba4cd8f8fb20ad732e4e2ec93d546b881255965cbdc5cba42e5151a265be66a3ece7556b2cd95ce431c96bbe3e45c70973591595cbdc7d99626abd5cb34789ce5cba65745089988f73a6322565a3a4f741417afd4a99a82cb5ae3542998f270ef7b8c766cc456912414db2505eae52a828ad31d9b2d7d87920a6692ac7658f7272988cd96a7c4c65a8292d66b1d374719a2e5ee12a7b8953dc8eb9a38e90a64e45ecb512b9129475ee74ab49c8f19883c57aeb2e65a9577880a543367290bec80a7244c143e45ca5d5a2d505448c9256973acf907964cc52b2d6b8969e3571ae5b8cd73a374f1ce39e8a5165b1f20225a4bb252a748e74b44bbed9a324c182d1d362427ba0a669b4334f9958f950905334d74da047491d8299ad10d74d8914555a12ef195a2e4146bb24f996a55975317225ab9ab87bcb68e3545bc069e1eec9334939fe66b1c414cd80b44238f73364a3fcd54a8c180ab49091151d9a0ded57bae5f64047b9d71912133602fb0b97b8b921d9a3ac51d7a64cc4f94acb5ae5452751c4168f012a2a28e1ab8989c32b31e8f2d1f23b6323460b1765ccc4a9a23355a3c52b5c85ccac274cd2e502414cd68adc335a24ac679d676a7d72e71e2335a2c74d873b344093319a43c566ab91595c882ccd2d7092b2664b8b92fcc4344eb1566d1c0f963ab59aff7d9213a4758c970a542f5e21772d44ae44b5d6484f14b5724848770ab5de1a256ace2b5de8725677a5c3460b171da5692a3e4fb66b1d9743)
(br 153
(k 9 15 0x3ac1d4bd68abca58f13b4e925af795ae44847fa1d05335a22dc8ed9dd22dc9f1db675c866ae4e9202c712d5cbde56304cd2a466a543e64ad1111669824156f010ed8c9e2b9a7a6c468993a854a6c5ebacc92b64a234851e22aaa9769d4ad5c8ed1d6a19363b656750e1378ed43ab466936c94a88719a709ac5bd3d2b80afc2f8f96682fd1dc24744fd1d175794523b57096a0b674b8c72f8ed414f7474d870bc50593b2c3acf91f26b24a9bb385fd35153ac66be6aa4c4389965cbb4eb8c8f74545e9fe325ef313ac7b92a2548766be65ad72963fd05689d23c51922e7fd2c788bd7492d7bcad7231c7f99a6396ed116ee912e5b947b393eb90f19099a7488ca5ab97bcac304cd749193c5734f4d8f71a3051ee9b29eff15ae10d5325421bc9721d5acd0794b89749e4225d9a444bd06d1d66243a2237b55eeb97d8324f69513a22b271927b4ab341ed2a49d1eb905c9f66f2f86a993311e3153064e9109d40891475ee51d8e9b1720bd789f71527e639ecc1488c72555a1c33f1c3313060287017a913dadc4a8aaa552256881385114d60287b3bad7e2e42e4912b52e5f0b9244cd12a48afcf72725aa3882a5a9714596bdece9b0f9668ed9890155c8a92e60d1dc287659214c498ae49ac041e49d759f3251014b9f34f1d6454f96497f550eb389962a246afd724c5ef1917e25cbf334f24e9eefb0b50f2ad2750e172ad2d51e0e25caf4b5448e112eb946cb5ae53)
(k 8 11 0x638eb254b97785c8cd3858e5f15aeb5fa2c778709d6ef5684897cff079a792d485291e55aef5ca5c5f9de3bcad2fdc2255fe7591739c73a04ff076bc62e3adce1a4792052e950f18b9ce75afd728f08123c9f5c8a39d41025f9fa457e3442459a3a53a815b91b192952248513e2fccd192989fe952f9d58e0db0111a95102e90694a8cd40ae52e9b0ff688755c863ab41d66ab97d925254b92b57e1d42f5a2778915f984709fefb1223552e3b582b92084baf45ebac5fb847d9de759012b5c25d172ed2b8244ad5f8ad5ebace111525d7a7093176ae5e287))))))))
(br 129
(br 127
(k 9 14 0x8ecd490b848c9c27391a2363a93266608c123ab568935475112a5729b192608c13252e4a45ea3482a7a66c754e46464ca47b96e3350553c767e2f4cd3042f5d70516e54b2666e311d4a531538510ad2365298b1e8ecb1659885ca0ce132429d3e584c1469cf358c919183050b98c8689ea831829182a34e79482d662b917a2d5a210a5acc4cf5c9973d28c679d6cd07129dc665860ca5a3058ed0c5c85ca0d6e17ae1415355346690656ca54e2225ea0c2f5a265a445e9830f0c1708a727e3ca0d7aad26260b26ca3a430622b90794262a4652160b2d3e29c759d28320a1d6e994a42d11ee68874a7cad47b049089f60b2d1a26220dd6b920a2128f26c8aa0a8394a22d173cdc5a92118e5eba4cdb29213363a0975eae5ce17298dd53326288a9c6099f210b99f982e909922c8367b34514a3d96323043aae4cd172bda8a6af717a14e63b2c4291ac1908c138ccb16ab97b8832f4cb2e446b05d22e488a9c53b3d9b852884a9d267c64c91825fd8ea3a7c9e8cf4a89725231e6ac174a3466c742f4f2748296bd5457279988cd4a67ee7a18891d24a8b55ca5c71adc749a265b1c9f8b5689314fc7f5cb9c4d6a24d467d454db1bdd532b)
(br 115
(k 9 13 0x109242eb262b91394642fe6f21759c305012b478ccc41ab014dc967e0a736ae470acc4a96a5954766cc66e2d49519e9f8952d662b9119539659888cae59ecd05458eb32e52a33cb36ab8657110bf9f8ad9b8cd15a80c2487cc45ce7e40686545019bbae4a0b97d8b5ab57f3f1313867b432620ad48afe2a424e12e56675cde3226267a6eb9136384cd56856b3572fb22a4c55abf8d8598419e4bf9894f4f59eb9041ae57a2fca78a841a9eb967b3459867a56b22e4bd9e99ae195cd458c5c97e33ca72fc7b97eb9b1bee7e29d390539b59a849c2ada18cd3842aabf849c3151a23a922568ad70acc19a9b3a85faf44d97e68b35222fc6697f630499d59a5f03a9b59a9b56cc42f5664641d59a9b5c84cb35a2214992457eeb9b8bf15a3dcea2f50a5aae429ec61b5364fe2a14340a3d9e20c4c97aa717a26d473aae662cd08535572354ad59b8657290cf9588f0989e56a4959a9b6893f14719a9b9899f431ee2359e262679e467b34a7bdd1e16a6a9e49fb346abdd372b5c86697a0f29b5ab443c8852d4cd9f84296b3119a5a90acf16a428cd4dcfe5610a5a9e467b3686b9538b926c2a5724d93d415c33f06a97a799e879908d133e0b430e126c5b86b4d9c34b3c8e126e422e49b7bcad661ee4d8489724da144295b3598cac234574186d538a76688311142a2572126cd0d52c8d59aa44be29dd619a6aa449d2643594e854dcfd7f1d)
(br 142
(k 8 13 0xbf286ef122e323e465059f97c4ad4353931266a1b057e55d667328699882b8cbf20aa79fbac53d6627eb332dee26695a9ef53ad4e16e7bacccb20aa7bbb3c38c9b6489b38cef87a0a3bce30ef47cf266a6c1cc9b448f5609d6bf5b88f875c467ebf52ca689b6099e27290aa34375c3c608e375c154e197057bd4c598c94da024ac4d9670f3b5723b50f659de3bc71afc5997e731665fbac38c9ebbcf26693f4cd7e9b5b860afc95a9e5f996f5286ef63853dc61cd962fc60bb4d54dccc324b9778912e57e355373f7bd7c5c99a3b4d54d9d63bccb38c3bcf266a6d922e4cb0e17a8aad0dd6a7192ef136598d5384ed5c870bd48fa86eb539c61925cc85de793361e354ef28ccd1c62e5de33d964dbde32136e3136cb136538e1599a216ad1385961964dccd3960bd4242b771bae0b47)
(br 130
(k 7 12 0x14efb232e317e7d9b44a4fba3acc192a129df6cf25216f512731b2729bc669a05f549213493e285ab475984853e498832cc47d069ba6dab471518f84389353a6e43536087d94f539973307331cb741c7d9ef513e27cc96593728f19485f62cc99b3c99a6a4e93328f376ab05eae11c6272a72de7e2434387853bec4d8e24194ee30bd71c868e29cbf13690d1e6eeb)
(br 136
(k 8 12 0xc93b49527c4e96a768b513e9564d4c9b8bd3568e2664868e7bb558213f1953e7e3ec9aa334f6785aa334726e7d96b5398ae421c64a9df6344a71aafb3689f2dc26e6e232fba3b556613f470a77d96e38d93539891928e5c94efb67b34335f65c99621ca9966bd1828d166cd3285ebecef2e50a2449f1532b1dec90cd2e4c732657014a8a38cd9b93713343cfd72fb090b066e2467eef6ab84719f60e153bec5bc667eeb)
(k 9 15 0x56c644ae6e0f58fa56958789585f4da55935906ad1e563acef172145de182ef6ad1e334b236244ad8c93728627ead75c653e2f6a615aa3c64419155e87960cddab3d11565919758b321d3729df6cd19a20cad1eefb7a84654e8321ea3bedd628459972bd3345e87ea859b150cb3253a3eceb13ab35e8cb66994335368c8cd488cd13a6099a9b878fb95a145390e1f677a1ccd1f65ddde8534842d1c9346ab433d72284b9468b333d3a56bd5c22e459a843699ef717e3049b9b81c49b2e5ef3f4ddf7090ad14748ae52e0639e4cda3a85661f6a12b59ef518231d420baa15987dd1c5bcac95c3d7221c5ea5c22ddeb756b841deb74d8b750841d1c9bc849b942cd5983fd7d4707948a5c599474dadd72eb6aca43a4b932c75afcae4b83ae4b371c275c3d4e7b853c3d9e182639ee1c2ad3d49b9bc6c4b8c133dea304cf8495131dc32baf90f1d625c5fc545f9c2c13aebe67a345fa6e5c8b3759377ab54325961cd5a4c4ad2fd721cdea3d439ab5c27585c94e3bd6e793a498afd375394898ae460bd4eb05692acb70b244f8e92ccd51437794e599cc6aa6e1222a4bb2c4552146b1ca9a862423ca6daac17a8b34549c95b3111aa1b0460a2ad55c85989fa6a2a98a54304f3217092175cdc47cb37584695b29485c22731f0f3217ac3e8eed))))))
(br 113
(br 127
(k 9 13 0x485294749e84ab24f64f8c146a1c64a5c988c125e5a10f2d4685ecb46697b354f88299aa78ed0c27cf93dd2911a4f8eb2343486946cfe0b35ad8f919b1d1928ec6432c8d9a8cd8ec3d05a1c5c404a693d3367f637d8cd17a37a6a1827b0bb3252af91dd9c9aa52b29f33f27a2f6326489ea1c2f67b0f469f317ad864a544697a1b592325f23ae3b3d2523ae3acda1c9c578bd274f7288649ecf9548aad5c46d0c98901aadecc64f4cd29a2a4b764a0b211217d835d1b6d3365a2ecc982ca4aa94308d68c060b1d9f88f16b1d27a4f52af92a23a4cd8e860ba51b0f2c27ccb447a3a34423a4897ea2bd46c162e4142550ebb25a82b349a9f22548329dd62429ca230544af40aa439c49ba1b253f330b5948b53066a888b5222a6a559219b1112a66b246689d2b58224274a247da5ac15e844af4ad334a68a94ba559269b2850d19b2b2415e48c657a2a44ac65934d10a4ac449892f354f89fca51116a2557665d3434af45695e4d5d27bb051a19b550c92f4c17b99b198e856aecbd324969e44267aaa89729cd77d89735e5a953ddf32b)
(br 139
(k 9 15 0x4148d1eeef1058cccc8c9e282d0c648f13dcef5e89cbbdaa11a3fd0d1982d8c6497a6a8bd4ce0a5f1926ac2422a956493d4648cbdc3dc9559a2af15e9252f4951455f9457bbc5f21df0f6ac9c3dcf15e8bd25592404f76a8d52543c93a7bbc5f21de4fab4953e4325eed584a1c569822b67ccb47ccce0a21c4c9423e522bf25ab71ee2457e43cbb43b05aaf50712545691d3884fcc55293c059225cf510e93a1f016a847a5c406864b535ad9354e501b1ace0acd0b52253f455927a85696a4fd2ac978a0a2b4950715693a4acb45697e5452af1415f2d705692abb3045192af17c850c649692b670a15b88523491285833d335aa21c56a8c9509f2ecadad8ad2249515a87a9bbc60a630f13528aad51935749390d238d144fcd52af15e854ea216f519fc945e9065bcb4388955d89f2357b3519a28443a0c43a5576224835ecce0aeb)
(k 9 14 0x848a166c3cf521eeb050afcad244c993851d82eb87bbc4fe5af70872ce122cdea267477585e9667129e4efb091778ef8c85f982f53be1e16a8fbc48fa4eef1aa6689d2b43892780ad5aef764c7433592224c15e898cb5aa35c669af4f0d75e9ab5f1ae2fdd617a2a5ab310d51ed7aeb66d1df6098cce8ecd0554c57ad79586ad7c1ae7b5e9935b2cc5e9aa4a8bd968bd78d4c6a8af246a6ef0bd356be2f45e92b2d0955ebc6a6eb9391917af13ae3f1127a35ebe0bd8ebc4989af2d7b8254bfafb5c579ae142b71c44ab5e5af79588717eb3bac255aef71de4a864a1c95ac898a8a9115aeb5f84a90a9109564b5deef11ae29c952fcd77884a9aa916489cd6c29c955ebc480afdd62f4bf204244aa8495f59101202ad5fcd448879254a36bb25f75f939093d4d70954d9092fd6e439ae24e579371d26a928c94ab5de20bb2dd5e43c24438875bbd4255e2564e268b5e5b538fbe45392e3d42fcbd949110f248d464aeba385b95e4dc74f513f4bb35ee26ccd3d490a3a4b9252ecbd43bacd71364b59a4b5217a8b3af4bf25c469369aa9dd7478784dcccf535c59d1c7a99a57865abccd4b8f94389fd440e2b33e6a21ec839fa5b356bd4e3f05)))
(br 125
(br 127
(k 9 15 0x4b44f5053365b3729a14e4abe67a14ef966cac12a6497af927e7a82c9c9487c99f110eb82ca66e33c539cf3d0a77cb36565342357627d966497a254c92f5f33d0f644c1453a2a29df2cd93a0c15acd2f4c19393745901284ad32ee6931527087cc447592e358ff29b18639ac5c8f9569fcbb0cb9a85fa3dcc5862a2e69a7cd8e4ea325a232a8c9e9a4666a1f215af994c9d463444693e7cb2c2d439a554e2d41cd4e9593b244a8874187120da22be730e68353af67a25b652333539cf9669394fc449d623429cc639a7d832782d0c5692e2b58e25d153e5ae44446a221eaf914e4fdae8d9a9c2bb131405114ab2413e46d36a2385f235e22bd9e94f19246d7c6b95a2d4f653d554ad3f1eac746ca429cb92b4aa5dd4f1ae63d7d36255c225c609732731d1b4d908608c12f4c72f8bb13ec12f4c7a8a9c3053e63a844f97a21c792225531c8098ec146b460a385351ae908b93249fb5e236524e5398e7b0712b49fa9cd79abe59b33)
(br 115
(k 8 13 0x254cd0cd384eb90c1454475ab64b35048b85664d972415214e5a22e4e156ca4579c23459a0cd4d9a33133c892427bacd731112a5f9ee354b53987bcd55e4847bcc49fa63110b1b3e5a5fcd5722f49527e3e4e659afc88c85c22041154e6bf633184b59e7bd8d061ef31122355424ac54f939cd417363419313e4e71166cac177598288720b379aa8e19a9ecd4709d747075a54cd569363354e3349f9d7115cd4cc64447b89b256a76692b5fcd414ecd888bd246b2a1cdc668b9678b929cbf0ea4fd0dd74739905334bf2442fccd7cab45f8bea3aed271b0bb31c48a02bf17a66922d12cc449d624567478285ab44bf143318859fae45095a344ad2fd22c7126b394856d6c4f4ae3e55e2b4d127ebf49dcc7c8f618ea112abf2e4e631ccd17a6399aad19ad12e506334ad2fcb931d8c498bd7bace6b27)
(br 124
(k 8 12 0xcd19a732cd4f1b079334e6564cd2fdaf2b1113c96632c849aec92cd2a2b49cca5155191b0b38dc459b37064cf54e18264cf49cb35061fca7254bf14ecd5984ab5c3f8d638ab431d5a6f2046a8fec951c9c8893507993b25119e8c7151569a264c9c2a592d75191549c4d88368996c7256d729c2d4a735d371166ccc3d4759c33f5387a9c2799b870936a71d67a8b370cdd2a1ea405c337828b325c5995ac7222144613843861e2b67e719aa9d9acf21e8290f197334a92b43d9a24c5d9270f0f58aa0a214712b44d9528f668f5386cf334386689b09b66a4e373f0734a5c2849ea4ac8dce470cd59b0f5385dcac66ccdae22a96dad1125a759c2545ea29c9695ecf25a446a257ac8cb222bd3267a952669c8f535e5296c1484a66546728a89333c569bc9a9c25796b366f53)
(br 130
(k 8 14 0x31c7abdc44a7e4b831b854e3d5ef530c14d8855f9254659a2a4a134467983197a8112bf306a32527e29d831970d1c4649b3ad4e6b8f731cd7a78eb19e2f5d64d4e1b19cc931c2679d7430ea4f875cd52270acc75a8635ca73992638566991c2888e1928d73d4e1968cd1ea9f9c9b43ad9a544eb0c7a8b05ea225c333a3c6c2cd9a305ea3048dacdc22cc5994ec12f5d61c3334e475ca44b9d659888a7d82112d75ecb425cb3669d630460912c9708c17ac86a634420d4eeb136cd1a25093990bd4538a74fa0212b2164b859f37182344a79f98e10691598eb224a8b043a88f48a02b34282557e53b1c48accf61a27585f6098c41cfc60b1d1a30451cfc5f94ec70eab36a8105ae7a9ec539925ea245094e29ca17a86aa9dc2c10f553bac2f52270acd3f27)
(br 136
(k 9 14 0x98bdc49aa6245666b98f4f14e499673f1c2669d617ad7384cd18275d4ce617ee1335263dceb12ae10bd3d8ae1d5aacd59d1c3358e6b853ace7e17eb935c3549559b841cd1b59b368f2b13d334668c93341c525299614f4c6bd9fb5d67172668892f5aef7a98709d666a9c5c99af719ac70e19f8b510abd449d6d70cd538cd04f1cc634dae5ee3358ed5af86aafc67a8a2fc4b5aaf798ae44a8974c57ad708d5fbac448679d7674a875a54bd18275a345eb557ee11d633cd2106d110a4392eb90eb41a9c26e62c91925cb3cf623295262bf09b3c89b96898dc498db632b96ab368f33172669ae2e4d746821512d70c1226a6af4f813f9aa54da2d512d72a6cd6489d26abd1828512b5c88d27d7a2259295166cd7087ba745c9c2325369518e2bb34136955c89570a7d9e29eb90b35e8a35c982e114f5c86392e42d8d4f598b34db35ab37)
(k 9 16 0x1434fc5c8651b55aeb19ab321e8d92746e7b47056acd9a2b49bb252acf05eab5d649d662ccb93243aece2b67abd0ad75966bf15acda391915a64841d1cc935cad5ecf4998eb2ce4ebf12e2b5d624493ab566cdbb9a4958a319ab393a66679ec32c43ab456af67a1969d2f4ad519331b493bacb30ad75d1c4ce322be562b3378db3d2a9f133538bf13ea393893afcda24eb97588dcdd275981273f5f9b40e645ab57a5cbac970398e2ad66ace8e1e44b966953359ed52b2544a8c3ca8cce4a24cbb19a9ed1c4a97e3db5e3628e53acc29caf4a99acf95d4c2f5d62b5823d966182195929d1ae388bf2cccabd0bf24d822fd66adb28999ec5fbacc14682cd7a56afc4cd75429ea8da38870ad429eb210bd998c187afea61ea70cdd0f1c25a85a92b4695b377ac8411b2b5c859cadeaf7678b92b456c9c569422f48b538f5385673d12e50927152779168c95b475ca8ca3870d1e1e384c799899ae64ebf0c1938bf2b6127a89733c95dac958972f667475cbddab29))))))
(br 117
(br 143
(k 8 12 0x14e5c9665fbc487a5a788bf468bd10a56afccd8eb842357228c9f8c76350d7e59bb47a84a91160a0c5ca8dde2543f906a70f29759b544fd0611a4aa0e8e50ca305ccd5114aa0cae05698d729b4b81d2d18eccca19cc40a0d4ecf15a8e9ae1d2c10956aae4a5a5a78af5063546a878ab57aef35c7a8952f55a2f5ae3d5195c8969e2bd74a0ec61114a9d2830f94769678aa4236a278cd48e8b9769ab1999817aef7c88f1fc972e5ab4b1aa5ea547cb356717066ae4222953357218c2bcfd7f634185ca3c2a4958892927f35b1afd462fc5cca45fcd4948bf21c78a02839acfe861ab590ad4bd8c4792f4b17b21070a5d7a9504ad0d0626aad47afd66e7)
(br 139
(k 9 13 0x20ac1182e916a66b44769aab90bd748469f2b50a39a91abd6883d5d28d2969eb54e75ca0c27a51896d6d3d4aaedf212a9ed4c830398de57d1c7f5ca8daa1762450f2f83cd1cbb298b0d1d3d41a5420d820f32d78ab57aef0a92b478a542329f51856bc52ab976854887568f11074b4aaec49b35f23360a4b5054cc0e256be4be20a8929a4c8e842be526416b63bc74a0a8db1a66835eb5c2f65a7891d27e0a2dc9caa3059b8224850b639a5449696794faf4a588b1e52ad5778e90b766be45e89160c142a6a5be59a5e96ed71297493d3cbbd2654c5ed2ce9092d2d7a6a9357499a2a2891233d82cdcfe25af90893792e3faf43792e478ad2e4fed51f221e43ebeef5e9812e4f56acf4545114f5aa1c42995aa590f9e9e2ef5ea541e2690f19aa7d7ae91421354fba44f90a91608b727b2713f355ec14508f54660a1fc6895b375153d7cb36b6b3)
(br 141
(k 8 12 0x43d05a99cca38c1335223e55a9309994d4e2673f4dcdc99afc93a8e12ab97685ed4e0ad713f2f52617f1d17e3a8bf5bc445e97ef9a9bbc4f83e4ed4154f532a6e71052fd17472984153e3449f73a9c93a8e51d16bf0bd2bebf7cbbce60b97396e9b1ce8f31d0c82882a9aaa8a72467b378e853bc5051af0f19a35e0b27a98809db1d3e466c9c66adc76a220e2cd7ca9ebe4444766e78b849b8f19e9373c642ed13e1d5aa2dc3ca9e864f66e23abd10238922cd6bc168eb3)
(br 147
(k 9 15 0x6097aad13f7f9ceb90a3335f2738cd7fb44808cd14d7c9e5a24a4ed266ff5c90560860bb4769fead01e56a66a05f22d4cd7fb4427c8d4a5feb9a1a3c8e83994ea63053f0aad45399aa2220b35444ff4fccc3b4f97a9e20dac182d4eb6414ff474438e7531fe438ff41cfc2b4d187a3282a7e86a714739d4699a8628c630ad404739dab90da955d9113b46093b054de6659d4e5310e3f892af4954b4c13987f12abb31d0ea6bf0f93b546498ed0bd4fc14f9ad85ea7c4fa7666125254b95fbb415a79255765e8a76697ef919a51d7e5ec16a6d704a95abd304a1afdc2146b9305aa15a4acb4e103c9b5aab9111475124755abd30428e731fc8770843a9df2bfa9bbc2fcf15e81fd7ead2544f95a8e8ad78af4cd70888a3a793d5aa57c2b8fe23b37404d749d2c952fccd7c8bd13e479e4952fdce35d1d112d523a2f53e255ab4707f4889f35d7a3d54f5317e5eb9e0ab3)
(k 9 13 0x96a0a25d1e4154f430c1568cd6888d39d7225499ae4d14d85308299a6d459053a4cd8ed0d335385694e3e5a2cd0ad5393526b3d235a2bd27e53919484e929d1a3352173ae5073717e16f053b482b9d662c6e177822d067f8830832bc968f639b96735d371f2ef24c3e4d594a3a4dced4749b9ded5a392973ace963bc24a94d6d4e5f85a66a94b85df4719a4d97e1eb21768952fc4cb35f21b424daf2d17f21828d70dab33bc2e4f2828f966a6cd114ebf948d723cbf11e5f8b73854e5317e60a6c3f92130526112b753ace3b37a9884c842fc5fade5af926296bfc5997e182813fcb74d8e91ceb319e5b9ce9b2fe4a2cc59bd4a3afe430512a3c4e13e57e2e48f3bcb34b88f15aef131a3afd0e3544e6a7251aa7fc654e3443c9364793d41ae4b373cd47791e51d7e28eb34b8a995122cefa3afc9b28eb35b9ce0f266a0c68a42669cc5aa0a66a3c7783cd1cff4585ec24a89e4e6354bd335665b53c76870f)))))
(br 141
(br 89
(k 9 15 0x9398ef528e255474fbc42e448972ef172f15e8256a24f662f56ac5c23c4a9cd9a5c9222e49b3353e12a5ea445c9c29f7789517270a7de22e4cd3845cb560311063d1d174a94745dd216f0f19f373987322e5f7a895057a3ab4a3a7dc23a42d4f18ba541cd3ef75c8909aab731cf74dbb46093254c95344bd7885bbc490a7249cb74c9d49aa72938a7a9a448b8cb29e4e9f7a95349c3886d4889b8089b4fbdd9a1db47095274cd2468e9f405c3050f7af84d5ee35d7d7e4d44aaf49a92abf789392660a2dc5bafc4dd9ef74d91722e952fe1249c9522e93afc8ba4f057a8bd0cf9ba542dcafcdd5abf13e80c15c229ecf091539357bd4ca1c5c54d4f96a6e5724e9b8915b87119e93ce5020e64dcb4399373788911136853549bab4569c66b5f66be43c505a7882be4ed9b94353c4e901669da1530174cdd9e21e78d3c3c505a7a9c5f99a82c9ea617e5ebbced12274c0477891788bf398809de9333d36b719a489013bd36c717e66c9c3d6427484289138be59aa7af83557e669d282c045c8f55f99a1227ad0e0b511de769ea82cf62e49d051ea42a6a82d4c93d2c77d7c78a0b4f0a2a15350511e465679da9bafcddee1d2ed076a6e6ef72426a9c2f526e748a7286cb7ac1421572708ad2f45ba1522f1a3c74ad896a3227ddebd889530bf4abc4a3bd5c221e78d4caa96a788f1464a254d1c3c52a27dd3177693d4749e838a7eb7170de9e8bf334bdb292d27b773d8bd3353e49d3d8ed1ca386f8f831a7c7a9be4e3445f9a2990955fa042557e9119a689c66a70d4e0ad7)
(br 73
(k 9 14 0xe11d27cb343062ef50cd7c9177a8739f2cd68d0c7398e10568adcf711d74b1e9e16ef50cd7c9ced11cf3f1eac79ba6c488f739cf9668d5414f922cc77a9054746893c7ccfc7cb1d361eb4754c639ac829da5ac66a0b537ca6e9e3e4829f2f5ad8f123ae73b48e99b0520a475533459af9a1a9c9b9e214e4ab24f11316ac062212270cfc54deac18290129c14339a256e8b053b05eac705f5b94f3f8e90150c3f9374045f5bc747aa362e4748e91d26f5936c147bcc5157382748d4dcdc13b1d2b66e334bb4748eab67ee727e5466e25515a1c5c9388d3849b4a837c9e021c25326e9e29c7093695a1d4df2bf111af867cde3a23a475db5f20a709378ed1cc61ea8ec1460bb58e18305384709ea3060a2550576c9c67bdea608f3895353234648913a58267c762e3dd530f5548f50becd21e87177cb2c2f4bb3266210f43d4dc20956491a4c5ab5f0b744d4e222b46a95abf14e57d535f93731087a9c5fadcf7a98bf17e6b16a64a6ebe898e864d4d1d0916488d4757a890ad2fd7b158b88923c710da8bab443a4e3d4af8ba542dc43c9ea68bafc4c52da9bddf2ef)
(br 153
(k 8 14 0x4f9ab3111a6a93eb92bea984fa6d9ecd112d788811ecf549471aacf4dcde3af70b516ad7888bf32c5bae45b9ee9b0b564b5e3a32c2252ad70d74aafdc2f11365fa2e18e6bafc5fc75c2f511d3d42a4f1465eeb9478095a1a6f4763bd42a2d57bae536474c713e63d0c46c5d9611b4754c54c4d8a74744aa5176bbb44ddd25f846b3d96286a72a257afccb0c92dcf73a69e9ba6e3a669c22fca70a75da2432c9b638a74f89b32ca7a9a2ec17ac144d9311371d6582dc5aa6da265c74e114e8bbd60a2a67a8c72dda29b2be12a9b64a6a5ba9c26c889cebe1bc8f21d05a9b2d9af9)
(br 161
(k 9 13 0x53c147498e3354f3511e3b4cd26d4f1d091829050f9a7a2c9b53860c149a90229d1f64be50f531e213670bd467bc63a3a4f582860867a54875ca3ddb4708f8e84391eb97688933e0a26c47b349295abf7cb9c2bd761e347438872edde09540be46692b053b45c9eaa91ea3c49ebb5728d17a64bbd1f171171c2ad22eb97794711a42b3c7c9727f658335f282c9c33dda344f582d1c33d2a3d60a66c5c6689512aed5cb9d1e28eed3e49e9d23460b1d1f282c9c1ceb53563a2be793a5dab909a9e5f2cd538e714e738c1182f5a3bb43c4ed53874b068e67c744487ad1d82384cd1931d67c1439ca74a8a739cb7828b729d9af94d98c43887789de4c5ce172a70c6cb26e738a739e7a39dd335768ef0edaf95f5ba6e73cc47a9d2c108b78b3e3a17a894553d3a464b2c455e2bf8b85f91d53d3427dea29ea68bb041a28d255963354ecf82856bbca732c3d57626d9221ca765a544d91d5391765c142dd36658c91a2b74d54ecd24e06a4d55aa7af8c956440d462e738d512247d3a47491468d48b8ef29ebead5bafdf273)
(k 9 14 0xcd23a15b377cafc3b4254cd95be596a71313049bbe5def7136658f91e33553b3c5c8cd137591732b5387ccad7ee726e4dd963b4e72fc70a0a5650576b5d1629c8ab5d3f470d539c56a6ef93f92b1f3374689f0bd8aa9a8d6b94577c5c9e8c97b9d22aabd1eec92ed2a3dc7ca1c7bae4709aa888bd3262e2ecf77ca54a64142b44d59270a55e3311928e8c92de22255c2242b7768e182a25ae1e247e0b270873ddf2ef26a889f226a93c16b2415ab5b192888f1768cd7c9cf2b538a6a2b3d4c53512a49d35469c24f5354c4256623de6af97794c17a8ea23274d44ab85e2404a71c2957ccad7e1dec9444ac9aaed17e3259af929e8fc149099a3e57eb7064c04bfa6a62d70f9959153e63ee74d8709da989b4648a73460ac10e911b05689173852acf14e8b91d4c4cd7bbe596203470f9669d27ba3c12b3539ce628e7925457df2cd4d8953dccd93a9c7a9c23e59a39d723dcf9578732aa78a0b27538b919ab717266a9d371f0c93dd1e255171f2a715e5cbdca61316492a74a9d36ef1059f8b51e31117a4ab8453972acbb4a6c14f60b564c7478c447a92ae121eed1925ec1512d71ee19ae13b62a1da82a9c82bdd8214ef115e70c145cbdd9e19af77cb2cc753)))))
(br 149
(k 9 15 0xbf1f31d0f95fb849f99eb90e12e59e738b93842e52a5f85fa45f3270f5425da7087aa12952fdf2731da4f4bf255f2d7a9c3c4a8f93452212a737a95e1ce6a9db3d0ed3551e955c84abb46092ad53e439a448a982739aab91aa354957cabd7e474789db5317e1cd2af96bc5c3e45b94e73cf498a9a9fc8431d1a3d5177c9ce9523a0bf3f73ba5060f93c95e60d2c8b9d23c9830f0f9569d25c9af2d99bfc2626099f35709093849aab2f52fc26284a5d3639a54cd19a99b5df21ea54a322e49b8eb3c2fe6635c60cdc6bbc6a667bb4418953199a424cd398b52555e33485234952b4214e24aaa5ae2bd9ef97b87b8811028d57bd416aaf7bb24465064748d399aeed19a2a4aca355e334956bbe62e1eec112a35ca7669eef923a3ddf21eef9a5874b3d2731c67854cddf2f7b1a0c29d2a60846906953a59e12aa77cd0dfecb1f217e918e9211aa79222955c89d202d51519a9357ca55c209b0f13f4f2b99ab9c6b9ea84bb43556e9a9093d484ade7a26c67c24f535eb226aa739d5333d2a5f85bd4c4089b2156e29e6b5f66be61e1ce52df327119769f20d6f93b44f5f2952fc465dae939c245e8fd6a8fd3b67a1cf111e2bd3b47eb552a3b51d74ae4ac9aa4b4275f26a9e67a3e450b552a232ed74bd413ebd0b9429114a942d57e821542d57a8710e71110ab707fa988f1c485afa3a817cb3415c9f5e89f76832e7a792fc42b34444817e952957cb5e2e2e52d2329f3c45cc749493526a4dc645c936f18eb3c35cb908e9c573515a8a8ad50916ad74766e136b935de245d4733c4fa3ab98cbb44b4f10568e2cd9a8d77695cb7a9896b359e244cd8bbe42dcad8e92516e7112b275e92913a67c753616aed0b74890abd5cb9deeb3)
(k 9 14 0xed27a56b8443be4244c9182ad475c21834776c9c2b99e19e6326d3e3bcf532474b3e3a334e124251e3af5828f557df30f11911d39c3dea2bc568974ac24fd648a891d27d8287bd60a4c47a95f150c182c9c325194fa3b097684c61ef51514095149b34668c943ce63250f097cc5c93a524692925243cb5f2183278e8cf0ad25447b291a8ec9c9389512aadb291a1a256b063a7ca9cc64c43e4c18e93128ccd8acdc7aa2a10b0560c9d3e3351d095335c246a3a335f30f638c722a60a7c17caf678e9415828d0e924d8267c743366e16b29a58953353d87be62eff0e13e50e5b83e5ea874787ac143d60a708e13d5f2791f2384d57ab054e414a8bb41ed31a8a5ae13057e1533c92d4abe5ae0bd68a44af1dab91aa7c89582bd45c8d5414f97ac7c578ed5c915305eabf17a769153d47aa55f2d78b88d2dce10e928d6c12af90f9a89e61e0715e95a545354abe65ad77f85697e254bf788c112a5fcd5eae119a70897304cf7ac14828e13d4d74a92d66be425592474cd3d60a4f5f223a475927b1928eb3c989ae2a63af927bdc5c91d7b87b9d34743d1d7a848c9c5ac74fd649451d31d33440881679a243d1d27d82f58294b4143d60a8ca7c2063238c7408167d45ea6ba35da1228d28acd0f74895f1d35c415823451a3345f35c6babd52f57cc5d9733)))))))))
(br 91
(br 117
(br 95
(br 133
(k 7 10 0x133091404a13d96751c9c549c64cd364952d51896a8c9b778b9132ef136a31721e55592d0d17471c64c48cd552228681a6c5ea8c45a0a1ec8b5ec4c28c9b3a8a35e89b4cbbe3a1322f57223a555da7789a2d5a5547ca1d4d2aa28e5a991525862671c16033f)
(k 9 17 0x12b12d306a70f18a5683da44a1a8f0f116ad77c8c9292e45925215224c92514e2125951a157a24448acca1a36958a73be4689a2d5a24a1e54f230f30110a244993293d1334d3cbbd8b1d08d0d325488a7494ef24a77902631e277a663a2a72711aa9cb449eab5f8091b49c31ccc5ca032b13f77c8c98aaa80a569989b2ccf3530e38d9e21cddf473a93323b3f0ea1d53b016692b4cd3f1228da26f128e06b91cfc9ec6e3aef5e913039d1dde7535c22499a9abf015ac442f53a3d91d172d751929056b84991175f78c762627eafc760650c4c8ad70a53531259b86324a8ba19674787bb41af3f29e464fe2640489a466624e4a66e26e6622d2746e8e9106b116819fe6ed72869bc3c4fe261de67014691326f1b0c63dccc49e8638c81a9e7e0a2c4d16518c146d667f08b89a9e6e26e676b0a8a428b18e1e38cb38dd1c0a7409c248a8e7e1462ca04c13849ba2653a4517238ec14125a99fc4e89151a034709d9b8f1a1946a712578b8e4e23aef4acaa917470a79392ba3d4cb5aa6137494feada3acc3bc9fc06be256731227ba3b8e361fd1b09b1ced743070cdc709332d11577ca68e3d515404fe2567353d4e1e1cc6089d1430f7788ed1460c1460ad54e5907360839b8dde22c4e99a73539052f64a9109d92b5c17a7918ce60a69138516ad91be4949259f9259b822d4f2927f110fe28a7353be65609d2468646e6f6f0489e29d17aa39b9fc89a0691a9e3a09bc4e3a386468b5688ea6f031059bc4c8e853ad6232b8087b09ea1a8cb30bda1c6c4895a274b522a92a44ad7cc8e8ee7))
(br 107
(k 8 15 0x474ed26ea5a2a4f4a5cc50af90a376a2212689bb449be61e42c9e946f9446468d02727144af53e4dcaf27a9f488808e3ada27391f3374c894d1c48cf5374e8c5304992c29d0c526480a765b4708ea9d7a6293b3d24a7ca3a15b4face4e38e36496068986b2ec4c93ae30d671a9e473f2029090f49d237ccdcf211324d5e14d4e20491c451225b472be2dcfdc6bd23a40d36c12023884ea043b936c14063a2724ea05ea4f53948b151b0511722f13246f956856a2a28ceaed5c92349d130f596a358af11231374b8589b16c539034dd7c264a344829a343d8e68953c8e220f71328dda1029d2069b07b4e881519361dc9b4cc740e68938d7a28c35a9d021239fb8cee8d1324dc2c718a791a7e0ab5)
(br 89
(k 9 13 0xef077c753ed508509332d2d7a15b152628566838a7daaf90d58b85e8e1568bd4f8f52b5f2224ad6ac5e5a3bced129131ba9e4a1aa72d66be42059a484f2d587a5c242751c2f90f221e413aca487c5c4ae528b89ec5d3e1fd5a44c792529387d7daaa115a1e4851da8e93d7cc3c3c93124f3d42a7c3ca4422ce242922296f93cab57af127e4f4afcfe2628eafa1e7921e97a1865274910e14493a43d1b48b143c4961fd22bd122c19b848c5c8088548c9ca5844922bd336b657c93a5a7918e870f7c9434fd272744953948b3427a793e8631ac971bd1224f3d50c9fa8ee338af53e2a425d5245d5f51d42750714b89312d430f1122257a24ea750a7dab05015e8e539e65614b48ca448c166e27454c84494d54f8c5499e456cee6aa8c22493548916289f2457b05939430ad94ebd9ea96a19e493a4a9689b1dca7a1c161e136959d462a451121e13a48a4c77939019bc144e89d22c795389e9e44e8f33749c7626e7)
(br 113
(k 8 12 0x136d53e45d9f213e7144c85a2eef6aa8427c85a2ead6aa5c3163a8884baa451ad4959174fa85ab190779e55a3bd8a2ec90b144393ead07b9fc4c4f98a56bbc244550ee875da9d1a3bca744ce95a829d77290a79ebe43be4289b55432322e62844c79afc744f977231474e54685b14858e944e2e145899de8729c9f1fe46ad5ebc48b8b516aa727e1dc3e8aa8d53a86464844caec3c8de9f1519fa6637a441e246ce31daf89faec39a7e46a75e8b0aa2889228922657e362ec39a7c9191a9c9c89fca53948853c6c53ccd234fa85aa354aba7f0b51c2862cd44e225c9b13a5940c742862e89a46bb11b9c89f9be4a28a458b05)
(br 119
(k 8 13 0x6287944d5b0b15b170931268ba8daa13675384f90e689946d596a848e91b8891d266d58b8cd1428e94b4fd5ad585c646a84e5195095956b5616233314063a14626cad96c2c4b57656c5df20ea4fc5dd2e1689a369b88ad446e227c889ab449976468bb70b162e26c3b926ad3149c9720e73956af616f1136126a16a8792868994766b863a2ec54ca6938b93d24c98a5b4329626cad9e9e44e52d24d5a25296d4d36cd7cc3c2357a709434c4789826acf61e2d4794f8cd354a30f273488889aa910a2c457a6aa7c29dab0f5c8a31e291262236431d14e45c3d8a3e4e122651ce624546d55088d18c3e67a354f9aa921a68d5b091b4552114eb27903cc85aa70a2d5b23)
(br 83
(k 9 15 0x1ce4e81c144152620a4153e9328e4e13f059991ba1a56474809338ec16275f11d5a85693e9323b4393a06206b59588ebc45da3b0589d2c1aa91948469aaa1202b57f880b35f23c4205464043ca26c149ad63a23493a3689b54458e62593f1de661ac931dc8b89c741de66060a8b6b3bc76270182cdc9e82f4f33d958cd1da7c9c231532409095e9e66e26d2919a5e936790f94167a1de524e53d4a6a75b498ff253534ae061c35311d3ba6ca99213a505468ed4151d17a6294cf28b0cd3a5fe10a792d4cd7c819ae1629e63a27d1d829ce861375318ae13b4d5252afc141dc46a2e6e234b51e6a622ebf1d89c3c1d2813c86b468cd41482a2ca34887922c1f455469ad5a164912b42b4f2749dc82a7c1dd22a318a828912b5e227c6aa446aab51a8b27e414d5234ee2d5d2bba186b11d518f75323a568469ac7b5dcfc8e9464fd5710d767715a4f61e8b8982c9ec56a268b1fe7a89fabf21849ac3e4d5384f6398e13e4d535a84b51c25e929264bd0f6e1629e6572325624a0e72b2b4f142af4519131232984b55720ca203433ba644fe46a18a1a261ec8b9596466a4607291374fc358f639cacf24ac7fd0d233b92344d16e113a45af4a1a0622c3c9173d89c158ae7)
(k 9 16 0x2028d202b539c1cecd4e88d2d4e74cb14222276530322e730f57489f2b4d7234689d73ae44a6665d88d1da6aa53213a4e6a108d0bb8591a77828bb21e3d8469dd770512b8ba52ed0af94b55ea14273cad01048bc488a4643e5245a355217a94a228d4e8e121f2950848b9cf1519dd7242d1714612e9bc14e749c75011422f5e291aec2363a95a025d9051cf2b05982c7482c0516414f15e9ad8a05ebc62e9309739e163c63a2848d1377893746a2e466b1aa5a88d78a1611a3cbc4b539e3a10aa2bc4d52ee467756c4c335f218e0a2e5ce414e78189690182ccdfe1291228d409193c49ca3b0539cee5f1cf2509d8292923a94c14e292ba4789ce22d3f1de0b01020477739d5aa1d652b98588ed4c414f98098c4b5f282874c963a77878e712e3e56a2e5ce6325a2eccd738314f274aeccf87d4c57dff3303cb9e8f039585dca51121688ad488a3af1045c2e725da024e5338e90b2035f216afc767f0510b4a55f5c89cc15291171d0d75f62b9c62894d2d431de0a33c33e7a749de3b0f898773342532144dda33e3a7c857b5478a3660c743b99a4751367c3ca3877235269182bd448451d35aa125819e51376844d9e8d39cd594ae451dce39e3a4752912b475aa70cf4a3267217f84ce3a2029340dce771ea404c18e9228d82b166e9b)))))))
(br 113
(br 130
(k 8 14 0xa341b5e7e2744bbfe668982469f999299fbfc9ca6657c80a732f9fc4eb67b1ea8e91d9989fd6c4bccdfe3d51d4ce3e1aa7fccd2f2527a9ae244d18ecfe0623b3327299d6c24b5f4beb73f89a6c3d4d78b9fe0de4192f3dcfe260adbfe67512267f88d106996bcfc4f9432d0ee9fa4a89abe46bb101449f21434e94e5f2be4f68ea19cc4f8f9498f64f5674f16a62912af101a38276aaa7c065e1e2345f2a74942347b2e28999a5f01afa6e3a16180a722443dc06bf3f8994f101a6cbc4f96618c7b2ce034705b4d8919ad3e2469f1362da34ee2344fa4491a74f73f6b87ccbc2463235e433f11a1ee721cd3e0df394887b26dae5dd6c9fc4c2da462469fa457ea77ac6c4e42fa0241871404835789720cb5c05373f8e93925a25e733f899471127cce5af0b)
(br 145
(k 8 15 0x244c9193131aa274c164bfc424af35df2226d57a93f0715092117ae9418795396c9795b74846d3e42737fcac2bd1d978ad474915f8af1231d09f29d92d778839afc122bf53b55ea0916abd4578792fd231d77c6c7f90e25d1d2b49f579ae152508a9274a13a9296493eff21c9797e7493f89a44d73d87c8ff1f2d7978f1908a2bfcd774d6d253bce60ff90a5a93cc43b93e22660a649f2457b451fe355291e2bd17b135791316d233f41c2c35d1d7885788d6bcf41c4a2a0ca746884a355a877c8d57a89f15327d8a5aa64266a6a106b4f90e4194e8d29a21c7953cbc2a43ca64a1418871e54e2a2792beb73d7f84a5422656aff7481fa8d8899223488bf457922f15ed144caa27a8bd265e27ecf46a8f15e864a3a834ccfe26bb)
(k 9 16 0x1292026091b48c744bcef8dc4495856c24f58dbe49f90e4fc9fc4c80c9d2251daf0b12788a3a49c4dcfe164a44d92f1142d0913a9f89126d2f1d778bd35d097c93f4bc4ad4e2d5365096c1e4a32467e8326694a7a4fe4289a5dfe23a97a6647529898f713388c4c998f793bfeb67b09d1e4978986ac2492b5df22669f9e50927f137fcac2fca77c8398f6ef29e3a09d235f2bf848a2c46271b09eccdfe4be364451d26294bfc4c63a88bbe269bafb244d97612eef3fe163bd0b3fd7a4c4ef0d780c2c5a9136283e90753596563157625c4fd06bd1064bca6164bc99c85010b53bc4d36ff6486095e284c127f0b4a53713077a6e17314246084b966a1948a18bbd44d88926d923d53126d4242c84cad174b92b45490cfc44d12549433141bfdaa31421d3a6b89f275fe89226779fe9b1826bafc26e263fe562034785a5e2213ad713a9b1fe1ef1b4d8d5106f5948ff106f58b91b4cc85a0d0ea10afc04837f90b18cbd578f73fc7b98d294dad47f9531ff334d8af3fcf795a16971ea42daebf7ccb4849de7a87bb263a1428ea2e2a45363695a8450b065ef56a874caca39df1b0f7988f793d6e221072926d430c94bcf65dd6c53abe5353f418f711ae94bcadfe09f86da3b56624fe3aef25e50d3f2d92e0d5a6a525ecfd06ff85c644d95a2268da6d6a5e89135c8eaf62e44cbb24e18a9789d6c2cd7a13ed762c6e2224e4dbdc2d4992f63a495336bc7d171312ab1d97931475ee262915fc6df223a1074d938ad3149d0ad5f906bd98a444e53f648c99884ccc44ccfe3a9b16a44c97628835eabe16f1)))
(br 93
(br 137
(k 8 13 0xff3d407d41d4dea25eef3fd8ae12523be226a8f523a98bb43b531a9a52ffa5ad44b4a5bf58a06d76a84509c248b144696a9b77b248ba5e1fe8bd2c836087aa844be8aa1b459e3b4acbd44e6168e8a126e5ee99fc14708bd386623145e98b3f888a2a2456a1c8ea444690536a6c99a5b1527e2457b318586898a5688d6bcfc1bc384ca48a0ea6898b9151da5e9c33116a5e98a244ed385423b4e156905385373f97bc494a3a13967c76a64c48e91a35cf7291519e8d547673537f8509a21dacf569dc1deb622cc14e6ae454749dac1a9a9c3b67ad797c3c4c450d453d6291109164942c57e84c95e48af4578a32b4a170922c5105264e19e88d244999fb5de229ca30ca1f48982a644c97aad17a2860a4cad5d21a27fa351d27a22c8da2a86133615667f0518a5692d50b84549294889146b55eb23)
(k 9 14 0x9b1e2d70b54dbbc3b44cbc5ae778f939d4e1013be5e404ef9e9e5367308bbbca71f29b879ce1de539474d91c539370f39cc7431cea789b77a4c7f9ae3b4f94d8769017ca6d6a6483ca9c809d29b7383e4f274cb43a5128a8d71513ccf5f30f18a3fce153b9ce616c31d2c938f93981327939be54e3b431be5370f04ca6ce17cb9e86142ff13f53450a5b537fc842b4d17c94b44487d34a590f4b67b537f9e416b4d0bd4499f537fba5072b11d51a564b43c55ec53a44fdfe465d32b41878b14e920a7e9e23f4f1415a24751f4add28316a649ce82c94475e27388ed0e0b014d82d6629b08ed0e4274abdde1da74a0c25a9b26506b513941c15af0b0f16b84dc74d709b97946e1778d73bc6b91d385de4b4d77fc8423aef859fee92868fc15061dc831f2d729e6bc2c3ca5a608a7a0e561e4c1539aeff15e42ced3e5ae2bd2d305c2efa5882be44194ec114e77c74748959e4c153bfc539dee11f21d34f7f88920af933c74b063a4bd0570a6c4bcf2384da3fd1d25ee144846bfd820ad969828717a4c551569e5f2d787ccc7a8f5578a90709f2873a522ad0e91748d39a847aa8c3d51a0e299568e13d5426b8f8fd09162bfc3fe42f527ee9105508fd09ea85c2f1146f5629d31f418f91f23a51f82c746a9f309081245e2e10469026b27d8a2d5d2304709e4e904cb44e69f1068bad92f4f54b4fc1cd8a5d1e656ff1214a51a21df26a9c28f88d3046aa0b1bad890bfe56f5538f11c2495f2ad043a0d1aa90f1909d210c7a9e27c9ceb616ae93c482be410b3f4b5a23e53f54bd506990a9468f1628ff5aa8c7a89fc14e1788832d48d7f93f1064caf4564f2ad1229fa128d7ca9daf23))
(br 89
(br 141
(k 8 13 0x3544c50a6a92d4c59af90bd4f9522f44f9ae809ed3a35c9f3e4ada26f54c90116c48a024fb351d19a1aa9f405c22a3432b3378ebe4f3050f57084e47b4893ef582905202415229d1153d65e7bab5f227d052127aa270f1c25c9365691387b3dda44c97a2e76ae41722e4eb2faf93d8ba0a89bd42b552404fe3cb85aaa10a3aa70188a0a4163a23b137a849936d52028eb8426e022aa9348c45de1cc2759b0119a2f492944994153a9107f1de9e274913989d2449913a48a4e4ead7cafc1dab909d8ea6e1e13ab926d3e26c6297ae156870b14889317ca3af744c1c57a27d8b0520a889f24949b1263fa163abf488ad1c282a75aef1)
(br 149
(k 8 14 0xf72521828bbd5aa769097c8cf3541ccd5849362b49927416d0aa76b88fa449f27467a6d9af93cc3c3c909474f574887be59a358ed1f32d7b8ed3e4f7a78f74d84b5fb113b62697054c7b22698cbceb111524cb844db55fa09d22699609c355465da4554535d271af2d0914063f0f7c91d232ed0cd26e5af97bafc948bf25e89bd5c21449b15b09384f57c91943c84a26424f544e1ec11c226e26bf768979dab9384908d6f510a3cc4daaa10d5809ee2d22f496f71f2475ef270ae539ef1348894bdc359ef131011d44cb15ef1d4d896b14750f762c741370362ca4ed12e29e973cb5448816c6b42bdd2e14b3ca453abd5c896c4cf927a47d7e97bf453c0dc2e7)
(br 129
(k 8 15 0xb90bf76a22ef0ed84cdc708708f582a44ad979ce1cf4347e3a5f20ad713f35d1382939738a102c2aaa4cea48ca44f4f31d7390f4fd1f82c4c2760ad7a59ec9791d8c9ce35c4e65f13828ed41488bbc7699a5ccdc6aa223b4f743e3a828e124a9881deee6594a45cf1320ad7a5a2c534755f8ad94a3a26e97afe2235489c3c2663abf76919709373dc44d267bcbc94a6f47828416861ee26f70ee274be13a5fa189d13a5f89a4dce9b)
(k 9 14 0xcd3d439e4e9f09d7099aad1e2d71064f8e7489051aab90911ce0af50f24eb361e20a78a75ae7b0cd43d063345eae53e1f2832525e9c2829ed223d43d896b86aa830f6911ea20c7f70ab51d2f835a9eb929c414d516e1e1adcf5b938e110a7aa4af907b3c5224c86b4ec15af4b105878a718a5ea645e8b94e932750ae3850553a44514e1778f93d4e1adab4e68b222919237889748c6ba73059790515b2d6a882ce44ec0470ab5ce25291b546a9cf391da6a87bca5cead35c738c1828bd2b46ba75e31da583f8f210f32aa52639cf127f0548887bb4608f2d5509052729eb9d3b7b17e7887bc75ce4b5454e60a0bd88bc4a2a729fc149cb9eb6a3050c3daa244d7709391e291888931ce9d1da6aa84509ce91948f70915ebc63a4e478c750f0f14eb5c49a3e91122e782d2cf61cf013b418b2d80b84488a139d5a296ed87ca4488bf0ea6a98ae780c444bc4eb9c73a5e919c80de4b9235b9ccbe0209dadb9d2f87c14608f27b81234b1d49962bddce8795130448983398289d2b5e31d4d81d50188897ab50170cb476c3c6a9c2889ea2a5da1fa7a9da7d1da771c2889117e9ea769952613132c75eebf1c27689135e22384bd8ebc42655a2526a9daad2f4fa2b4c52f4ed4890170b9c928bd8e92f35e5a50c9ecbe1e25c831e33745d2f0bd3e922e79cc151713))))
(br 129
(br 77
(br 96
(k 7 13 0xd5132469264fbb46a9da4a477c447fa6220deaed3543b4c6949331da5ad446a168ea2270851dc2ef6ac6494854d2f3cb14f5709132e443bd44bdea4a5fee976c3c3d47bc75aa4ac979eb0f15f319331d76852def1d85afc42dda1ed0b2348991142e4a9d10b98a26b5355dec92264a4649af6d07b94a45fe27ebf8e8c57089bd7d472731d2429ccbdeb05)
(br 138
(k 6 9 0xf66a90f3265ee10354f2c570884cdd1314f2b94b9c4dea6738e743cc9978d5324b9a3bb499897c3e8628c54d4e499e66e89bfc6b8d764a3214766cadcf0b)
(k 9 17 0x13723a74cac3bdc22b63a3fea3331294adfe4163b0b082cce3a51c56d0e529785a9ab2995bdc7f8f5354c58c8c587899a1677c757e3544e8f2c51ae8eb460a4843be3a46daf112228eb456a17e354f31d3fd924ac7acdc9b8ef70a3b3309d1e5c28e85fbb4d5326131f0d15a91d8c8914760af71de7fc2d2e51c27592ef21e3456a4251b6493382c7c748e13fcf27bcacf74d23a6a8e98890b0f53bd2268c7477c44e10795c87977b563214689b14d706f4ebbd9244c41b5e0a3a4144d548b348594e79738859fec90e780a16465fed51de6a96a244818c99217e63265cf1d1aa62895aab1335c77c757e17f1d7386aa2c4ebbd924742fb456b111aa28a9d31592315cee12266b8cd15f8da3ef517f1d23e8eb5ea24dcf535dc244cd7888d7475a3054484adfe8e8b93bdc33311d889aa73a0af723a82c7c4adfe2fc813bd058ec2d2e256234b56b8ff8582659b2b73ca44657e0ea4cb9da31d129388e748b5438894bd4e911f7a9fe8991f6bd85223d54251c2d49994c7474b5da30518a6aa3a8292b44ccd474d75a8794ad1d2568eb35cf11232829cee136cfc8796a43e5e43cf61ef192d63a2d5321325cc7477ad43bcea1de7594c66164dc668bf4e98b192d62223abf7692f27c4adff1910a4593a334c53cc3dc23144c95328f114750b4e92f4750b5abbc3a94b4e91b5a97eed648c5143629435ac7462b24ed147768a3b34bf3de220ad2e4f3438e9d417e916296a768c56487ba17431692e5ee2e68f2b0855096a2d57e28f3744d8a1e4a15cd2ceb290d1315ee53aa60c96697d2640616990cd077429327962b85cf31)))
(k 9 15 0xc117c68bfc345fe7a94398919344f560a9c354eda186ac24f594a228eafc11aff385059f982d709fa0dae4750521e314d173cbc8ea5220ac1748f5629a26bd2e267b064cbdde1cea723abfa18414ef5f20b3714e68b9c6a93f57e228295f8eafe271b05f9f93f0f741898bdcbf436685fb345f99b19778a8982836bc2c779ae4bd230692351d539273f2f8bf20d094b90910541bd435632ef08fc14649c282d2e7e91b5c82829dcf3120a8ecfe97133d85ca0c336468cbbc54555b3a5e33448c767e47531a1afe16a3046ae5fe1525c8f756bfc7a8e67fcdd061114152953506ff20a22b0f325057fd0c5142e4f239d9a850cf46bd5ff2b53866a0c29d92326167310f5c95a1c2ad64a1dde52d371da828ef2aab985860bb50b8ed0c6a9da3de3a0c1a1a4cf74e88ed0d2b539cc0d5446aa64cbd2342dde42ee6182ed41456c2e86875f8609dc8317a106c1769c2a715a4c48e94ec17684f52bafd2e22bf0bf2b429dc2c5988bf17a70a9e2ae70ee7b84c5dee16286509e304c67d18277262f75f848b042f513452532531494aa71553b243057e11d48b054f058992b21683041d2d2b7fc3cbf23a28f2b88898d1e164dc9fd55157fb249b89ed2d474dd8251c89a4c46906a79fc15ae8b))
(br 133
(br 77
(k 9 16 0xe73c4e91de3be5a73b343be723bc8b1170513e1d49945cc47790e4c4f94ca0b2da383365a5353190d1c67a9a29a752668ef71d26693267a9b57959454e490cfca2a72989314ca52e71ae77a3f4b23a9c91d98bc45a92e223313c82e4b53a933315f84cbbc4cbe59b2da9a0c20a77b5e8e1056b9df479c888d1e621e3313046bbe43bd7e9916a7897f4d19a6bc165e20d4b1219fb9c3be6209eef9fafea6931e2828b56887c9e2810eee920a7b9e2c52f87c9d24a5cecd3fc3c4c962cc6b62d4c9414326628eafce79293119a8122c829057b9e2c523a66ba4829f23c45abe6621ef297f90520a67bc63ad14190520a988ad4c63af126274844c760ae78087518a3a90673bfc78c744c65a0919ca426d4c52973b546aa2a5f9ce1d51578bb573430755ca628e894cfc39e7f53a7841a025ca0480a0a8e9194169a7c9dc3b5728eb1e3e1727fa0c3e663471a2142788d5739d5733918ac924a3c505908f996c04405059f8ed3c66267c76861aab913294b344b5064c9e3311e31d77a8c7b9d26b9574fdde2ae771ee23ad182d3cd71197bcac668649ab319fbbd06474ff232475e2b924a5cd3c7cb5c35d823b45ab54c94a662efa5878a0a20d8a8097281172c70d543a9a4752d32652ef4b888862a0b674963a5cbdcf1222828f1989ae8ea025cb4494a8a122d5129b4b259a3b5013266227f29262991e34d8ebbd7f332724ca5222a9fd557e4e4ed27e2643558329a5bbd9231462b2450b549f95a95bdc6a841b5672454d55693f2a7314a49964bbe5a2232d4e5152967bcc48a83b8ad45bfe62992628a9ef297380914bb167276a3a2047731c8aa2c99dc592751929f8ed98a2a997892d4cc459d3391924b6029ca3a4e51d74cfe0b13)
(k 9 13 0x7887722dcead131192890915eab5e253c57a24c722dcec50f12d6723c63a23af127f0541915062a66973173b443342b65a2b5e28cabd061e28cc74252ad96a32cd1215685e992c523aad788c51925eab65b134bbbc2b4304f9b9c94829f30105f20dee1439f97de24ce021333f77c7522155768bd78ab422e7e99c044cd4b20b3f8e860a7498a7e60a2d924555a7d0f19f882aab3f45945415559991d3f498bc69691899133bd011924fc7c9dd063de262c32d77a6480a627ca74404554da32c4d164c4ee4b5f2ad66afca59334192d4e4768609a32d7cd2c52e5a1f2af30672838294720b3927233505a3a66831da495057cd2d921832f4c5334b4989da7cab4769827ca757ed70919e277628cd1ce78c75a21e31934473a245ea3283232789ce919dd721ce788e720d1225a9497ae717af13bae4789163c4c744b1478a3a39d0580b462612d48dab131133365a3349f2451d91913226bd78b149694223a978c84890a535313c92ebd78ae5de1e283404998859fbbc4e9de7893f7b97c8090727155222c97e859e4e837c90580880cfd2d12115590c75019fd3ddecd2ce28b55978efa383ad567e3dc98bbcf1a184a4bdaad9e4e3b4d510a245ab291e23b4f1418ef3dcf148af48c921aa931769ee4fce78093111715789d69eb90769d67e3de3a23aef4059a4a49faf478c75015c8117457ec8ca9a86a5cc5151555ea0b3f48c4d7ea3))
(br 137
(br 77
(k 9 16 0xcf2d498b9c21ec133e4298bb439e4298851b3e5ae10a74598ac9165101af9d4997399e4e45f992872035f33daa0c9a2c24f119331768f10c564a1e13a459d4c580cb464a56454d580cf48091564a1f3170cbc33d725a9823c5222d42a63d92e7562bc462b9e7218ae70eab517efd95875314b512d68916bf15b96a62e78088b1e2bf112c526247d824ba5e0c72d2d49893d60b56beef64c4411556a569cb3dea242f5355da0973ace43559e3852ead9687fb456a266ef4ad7e16af71ef312aa95a73157382748d608468fac16abbd923a4498c6ad2d431b14274f6a9bbc458215833d77bb61f290e9406669c90f688851929d13ac13b95919280d7e7e46d290c733dea74ce49699e948305d3291172dafc3c688ee45c051a6a83a4d14065a316735b7391b1e2c913d94c3c9f88d182771828b9e8cf3068b010c13b91611ac17483ad6dea4fc1ad175b62ce65f0506331c70bbe66296631d5ee0da80a22bf3c4c91923c4da990ad78b84324d1789fe97c167e1dabf1eee721e1eead116c5739e43bcd294932b515f77b24769922d532275c2f1988385eabf2d4c9094a728d74c15823d423583053259f1d)
(k 8 13 0x19273ca51d2ca3fe3b3f0f18ecc43c63a64878c7468a35af231924450545d1a1072d414c96a8809926f20264a5e5e2e480b45ce1e246b5c6bb26475b1de29cd167873c252d8a83863af139e621e231592e112e315922f52f1af5f788d173c44649cf2925e57e7f050f53be7a3bdae64c8eb63fc3ba7e77c8c1cf295c9234a57e912229493f82ce4444f13b57ec91c29493f82b5c918afbc6623d4ed9fc76967b1725f9920d1739015fcbc64ca448993238a8f11a2771e273a4680992a71e282b5c8a8a2cbd4b98880a3aa79fafcf63f4f712f7eb8480b54ed0756289d25ec5708d776bc4475015f9a2e7097b5e5a9cc14384cd5f89d6b8a5bc4f762b25128b))
(k 0 0 0x0))))))))
(br 103
(br 89
(br 125
(k 9 17 0x1111322ee224060aa908588bf46aa3225297a64d57e8a389d2665e791325ebdce7091117e8833dca70f649b9e6a3e50508cb9d7a82c8c7e9531117a7c9074fd37829bc8095a4bd054f94e44d050de398ea3892b4650295738499c49920295a04a17bcd68a2745ec644c97afd84abc8988cb9d2a2d6521133aa742054e4e93eb520e20d024f89a9e4ea9588843e267ba743a8e74d5069526a9f5e90739d3513e53cbc44c4daab9256a38a7226c73de6a35427cd52be7e4e65f058c9234bdfaf517a25a206a295284284ee4054f2f6a89d27290aa49aa32831474fd374bd53018284dea32b1191952a54d1c0c74ab565613a4a9ab19a3a0c4ad2a54c0622222309022b4e3352562b437c06364c61ea97cb34404ee274bb12f89ab456a26d59492f1ee89a7498841cf6755c8ca9535411b3cd1ca3cbc25a79a3b54eacd8883bcbc3d40f2ad37cc60e950ea2046f4a898a22759ba02cd7c8f50719b93780b348098f13829212ca3aa6a6acbc276229abdd05135379722565f1be629513a8093556c4dce9b12a15d3a2544852a26d9a7595866cae02236578f29513d9aa0a9d4f909113848514b555379424f26a37cac48d29899299092366955979955a25697a7c6692b0153856c8c4e9214f92156cdc354959ea424459b2b83880a84a925e89a0a9d091a5e9aa7626ad25e4ad2f81a421ec9b15a6f22e7e95738d525a4fa747394f2f1aa5490739c9f20d3b051351be061e43286f1ccea4fc1e369509b3a8989d60e53b368ee1)
(br 145
(k 8 15 0x832328b1095d916a306f458e719a8b95a741a4d5256e74195a5da545087a9fd2a32d3a458e70ae3d509384d55383f57a4ec24e173a2c4a8e94eb2c458cd226d5508cd39d3a1e273abd2b2b418e128c2e4af385daa117257a5576810ad414b551874a0c74c6c3a506cb11d41a2d3a1357a9fa709e4a98f53f4e16aa0d2a26a2ed2f7092b6abd444cfa274899fd72213130ef2f708a93855eed508951c257a8c275727095f2b1da385464aaec0e24aa75c28b739d449c1c5763ebf612176f10e75dbf55e15350aec78bf5ea0ee45cbc45976f523af10d52544a9d51635576e770a6449de27e82852abb0eacb7a8fd669273f4cd42816a81255e27aabc4accb3a50640881284f14aae495a36cd9a92b1d2cb1357a9fa790b95db9c9a8af76a86129f)
(br 137
(k 8 12 0x2b4bb949aa2b4bb70bd4f703dd3670ab5db371114d5ee474ed9bad40f5939ed068e8c71eb275da03051fa03da867305474a8cd5ea46c9b26a54a9ddb0f202404ad20b39388ad7093520a9a9533925f011059ca1e4452f16a4acd6035b3d83d895275733504e9dc8f2591d10b113b425573353daa4818afd453ae19589d0a15453a2a285275db0f2228e92b43dda097a853b39829d4272af425ab011c29aa3a475ee5442866b0976ab536e7)
(k 9 16 0x1fb1924f05083939722b48ba0deaf704764e854d5eb0f05693b1d4d4ed7b893a12f93b438612334e1b1c5c26aaf26df20eab976bdc6a8f79a8ad3547a9c25d2544dbddf32d1aa7684dbb5ef19508cd3b48cbd49a929474ed4d63219a8519b359bbdd6a09570c44579c2f913e2e51d26af574c5c4c97a7693526df2264854d49b8ebdde217a6ac5d291eb351277a84ac1d3613a4b26d352059af913626e12ed878d5202ad0f222cde9509d7bc74274bd2d495aca6a8388b28a515022b4bd0f6b5acd848ea6c254ea5e84e96b4540cd5eeaf093a229509f2564e4db56021d25a92b110852566abd789da2d4851da9b7bae45092f5692f4e879274af22d2ae173cac12a9b1314da6acd7c89b92b7081ecbae113627dc33743e5e2bdeef909b2bce1568af4f93112f51d3709386321d29b87bb5420c7271379acbc80a6e2549f2b50f3189323d52cd3b43a93e12a7b13740a3c8ca6e9313793a7d9a3e5114dd192b6a18939bcd55ef75a84f8f627d6a3e4bb404de2ec74a7c4ac064e26c5493a6f8eabc4f87538837aa6021c5011013c9429f7bb346a92a27d3a4049f2ed422849f2eddae18291d23b0f23a70aec93a6a475111eeed12b355c8954d82bd429520a1ce6a9d70a7de31b07aa0e5220e223de3a33476bd61e13f8c996f523a41b860a25e10a1ed3a711ee4091e284953daa656b912f45845a84a92b43ca7418f1113b353d9169595b85cf03))))
(br 101
(br 90
(k 9 15 0x2ec4b9d6224060a29d9241529468ad4445152ec926f1d7b901324bb14364bb457d5364bdd0f13262908a7828fb11b4342c2b65af94a87cd0d0b5183db244749bc45ee75216811377bbe43c92a7b9468d3e88d0f639a549b83ba55053de864e49bc750f89a4c324834a92750d377b9f2a334846a174349d2343bfc3b52a44cf71ee8126a7f91323af754a3411a774e92aed4789aa348e91af108195bdc7bbb52eb90a34188121e304f793d35321a44b92f49c3cbb828439c4909032712a28695a0d035113a7baa24ad03197689d143344d2932663a1f687d0df21068115a2b65a2b5ef210bb43e0a8ebc428d065da1e28df2d11f68988ec4cc64cc94a3b133b8f74cc8ec4e2e25c4794e79256575146bd44748ea4d3a1e481518349113b4f69507324ca3a99133da0449881475466393882895a9c979a9ec76a0a3b45da04399469910e519d66b5312e4c9471d3883b4d33d177054763228c8f26e930992051e1031729c99a6e77499544790526e7729d271b549292071d48d171e41dd1e4b9294754f130ee2752e43d0153c143b8ff48da287102608ed415e21723c4ab351e2ed1065dc16a20ee95bc4c17ca5448d27a9a327a9015692368a8d1aeb075438a309d28ea63da0d0220d2a13a69097a7497689d49525e818c89909d3ab449512b1ee82ccd133d92344c7328e5e28c948fb3de6a83a9a04e22b4789a21dc979ef2b0fac920d029d1027692b7ca54c603ad4d0ed11468099245d0614d4d5ee8395a042050656a543a8834092e2052a4bc714c9de160f220d46811357b8991c50e2b4c9404f277060cd4ed3e55a4ad550c26341a551aaf)
(br 86
(k 9 14 0x8d3ac2a51aff3b4e11fe7590946dc2f911a94851bfdc23ac51bfc9790e51b85f24a444dfa7ab848ba161e4f795be52f2d1098e9c21c438cd4e17a8eb08738cd4e1769fa1fee13b5423f41a2ff9e94649e27292262e5130594ab85fa75d44758af7a857d7d3715f457fc851b230519ee838e89d25c4ba545193a4b8f250a7dda206970ee4f8754aa0dc249ceb1ee76868bde6aff25ea8a42f5182979467bc743fe7a9793e554754ab851b190ff5c9eaac83ca42f53fd3294854626f58e848dea7fc844bc4c4d53e4bd234b8ff46a55c225c849317a935235d67f9e47a87f9e662609c2957cc3c469fe858a11c41dd5f133acf51a2b91139cbfc9ba1644dfe999a9350e2f51fed12a42bd4e8a8af7a857982777fa36520e243d64455d64b5fe4d6133d1eb2f7c8af1f29327c97a1c039a55f2939ba0e4393c4384be6a9512397a1d5e2a691cdd470e681cbd2e27af9499942433757844d219b9dd26ff0af2750e498934b923214af46a9dc2fb09325c91a1e2648d1349c4b8fb499cc979234f9f2878484c60e89bb487a5a8da3a84be5363dd211eec111da1c04509138091aa91017e9f69f13584be55e2348321c1e51a48d0ea72269b152a310e399311c4379a546216a1a2731484c14da55fe057bee5e90849a7497898ff2bc3ee5e3aa750e770fa3f8654684bc4ca33aaa45190e10e51954439b66a0873f9f64a9f13a24c4e8e6a77d92743d217fa55c2c9)
(br 92
(k 9 12 0x409e470bc53650a144b8bb25683a7c40881cbce94f9d542ed074ccd0344d2e384e9418ed1eae1438769c2f51d2830ed1063ecc6e19a9e53e093c45e2e911d78bdc3eda21d2834f9e4a13aa744b9513ca325084d9d47da7c2570b5787d8fb75cd53e4da0c2050620675cd53e978884f89f91a844189f50c6420c83a7e4e1ec93a469f75bc5da079789427510b788871a68e1ff531ed0baaa0c3d89b97c3c7da327884ce22f126e83bec3dc3cf25085914c2ccd52e9f70a544a8478fe955d9160f14aaed523c43b9a27520d3a404344f14e9652e1d51510695a32305012168dbc4ef351e2257234bbd478841a84c10ee95bc66a2aa831072b70a555e4b43d4ff438e14a8a8c75ef1923a12b0b9a84ace5daf11294753513750e26ff3bc3d361d2f538491a3246d2378bb4609e23ed1940456e6691bc65e155194048d9d6f19e8759ac91a067907978a5455e4687ac8f124e3c5d72374cd53e8d)
(k 9 15 0xa2a4ac93d409f709f279879f624d1d4047593649dc29f82a14414e94b9424145162682bb470bed929d03e92f4da04993e409b226eb9a9ec933c92ee187887a46eb070a4c6387a6ca14f8ff1161cdf6e164a54708e1518e12358220ef11234fbd5323ed2326c155d68d0ed3e5133fd36c94a84f477708e144c70a6678a0f053ea346483c4aa8d758c94da555249cff22eeb06f8ba0e7d26c7093624f0524e83c8cfaed08395dfe08e4fc151775a5542bb0a9a044be329f508c906f1d6a63d93ea11e2f53e8e10f1404fa405d3050fa1ee5d87780a6c49dd29f82b0426e8622c3dd163dcef4345cca3c4fa2b2a2a8c7ba26813c5011234382cc5546e17eb24177454586d1d53e10717107419768b0ba919d29f82a851a2344b91b1d0f6439f63c877384714687b5087b1cd2e75074a34793b8a338a7c49626848633e85909fa29f62224a7d0fa3bc75e221dc22267b50b241d4e21d5a2425453844ad337b9ec7494522ef57ba343452b939c255464bf68b0b408829d28120a385ea3d66a7908ba4f059a9c53e834e8458c68d11b4ad2d1e3371ccf24b84bd4511246f10c691891bc656e15486b0dea3509d470945384aa9c30b408aaa570b2aa8d0eb95aaae1508e108bc152d7ca04758fb2aaf9a288170a35828310593873a387ca048d102a1419077d846a0c871024d51a7791aec0e19a98cf2204e1418298c68d25c384f540a0d8248c3ae466b1027c9da9a9c28350a7d2aaf))))
(br 93
(br 125
(k 9 13 0xa3b041292150ef54c9523d489aa51a13538bac41d32af5e88d1f221dd69f5ab442044090a876a8c71fe689168746843b544591e3588f1ad0e8d5489aad448d2f9aa3497b553e2041ce9b10739d36793a83cc1c41b9d031108d8391b1073f73b552ab9107418e7759c27f8552bcc78982529aa3626771f282c1c7c91346b1dea1263ad027720b0739d6a17d1315e1fcaf3a87f4088b23c7707757cd51a530fe31d073d532408b91f4af46a0c73a4d2aa109b254ea26c732bd1a25457a34ba26cde4a4f94bd26a38579fe8313226caf2e51b212463d5f2354f97fa560e15e70a0d0115f2f1352a323758d55c95e95739092e49b1367fa544c88f20c9b4689a9fe9b6ac4d8e0ff6892f808d194a344066a3fd524d515195a2424ff11a94a171363a645491328898a1265454ff388ff4be02d5113548f22350b2a64225e75d641cd5f450ca3ccc4e228a7144da2bd096cc67a4b52546eb24265ef9126418c6224ee1136a93cff54b850ead)
(br 92
(k 8 14 0x26a889aab52660eb6a9fe889da85a550719088a56162d89b378709daa122e889da9541bc495899bb60e1c2255da2551b334d8ed3542048d21ea69b0ff408e13d91aa141c3c2560e1d31b4d875cac3b5d295a6ea62a69f94227f114d52b0b1d250857c4446a5a235e33527eed4acad060811d68d26a9f959dc4a90e354ed4fc1c234819a9da3b5428310212b809e33546843c2d2b6a83ccac74c6dda9ba1b9c3c53e579171d35775876a048d26a4d5021cf3531d1a954189507318d2a8d1d20f1aca352a830acbc5114aa1e3e11a4fc844693e871aa1423c91b570c72b3b8d541a545093ee983c8c1357aa34e15084acee41a3431d063ba86463f46a9da9518e4d4e13b4eea126a768953b5026392f438c746a6e1f13)
(k 9 14 0x2560ac121e1fe465da7ca55061c278a3241e0a831f28285f4ac3e663b447907171f2829ddd620c4a93e11f4aabd1a7741e4648d170f645c96a730543d23469dc43c999399fc151ac789a847c844d1af538451906f9508711da951d685a0e322268d12146a545a8995087aa547aa0d1b07918f5384235d72b12648d0f070994392621c26af5b3a4cef130eb386424389892390982f54a8c789a0c31cf20f2f92352a4cc3d4e14c5f3434387731e269b878a1a3e9b1355663eeb15e4d89541cac257314da1257c1dcead073bb552227053c57a246eb3d478a46879e475840c2d5e83041cad5ee74a8ff4750b13617aff0c74cca4a8982ed28660c75070f39d5a4a43fd074a8ff13f237aa648987775841a055e48c3b98f137ac144acf61ce832569989f91c1c828ef133e95e21f1341ce74dbb542e910503dc4e0a7ca8491883879e2997a90f09b26a8ea0e1e99050d368787be55a2b4a31354193f0f15f0509957bc57a41c7721e9b1463e8f143d2343843c3d367120b010fa3ad5a3d4eb518a34390b4ad36830c74d5ea1f4879187d21c7fa6e1e82c4d1a1f228d1346bd42466b4691f4391f5188d89bad6ad1)))
(br 125
(br 77
(k 9 16 0x484ff266cd1324d4ea64c4c1f5c27ca0a4153a44c4cd0b056a8d538511264384b28121e9322270a7c1cd337f95389839c8439ccdc2c94ab0420c9f4a849b847509aa8506812659a44c204e1828a1446269d132116e750b3592af093709f23fd1325e4abe424e42898934ab8582253130cd7cd1c8092a2659a0f285a643ca36273524235626ff638a1c951b070cd5292a4f932a2b3d131498e72f2162a5337fc84494a720dce1de5e075419dcc7858989c48ac05f2cd09ac6dce3fc754390b216af26a7910b99a74ee4a499c2d8f130872a8e62a673c6cfe4e89aa17590d23a8c7433c83cc2e422367f1cc8999a79808ff6087f182730d29d70a5592ad041b9d2a4e48313995b9d9a254a1ab280cbc204d19c84acfc6380c4d1a28644e1e14e63c4c873dd06304d156a36522740e5069510120d9a25c834aa047ba264b473cac36ccc368ff13073a672b29907266c73d9e52a256790c73d896b9e5683669d6224fd2d46c21e6a40851d0143d0e8b1ce8615a4293a3cd1e672f0f24695b210ea4048d40c4ca993e46933234834395950e0e22d0f4b827d4729db49f9ec41cc641cadce957091b22c8d27c7513e3ac1c46866c05026d0a9081a8a22793a93f3319a10980a065e4bd353fe864bccd222f79998ca39352068625ccd25288bde661d48127ca7979cc3849687999c444465b594a8814d440c459a4a453e67117ba0c22260a0eaa1fca99c91b2729a98d3f80c4daab9)
(br 73
(k 9 16 0x3ad3ebd1d657a262bd3e4d4899fc8d418af3acff80ad427c759fed520a948f97a9fe668533366a7f0ea4144dd472ab55d666aa56aa120233497a0a27e223accd6ac64879fe4cc2acfd1b7599aa92027f919759ea57a356a1e4759fe550e2af26acd1fe7590e4659b4713f75a7c4a5357599a2428cd45fe3f5190fa8d84c3d7a3fc88a0a4257a3adab191aa4ab85820fab5304584ca448448e2bd2368aaf119888194fd4662282cfd4723215e6554cbec22a4952866acd11a4ab841948d5ec2592a705493b1346d92758c957898b259a12a46dcec97084ea12585316695ec91315a9ea8490166b565e1923f48d5ea07093d49e8a790b84b5a5ea7857aa43eaf6a614e7b93c236a2630d2709de664bd531822f5ef4381c4e5242497bd4a8898a566aeb3840df1b5488a9c66a70b35f24b475a673d11a70c847c9aa70b349ac4dfead)
(br 65
(k 9 14 0x48c8894391a6aeb071438f6214d27c888a46eb4fad426a712468887ba066a9f5a8f9103352f53aaf1026687143891a0aeb4f83ac1485be4336164d49ab34e281232216739c59ac90e766b84515928d57a844d51a12d4659a89c453a274d53845a9c26aa1c22666cd56a810ba44ccd31af52e41c95b9d0b29aff16a5e91b2910b4ac441cf2b4ab842551a12a46d9d0e204b39ed2e2748d2569573cd55e07163871ac9ab231aa41d2a1fa8ca558f1122a3ae561c3333ae3211b232462be567aa56b3354fae4669298987ccd46ab1c7c98e751133fc7fa46174511c66acd63a645c9093fe3226b133fe161e485c4d097eaf52e28eeb424e142c1e6427a9d61925ec8613231015c83cc05d6274c97085ebace19e8878e199e0c388f2bd2131513facc8d0e7bcd53e1c25093a7521c64a469f10e73a34324ffa98e113e8d91c24649f2708c93853a3e4e14a9bc4a8bd2543ca8470a750e34497286a11c2953a8713e450a02c90e795b853e1c4a11ee6146cd55ead1315e9aa1d6bd356463accd7c895a7aeb27a56c4e521f4693fc4853d5ebac83b3448d0b45828a8c8cb518e3fd1669226459f44a626b921c585099490991a0aaf468ff42415e989fe84af647210d588b349f94591a67058c89e8c9356261cebd132d566c8c8989966c45fa2744e95a46abcb91ea429aa28e8582b05c24fd230eb5a82abad095e88d57cf47f8bd759c27ac142d50e1aa46ad470ab4aa2aa80a355e17a46ab5731313a508a12750e21495a32715e8354e2c71aabd4cb366aa7)
(k 8 12 0x2f489ad444d5ea113f51dce51d2eb927e1114153e4d6033f129549053366b4781a9c5a89ac3c9f5c84de462f5fe975682f4b59ea7c7cab45c90f5e8bd2655b3521f193854e730eb5e84faf55e19219a73b2646af508445053563243c9f70b0411a38912eb4faf44ad297f895bfea619a70d0c70d4ce615246bfce13341951aaf9189fa8ea1a6acd38606c9538813547b9c26aa6a8d12e53c3c40e22255c24d51a29dab01029a555e750a7a38816aa1631cd591a222341c51a0e643a34d63d54f2f9aa7d728b))))
(br 117
(br 92
(k 9 14 0x1132468b1aa12b23468ed23490a26d510b899d29d11a4d4c63545366eaba364685a54ee2269d06f06f78cd6569573a0c2355a2350117aad1ec4d51a3fcf72b3b89a9ec8d23e95c04ad4790f8988c9194a89d3bc7c3b4d59acac4e8fe85af46a92a509133356a8141a5c7380f35f9ab9c7722e3b4739e31148cb248ced8491725cb3a7a66b9c48eae779aa0e569f1ce12b42c8de2284791cc5e96a73891c65136aa0d021ce730f14662219b2b9aa0c509353c93541a87234f83b9ea8ca0c1c4e13c8d52f64226ae74659b2b13587c4cf640c486562432b4fc8c95a267b11622e463fc4ad4342c8e4243d3548e264a43b93a45c8dd28346a9c46913769fe1fed512a1a622708ad468ad6aa5e5a0eaff4cc4e425d2b2b7fa16838c87fb8446ca44a83d8c146cd626ed878e144423f114abb5e226a8d13546a14d548411af19a9da20d2b88a54cd081538f695c4dce9b)
(k 9 13 0x20a085a0e0a95749a21dd131aa9b1da4691748daa835084fa5424c9b4287b1c27ca4d2b0f0574293a6a8d58c83493670a1470a760a830354aa9393a32a153b0458506216835793e1068d0837fc3c4f9518791d4b8814689e9c48d41c148791d9190f47ca1c8ceef1538f103ca273542d3a83246739234d5e29f22622623b358ba473741a8c48de24753523a42a6a830857ca6ae71597c89d8e843946e74766af13890f28b2317c48cff429a43c66a7f8851d28b28e465546a9da2bd1f208993c142a91320e57354092b0a68dc1454c7712b2b2acd41de7a95c751a1da829ec76a7c51be420d0248d3e41491bb63224c9f151389e244d0540a0d1aa77a847d0d1f04fa0ca78e84fa0c21c8338a9d7a27c49a9c1a54e8346cf442d0248d4e246a723b0111a839b86f11a2b2f942d03018fa8c2366a4ad0f9490188846a9ca1abe4ea5c46a8c938ec4da2b5027dda7084d6869f24df28328426a9b26e933b8ff26e93688834ad3e4aa35820a3539093452f231134984bb45070f27a8991f20ca751b9d7a1aa4fa9c91868a367a3e4ed4a8f966a0c7c8768c1565f2953366e9311d739da7f87fa34d524e7fbe66e49d23538ed8fa8c28aacc051a23446a8c46952938e9aa76c4d6aad))
(k 9 13 0x7aa0e16af520ad1898ad29c56b9e361ea7097aa7046cad4e3dc7514e9f0f74f8cd53a0e3213d3cc1c95a9e1eb945c0c7a8c920d4e45873ce45a9d3013245e9921ab17918bd31dcead1423254e39c80ad5a27b89883b9c4647fc1d0644cff47af4899135e9135a840a0c3dd06b557b447f88babc74b363e4b421dd263c8c31d394b602e789919106c9192e70e94f98f2383ab616a3008394a6a4cb9d9a68abc7f89abdcff8c88328dce12a830e62552e2658f01202e764ab4106d57b8951eed54b8a1a0c2671d3a92af78c91110a1bd2ae10f7418de4452a75043a0e6a8d78846cd4255c24066a6aa04a98749d481a19ccb1aa61aa81a191f1034316c94a3f639f8e93345b19a7bd8e568373ae61623a1d60a415cee909935542829ce64abc2352e3d66e3b501829921518ebd44e92e3cbb4355061ea9d2561e80c14c953b04639ee7f9da31c252ff469c297968e13b47fb1e1e31dce25aff22a4552b96b9d92ad10a384ed3a8ff3b51a0769fe7757a347f9d5aa1fe8d1fe7bb54545014a869889c226a7fab50146a5e5a1eca8a35291539a9357a95150c96a6b537fb842b28d7ac74ac860d4e6a9ea860ee750ee8d256a2ed87846c7494cac8e88d9a9354452a425396ac04515518e951958ad84a1eed73ae6269b))))))
(br 115
(br 89
(br 94
(br 117
(k 9 13 0x830812584b41a9c146818e84893a3cc1e52829dc82a063b54783a7c8b8a789a3e116a327c879134aea24ade29d0f282a449612b2b14f0f44ea620a4ac3d2b44c4b93a489614ac7cc735063418950d1584aa38a74a3aa61d48394a8cde4fc2aa4454c82d64c6992c2409a24152278a74ee50c415065c92a550714890a4151d449064717241535ad9dd3f270951e6b2484a5a42798e89d25c91948972549d244a38ea5d84bd1d3548ca5f62869fa046f04b244f32912e53cd412cf3478189712e4e8bb4a94b2fd23357889d1353b9164bc3c9ba7ead935a1a8e8312a4caec28f6194a4a25e729aa460ac511248892c5d3e45c95a53592e84492b594a51d3792d5145dca4a8a8b1d4085d9bc25cae4fd4c27c4f63e973c97e49c4a4ea92c1d464b13e47d2e49c4a4ea92c1d4647d2a63a388b089a2ce29d12e51a0444ce2910ad27c6fb587527ea644ca3cad1f31a566ae1)
(k 9 15 0xe6719abdd230852f85f0d67bc958a38c0c4d4f212af1ac97e16c4aa4a0e24ada66a737b826a9dad9acbb9190520a7b9f4414aa4d5253c9ef592fdf7270bb122959395b122bb8c829d324aaec1ad194aa45fa476064bc518955dc9c1314aa4b2710719a384ac9c53cbd76731fa4d52593a32917dc24a29454754e494a7a582b5f2789acac9e27cd1509ad88927c7ea64911350c64c902f13e68a18e12955d9231fb711ee3c58b593e4255e22c6a9a055b10238861344713ada5ef35135788c50e3357bc745662e0e7597c95b0e6f79ac9e561fa8cc8c8ccd41d4817ec24ad84fd644fcd5ee1cc835dc9df6af10f245fa3a5553588793ea71faaaa3a6ba5827cd60f34f3dd2e061e4c50f28c8539e58b031515c5594292a628793a4959abc44c535263293ca5e545d2fd12e0f148d2c852d87523ac512e8525bde5649d2f09194a6a5712a9791949d4747256a707594bddf6b912a5189d5c8832b55e16c3b92c6b17e7b4890f4acfb1721acf74acfb48cd4c61d45194e832b45187dd44f14eae49a89abdcea3c55aaf1e282a6a1ae8691388f13ec7d9d478ab41ed2b3c91d7b9f678ae426af73ecf24e60a4e5e29162c4c97a6a0a2a56b3170f25f92b3578827e5a892449d07337a55f241c4a955518a33a8aabf4f1488912129715ea322d5b5b0ea22c97568f148d2c458564d6af4a878abd222c2f13f53b2b0fd4494628d22bb9191d244ad8993f4bc25cea4f897569234b0a727ea2923a89ac4b4ecac29e9e52e262749529e568b818a327b2725b134bc3c97e1bc6351d1c9789d1164bab49194a6a24b0913a51cb527a395c95a8e4fa9c979124f92251aedf6e1))
(br 76
(k 9 15 0x15a54c4c1ad3a548959f7277ea441527b22e261fa8b1aa7b958fd7dabc15b5913b11107473184de3a95a525702f8df2741d1c5463a88a531f54baca394747d063ad2b80880cacfb6a92b3eceb28a912bc95a4689a2d5ae111f40ca39ef2b9b87bcad2a445314ae2648844e0a0eb454c6228ead44f6268192f7db56029b126959237d90322c2b6462fc95a3bee124ac8b24efb4887b22c80917130f70312a51d236acadc240cfb444ed226934db1c3c52b40e3a0753eaa62644c88cac94bee4e207294748892b49e3b457587dc9c5492313246899f6af226eb0de49a6d5ad10ed4455347536222953555e25e6f355c249c39a4e1aa4a9cdfb091aa5147ec252aaf0bf4185fcc53d6ab864612b2b05fb6cbc2b4fd97a46af1fb090e64895f2709ec8d2f6ab85f618c17e1e0d631a560e1aa6f8fa6ca2a7220c8fa566fa88a717c959be7e4ad5ea9095c5d1f6ab846a93e5fc9dd6bb2461ae0641501938fb1397bc747b91711273058989540488c0c3de0281c744890123a82a5a5f4988522c75246222d47922cdf134d92d25b1341439a8a25ebb9088b25c1e68e7324e97aee5afb12e4bd21111a8c4cca40523474f24860b03708348694c4ea5d8a594ba39267948ca45f879909138091381c74476722445d90749d236194961404e196837a550390c15d6c5)
(br 79
(k 8 13 0x25675835c4696791f6a31f66307dc9e963ae427506b959d7171f681b8422e957c91776a0a70845e2276a54485171f6e140891a8c8b9c2794486345d2ad55c88112b9a84a9548e9e50593bac7d87595a6d6abb1d60c63aabc95a6c93a2eeb7c893a6b4b22249df28ecac7c8633de6afb0ea0a22e8eb277c8a5c9e221ac631d5179abad3a1f6b93ac958eb9a92b3ae4f11136079318eb2745dd6f90479e493a8c204d67175c756a82b442be2e7b84d8f75c94496a427b9d45d89eae4af95c5e220d625576b92bdaa2430308c96a7595bde3a09334889ac93948bee0a3c44ea0b0324225a90cdc4e9232782bedc2c5)
(k 9 17 0x70a8451882bac51a0ae154aec416062727540626203135791d45c26c973294f05758bb25c57a55c2c5089a429b15e95c18a128c89a6c93a7251d3587bac75aeeae3ac63242e15392f44c48495a898c4a9131e536579d41d697a5a271708f2e9762847ea555ee195ae457879255724a50141dc217250ca45092ae191851ae480b85f62523aae5092569fb860625220ebe4e4ea70ae44590157b16267b1a25fa0a17e3cd2d05629298482d4ee5fc949aa2224b4f0ef438e9d403cb166f4b3a8a1c963a84ca450e4b054d84749ba1848a6e6ec570901344bb3544dd2f888bb82abc1d5f26a8ad94c242ee523e456ca43157705578f918b2941523271275697609d2b65a90cdc4e90548c9d8ae17d9053544e8d15a95a34522245f6630b49d4ad689c43a922a90952d49188834d2cb52b63a769aa3b4a24d44b6029cc44819ef1d3a85ac743453a5a9d476a442bceaad9485a8714ec75012450f82a6c3ecea8e95a0ead12b6020a30135511475292a27d91d446027523a4e60223e1f054d81d6071d0fb81ca4819e31109717ce30548b14475014e845ab57e13b0325a5fc044e92d45ab58ae18983bc5c3c8b58292b2710552cef0723a9a85d9e91d89849e024d4ea792028ec4d6a44cf956b4445e96406261a313226759489ea43072629ea6f138e91d1d5296a892cdd0711d4e95b3d4849513556c4dc251c3ba0f3f28e0e26f17c779fdb4548e14493c8ea1e23b515491d4e994475019ba7ea724e24f5b9c95b9287741ce29182b15d693))))
(br 93
(br 145
(k 9 15 0x1468d1467516a4aa64e1041bfd3220eff1075ec252ae90469329112a2648d9eabc878388728c25ee143c944895e3e50e957d8e13acbd17a70a1c31ceb2551a4c9432a33f53d0743d643e95e384af5e9324d498be55141ce143cf43fd3243ba506ad1d63844abae3e13e43bfca292a2fabe0e05f43922ff0bd4a8bd358beaf24a21c774abac24a875687750b85f621c3fd0ea912270a849092aaf41b1415e3ba2e951f6a36a83da0e959dc438f1444812852a8346876a6aeb41c6abed3eb90e1245460f948a355a145579d68d03ad15fae1548c71c20bee14589163ab4384eba29daa94c832ab4a32864a146d503aaa2631fa83548fd50a3572102af32420d5e5c8af40c5c5c9117587307e833555e7522264a1c2128b5787b2128321298a866375a652abf0b50c57fa55922e451656a1abd1a2d445b54811fa17e912e4af8493d4843ea8dfe27efb50c484bf41cac426867775a3652444f93b47c9432a2fb7589aa45457fa1226b0f0f13bd45728d1fe84b250e1d69512ad51f25789527c6a98e12255d7431fe515212fdd61ed5ea92a25793184bf41e48ed453f7f88ea42a2caca9255d6c54c88c8fb398a2a650743c243149fa7844a0d072a50e107193ebfc51551388fb4084ad15e290abc0e75351c40871a88c590cfdf6eb5e88a83b88345afe8a8d0eea29453c4aa428ca4fc8ea1545469454cab44087722c4268622e7a832bd1a4cb54a388d2255ebd08590890a5e817f8870ee32a328114f35943438f28d78b15c2a7)
(br 117
(k 8 14 0x993852924a1de4f0523e9594313241cadf6a704dc04c641831c04a751857936634a88314ea35e89b131a3a86834c94345d5307785a2f5923e7d91fa1cd50e1dc4951d9fa2f0749ab442c2bcf72b0954f63e0af9aa5657634184aa6ca709539beea610782a6ca72543b9365395e8d1525794ebd14e418c6992b22645d8289b41c8ca065247d0f9aa1e8620a8ea2e3bd2c2b305475293bcfc93bed26c51460a19e6429b15e951f68fa8d021c226c70a9dab2115a0c6774d94e7922e3b495a873513657c44c695468fb26b430f2709f64d4e1a19cc83a8d3eb915a18c88a3a50e533f28610e2ba0e7f0b29618ec60ca63a1c7ca19464fd4341c9c4185a9729b15ea92b4c72b468839053b52b4312716b3f808634aa8c9592ba384455240d14ed21688a567e204409da63a1a0d32bf)
(br 125
(k 8 13 0x24c94849b14a182a4421e52b91054192144526ff1364f89f0d55ca6cad318c524aa12b526e11aa41895649262d44bcc67fa553218c995e87512ac912a5f93f49d2f43b547f84aa5ed54da646a89927e5fa4d5ae136cc42559210f3f6a93257a122fca12549328c50a0e4e12b3f49dff1518a488b5988c57f8b91728489998cbc95a4e1b4c52665eff6a8af42439906ff5e84bd0e4ccc4908c597bfe2224493bfe0a20b274bc3fd5a5e91b17f2d6acc440840cbc29e5f533190149526265473f70a240834895ea1938a7097a1c75266629b5a9093857a26449abcff17a4bd358dc245fc9d2a2649aa5f093fc4195e20c6324d232712520e4e8d824a80a1ea66328e5ee156be43a895648b518c88a55322fc41a1daa20b594455e1463190f1111b295c92d17a96a4294cfd2b7f81028515a752f4d5a1ca61307)
(k 9 14 0xa70b99e9e441d8a5ca5412a9983ba42054e4d92a41cf94689564afc578af2e4ea5e8f926c4dc75321e4bf3e5c22bc5c9d351242889325ecfdfe264579fe4453535572952522b4992be2e3e66abf23a7f97ae9b1a0c83899133073e4e61324f93731136578d53b5730715a2b5c2132bf4dbe4c74313d7f9c2384b92fc4a9c24c8bd4194eff9885fabc2bc9b4058a28480906995fb862a132911329b3845155e2b5c2bf7cd4c5390512af95f896a7b478387ccac21d053e63e9b0e6a720a7cafea61dc22e4b4888d5c9fc414e14091a9b0a7829f23a4b983a7c1729f839f2730ee53870c1536989174c456c242243ca64912354f1d09f21c8d76ae60e7c98e8627f053a498a128ec1c5a9424c9c21373f51d531f34392843c252abf49c6c8e8ad70972256621729517ae924e4388d21d731f418953a4439c2b903557287419266d0ea4c84c9c2202656a9db4343cc4254e9a7c553620a4cc0441a02405371d07521d0541abc80b84235061ed46b908141a4e70c54254a10ea9b12aa36490e15a9126c56b8526147010ad31552830be954ccc57e1d476a1c17c734aa64468c5398bd41abc568ad2fc8357862c1456ba5371d05f499464b451cc52b4a82f6569fba506ff0a38887328dda1fc4a9cc5157e4392a834689fa0d436aae60f0b))))
(br 81
(br 117
(k 9 15 0x3ed132a448df60e31d83a7c4a51da88a77ca340ead55691d27da2cd13f91832c8e8e24b393c450d4b85cc492b8418e8e5ac639a8acaa34327ea714f4791bed5a2444f9ac48a8efb1f6227234d4d6ad08148e863ee4e20616122f19a9dca39f244cfb28e27e47431f7353888ba8e91d148526eb3cd51a10725a6b4310a45d35b5cdcfe41e16830a296a818ea46474fe9a9294753511d20e6aa1c8d1aa768af40ff171067516afb889da708e127ea91dc037cb4ea9ba386345c54cee1be324d95e759ca0426b2748df69f6a89ba8647ece3fd9a256a2831224e555419754e5e2771250df55429354f9250f278cd522d113e25490a528525275a3a7292c1c262a8ab29a9ac42e62aca6aa89dc7f3c8790ee3fcb52e13598935a89a428aa251d2378935709d506ad5eae44a84fe22444aa70aa4d113a1547d385534741911222b52428885970aa418e225ab463a4fc2867f2726a88a75220a922e3a9aa1470a0b6125a8fa4f1180935202752026325a938855149591b855a2af31247372461bc574ad1c1de86262854167e3468a4fc93a7f113b440c68cfcfa4dd432ac8eaa0de2bcfc42d2337a2c334ed254aa424fa4fa3a0c4de3a2a65298a44a3a6247e7e3866e0ee9d0c61f9549193c05324947d1274d543319c2950c24a52342a4a0d12ac8d3250d1f49d0b2129f91723a3a0c3c4379f470884d1502594293220420cf2d13864b1d23a454752165228f0b988b92545552b61212859a94728ee192a4442c3ccd44590445946620ee574888fa4e6378892a4f474d412a771fcd21ac7f318eb2370ab57abf)
(br 125
(k 9 14 0x1011f29f12738443b555acd091a2a48d15949273fdf28d046c566a27e87858a3c55317fa46d556b1c4fd0748c952d475889c21234093e9707520d023fd234fa24a3a4e53d47918af9c2892524f8eb1921653a6e7e7b6aae4545314459a255c25c889a3491a269922693115899724c52a7b488f924e89b84246e14aa268d5689920a70cfc445324146a9274ab867e7b4542664ef980afc7087b5c8e13fca18519b8ff9fc8c1ae464fd238cae410b2366a4ed11c27f91941d72214b911949cdecd68d1d061ec9ac64acc1c83925246b9289132e42ba54f6bf22a9aaaa468de28f294c52f4d4f64bb4522484baa4323247192170712357835c8e124d572d14f92914b7fcc44265291b845ca2670885917317f8ff2e40df5135a44acb8646511437f8570713e922579ae4e24b2724692cb5c2f90c69186348d727f88d2a50b54626247091133acb5c29756af4244e10c69b9485f9434ac26462444cb34b52f4438f22169b45ab45a898a4b0b66921495c245450c85fe84c1c22c995e8912757e3549d508e121d5b2328884c9484cbd231255f887334af56c9df21fe4395e4dcfc708a932a7a8c9372f28e9fc8c2767e45a84245aa2859a12390a62655e8912129fa4ecd27e9b24626e7ee14aafcf61231308756bfc1d4a14c55a48445cc4939333f5fb349290ba58752cabc14f3f3d93f8587fa634731a6c4c55a2fd2a254ad92b8512c9)
(k 9 14 0x16a5f880afdc2930f7137015fa64386964db245a8936397264d6c848ff4066217263845d1a7092d7a6bad863a341d55ac94da5c3c54e2e45c9a23c55abd324d63fc5e992f145c8c2f58e2033517ee1458c7202bf08b568635fb2537151d22f5a207778af438602d55c89aa477b5ac80d2d7e7b132708bf9f8325fea725298c4d2e1ae46324bd83864906bd41c749a25e973133d853a2683af44899a45626bf4586496a99132648b93250e0a731c757f3f0875c9929716a26e97a7ec95fc543456a5c898ae6267b11d4c498ab593074dc0c41d5e25d0720e8f5e857a7e3fe624c5c2c92f4334f113731385923c420c957f90f313857b0756856b1c8988ec1d3e44d1ab509cc74cd8392345626bd6881d43ac44ed3860e9f11f3b81c343479064da5c89a3e4fd3689408830759fa26770591d67e9b3db541dc3ba0d133d93129e7692378c7c3b93156c4d2e4fc25525a5cc47fcb4a9ce414c831ee8e2cab89de463c5db4583af57226c3aae42b89e6aa0c49d1d4ca0a70c04202e1968e190a3a891363852644c9b4c84acfc1dd074f44cf73115e2f503669c24a881d3e4a0f6bd5ca272313f4d89919abd38426cf670a54949c325a7a27151457092a25a988f7455c850cfc258d7435788b12b3f4dc1d7f0b)))
(br 117
(br 95
(k 9 16 0xa92869fa44508a72858b0121627e8b918a92448b9aab417243949c2274a92bcc60af546264dc9bc4d16a90f622c96a78e822d5250a142a6264a84dcad73113a8e124f051032d4a98ea0a40c7b18c7322e6a851277c927828639ad849586315e7b22e2607fafcae07118084d889cd53f4dd1653142734880968b62a9c25572af2465144925881578215a3290ea3bc45729d1c24a4e1249452474720682cfe2257c3497268923292221a60248c14e142aa50621d0323a9ac4c8098c8993f51e46e10258c73580843cd52242c31897472132370a0d5a8d10b418a393f85a0d22123130ea44d228b26a22d0a835484d6563c418d7351a3893bc50a834e9230f62e945429cc1132525c74468f6928e12e88d1ed0a8353870a341fe62789092bdc2951474d4ae9109b92351386468587510c25a0c63a3931384919aa2d5abd02b4873745880a57451314b602446569b15a8b898652448e93791ab49b8189b13144536b5226af09bc4e3aa3849e8b1340e23011138ea8e38646ad3192b51d3718a81cfc3b903431c262c8c76a46a8891d449da188b11b4348d27a38812c685a066f10b81c44ed1da4ac8e7e51c8ea0a81242ed24f111da60df323a2aa4a2a1628b1d21731769090e449de298bb68e38455d4721a133191ab50699)
(br 87
(k 8 12 0x2161293ac4d36932220c61d6269b12342d2a42d2350e4289a0daab91135c913688ad1ed4e1c4a2a6b2b26aac8f1246e19ea26ad26a85850e46f13867a22e95d44f1898ff48d0b2874790ae4a28ea929139aa16d141af4103433183dcacfb918809594d6724d55a8b122d51354e522569573daf62625270a264390b8292a8d2264f495d45217fb547d889344ad9b9398989abc4ff95af50623a949058da2f3728e51dc2272918284fe0a9194848ce470cf52124a9ed2e3b0710e70a522450182bec4a448c1672809372734b8ec4d26c5)
(k 9 13 0x24c9f11b4988d9488d43b448891a13ecd44daa1ac831135491ad5949214fdc2b9087cd4ffa1a262b6462a245a7ee127e46d139cc1489a0a4a9ec43e0a50d3f7fa1daa2a67fa1c57e26819ec82a524066a385058189121c9eb86468b0919f8874153a44ca3b850545a0d1a0e691102830d120cba19480a067940c744e63a4dd0320e421228194c14257533992b23a94cfd06ff091398568caa93444fe427741c8d3214b94d6c4755248901474f3130f220a94aa41de0a9112279a890545cdc43a3a083a46735351e0b1b048c163613c5b7d8948adca5194960a912c71d8384192266ca48eb850581cfd26c527e2ae4a8f2f1316567d8fb0b28e93f918cda395751e6b2b818d11a31d123ababf2b8989e95f68a3b132069f1512c29b9f68d9e90e18a9a9c33d21e0626f234d626ad4589bc8c408974302149d9eb144299a3c90ed1a1c3c668cd2587925470b34b32b04a9353c9c4e19584c90b4368a7ce610a691ec8fa1c2a4e1a3951385fe9ab345ae7e9b87b95c0c4e56b9b9379ac4c27502768a8c75297f882959544f266c748ea0b21b595110b3f08d42c24384ba38a7497432422434727f595158a4dcaa8fb336c33f55e6a51c3367ea3d846693a314f32522757a8866d1d57708668f32b0711e6a284a429f0f29099b3fa1c8d06bd)))
(br 125
(br 95
(k 8 13 0x858bd53c8c0ad36cd60627ea3a9e47090a929d222655a40c5095f250fe85a545e9234392b48cc6a764b34256a739864a849f8fe950c59f909a3a9e46e11314a52f4d52356888a5f31809154bd0b15285aa6f764c4c70931385aa265252544c5aab90e69292a35573473a8b91ec5397289a3499488a72567313188c0c264a5b56631380898b1c54e4a4ae024a94e731314fc4e8e7075398c41c9953c0c8ac4d929b142117252bc6690a4bd314ca9d22334e119a384c54593b2544c4c9c29525e18a70a064a89abc459293851a21d2a3d9294bd32a76492f44c93a128992770a848193189ad49fabe02113858ff3110e1b59a4c522d510110f3136cd45388b45627290959f91283b844d6124064e24a4ac9d1b70be55a93)
(k 9 16 0x24c4488733466a4c6688ca6a5143a2c22ca29b988ff22b138089faa49a9369d22dc215287152cd03992731126cd22b13af89490f3183a6d6ac9043911205ee6698d131ee836aae446899669290a9cfd0640527217f845b249b202ad899294ac97a5c94c1c17d17231074f88b64c85c2c51127f9c221c91a0689b855a1fa8c9cc91bfc2266240ce2cd22a448a998c4c3d91291b859244c98a2621642ff28a9faa21fb234d66221642cd2063368a90b84326527f8ad9a9434fc90d164611998935495c2cda3c2506bd14e8584fb146294ec9a9821c9966b24358e1648e12659aad17ad10c92f68a4b5c2c50bd112e164a9e4620256b1448d1556af42255a1394066b152258ac98988d3244c93e132a719b0b649cc116c98ac4d36334172a29d6228285ca8a43c45294151a49d2370b142458a2b4a7112c543884a8aa13a927485c2c90ad848d19a8489c2ac9a24ad7212eb956c8cd650d454fc590f656c244fcf735538ad19a5915a68cd616bd41844cea82a6c4083e4ead19c868be44b9f2e156b34194996696a1f28ac0483b855ac90896489725ec928a89c44ea44cad08b89b265224e1ec4914e033f41e0a49d2d25c4f52164a033f0c990c1dc2c549abc3fc3fc4ccd0993259a89a6d5221c25e5225e6a91c4c48d32cd091b24996692342c4890f3589a2c7f90e4a87cb24996691589a6d5a27e9527e919d425487919368d252233319aa46a3af572c7))
(br 77
(k 9 16 0x12a80a4cad0769c29f23686b9256099669934f8a827d2b4ab143853eb9838cd1727b99a751073559b05095a0483a7e86e1418e14542558b0704ab8453c93056299b3f49abc4391a648579a33f0c9a998f2525501499470a998a2a5144c97331456c72b1314568e8b05f4c849354469ab05578875ccfd06bf20a8e99a10e8d3857223a4a54754ce183ab59213133657354442360f1d12b8e87b64926286ff131318f6c924cf266ca49fc1418d1a4f8854983c99b2b3db842543c98c648c9959ee622547f9c2793362a0638e9e43cb360e9962862cc421699989098aab442d1a1d4cd3848798ae58e4050b325054444990a4cc744a59a24612808d52663a6d1aa2859227f294d6131513f648c984a220995398c2654e938ec1c2d63a2a4956490118a5ac747b96a5398c64a035311180c2d33315fc0c648e15c8c919299578d52e58e2e49a89d3dd6a4441e52256a03590f731abd8a18c9aab58e8d13d5153507563cb55a1e43c49cd6cea3c4c6af62b252e3542026d1edaab91c23ddaa194794cb1422d8ac906aa1c996283ab2418dfe85a655a5cb1c206b51c22d6230149884c05aa3b45ac74978c52d623014c8a718a4a8eaa964afe6219246cd44596a4a480cd51b09ac051a405928b62a9c8088b64a5220285122d59a885cacc90d59ac05424056abf2527691a405aa3b52942d322fc94b1480a168b64abe2b13)
(k 8 12 0x44c2b4adb14d118a68c562624a4a9433584e63b052fb160eaf23a8087f0fd669c2c91c30126a9893141e4a80a269150891116264e1368d522d233141c6697344d17155694528a264e1a3c54a191a414d141a0220a832b5014acfd5ebf2261a22a59ab51c2253310d69127ecd12e44cf683b86968db154e4d5290c998b340d69153c75130c566882a9e3a474c92651589c6c1334312b3f66c2d7e26ae110668883a1c43b855abd11189a52829056687b17c1265fa5c1c3dcac9595b1370b14548bd2655a09964a842352243ab6124d4c52a45098a2466b158982eaf4c90d548837ca48726592a1091a0d3248d92a902fa27294c9194d5aa2272926a1d49985cc592ad66afd1703)))))))
(br 100
(br 133
(br 79
(k 8 16 0x18a20e3b98e737d996ff14228d96af1218387dcc52a9b1361cc4c56a83b38ad31516d70d68e9fe4e45ac85aee3123719decd18a9399a3bc3e546cb5794752daf1718a71936041cfc80d3d257db14629074eb2d5e668cd3144192280a744d9c6b56bc1414645bec7d9deaf56927176ff1257d9de41abd8a3344fd06ff719214c53520641a2c414e24a92e414cd419f63043e8f3251827ca627126260a56969325a9094798a6a20e72e36baf465851b2e2a334bd2b64a0c165a760a35c97117211770520e41df6a3628bd2b52ae1)
(br 73
(k 9 15 0x25a7bcc425d333f3057ea12d412ebd5fab42ed423ec779071e47da8ceebb62862aa59624a6588a9948989a8c3de26a15fa44548994a8955fa3a2b4b511d83aecee142bf63a6c24efb718ef6389d2247d9f29527e7e9ee8b8d5828f71ef130556abbc36a5532a11f22562aad5fb34254cb5487db15463bccb146c55d860a54839073ed7aa3568449d4c52f4629128d0551e6629fa54779da1f676cc52d4c8ed45507929faa11070ef3aa5d7aad5fb846697a628e14a92d3dcc125cfb25a4e9829b29622c9d9287dcc4c1266e14aafd5ad72267d890aa441af60e22f1312e45e26f13ec49de254df7076293511320f25a989741e7e0f9b09828340460c4d258ba045690144d2e7ba2ca1a8e9f8a3a5d0745d06456263e64abd5f9070e62ba04bd12582be42f5054a44498a264bdadce4808af4f1f713978969e496bf68e8b28e24af9a5c5dae272d74fc35d7a8bbe45fc1c15b4394a2619a90dde7e4d5458ba5ddeaf)
(br 61
(k 9 14 0x4b8d71f43ddae975ab2c8389d4b8fb25c4bc0c3ed9ae36389525c2792a7725a40498a652ad75aa6c4b9ee1ef13314954884bb8d9a7083bd9a899053e98a4aa5c6692ac74d83de26911c6cd38444d2e9b50afc32cbf19620ec52557e91076c9cc75fb85522fc3ec4cff18a5f8bf314eee150aec26d0720e2a5369709d938fb7f9c226270cb49d4d9dd8a12ec52022652acd04aa5c133314067e774dad4bd7181e4f74ac9c4b9ef1312a8386a8994acc58e9b1059f88b2268097a4ccfdf620d0117a957c88344d25405297eb3483927a2897a7876c4d011f6959fb857ea31ae20a3a9394d5457ba8437a6ad7418414ee83b143b4ee83afd763dc7b97e50a641de4f050c57b9578987754e0b390ef4b8817b9134bd051224693ae111391a64ef450bf4c8812a60b47658fb20c70ccc82882a0d1354875385de9712107d9cc16a641921335ded720aa589fc150625e26774d877106458fb41ceec520e7b855314f73bafd46af)
(k 9 16 0xad12e14796a7ea941afdc60991f6e3669ae334d72648d89ab46babd1612aa90f9548d75aa3c2b5c2971f218313479134b8990f995a5ce6af658385963857ea9226485133144ca55fe10631517132fdc2a11de89899235962268b23d8a0c189c5c775fabd761c6bd17b611f6c72967da4612341cee3ed8eadb887db8cc55e9a42f5c607583aa48aa0e44d2ebd6287893f7bc4d7e911162fe2a23e3de26c50eebf3ed1215afb32df2af022d8efb568489d49925af90eefb5f88325c9fc0445a7efb71b34628892b626454287573bc8c56a5d964c53f18f1512d8a87998bc491a7e8abf57e0ef3f1169fd1df62fcc71dca58bd2557e7915a9d0e23ed2b3f83b85465712e51c7fa7f130fb66b8d1619a831032a6a3a7ee3669c225f4552c98aaab08a1489c33f899473e444e96a3ab5ae8b5f8a3aa49116a20af954a3c1eed75a84ca52d73855a976589512a25ceeb50954ce0e44d2ea90a9a0d52bf2964b8994a9de1dc3e4c1929de8b1c295568973e552d74d91314b93882d4c9cd2e0e415079fa0c83925405ae20ebf25270b3460933839079fc150625e269b12e4562614254d36813994522e82d4d4720e609f33341b2d5e1064c99627e8362abc418c5988bf7caa444ccb2fdda3fc9fb848aabd8aa11f29b5d84d9949f8fba3a96ff0f1629c61ee78d1c7dcfd4b5fa4422df612abf93878afce38b8ad122255c2bf63c5499a3e2b448afce3938cd8b85fc9ccd82be4718a9629134545855589bfd5a9724e31d17ab854c9d17a98669fe57ce470cc52da5896afc7ba5aa91c27fa568e2b5571da244cd386b6a11c2959fc1d466f))))
(br 127
(br 101
(k 9 15 0x9f939c2990ea45a843e9367087d4886d50abc0eea72269ba2b044592d4e4ea10ef9a2a2a41c838a3aa9d448df34508b27d4290a0270c555e12132abca2a85828d09ea8ae10f6a1918754160e21c4c923439191dc9f2ad144e60e48d438c9370560a747da464252d48dc624448dc6878c9070f691549074d891a7c9b0e19189b3865e0c6e326c98b84fa3e47095c489369f24687a1a9d8295063a990f4de064c686424a19e64648c955185328c63262793dc1b53f0948893c1c489424a50970c8c50cee4fcc53a123a6a8aa725a9528a1c691a64952461248e5a9f5d84f9030708d9688d066912867a50d23a69b4536568984fa86467b5782965f31bdc5395e4853f2324296c1ca29014c49b4ea5a57871d35ee7b54b145789522e8d518e12648a98270a35162a67ca6c91aa64c5f2a312a3c95e4da3a9920224307709828d318832427bd4d130c181a2671a6c839f2a33792712b230ea45893a46454c598a9c8b369454549560d4c60a34458da22e2a1dc8aa2c956090328c44dc28b91cbc9784b50951d0c9ebf646f943887146419433f5163f92720298d0cf220c93bec84c8d0f15146484a3418e13f89d246719b50ec524e1b4e221d82305c2954fab44a8a6a72811f22a47d3da543d83e9e4f731a354e18c809029d0633ba655e38c60a340c6f738d831d12a7bbe43de5624e7d71a267b4791541c3a8bf232466320e6f091c5d1af9518519032f2a626473979b47b28691b04a98519de5f4b1bc48e86f94384ecc481a86c103d9832f3bb8c3d84acacc643be536b5)
(br 113
(k 9 14 0x16b190d6485313d921425f6c515a1e456e4280c1480860d350590a556a9b131628c5548952b51644c7b2b4266833b8308e33f4b89fa0e7737ad53618a7726687266d718a548a99f929a1c1c254663dc9df6a3093a32cd4185a9e49fb3460a54c61e5091ee3c9828498cb63542575f536329503e99b5f54866d6e321f49487bcc6bea9252a6c9c334adc167e535ee60c64b2b53d86098c668a39f893ad4f260d845554d514aa2ab2750cf21cc634e831a5582590e61ccc614d3da5583097d92921e17a9f3891a3ed0f3190991d0c21d2a45431a24c148d7b192be4a9aa82a46a94582fa1c4aa269098c5492a254793193eb516a3550e4cc4ccbd2ac14da9c31899b54954384fcce0e23c488aaa71aa4aa1c9b13e98a0e3d90535495438f941d376d5489fa8c28ce29f0a327d7a4bdaa871464bd0ea707da9c87978a79593d14f3f91a56320faa70a9a1d4ed514e51ad49e92d306723068a8491e21e7b1f691aa66353891b050910796aa50e95938a120e9f28a3c89f13e519be7e84a449b28a948f24c65a84a1d8abb)
(br 125
(k 9 18 0x384a9232b51315e94d48d5ac716a20aa92d4d21b59a48835505515525a9134158f3f0a99cb34aa18c571ec6696482b1d3a4543e8d27c99b273843db14f22f4d50da3da46c533612a71054e87b6686f1c29f568872243b9ed8a224f9105408ee549ed4eaf0a1a262332191ab58e0aecd0ee438aead578a1c6487a42e12a6831214aea622b3119a4252b2b4a686632524695215a98a7b2170c4c94a3211aad31e423844ac84cd84c8d4e8b09544d5a272183213fd4c18d6a2d49560ccdae1823d9dc1c48399c1d5e1e41e49d99a1c3c895608954ccf67325694822d2b2b05b6091721a987927490a0ac19998c45915224c1318772a4af3dc4d4e9b1190e69f4a87312b1938426d19384e69f2668989b226a654c9e8b5b0cfe468709090f4511260c157a154795a899a1c99c15aa41c99a6d194a98d4e1064fc9c4893d8a94d0bf451c33d91a9c389533562a918d544a1c27cd5a68d54267b0762aec2f4994a853a1d6ab284ccfdaa18e45ab42649162a7c98927a6b544a8a148501469aa5f8a93f27e8127e2d4d53169a7722c46b1c3b98e8715a4dd8a9f24e8aa6215a9f17765232d59f98d124dc2bd0c5e9294855a4c5434a8cc4e8a74dd5a4a84aaf498ab6866328e50e9a18f432a65250ca931a34534e15694d4858a9f8389b0634dc54438c6355424e5315346356c9df227cd515a6293f6b9215146322c449f33f53d84569214c52a2354ec7056d0df229ca2b14a3099193128a5511a2748d53abc254a9234b2465ae4fcafccd36b520224299a6d4e4f9234bd2714d93a5e91a9c80cccee54b14f6a3)
(k 7 12 0x53b1446b5c9f8d5988a735e466b1ae8b1ae629ec5698a9b2264647718d4e2a5133d8454973182fd2cf6a74d8a91ac7b1311294c5c2416334b12b2b53a2c8aaa64dc82cfcc62558221ea73da6daf030a7a9d0727a56d4f2309f29dc32b1531ed4e43c4d8abb))))
(br 145
(br 79
(k 8 11 0x3bc6ba8c0a344cdc4198a50c9d5e08757b1420cda4bc9560ab43164218b2115a8745a9e124f5052b32520a4f57af918a568ad288ad316b254a8daefb0d520e958489550857a12fd12757a12fb62aec769fa49d5a274c512a3f58b0912a50c9d220bb4a8bb3f58a3e4fd56c250e0ee9aa2a8d077c44f192a744690e9aa4a24efb3f4f18aab45d8a31233d7eb155e25451eb29eb15050a9628871e55b2513556be5aecb176638ad036a1d5a5dbee126684d636f1098a76664d6369f8ad84bedaee3)
(br 67
(k 9 15 0x1debf048952cd9f89ab34f2124568da3dcd53a2b6122b4a10f67ca9d5e27e77909a3afc44cf956b1c9087ba28899fb454250397856c4cac961b2a7acd0b19ee7ae10bf0e262d86cb099f9614c428b84316325f95b09a3a9d16fb07c8cd77a2cfb5681427b66c6cf909d22d094abed7e182ef1ae989f2335df1b24e3e6364d54549d3a25612fb19a3e6128b53b8c14e45bc58a3e47b6b854ad4a117a54916c508b31cae449274253f7cab42248d16af91685e98a82cbc8d3e4b20f93bc9c3e6c33f9a8513e612a77da8c4083f9ed2a2349d4594623448a541b6129d13136a2c24e70a75dac12a63b8f13f516c55389d1fc3ba06a712a8aa5c5393a144eaa30fd4bc328b20ea53d14928d7092f84a2c77a6a14298d0d3584be55a4c5353b4f13bc78c4d6a1fb530f6929dc78913769577ea2c489421ee8a0aead142c51429d03dd14ca8d70bbc778633f51a5aa12f957b2c234385da44d2aa95f88d28cb5255961171307148abce1424153135183da455ef10f644d095191354bf58a25489a620be45b15c284cbc8d071aa4c5898c570bc4235163b97e83bb4468914258afd09193a620ca8d18238a0e9584be54ebb)
(k 9 15 0x2fc70916264629fa76a448b08b7ea34f957b2c38ce154846b2d5ebb176234fd3e596a3035d6acb4b83852acb3ec244e165a857e0c52fd2270aa471a262fc77849c2a15d8899f6c52264d4a3c244ab1df6bf13f7d828f094fd2afb5fb5d4609571bc4fb15b71bbcfd08b508a34c93a38c609325ebed2a0bd354957dc646a8fb4ac9cfd3ec244e9122648d1029d2559651882ad43c9f2bd1e227b273ea55c6d715b2be5e9331b7185ad7d052f45ec24888d5989112ab219f845a24992549da2b1c1c66250cd5f6cd1e281845bf4ed658fd07d5fbb57612a793053f12fa28c59fa2ca2c246297a2fd2a29a512a53b357db854e3c4fd1137e9da20e53bc58abb0ee839ae534bd33462b84235c25ed1411b15194c59fc24335525fcd54efb24e24f454f5e255dfa7d94b23b471f33d8390718b3d0a162c84a3a8a285dabf77b2d5e7b)))
(br 139
(k 9 14 0x6ad6cad8ad3143dd7e6345a245f98a9722627c1cd3f0944d2a3bd1321c225dee1041a26f13bd1283abd8a1270908d49b844190e70aa470a8c3c6a6318ef8d860bbe66af1e29891260c4d7ebb08a98aad23635ad5e27c86b99a789f2a90a188ba2b360235d1378ab58e24af91277c9dec110e66c046bbc48d8d63e5263e477b351345a8426287459f2a95f822ad7788d77ca2d462547d0a3378ef4253e911f2875db8c5a84aaecbf2d5de2ecad2d5da18aa92b443ad5ee17eed15e56bf62a15ee12127090e57bbc70bf60e07321d5b090955f95ae11fa5495a3dd6b1307e9ee4ba18e1476663f51d18b0920a8ab86a654ced3f626af4b8ad2d426a9310e9556846a1d6a0c6b52355ef713e4750928aa5c4e6a122af23c97a1c56a4c9f9391d49d134684593ead70bb4469424e9095155a35c4255a874a8d75a83cab4489ae954fbbd820ef4a88756c245aa122563dc87999468da2abc4c4c156b5df2cb)
(br 151
(br 73
(k 9 14 0x2fcef1057c9de35c1f2ad84d0deecb0c7779271f31d0c1768877cc25971b0cb7ba1e31d2710f2fd4f1d1272a6024fddecd8db8c628a129dde11a77c2477b357e17e29cf68db35c63bc87a9c3054ebf4dc0c6a8ea4c8bf0b6a7af93f8284fd7e53c0425d8a5fc45fa15f2fe233f25c29e37317786b936ad16a99262bd0bf9f92f1118aad89b9fc15e22349b22a1c49b9888b1dd82cb3bc3891a54996d776c4c5094e5f8a12fc4e60aa7898a784882a9d9a2fca75783155f056b8539ae29cd75ec4c15ea74d84da9e26314bf19aa7938af1c42454617c6557b149b6bc14315af4d3d85da542a49b53ad446d4e6baf45f94e46d3f4c84895238a9cdad598853c4c62b5caf1ae57af429d3f898a7668713bc9b98b540b5b0cfe4e3898a4fd37054484aa6c49d7e14d2ac9c266129b53b540bb3ba6e2614291938bd6bc15822b4b51273b81c4ad9aabdae75038cd59a6b8bb2be4e35612254569fcef16a35d5a9ba6a1c6b8bf29cd714eaf93c1454909266d777853d152593af5f2fb)
(br 61
(k 9 16 0x8dafcef1eecb17e3dd5e4d5092421668a84b844e99a41460b852a9b53bec09560a9dc22fc29dc2ef5d87cbec3ed5f271df1d0af305f6305dee165ccc414848770ef2770b144fe4e3bafc578af22c9395e4c93626e673f6684e9dc8b24e5793613a9b99cfdc23154b84a9c2748d11a44b155e2033f5a84c91245b148d13f2ba557ed77da8c0e1a98cd4e27ea9152971294152eaf0b53b905384974a870cfc4167e6554857a3495315023bcfb4ea9d3612aa74cc8b1315496a4555ef10af2d67a2627722e8aed6582fd524a9427717e87070bbcfd13270bc43c470d867f055f87d3861ea75d8bd17ee13b41c2952f57e26c48c14bd3848b62845cf5aef12621649b04ec450153c146b87726a8126d4ee19fbed471314631d3653c87c4d2b21e9b19a848c5709311c2c1212c54dbed4e384c52a44dad5970305faf4c58e8bf28c5da1c41454bc42cbbcfaa7898315f63dcfb5aa7c7b9f63157ea321e7da9dae27ca302dbdcefafa1e4d5f6a71527d9debf6683ed2ac119aa92ae57d291e280c154e43d1b404fb6bad536e3)
(k 9 14 0x1f27344c6095a1de6b2627f10536a9d7f030ad0c1a5a1e7da9c84a62bf8182758e458494c552bf1f615a8b8a91217e6abbd82a789a6c08b62a6e262f45a8f76a98a3554e16aa740a2456909539aef97da8c8d90f3145498a7e93f4c446b05dabf8989b17e539b489089539cc9fa1262a8df6bb0ad0f2b517e9d3b91629cb52b4da25444d1638606ed8a88b3bc3855b0311676c4d2e0ad254eef73bd13226849c30360829c84ab4bf8d9097d9de7328df2cb1ae28c9b2eeb62f4c504da2df6779eed59885d94e4da2e2a17a2fd2aa70f7136ef53b558214e51977271f6d77cb8c1434ce1ea73bd763e51b0c125e66ef6585da2493a86f904dab456a1c939af052f5f21423854ebb10915ae1539ae9b609cc6b85ec9d5a15ae12bc4a98ad744a8df61c2ad28c15a5aa9d829b15a26ce160b2e06314d517a62882be5371d2363bd164db3422cde1be36224f97db5dc69f)))
(k 9 15 0x5fbbc7791d23ae18786b8fd70c1c5fbdc8e8877cbbe66cb19626ccb839051e31d87b8c29cbf8e9ee47465b85e217ee332df31b1c638d4e52dae23a82a9d370314e6089b98a124fc9d0ad5f9b45e8c546ca5c229cbf0bf29e62cd1465f86297a4a8d246cfc4ab054ee127e2a666d788844a0e609a429d9a49dae7b27e93b560a0a78db3414e9b21cbd92c242b4bd92a66d71094fd464fcef5f8c14254f277cbec3f49089b4abbd7611d4d90570c3c35c54926e199c1c83907286c118dda7cc6d96314ef12b45a9c668b5a0d2b45b5c669da77a6c8e89b21dc24451d415aecb8182a58a1f5315a88b5eb5c29e4e1829510ead0c14aaf6122549398392a2aad1278a92abd6bbe47c91b49daf0524a9a84ab060ae17d81b58a5eb5ccd21e4da363ed1b6bc1446e1217b2b6bbe45d877912bd315226688b2ed2b46ce646dae335054dc75c63bd1b40c2f4953dbec46d7626e0624ec141c8a8d74aa6430636242ad8192583b8596ed02bde307658cb8d8d732c9b818f74adc62363cad45d982951eeaf16d1ee9162898a6d6a24a594d57ad712135d7a11321628c1126bd4ab85f7110ef5d8a735c9099a9b818c528d9643d07256f771c74819076590f41dc62424fc9fcd636d71078da42e17dc16a69f))))))
(br 94
(br 133
(br 95
(k 9 15 0x8f28e25aa96b91f2ab3f11f38e7e4fc792752d77d1dd68327e838eb1f6789d7351e275a049f98e83d55223ac12efb989d7351315c9d645dc2ed568a7bdc98bc4eb8e8b915e495c21d5728f19a50d72759fc3f4f15c99a1e52d709d683a3a8cb195e6b95a2e49538c4a9729111354b5c1323ccc4916b9c25ca262273f75ab51653c91d14a7a2b350fd449317cd1c55547274aacfd5227f472e8f127f514c43e98aa94c878aa4971e49156bad068704c4aaeb4192e1d7231ae75c4c9fa8e4ba0d5e44c475479189fa44a624f5589bac24f454fd4748b8c3ba4e58d47439515148ed2c99d55470ae43cfdd6835484ab34eb1313c5117dae441cae334b925e8e8314517329495023dc8fbc4fb9a8fb9193324688cfc25e9e4fdd689a4f3512e63a4f2faa818f3388bec3094d24b11269f458d4f4c5277d9c6950eb2ba0e8e910579f9311ee77cfe22919334fcf1232f79a8ef1e277b8c83a3c75467b08943877c7449df24ba0d9a1de4a8bee12265153f77c748ea4a233632334f27f557791d4c51589a45463dd250b69523221eaaef14583a4e1c2a2a5e8e8314352e523be6a44e5e8c8779fb471112cd568a9120e44dee7891977c740f9a597e5e1fa5fa38b0d1d4d5462e15c96a6a7ba9b5d5e545313c4989e287132789453c4c2af0c2194fb46425ea72d98b5c41e523ed2d3c66225a9722c8544b843dcf189877778f91f355464f141a455a93)
(br 81
(k 9 15 0x3e5a2b51f30504abfe0e77883b14d18291f0871a2471ddd713147989f225aad75bbc6895a3844897d5b6292d778eb2bd2a28f315cc1de23ac75a0e47ba483a263c4f93ac5dc4cee47b456b4b0b9438689dcc71a23c55a878983cae4709e2ad12a1e5e244d5ac777851522359ec3c4ef629722355a870ee2b4953596a1ad1a9f83c8c0eb689722e5da773d8758eeef0f14162ee31a21d6d14e91e444ff718ed0b2f15cc1d3e19b0738cd11fe3b438e7e2e4e9a1bfe0f19226719c24c5155c893c4d1f758a5a8ea1bace10793a91652dda88ae60ef12b8569a323414f10ef1c2ed1c6ff8c8d18285c9d4611de3b8b23acb99a9e45c98a9aa75e25f0ef32a323c52d7192d4d5a223e83bc5727b0d15a87c9d6e33460a115a78549d60eb931489b444c4f2ad2729a92d4d68a98b8de2384b91155cbb4454ad83bfc7fba47fb8cef8c90d0e832721e53e1d666a55d23fc96bac474f2e11233c5193c9197ba458a20ee10e18c9e23fce196a0c759c295049cb5c2ef10e9683865a9378c4d5a169a78772b6ab3f0a8a448327e9e4c551569214c60e7920e1ff313855b2d07727e9e27e0e21d5af103ecb44895a4f9e5e2768857b88727ddf195ca5c12ee16291e11e795c85c95c335a25ca1c2b8751727b3bd0f474184b93f888b94095c5ca1c5cbfc49dc625c63c657268d547192e22c71b1cae20c8f222b943927474885b44cd1491439c2c5226d15d8d10d193abc41d2a1449762bfc25d8ae10c78c9a249c63c64d128898a22590ae798389a9e52eb94f87097257096c9dc22629520dfef90c71ddfe2633538441845cc572ff4f88f1dd265110e4b5c2254b97f89389a5d5afb)
(br 93
(k 8 12 0x12aef22644daf231d27583bba626296936bc145791d44c957491368821dd6a90be41ceb4a9de89abd8a25449bbc07775d2d2628aa897e471356bc4479de23da221c4c4894391e996bad4749310cb516b9051a2304f1465d287105465a241dd2779ae935790720a4650ec51d24647ccb50ed75484a8ff7490f190e13acba76875c1d134988fbace105f919db1343bc55a83041a1c9f11283abd8a24e21d0689abda20e63fd0630626571133ba4c1e48344a1d5a089a3d5a1cd5e570895688354a1c96aa2608a9cb5515495357a4daefb)
(k 9 16 0x5ac8c51d2e51d5791a0a7304bcd5f681a2c3883892a730fa3892ab5121474e6989e646484254e69acb5f6e312da588292b4b4692e1ef2d4bc2dc9c4aa4b4b07949495a8ccdf693161919510f21e583217d83c99a851f7518c9230b528f25a5bec9999aa5c66623047499b1928e24d83059c9674e433468c14b3472a28ca62758ba3f482bac7098268be5267fa474b968415d751075d2d6a8ccc4669d3110a21fa85274f675b448c9a2c19aa0c0e6b935d3e35c90bfc7fc4d5a1e27dab435e4625b477da7dc6414f11de3fcef6ba5d26c709f2b4d715a6bcd4e635e2618a9735c8294b88a7c1664653caacfe228725a3e64e41e424fd0eff14f49cd73d8c52e4ad35c6b95b774bcd5061de6bc8c7892222ef1569ae2e4d125c4e535a5b5cf7131394a5ae275a23bca3b5e462542b5113ca5d212c288c4e5a1393b92a56bbd074849ca6ae90ad43c4de2314a3b5e0a837589f1cc26a9f829e28b1e22327895e8e6b8a3bc50e5b0711cc2556a6b4f89127c78ab50f230a2a2e0e25473939aefb12333545246eb27f0712da3a6ad74f95749c3ade282ce475983351453ade28c8f93ae0b4743a0dc63c456a3c93b8c51de2ef35c8985a92a6b17e0e24a8991b056bd2c7884498313182e3232ef4388cba4b0c141f491475a217dd34b838ef1f254e72a3a6b056ba0c41a2644d8a1e2ad778ef44c77c6489c15ae9724e24ee324ed1aa86525c9aa968356897a9e20f21a9ccc4bcd493a5f4b6bbed26af))))
(br 127
(br 93
(k 9 14 0x43c4c41c1c8387d544a7ca49ebe50ee30e14388354b5c484d11aee1439072c2e30fb2b31a9c4186aa0e461bc519c49529c578714f89f4a94f230a929e468371c6429a8b98ead418c508d43ab6261bc315353c91a870d52350ea90714392a1c4953ca7dc62264aa3448cf922c91aa72d41aa5ae3a484a1c224eb43a34398adc8d130c19ab8ede2242b8c6a9b05153e92b38dd67953c3c20e66918c53462620eeb1511f545adc8d13539ae1ae53cfd070a32a50627d2a53bac2553e4fd452b6b0d454f2371c148389f5384388775a9da223c388714aa7c878919cd3e1e4c6a77188ed44439233191aa72267488943aa5aeb510749e7a82854a1d1241d2713557a1d2a20e93abc465274d4e29f688931aa8724e48c6aa458e17d0ea31129f25e93a0eaf62815d072741c8992a44d161f42ba4506c709526a83758398f3210f33124441b85128756843847916e18992aad10e458894693d4b5f2a96b841cfc8b0e262a64839f275a34419164bce75307d358389c27939a7c07951cfc8b2f93354d2324693b8dd620c7344a1c264709e4812a88c9aa952668939844aa470a1254e62d5438a2aa2264bf23454464aa458f3070f28912f54cf2c13e98d4efb)
(br 125
(k 9 16 0x1531219ba462a270cf43a889a8c86668313341896a42a8944e64b51545b8c97a6e26b151c225cc1a8c8666930ad548ae2b4c622493a329a9e488a5491c14a8a47214f84693eb928691a26ad45b1c08d489234fae426e8392f23359132bab516224f915b0721c385112a688a9b215c9212aae15688968a7d0609f9190721ea67110e9394d22e0e9510e838f993a0dc634427da35524e0ca4695e6e11b4d2435383897a2690cdd2ead49abc243538795a10e7113d2a3353889eccdc2794f8a19e4870f24e8956098c247514d4f29f7188aa7ea893571ac6a998c24291bad0e1c28d1e4c6ad1154d4f29f458a9c8513097206ca7c8e1a99e48c9353895370b344ea4648c8c97642091d9632709198aa6a513c921242a8c8e0a9f0aa4e9164b8551f4ba1a47d82856ae46922a7d3c84e9325127af90f2971f222cd2545aa896698c2ca121746ac25128741879232cd0e13c87157842944eb2ad543ac971d655a89164f51911a898482a9e5830f0717588b3e879304e69f08b152979888d4642895509908732bc8b25dc260ab45448aaa28b89921a98971168930696079234ae8b0ca449c65b9f84bcfc449e4c199b5d26a70e11c58a0c65f3ad075c8e11f345055334a3191aab91f246b8cb5d1d0623293a5497909247516ab146aae5220e30720e9511a20ca2123094bb149192e25e322674d51e0eb94f96523413e7998a42eb1213aa5c09f3ca7e7538c1f49fae6ca8b98897d9453d3642510f21452d548234ae832552225b3138be4419214251a55483212556528d1072d7c9554b490a35d64fc4191e20cef2d20e53a2ca21f24dceb2d28f094bb855aa3)
(k 8 13 0x4e51d16b3111d3594e2355b2323a82a2c6b8438be3ea2468b054e26ed711d4ba9c4b983053585f212314b92b4d697518b926e9590682b5c18244953235af0f2b9058e842a5d15085448858ac65052572341a9d17030609f28ca46af087a466327d6a0fa79246cd41a9e56254a70a795a0c8389f20d4f2308a9e44f90646a144c4c13ccd54f0f13e1bc8383a470545b8c414414d693838e131474ad52318b05419231234f9232452a0c7332af2341c15c62e4c52b46296a3160b0702462e951079fa0e0ae3518a1ab4a19c69f1261f287334e9418791c4930a19c4e7234fad426a794f92b50c21ce9a8ad471a8650d0e27a9a9c53e793992b256938cd9a927b5a469f28691a1d062535b11a93b8d270f1c61c6938789fc8446c9d2323a93418834752312154646e34fc154eeb)))
(br 139
(br 117
(k 9 15 0x11335c0e946a26f15c905629a22268d415ae831ae3c50535d52244d120ad757aec314f23bd6a3a50f20de235d533e44f6a31d82877ad4389def10e262c15321f2831536bc14f11aaa9c3d2a384628ff0f1de709d52eb320e7191f4dcef41c829e2e320e719377cb45062e46a91ac53449abc505488599c668ad45998a71c148fa0e779c668a26f19c9053c4829e2c51e2e3089a3e8d78b45761c4d10e3a8c1444d3768bc63aa30c524678ab4a6a8a3c672a3bbd0644c54a0cd112341ab42355a54b5c254c57890f1070528af154b8d760388d2b548d068d0e3828299357193941a35e2c520e77a263be464c43bd1346d15e2ad51a1c314ad2ecee15a2eceef143dde414f1719056b8f10f13bc9c7889182b141e52eef113255e257598792d46082bee69eb5c51b8ea305145779a271898c4c3fa8b3759bc63a1059b9053c50f9384abc5c2b338c939520c159c9e0ad71375a8b38785da55e2ef7c82f922c511d89b4448a3ae301ae5b134bab4568ee8390f77aec17c838384a95af177abc2a21f65a9aabe0ad746a4c418a93860e43c9ec14f11e295cd42556a22477828416b67778c9c15a9578b856648d0f125254599c6a22348388c14688adcd5664183fd45354abc5c620c41ad49e8e325a9346959224499076112a41cf64e2b67727ee39ac15ae161468f3231c613d989e5670f1063049ea627d27a4f6967159891cc415d0639b0452d239ec452ab51464b53138d665685dce4b59774514551dc7354abc5de9f)
(k 9 16 0x12325d392631d1ae35c57897708f96b9ae961d50f1c2ad4589135c585ae0f93bc9abc4f268d8c3bcd15ab5eb66b4f8ad20a789ae3c63b4b1fa828ad78a2c7887ed2e721d3056b8f11e34b8ea4e2616a8cbb4979aa70bf47e8bf43e4e70be418b5922d5e5c8e17c8972649d22c5fa27518ebc47e8fd968ed1fe1e3f4f78c8f93b46895ef75a8579c2953a4514c55cbdde29f95877ae4cd0d12e4e65790f4a9d44a9de578f170ab49a899a88e1769ded71de565615446b99b110d7389be0a1de38abc7687d77b5d6a49c77a3aaf135544f2b912ae178a7c2fd22254bf708bf41448bc64e3e4ef2d50523af157a4e36b321e5f8bf28cb37884fc1427df23bd66f18e8f12fca389859bdc2d5665657eef668b515124d662a31b4fc144b57e82be5aee30e312ad77c90935ced1c6ef8c8fd166255aef915a4f8d74abbe1e09977b5d6a166d7059c9caf689c66bbe60a1f210707919662ce3aaf0a32b58a27ca359b841bd1d59c4de2bb))
(br 145
(br 79
(k 9 15 0x3b477a8c838b93be4e3b4f93bdae274b51e41e59a6b96d4e1223f59a57c1c6695e3c4b593bbc77b5cd61fcc505b7c9e3270d61ad6a7887b1ae939acf2efad88cbb4f9039a5cd653bf4f19583fb5c49df2779e429c7ca559a564ef3b5aeb524e57972f18dacc3bd07578ef6685460b1b3e5aee309291d38b460e0957cc9c8c96b075981e60eaf7194ebb1a20e2f9314955d8f9598d11ec8912a77a5c2249735cdc688839997650dc7072665d8b30e241b44bb7cc9d5e28a8d262254a739922d58489994ec7084a5d2751b55720e6a8cf43aaa3210859ebe449e7a9fa6aa894f050a79ae6653c629ee3651c5451a1458b4f39b8daefb0ee1ad4749df61c48d20c26a953a4a1a6b05ab9ddc62347896a46d44abcd4828d14696a304b934507430551f42a93d3e9c4664f460a43435453541882a0c73a387ca0c1e2afcf4e27393bec82834aa6a29a87492a715a8731fcf2069a8a6a831453e8e234a2d1ae3538b510627af9445c68d08d398e334506ab81c53a71a0e7f510e38287138c71a0e7f350b0a7a9529e0a1cdf64f43360a4f5f36141c9dae29c586aa254a7a28609153ca9e862b441b5e96183551ae632b29893d4c6c279a3be471a8e29ce30957c9c7479ec45deeb)
(br 67
(k 9 14 0x2fc1ecf95495a5f82b66683578e113a44a0d4efb077c6c8b2b57e1f6832b47db5d4e2350515afb07891a5fa4483a2be55ee30d73186bc451a51cf977887a2c48a26779ec234aa9f8f94ea0d5248448be41cea63bd1a25b557cb855a3bc3e6aee30d618a8d3e63e55dc6910950ea929f2835f883718929c67ca0ddf4708d7091f38cef7cab55e28645d4c4c93d789ec9e9c6a19c28d27a22cd1a1be42fcf1708491c51a495311e23291a214f33d7cab4398ef314f25a8889ed1ad71da416ca2d4779e42aaa43ca74f62a271abc415c6a92751a1dc5568ea1955a2bbc328794ecfdf28353bac7d9720b9aa9eca39f2fb1653e54eeb418fb1f6f91477d9d6c51f6b9488459f622677a35d6e103ccf52d4fdde4cc70a9df6f956a8c7e9273160a2b4a77086bc1453896a8a9f97e26f11a25393f6b9c2444e144bee5e29c4c98e71a0c41a264a854c4ce153bc4899a26bad4f644cac95e89bec71bf46b9a271bac38e267d87da9cd708553b8dd7050fb629ae286f13ac44bed4ee1469094c43ae8693895a8897c95c2fb1e25793241d46d11517595249c235122352b4557b8c4a9c220c8d54b5c7895e11a7d87130686eba28652d662236121453290afb70a9df2bb)
(br 61
(k 9 16 0x86eb22d52bf1ae3ac75b1552bb2121debf48882be476cd4ef6b90f2d448bc4879066f19a315225c8e12e4df0710548972969dc385064649a9c44d53d4b6be7f828ac9c4ed5ab5d3a43cb5122f107f38e1e6f2fc488e13782fd227f2ee4f0713d4c5517c9274d60a564ed5a870be57ed74aacc2265fbac5dc9cee20c47e8a1f2839ea8e4c9050efa39e4bf48acc8c9fa6898abb838ef1f2bb3ec778b9488c53bd3aeb6babc2e5f63ed66232914747f2bdde0d6915f862a262451d5fbac998ef2fcaabed228e977273b8af19a70a8e8317e3ecde2fcb917f092be8e911d277c74bb8383ed2270b14b9122bf63a8c7d889b14d71ae8fae46bbbc44cb93bd5e28eaf54afdd60ef89c74898b91de5fa54f21d67dae51384a44758a9314eba3a0d469719a09a9e4957888d62d5d3f2a262d1c235f35f7586691ae30799e97e0fe549c2bf449091e52e27af917e9ea260aa7995d44a88f2e346bac789661decd718e92fd131a26697f2b24e20b514d55f46b8c234bf8d88d3c67eef7592e3a0cd5a8b978acc6091666b8caba9644d2b2621667ae3af8ef38e8eeb8788ec4c275727083ca247c9de70a759a0aa9d57acc1de9d66b8c19b63af8af2e493b84a8a4270b36aa2e4a8a6288b368efb2c69392b5567e19b2bab9251df3d135819de3be7f55bb8388ab5528a87945aabbc1ab51849f32baf83c99b2b1f27497e668f2efa3bad06414215120dd3a831dab52367cb8c5867e1e485334379e8f9335124fd2771bec17757d47a89e4fe20a4c92b35388894f5de628a89c76127af90859f9519ec451aeb6b8789f43b60a265e246abcac8fa769f2d73841de3e2aa1c4a9234e1b0cfe26152555612acfdc647c4a8f3574fc3c92b4795bad76a7)
(k 9 13 0x22c13210cee6baa48e9f29d75875aa4489c2ad45afc568d738499be50655d3751c5c9a218b1f3ba0c7cb5dd61f7270fb4194545c1c75927545f2d771abc3e4d5418af5690f15ead93870a0d271f6464a3b84fd45abe0e384a5be5ae0717c9d42247099a717ca0c838f1958389d636385171d0ef3e6963b4f995a36d74e9090f156abc769f277b5d323346aae4314e13bc971d1d24a8fa3bcfb668fd5787db55c2750e64aa2618a7ecdc9544d5e2b66b0d3131aa9570ab43e5c2097b865b4b77b5d2eb318a719052a2f96b8e33ecd71f678c4d5a15efb18f131d6c535d5238cb3226c708d82854cf52f415f2d74caec2cd5a41c669722b46b70bbc234d5568f18ec4e9615f070f19b98f13458d50e1978bf24ed17c870a4ec52e493d55aa91127979276a86b7cab424f0917e68b35f249ca8923090b97ecc5aa1d4ad0be8d17e56be42b52e93b55c3477d89388d1a2f93568e3ba0c3451a345f26a8d58f8fb3bcd12fe8e91226779a249c7c9c290a13375fc75d615b9398efb08d3564e63c4d76a3))))
(br 151
(k 9 15 0x3b55abf12efb0f91f2ad5f86ba2d4e0bf8dbe4fb57b8c44d1617256a5c56be5f6a31ae35e360e960c148abc626444f94147cbc5c628ce30e34a8e1538e12fbe41e4af718a739884a9cc6897daec8183861ea71c2ef5d8b52130f0b595c0c2bd272223b4ded7828850f74aabc7b9da77b5d6b1b5984d63646c147ba0a7cad4f119a3dd5e6b9bc2cd9b0f7186322c6bb8c6b972222b915a62972e151a5c458a739b040e6a75d8ad3454625ad771be4708489727098c2edc26f938889dc709bd5e35493be45cc444b8bb29c3e8e3473cb84e6b37da7c1725f8f1416728ec4d46236d73bc152e9828d1314a778c4d7624e5386f6ba063b627050f766a264d51144cf73b5aeb50ef8d87eb5e26bf59877afc5f9e2f90f937843aeca7898a76695b17f3f14ef73e5af05718a32bc4ba4e15ebf2cdc28112f11222266888deb92cca770a7c2fcb314659ae62229eb94f8c5254b912751afc5facd23470a76695e7c9c32b43c26b114f95e538444e19ea9e261f288a7c88a9dc6d77d9ec0f93bcbf489273bd9a3dca757ace3656c878af829e23352a2fd0f53891335df1b7190f4148eafe062fc5a9e282ce478ab48293178c743b5670f1da82b5c3a60a788ed3c61ebb8991316648d1c43aec49c2ce2693d552218259c9d770518230531898a725c93accc1848bf2cc912630f66b54549de3bc5997e53d1c4a94f0f93be4908c525cc19693108b62d667e48569129486da89cfc93a32c182829ec292c9c9fa66ef7cb5df693)
(br 79
(br 163
(k 9 15 0x3c4789daf714b838e187aec3a51e538389d27c8389dad737c144a838c14f70e2ed6b868be59ab523a3b57212a7970bc5671b19a6b820c3dace9645a3695c4632116e18788ca36d782c0c20cf18888ebc5f235d0f2ec3da1e334d737c6e0ae30689c6f9166539ae77877c460f4b5a8344e6498ad1db073450671a9c484f229c98bbdf2485dab387856906ef0e6498873a442a6a7941a9c1a2f9938ef8784ad44f995a0eb308388b8de228683a9c50d1229c710792394e899392d4860eb320e2264ed70a71c63641cde41d0641c3c9e290a9e1ee382bac29cad758832443aa4a9512a795984e92a4d4f2832661e52e83a8c519ee3cacc598e6494751cd2a2e439a9c9588da5a733aa4ab33c90ee112d9e90724c3cb8d2a38c92a4deed725a0eab329c5c96725a58a711a9ab8d0e51870cac8912570c1ce34abae220ef4964e495c2b335c4b5de708a7083779ae53c54d593cf4154852d4c629ce649d33419c6871d60ae49ab438b464ea312d262489e43c92260bbc8d84859a2498ab4e37589391283a0c93a4ce36b83cacc5183cc9d666f078cf64e92a4dc2957c8f924ab31c61c73515138c94a8c9d4eeb08b26ae38d89393b5e0afb)
(k 8 11 0x236d73ad0f11b3ad66f10bb14eeb8791b0a7255de4ad66eb788971664ba5453853cad66797db841c61c56653bae1e78c7406bbdd671b40c2ce0e77bad6a0ad9ef2759c6ce31727792b5383bc9c93c1d664adc6eb7884b9a271ccc9994e7bae42160e2cc39a9cf224d2a2ed3343b840eea79f8a72cd254ad3383bac4f4f72c892cfc306427bcdc3c860c850639ccd0a3ad3d3de6ad77dc441af07718d78185799a3c4adbde4e4d46f6bace36485110939fa6e9ab5df621e839074ab8c838ad9dd0793acc24d5b93b5c3ee3638e1e1c4792360e166891670793a9dd705))
(k 8 13 0x1af073bc78a0e335054761ee323a6ba1e8291641c66a3a70a9cb335e970311e5391d1bd0f71848c144dc9570bc44899b0f598f919a4451d3e522578f970acd7f1b0b338c54c1cef5a90714e49d67110b329e4ef97881fe0e4b9f2b3061304719491d4a479708ef7ca9e1e08e94d8b0715b87906a715e26b0f53b8c3154e1be0e3e4d593acc2ce0623a7cace4ed782bac5697e2cca7848b329dd625c5395aeb0e23cacc59d4c5997f290ad315465fa340caa77592e1c479598a323260a9cb3166bf94b55c229c29ce2b314e2fca7468a32cca76ab8453bac4fd3353b5e222fcb30f66ab34598d553bac4fd2753b5e0a2fca73bc538ad29d5221ca777bac5492d77b34568d1212ad5183c9f491071244aecd5997e20a7d3350953c9c24a93a8d5a46c254f3275989128c4aab57e4943cc9d4ee10cd99866a0aa793b5df2fb)))))))
(br 106
(br 79
(br 93
(k 8 15 0x75acc47a0e59ae438491bd4eb599c638cdf05091bd58a45cff3ac8b9ff072a64cd1e83c3c83c8d724142e509384eba185599c3c4add61ad3282c8d4e3fc759ff050897f9d70f0c5388eb539091f43babd2b2371a340e2eb5983e936ff26292923538e2eb719232470711183bad72b509fa1e2282838acc9b28c09e2d8ae734ca5471a1c5c8eb43c44518b93cb842a307928a7465ea70a4f05a38e12e4709dc5ca1c59972304b948c9c70a1249d6aa7978255330912a2454ef5060c154eeb093a8e9ab99184389583b8c3890580871384304e196a6b0946b1441cc69192721d46b91c61130913255318875aa9dfefb)
(k 9 13 0x568e1628972d572284ad4dc0c285de28413d99a0e2e91bbc82a4648d425aa9d8243c43e8eed083d7d6a8cc4441cea12f2d464c61471943dc2ff08cc1d0646547170959accd538a38ecaa9ac554d6a777c8d72eb1528292e415235087fa475b1ff2b46c82a6c4662e53bad6a46505095bfe328290725d0591abd8ae30ff488ff708a6aa2ff1394660a91bd426d1a28c24e153849907051d6848a17a9cc174e649a448296a9b38582232ff4bc4d8e688bdc1ee2225e5e4bc8acdc3cc9dfe1ff37044a325184d1ca8c9e46a35c826cad43946f90a77ac1428e13231362b50e4049b4a8ad5192748e0aff63bec408879f6998490512751bedc24d882a555e0fb7c87950bd477ab63d6563d4b528636af16a3d60a4152f0f57ca5e82d1df69b051cdf1b828a3a5e79073a387397a55f6e11073c8fb43e7a90870a548e9c279a392b23287a573d2562e0713860f47073a3a9e0aeb6082d4d7171367084d9d4e1a3c0c28eed0ee53cbc3fc5d425ac6c466124643ac84a17a87907b29d431b0f74b7790f2852b7ec8c20e70cb50fa384b5398cbbd070f32b0a12565a8ca1f3d8bbac4a879095b84f3478887f28e4626c28c79a687970d1cc1c9c9729e5efb5c9190eb2321e7925645dd6971d695a463852e3cab43f64643cf24ac1e62eeb4bae445d230c64dc6df225f0348c429031b7788b98456e22791728175ad41ce3646e4640d2f708e30a7a3a4eeb828709df1b1357ecac9ea629c83bc647fb58731fe8eeb8ba859ab3))
(br 73
(br 133
(k 8 13 0x3eceead23244e963bd2e2b501244e17db144655a608ef5a8419d719048c1dd70562abc1c24ba32ef54b1c4056a20f05629133fce124e15d07116877f93f225158992d4fdc2ad7daec639ee262a12b50e20216501779433110777c75361024aa03271da7b8ad265df1d5789513144c7451ca3bbcf75aa0c1f24b912b52850e82c047ca2aad6684cc74949f32544d011154959a4064e3de26fb25227eef8ea263f50193d54938f78ea27054883bcfa9931449e02950997790749d2aaf1079292a6392d7792548a02a120e778aacb5f24cd3f48ab5c2bf)
(k 9 16 0xbf04ac15eb0720e2ccbf17e8b87b8c24a70be57e29c609f24167ebf7190517e66a0a4143c976bf70be4177054a94ef559c6c26d8e0f23363282bd567031c604ac158b075790543d7625260c3c117294fd8b051deb55387799ab519a264f27c8a112e79336530f12e142329fc3a9066f83894c3c8353c1566eb094922eb3858a3e5050a1759ea2461288843e528b255c2252eb252f549e0ac50e13d52782b054e3ace11c2951ea4b5c293c1449e0a15a5725ca770b35661f282b344a5422b52a4a54ef50ad29e530914e204959f8f977967270f91170725d4224f01598b34049fbbc3990e93a555a24a94c3c2067e60ccc9f9832753b857e2520ad3f8e2f94c8b37095c849ea88a523d60b07041b15522447108336b855a4c5114aa1d76fb0f58787a90566acc8499a7a8a12b49125c56a1d16bf20a5a97e9b8181eab387898c3c7ec057e8b1376396a4e4c14060a4057e9b8985ab8cc70e35aa9c18ef518e9b33542404cd5a937404304a17ab1ca782acc232c14c5ea49c9b7c901202599f35577afe361665fc6c132bf7ec4d762b41e5224bb142843e4c6898088d25d8a3d47aa84b560a9c5092e05b3690245a9c3054f5548893a6289a8418c9998982a78793114e899de915682246d9f9832726260c4c57e7a98b343054e43932a6c2602bf0ad3061225cc129dea4d84b9d480c159ab31093b8599f456a464e2626d136f922684a250ebb7dcbc2b5f67189fbeceb1f6a91f663538e3578e31d644d057da9d823ac4895afb08ccfdd6464a8a32c10639ac2488a3229b2f256033f7da9c415192428ccddd6af62860c4d8e20a5a9070720a5a98f130ad9389b1368918a5f4393383bed76ff))
(br 67
(k 9 15 0x1fe808ff56bec8b815542832b616ef2268593542dd67f8eb8c870c2cff7d8ff216971ea7f8ff75c6471a2644dd70521628f3f7fbed52c52321363dad626204569dcef0779d53656cb441883769df198583d4be445129107b2467e408914b48a902793ddde2b5170b03ac2e7e45485cfd021ec5f45bfdf6b90485d6c5828ff18aeb8784dc4ceb5a90128c8095a41bfc2029b3691242497a268b7fae4101519073f425fec57da9c4643b9ecf985850a16831473fd4256841bfe3244c4ce0e89a448382b15d625c7592ec53045089520d8a60c641fea3bad8b0571abc42c85b145092225a837fbec3bcff4b889bfe0a7d91341a6d52216a32263e6167f898c2cff8ca6c9389fa8d9a1133f89893c0427f1599a0c98c4dfefb56b1c80a161ac7f42d5a2070116a3bd723b4b5419134cc98ad43dae6030b4d89994f011425695344d4e8b0779119f98f3380856c4d170b7d8809230b09145a9c779f63d5314049145880a2e2e262912630185a844bc7cd4d167d87ccb4fb85ab5c6bf0a72fe362fced8990f12744e027cafd05718a338c70a261c71b0ca8b989b45ca264fe6228ca727e9b708c526612892362b64e848ad70be5f620af51197a856c65d71f10707048bae0b130f554a1e3d4eb82b8c89860ccd134a880ccc8338c60a63134c841d22f53b4f956afe2e172ed09b5cad420e8689c1406d4dcc47cb85062aaed89afc9885692b3f8989fab5c238553136791062448151cfc8b5cbee164653310599a9c42d3341c1c2633522a60d4e1e82c4c2b45451aa98792f1533382b8c9f89fc4e621c685a0f47119419468992b3f9689f8f31512b2d9986306353a8ce39388b27e6d21228c5398e7e8914ef997bedfebb)
(br 61
(k 9 14 0x66a4e77a26e350afc25d721de9762abc44ca8a12cd418849ea2559abf0fb5fa2612c837ab05c62848d2d45ac7433572255830f13f62899415822d4a966a0dd6a71de5f8b931c334b97d8b9314ef75d1d061f6a3b1475a26779f6b904ad1df6bf4891318aeb3be3aa320a3bd3225282a8484877b05ea990f53352a425323d878a11324ac9c4c9424ac1c4c8e14ab1c548bf4c84659abf222794a8f52e543473a8a128c5c99b4712a57c1c2559a255c2c713241513608a38495ea741acc4158a5f882b14b320eb95485987775b143bae546082d6d1393a0e63acc89afd3208d3bae45c98eb32124c4c17a9225cafd2a1ea5c8fd3e4f570a3412ac17a8b9948f5182af4c9c2bf2d44fcc1385ea75c154ebb1017191d12eeb1f682a458a1f7271f6206838c8694da5c508ed5a8b520e32969dd720974daa58e12e50b34384eb3be5a14677918ef3ae32b90ea708eb91a3282b155e3ac146ed8c8ed28d6ab95d8898cd71a844cabc489ee3bc954b98e2545a9726d16af741a269b12e1768093f489de4e0912559a709373f09924602384914ac9d8e4c51d7b931136578ef5cd348e99a1164abf6629918e7bc168ea35fc2c27e77718e328efb44d8a16b1324e4bbed722e48394741d72eb1ef13578255c6c120a879c62e4c513189b05f70120a1425acadd6305c6136b93144aa0ac17d9641219fa73055a8959c2eb13f5199afb5c8a8a12fb62a0d4e1f6266fb4daa4234b22a499414cd41a9d8e4142d60eb914616a5f2450554b8c38d0f2432312191a644fc45cf646e14696a27f2313fadccc9ca664667ee382a9d76ff)
(br 127
(k 9 13 0x11a8b38c46932eb1c609b22a8b46ae4264aa84b14272654152225532c17d98c839153062612b9184cd368d3192118d06b90c618d06c57587548c4a9071920e8e88375c145a94282845c8d32cd0c64cb05c6af040bed6a18c4c5061f75148aa48d6290b2d442e33152169710653c8c20e6eeb0eb224ae18d4e18d2efb5ca8c41499538898cd4cab51629c3b91a4e5522455afb5182b4c199bed36c71525a88ca0c82abd8a28c51df65745d075c84aa0a631137da3282a0c31a0ab553856a0c3cb8ca706f71c1423c9b71ad42545192b472b863838ad26d8e254154ca5192a6353bed32146fb20e24248ab58e8322e57b8c38d139f8993865638d138ba3c48cd64c845c8dc2a71f6718fb38e4e2731338e2e226ad639bc31df645dc61fc91abe0e20ae321f2b24e95a5e233052567efb109545f62a305718e148657235398d1abb)
(br 133
(k 8 14 0x12e5f9d5c6af0b55c97ebb1c60eba1a9eb525c50dd7191124bbed7215f473dc8ea27173857ea30899c68b5780eeeb54ae45c9c275a26ad1c257afd7617e48d23133ac7d84fd214ad1d1731d7ee151a348995e315462d4899c2fb5d844cfe41aec3344b5f2e140a8d7e9913f898489032c698b34b93851356a2c2e506234a10ea94ae5ee9b5f883a0c41b14628755c82fceb073dd063acf789a6c5f93f9488392f3f17f473a8419012452f3f51e0a41532e3578af2b456b1c4d9054887babc89a44eb3851ac51363eceb8cae448a5a1f7271f64fe26c7918c71de7dd1e2a2453122e4cb3449e964067e45456cb68ee17cafd461d6c52562d626b9136709133855a5cbec56936205462271710327226c74cafd766f)
(k 9 15 0xcd45ab4226911ea31c39d1df671ab516bf0aa8ee835c87a8ee836284ac6d2b20e8b3adc6af0c72451d2b626314b9758c52fcb918a1de4ad1d7e5ca4470ab5f6a312e25c8b878fb26e83a2d0652c25e3b3f23b37066aa4b945909455f7473a84abd450c4c2bd2a50b86561f67e89539c2451916484adcc58a20d82f515aaf063cac779f7473a8fb20ea3a2d062fd5ae14cacc44d056297e568b92cd520eeb917e8d518bf0af7197e59c9c44d665fb1d32bb080a2d5a12e20d1ac512e20d1ab97587bafc44d2c1228d62972eb51844d6a2d5d6a312b5f8af41a542724b6a2cd38e564e5374ac19b398fd2dd69711d18339406261de360af70afe562d50575a65660eb59a8c1d6834aabc5996a41a64578834055a48c4aa0d723d4eb71a342e440abd2a202e12bd32bf5d84f5064e626b9089c1506c50809228b56866a2d42e3246718c5232b975a8c4251687866d6dc64e6262da95202a18d9054dc25a9bd468e28432c16727522682a0c828c54a99b0f7585c9427944cbf0af2d89744dd695958849c34b15b7ab8c4e6964e517130e15fc6c708c17a8d64aa263857f2b0798792d4e60aeb4cacc5f870accb95485fae5462e441a26bf093a44e17cab45caa45f9c6899d6a346875b143d61e3acf53860ab32268795182b8c70a0255c7ed2c7ed4e26bf4caecdf17)))))))
(br 112
(br 79
(br 125
(k 9 14 0x1fead4945195b351353fd46951fe4a893a0d3a2374711b49e8e97a7566444ff25f3528e9513a42c93bfd2b0726a7fbd57221d0b4bc2ce5e4f29c49e0e2430f1464ec9dd6ff56b2c4285c94e8910550be4eb46aec3fc979fe6b5680dead358f32f7a890a4e99a9c65a3451cde53a760a42c858b397a044f49b319674713741937113fc4189b20d0232dff430a70e63191b07888737f8631cc494f2b325683a3bac9ba6693a1624f5546505a394742d05418b305aa73c86babd1a934ab045992e25d0e3c453a3420e634fde246a548d90199a1e2226eb329cbb8289712ab326629c78acd2a4cd254b5471113f5994e29d7705a38bb1ae29d427b0c6518875da248192b35d4728b1146b04a3a4eb30d79f8b331a5e5e183271274e897969836b0af938a3838909cc8360934bb121498939bd473f8589ea344acac24c891eea2849832725e9aa1e14d519454324e4f1914610ebb12e4dd12a39f85dc15832d25e28c93a68c14fe0a54caf126c1469534cd3f96c85fec5)
(k 9 16 0x7eacc15f518b8ad778ad2cc368f2af768ad13d4a91aaf7c828a0c9322b037fb2c3d57610ead6581fcaf7fb2c7faed8a2cceb668f53f417256b2e2eeb1156598b0b4bcb432e2e13ab92b4c12ed1b18266997031725d895608af66c2dde16650d722cc97568af2cd42cb0779672f50aedda08312a792b4509071530686cb0d79789320e422e4d70cda3a86cb96c2c5099a29ccb5698214b98a7b1112145d1c958c1a1cd573037f8b924e4f459972568832cc9350d2e2ecb10a46859c5d2ac1166cd75c64629823151631c12a7953b05367584d44e93581bfd72790f93aca1bfd823e4eb3049d25c7fa355a1d7171ea4cdfa819d7352868a9d63d90360bfd72950755493512e41d1c75bfd5acd65853a1c287217a9e5770f09512b1b5998e28f1b1264b53141d470b628959667a9f40ed8acad7277a34959178d92b3be16c55d82e4ad75c9c2544a9e65699c1c93a0f1b05c83191ca756c9dd62561e0637595f2b0a3a893b33099bb572798385c89527566798dd1c8dcbc95851d164e5165e10e832323e55a83a8e8e41c43a5e670b65bc463881b5d8214f0342d8a41c40d1b7aa0ea910b4b90b7c93383825483a3c5c20e0f3375abc468f93aca1bfd2a4cca1a063ae669553b059640c19b2183851c831bd2ac1122cd93a2eeb0c53368e3350735cf620431d1cc5142cd48c6d663143162eb329c266f523582628f93acb350b2d7705))
(br 73
(br 133
(k 8 11 0x143010cad7196f1414c1119414485def11aefb62abc8c9277d8ef46477946f120e9fbed8a08d4abed8218a32a5c769df19121255062aea3cb52ef120e3e65a4e982fb65ab41d6ad316263b4ef8c831d42cb12177ab4659de4c53f89b15e232cd782860a34518f94fd0ead24e9f982c57daec8e9224a8f140450d3f51e5aef20295628cd1ae205e24fe024b5dec5106809ae95578990794ac94fd092c5d27768f112da2bbd8abb1297ea4a910c5256623f65a0f69592c054225c9522c3bd2e3692b3f1e225696aac1c94a4aaa88b5455596be48393f3b877939559495352d5592a455abf)
(br 127
(k 7 14 0x2b47d89b07ba5c0c9f92a43ceeeb0f635c951dcf250c83a561235e7efb5388288346cdc24f3f80bed5ec5056bed5e09b819d70f25c1dd8a568d74abed4ec110f539336b90f21e692528d89b1c466969b879425f6879520f94ac3d8211660beca154c20e36c24c17d9a47da1e3ee5af912145921255820eeeb96a355acb0a9c5d9611aa9c3c96c16261469395c24ead7ca1c4fd1a7cb5df6bb)
(k 9 14 0xbf3bc17e82d4cf93be0e3e47a9f2c719a5fbbc4c4c18e89b142bf2b5f34387b2c1f3053c566166f114f05659de18a3163b058387930433446a555acb2ee1eeb18a26d762ec21df2ad6589bbe4809221be3a41d371bdf30503ca458a5dbc5662cc2b566f116623495508cb24a9ba5ab356be57f1b09b20aeb5391b26d8e0eb8791d82a9d8223b0559c0c2cca713a5698b292e8ad2ecbf2ce6a3acad2ec4a95abf17e2b59ab30cd2556653c46ca46d194a48292a46c56a0a53c9d9ab3094bad4e2b47f122a759b1429e0ac10c52554e2456625cb34a55abf3480f32953b1475aecc123296a4e41cc194afd1a2b4328f36146c0cb2d46d5acb0379062ca6d32a1d5abb1274a91b66845a5b0f25a59a7f2724b1b56afc255662555a2b49553b05f2fb1ae6284767e8b5f88b25a788f16ba034b4756610128a92a6e917cc14f112256a02244ad7c880b14990ca78ab63abf8d90f20ab3106d73bc808af7783e686a9bbe36bf0f59692d4c5e215af18e896a24c146c4d76182bf26e4b52e8284b91b83982ad5fd4c568a92b60e1535fa862a60a342b63220e232f560ab57e1835182c749684aa84ad5f8a92966692aad8785dcb45dcce0af9658bb11a1e24dd1a8ec1c78bbd5e21eef5db14568f1416a6304cd7c94b334f126f058eacc09d82c756608d829434b43d76464a12349756b2dd717)))
(br 67
(br 93
(k 9 13 0x2fd0aa70fa28c9b428898853d6468b2167fa6d1ab904dbc478b5c7587b9183e90a7b85afdda48c29c89972bf919ecf97a8b9224226fd3a90a086eb11329e46759648982afc7c87cbedfe44cd7112a710ab991bd51aa9078b2cc62050621eff3c4fb4d8fb1f626e0a8cbfc194bf0ca5fcbd023c4fb4588b46c8d4e113053c4fb1fe20e4682898c2c89c8de2c751b141eabf1d6f1091122fd5f89fa9c36995f61dc511b4489164578c8cffa988b0ee264ca6d22444e7e3ed13988a31163391bc49993f7d9131fb230fb91aa466bf97819646759dabf1161dd124b48b4fcdafb0ea123593b5233b898c4d16f1858910eaa90ae78a2c31499a26f58ba161eaa9919fe8912344dfec124648c851d552eb46885afc4bcea2374792bc49f9552b3250cb359793349d2d7fbec24e84a5a831559e995f60eb6178899244264caa75f84194e1dc8b65d543fe5af546c8df2ad)
(br 101
(k 9 14 0xc7298973ace618e45b34978f9a3a160ea531ee46954888d25e31c8199b3602bf1f60a2fb116f1236463edae808f90ee45c8c66c057e0f94aafd82a713a17e8c9cc534a87cc5cef5084a8a14ec8d0b0815088f25ceb1f2c14a90b3ac6d4ed1d064bd0b12a3c4ef3ad8a4ec8c48cc14a91a3ad3b550ef4bd3d32848d0baaa557e3ade230633474888292f7db1475a7602af1365f9193c4bf8a845a7445a8e4609d3ccc445ca60e3fc4e92b0b0c7628af3a8c14a89531d3b474189b25cfb2fe0212f3c92e85106789f69192f48d2e9d6bae415ea63051a7c8eb1de7ea5c609d68d3e65a50c999d68d8c8f10ef5fb041824eccdde3bc8b7da2622e0697159968a3c6de255445ca4637dbe65e53555183451597c9dc51e3251e5a6d0f925df64c5e2305558ca56163ac20e8681a171912d7c9d6fb7f84e8c13ad5e519dc75982951f6285fe3ed039783acb5f22aea3bad1a8b0818b691274a33b8a3bec4d54250e12f925a81a351729212a88a33b8a712da1a7a8d4bd17130972fc4b91b174a8910daaf274a33b850a760615c3aa6af92eaa1a5a124519ea3516fd022ca2a77d8514bcf97887f0fe99116a75f8ff1ac28a492f9827f116a74698e46ad)
(k 9 14 0x20cad10b8090b14654d06ff10645c8d5afb123296f113a12f2f42bed46b902b48b9193f404f6fb10243cee2a646a450f2b646eb5390b15b230ad9192785a0c14c6351d22808539df235683b94777c8c28eef46c5c51ddf0b41bad5e48c4cca77fa5efb0f13ed5a3ee030b0a3bc4a388d56c8dd615b2d28e56bc61612d6ba032f28f0b7dbbc78a4615af185856c8dd640456c8d0b7da2d46c510620d8a568850c5878ad31506eb5389792f819d70f216d74db044147fc4c6bc2c43dfe8190185ae536216ef246d720635e4640616b951b1ca1a024044a9013daa4768954189580ae6162e485aa51303ccce026b98c44cfe54c9fc4d4e14e9114ead9181955b2327f1385a2df60ef48b14950831cc8b87814d8a8b19a429cd22a708b12a734888b1ce1ea121e0959ac3cf620a8d25506a9157318779cea629c458e69511639bbd1a0d64acfc256ae1fcca637cab46292a41899916912ce29a27015089984a91b11809ec6690a4952a915493f44c329228356c2dd6bf)))
(br 70
(br 127
(k 8 14 0x973187b81a269b1013dbad4e106fb0c6404f64149541bad5e3acd740546c503ad2aad57b0429cd751889a9c87ae536c70ee4584aa2d422553623d52568318d70be574588b97cd73ac554aef996ab54628b2309191946455aec50a28552bc8d16ad5384b4ebb194642c609d663a1c6490a4efb1d641a03050c612a83aa85398d5a14e792a290a56572357b2c28df628d960a1409522b4c6fb0af54b2e4e2473d06f91946cb2462a26f96c4e2e18a285731326c41946898a928e46cb638a319645ab487a46146f596aa5ae44cf93ac3585545c8c4ce0a4ce1e4fc62cacc722c535617aaa6467b2563e5f62a73d2c62b6aab0bec3e9532b9198d4ebb)
(br 133
(k 8 13 0xfb45abca3afc2b52e25c770ad4a9cd5e15a972bc4cd2d54a0d7ecb1163b8a92b6423c9232468aa84ad8987f13f89a3c3ad52835faec41cad65845bc4fb6289f88327d1c9fc1c96c5cc75fa8c48d966092f0ef053049093f82a5e51b155e1ae97116c725eaf12e63a6d7232c44d427731cd75d877b14958bb20ca393d144b98e939554ae0f3309791a2631d4618e4aa8caf3f0bb35e46898c7405472f5f9ec051c1dd635d2741d3f7dabd8a13641abd82638a32550524282a5f4d04ba555a25d5241495a555e22f3315b2f51d14255054d95e2b54747658f13ed2315a4dc84791f66b9970512da58a12b49b9fc4c6592d31ddea35d89b17641d1723063a2c9b9fc4c5695220f2b49e8a2bc7595583aa6662b499a5a95aa68e8313f938f98b877ccc4a9df3f8389512db1bbca3b2d1363a8d7e6f)
(k 9 14 0x10f14ebf080a9d8a4cd135fbec1017db154f03080c4c80bed8a4fc49e026bbed7ea306ba5c63a6d7220689a5d522fc405f6c55395ecb0d78d8a79987735c5fa1ea789aec09e8309ba0d8aeb5780952ad448b5495eeb5f8779d6a917e5490756a2c22d5a9701949183d1d163c4fd12aeb95abd9615acb0ef56b14245f60af472ae48cddd6bf518fb32c5c906bf1f65fc9c4888344eae771136597ec715e3d552d75d83eceb5786bbec55e56eb53b14c131c35d2e31d524149523a1e5aec55392f2aa4b5af05083cf52b35ce2539e55ecb0a8a5a29d16a9116a112b8393377abd962bd271525ca5c3163a878af41a9dd6226910c575c74d751afc5f85c996a917e89a84ee639ae08b9e8f527a426aa2a6c2ed9fc4c9f89fc4cee4fcc595bad4ebb3dc8c22d8a5f8415061dead51b15d625aa90ad5fa2c8f0f9455435f9433ae0a4ac41d1cd791abca317e2269715128e8b919f2bf548c12268b226975681dcf24a8c14557e51d0182ccc7aa7a3f4f55f83a95a95d14569af3d4aa0b2357899a46af2b5466f6587f2fc82835d07235faa4659233b9065fabc5fa8c758609f2bf52e562fc5f8a12bcc182a0e661af5b256b91ae828a95fa0c35d064155ecb91862a0aeb27e2a67b23898659deeb519bd7717)))
(br 127
(k 7 12 0x3eceb53b0410f4d8f703143404c6404f6fb12b3dbad4ec501ecf282a6d4ec715a1827c98c7b538608633987b1dc6298cf2a72bc31ab5f62bc3064e90a46690d760cbc3065e6f101246d75395e7b8287b202af05745ab542cb19641946898c744c8b98ecb29e462a7131ea4bd8a7987837cbc204c7539ae7b8282b5f26318a5695df6bb)
(k 9 15 0xc11f6c5080bed0f5395ecb11329cc7226d7828a77dacc829e287aec998809aefb518fb59862c0451b5c0a7b49435353e6a8510a404d74a99b550a75d9ae87bb626bf15a5f8cb57835b5d660975695ecb0bf48a8c638c531cbfa384bb2cbf5685f9d5aeb30cb2b913639aebb978cb2bca3226629ae31d96bb0cb32a0a15acb15abb78acc4c5ea778a375afe3a1d6bf17ea30a35f86ba555e18d5acb12da58d79e93a20cd74a845afd5ab314235cbf56aedf21961f67d12aeb6086bbec95bad8aa703ca74cd65abc4a835e0a651e53a4b4951f5824158e62acc255d6226956594219acb57862a4475c75463049147c3abb477b1495a556632c62bac75c3c83538b36bafc29cd7142bf768bf2cca735dea2fceb62aecf7230bf51857c141f2754055e5188b56afd9648ceb23620d96475d7053c41e3454b4c12be56bf598830af458fe3b4c13e491c9c7ca66d741afd7617ea307cafd5222c975684a9e47cc8d5e40482c7546cb1e2828d791895a8495afd05978a13c4a3a56bf13a569315153d4ac8c4f4d732c15f246c5fbc4a8c163ab309a9db4b5fa1e2b5e28290f1d70515af18e8a12b5f2bb37c5c3c4828ca9765936608226f12272d4bb2d5a0ad7db344b86f828ad7892f49df61ec5692a771e646cb578fb0f1415966bbb41bdf6c51e289ab5761ec9b075254ad45976244ad1ecbb65c8c52c4fcde8f5d93618f3f458d73dc4c4ad337692d4159a4c52b49c7b0eba895d2a5454512a45d2ca8947328df551452a8ee1552a45bc47c92e458ef2d56a0c638c7938809dcc79783b9246692a8120258d9652d3f89b1cde21440942cd31451d1741a02952ba8d7f0b))))))
(br 118
(br 79
(br 101
(k 8 13 0x22aad244ff26c8b86d2cd073aae44ca2e4bceaaf07521c4be16779f4ebaa83d64242e62ad26aa8ae4f20eb90ab47494588ae42bceb21d5a5cb051a49cff1fe9115a8713d4868a84abc7fa7a2560eb914e1e521568959ebad432308125d2a5983cd2c9d22e41d1775a542a3173ad2a971115462e45dd68d5c8952144c4f28b1d44b9c55a21421d175c88745d5e950eb5d9665c92349d2f579d543191ae99a4e2e435ea2939f6461196b91593ab48389145646b91aeb38d841d36ad25e93abc1f54628cea1067b25d2343ae61618c09595a4b51a3c1c9e879a994610651d1d5b271762574b4f57255d272629e9e55b2375bc4409e2236d73ad663acb31074d91aaf5082364e9c88d90bfc46bac49e4246d3349ea24ebd58305)
(k 9 16 0x2961eef12d65612ab58dacc8ba4620c754f491a8e324cd1b49c3193d8d89e9cc830f2a393d1c3c9469ec8c4d6b251935496971778bac4d9ae2329b28cf156826de30b40d72c713691a0a2850521e18e6e14f0f2d505a1a6c2d5055390f41536938188ea0b070429e61e21d6a46d2748e0aa775835bbc5c93675c3c26ceb42a8418d175c95e18c994d9d6b511b7a90745dd70559b043d53612383d44c15ca0a3bc8a94b83917758eb3061e3aca741e46b946848d4e43d233ac1e5d7179596645d0b48c91a360eb97889528e7fa167590b779664c547839d4839d63ad671711759bc441cef2cd2a1dc9b3bd072ccea1de838f5539ccb34c8eb1437aa3cef2ce2f0f22e758e983899538f50ea8b933092bd67231235387ac8e0e246f53ad6705508872367fa2e829211c48da8487878952cca791bd40e25559bac1d656264712a93343d073acf229ca3c1e369b2163acb651d2f167173791746de21ec95bac99947072362062eb3a58839e31b20e75967518783cbac43a9cb31663b90f0791ae56abb))
(br 73
(k 9 15 0x1fe8da16a915e568a194b7f879414b54dc0ceb539133ac9b226759374dad43d49b16a3b92f1397c3c2465f0559b047894224505609131fc89a5c1eea5a460e758439ee914188b2cd4245d0b4bc647c92e49e3645497898489de16f1568eb102ff055275557fa0c4c9110c6851d6811d641cf74da64ca44c7a936f70c64db04b31d1371eb558da26182f50c646a32eb8ba161f2f70eec17fab56acb0859ddd641d361177cb2d0e1278dbbc65bfd171d24c5de3fd966bc2e321314187731d0765c2c44d6612b4b6bc5de220e659ae8d22e99a26ff196899af2f20e659af0b8284abbcd71aeff226599af2f87aec878f11e31d43cd70c1439aebb8994b43ca5c7460a3a9b818789831d0f1235ae8b15e4a8af778a5accc189aec509153050944d5a1df332045a91ac18eb2e2e49c93abc6090e4d95ebb22a2268b57ab44c53a568af26d3218278abe2f1d04969697a2c9556b5e16bf)
(br 95
(k 8 14 0xc115b03226cb08d2a4234ca8b89aec1e31d0779f54e43aecd743e267b054cad662bd1608b56bd4af658cb116750a9a3a4e8335dd635c93c4d760f923453aa506eb08b116144b53194f312855acb15244e5e18c8b31d1a152833adf2bb438cb44ca2a56eb12a7f1d631d9618cc75dc9c304a18989575cd43d5761f6262a29f94e899f49575aa431d6665bbcf7231e26b86bcad6649caf4ac5a95f1d10991a2631ab5962470949c59c4cb0a62146664ad2a89b5caf26620cf991860a3626875dc5c519175d8586aa8b916bb438ad2471d0813c63aa324645e26bb5791d1068e976474bb78cc53615a15c875da549fa4f1308741e6641c91a42879f82a50f67111aa9de4e22c5aa56628375923117130aaaa4b599848d2ab598a0daf0b)
(k 9 14 0x20a75a9c878a73be46226ef8bacc42d365188487b6bc8d66c706bc141de16f123a0c665489af23579170d71e2639a9df23598ff0792558e1dc9098d5e45921217130af459e419516874b8b350c8ca1a2610e6308b43c4e4628a65254c785bc55a21625caf919944d9c49b8ee5188f25c28ce2777590b3bca157898a84630f77f9dd36750609273de63177a8439eef945dfe234630c6ff0ee4bc8dd68315e43878abd2a24278abcc659ab44b9133d846bad312ce2e7f851966512631724e46bae4648e16d75ab2c2cdd64d859c5c3dbfc41c2dae2b497a16d725e45df2cb43875b2c31b5c7593344cf6ff1fe6ba272f20e41d966bc2e0a44c599314aca90cb356bc5c4392a41cc765c2de235c479de6b86f59c5c35ca720e563049b35e6630626ff8788982bc4dea3d4af83a848b98e22c0a2a94188b2fa1e2618e834f4e90b59895e950a94192a8783ab43d4af54acc758639386f8ba0e244ff6384598ead43b2c11a87639663c48d4a8b326275a556a0fa4aa344aad41d3514f60e7aa0d52d70f6438f282851552ad7887b5083ea547aaa4c746a9e46bb))))
(br 90
(k 8 14 0x12aff4dbec7d91748dde53bac18e4e3ed237791d4d88d94391c15ea45d0575acc4ad1b11b0817bcae4eaf5992b3fdc624f0521c91abcff7d81a50671abe1646c95bdc3fdeee31059b90efb42d361671712353a1c3ee4e8ba8dd6d112a53846c14997a88288d4acb4ad88d4a9e423da245d66265423d491b8d2a55758f508d42d1e48d4ed14390714f2f2548394f050ff99a1d36bb09b2b4d185896bbc82a46a7758f71eca7414185374745c51cc643cf724e44537473a91111e812162f2b0639392777a2eeb2c2318fe77c8d66cd)
(br 93
(k 8 12 0x91b04304f2fb0f2a115114f358da4e8b8a791c144d8759367aa65f63acf5828771de599c717093c6c91c24ea9122e78a0a3acf513309878a1a7b171c69ea65059188388299415f6730ef8ba163f5271cc45d05409de46af50a5429ccb7f90f48e1226aa3bec5099653c8dea11748dea3ec8393323849cc3987791abc7da461d7233ee8a3ee12c14a871bacf51367d9c7011ea71a5448e3acb24e978eb91a9e0a8d)
(k 9 17 0x132830798795b7d853c6e0a35cf77e8a71eefd50a148d90f7589b7d8fb5184bcadee46c4dc3c93bee5e15e6bcaceb8b84c8eaaf35e46ad2461ea793ae1e4f4a324f2f7d875a143acc691cd5e29d10b8289acac3c87f8ba360f2ef13177c5dd70f0569e6621e54e3bc3f9fb2b4bc8c26912809230559b34548a14688320e9ec8c51e3685846d153d91b8d2a4cd0b10268c8ca890b68953056683bcfd579d6950c2408879e522cd5990b45cd12ae7e815dd67927aa8a34e24544d5d68d68c8c4a88494729e629b02bcb531a39314f646eb26a8092350e62ff3c84d67a7907fd0cf30112e13d418ef3526cf2d166c3c75a12545ea14e79988454a73cbae0210f09115a3bada24dd2f42c96d0c4b687237fbec45e1245dd6264979d5177f9093fcfb07f7594b7fa132343a84257594c41dcefa5a7b23759334ad2f03ad449eab2ef3cc8dae24677cbe3af156b2c1eb0528df641482bd44ba0acd658d72367dbd5c61370b10b78a46e311b42d17969e226ccd87841c3dfe21c68b3451a96ff1e2d791b2c4d5fe4948d8f593e0ca1a4f151ae93c2d233fd0e24f0948c6ba4f1526249e02ff51bed5ac7097ace1e2ce4648d2f7d8fb1f6b34e8659f6ff0937db5ceb474f51fe1ae32cd775c8e7a11acb1eafb9798c4262a7ac5c87846b2e4687568579fecb19625675c5d672d0a1bfd9622eb375c3c4f62e35cf54c84ca2eaf21cd76589ea8418c7356a35d7231ae969094682b94e73166af16653a6d32fb4a81c5d723053cd6363eceb93acc21649bec85b2d5e246fb42dae07993c6c2be3691b2c49e8e50e46fb7a91b06359c9d0b45c3d54f2375a5448dea7580df277abeceb59a7442dae65a360ac1)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [134] [] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15

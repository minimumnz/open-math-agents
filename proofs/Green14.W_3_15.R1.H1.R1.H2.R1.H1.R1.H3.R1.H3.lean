import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3`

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

def rootR111 : Nat := 0x2000000000000000000000010009000000000000000000000000000
def rootB111 : Nat := 0x4000006100000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([134, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 122
(br 95
(br 91
(k 9 13 0x8ea747b0ad274e68b13a3d916c30989fd1f0c6ad11a4a53ad78b86695a4ecc53d0e60b341268c74387aac47c46af71711a2455a4ec8d56e320a202998a92d0ab56a2c4693a2349d6b8732ace356c242c6862c93d555221dc71cfdaf059193d0c731246ab096bbc2ace671a1a7b530ab0ad55d4ce66187f13a4d9f4c73787bac49986598992b4b547d06494419860bb296bcdc989291ce876b45816b292763b3f21e8ea032f03e98c998a899908d794cdc47501978b52746093a5a8e66d0b639a06a71f4d898c5c4a4e692d0c46906205362ab534393d2a74124b4339c7caaa524c6ca274a991aad39cdc11b414f63e2aa912b66f235589ea4b2324a2ce0249686405c72f14e71cfc458c62b4d79285698e4214222cfb1535e52156ad35e473775c0c1335515661936599365a2766224c9b2a43fa6420562304594d932b5071cdc499374358a349b951a18a798a763a12d4cad4cd1024b46526a7e9d20671854b8e7e8d80880a34499c73f2875126e92a03450a227e9d50cc450e063bd2559851d669d3364647d4382ca441449a64fa4551d4a51a4a43e8cb3166d552250ca1a4c4c8a1a1ce6eb0aa942286867f286913693112938d0d16ab10e2aa913984bd474feaa6d49b8c3e88b4c850ca43b8e75548acd5b1b)
(br 97
(k 8 13 0x3ac4ec3d1709ec7d374e865cf46bcdd63031624ec6c4c93121e814e91b1970f5a92328f1b45c4c8994a84cd1d970f58822e4651a6443c43e471755a746b91722e1ea10fa35c96a7b0f4a87588b8dc74d70c64f5170f4eac4e3431059184ec7cd70d74ec760651e36166990994aac436a845587120298a65d64de369d87cd40d72d6a71f1af3f0d7bbabf378185ad7c4e8935ac1c1967d5894211d3a4756b478da6c10743daa9921ea12d4959192d1164aac44b602a11478089ba6c998ead636e123e12996c8e0e0cb96b8c3a855cb5af238b89ac7c3e9234eb5c1c6522649e9c53b1d818cd08b83cb44e8a3a2c9ba6c9ba64fb1d08722cb3a3a629bc06362d69191722e86ab2464d531b5a751b12a409358dd3422e6e48e5a4b5354c53a2ab2d4c5358da661ea9)
(br 85
(k 9 14 0x404ad28715115475d72725a8a92d455f611c63d3cba88e9b202306aa871414dd3a469014a9ce071f13d4d6ca4d41c495a195ce60e690cdc8e94f1ce3f35818399c32d25a29e3f357dc3c9891f9a84d90f1f0932b836a4d0f4f63898a5b014164f1b08d3b62a06746ab6424544d58e8abee4e26eef0aa95b352029aa366f0310193ace375f105455d615b09455f6286632cc599cc56bec6ba128ab8e3e26e7324eb30bb4758e93891079235de579ba4e3626f1b494929214969e3b46f9bab45391546e6f011256394f1d81845926c735c1b4e63bc8d9b5264c6068713a1cd1a08fa198c8ec0c739a94326ea1c0dda0ef8d9973735cc74995e1f3b0b1a031f8186bcdd4171943080a1e3f030a0ab4de23502e3239254c53710243d1d2b52743126284ad26ea1a74fe47d3746c0ce63351d0f2ad049d0d5aef2a42028f9ea6e12639c3c1cea31da1a35971722a458ad77865d56068788b2a70f09ac7d31878a9236ab03ab88495547c235974f8194f47e1f3513187b849ea1eef5389115a489355155546c245551f48c0c4768670c542b606af9c2a711a285de2aa8d84854a4606579b90f2626320a87d4c2b5224192ab314356a1eef93866cc51f11f9da6e98892bbe82a1ab48aa6250d5b9ec3c2a6628f8ed10638a3492ab43990e95a1aee2e157a19c32d49c488e14a91b150c7090954c95a388951434a906bb56ea70f24e10e41cf52d5488d2bb0924e9da1c5daf23)
(br 73
(k 9 15 0x31ce314e8aa0e06d43d4c21ce196b561efb2aa18e4da4e7d18e8da693549d322743f8e2ad43849e3a7d274399965398e8d8287d15b4328441d424d54efb24e4dacdaa11663d0c468c73e95acb0ae83bec4963a56a5ab370c6c162c78792d18f0f838ad35c70a4f07121a990749dab0f7d86b8631aa7987c8456a022b49d6bc946394e1ae82c94a758c76062cc569226f29c2c8654e91d3eb1c4ddde5713a3bd2756a1ca38a16394e2b8aaab4bb43b5459a6e0fa8e95ab3838a191d3eac4a163b86373b18e719052aa8d20a9d20b1d43c4a69e9baaaad20215b4f59b56362b50143c39a9f1d1214769f3524a0e355568b12d61e31e3b4326e0614e29e134706314e38ca612ad212d72364e863142539cdab0f7dcbc778a19cd762c443d37589295ad0e063bc910e6ad0e6d7718b52b456873244398bf43469deb1659310714694b56d0c9692d56acc1227d21e5d9228d589291771b56b2dc317)
(k 9 14 0x569c65d8ad65a34818a1b55764a48115e8f659c69916615a8b7180ba7371a557617656a2c96a3a87a3d96b108e97656ac498a65662b4992c59622cb347e06174469cc4ec7349d1e3bd16b171846d5acb236bb1163bd660ca8aa0dd622aef65898c5d764dc659665dc6dc29909d2656645859a65062bca3488779c28b1c71b1c293bed5a22e93a6576d51960e68d245761de9d255662455722aef09539b8516b1919bc7d8fb46ce34c8a9bac6ba1efb12a7dacc489ae8eb8d6212783ca48d8fb46d1ae11354b60a3ac2360ebba28489f432d763adae8d948bb28e24e955dcb48394f1d8d86ba345495f46c15c6b104a8ef4cace8e28d2227a9aa5477a661e1669524e1b54e83a6576d5919ec20e15ab18db2ceb21e28e8d21f35354e139beea62b44bc8dd1d165dbec8792746cb512a7358bac2b62ecba190f092a2a9b6b8a787ac4809362864ee6a8b56b56060958fc25030bb9d87b32cb6aaa8ba3c6c0e665cb68f171098fa064053b26b478d880a8422cbba3ab62ed571850d06eb15acb15232aec244ad7d88b27a8fa869515aa721eef75846a448dab59611a9108d84b5c458a198e12ad7186588b38a3448ab43ee364f438cb5c6955dac446e8e568b1236ad6584c8e28d236ad5db864687)))))
(br 130
(br 101
(k 9 14 0x87a369509bcb52ab1246879f648d0f9e8b1404d7236c11833796a9450d62cd055e3aab255824b46ba1ecd0a321e930fa9f3c91d1aecd55d0d627121e27c87aac59a558243c55c6c8798621d57435a883a068da865ac748394391a1ecd09f3789dc1d2648e867d589fc4f986a387198e9f9791d4ce0e4bc38edb4728eb106f609624dd6a9325ea390737a7caf8b52966ec32ae3612f588b14f95667987371034cd0152b1c5392f14e63d1d2631d564dd871b87a6c2048090248c9f45cc2af28663846e0e9ed7c4fd0cc2276a1c6e02bb52833ebe18ccfa1984b099e19f0746d0f45ea22ae868121e21cab8d94523aa2d0e2f015a92307d91f478d8779193d50e2ebb156818a8cb62ed72368189ec5c9ec8ccfaf9031c71741ea246d030932aea317a1c746b91741ca78d9715466e2aca8a4d8f0f58a3423631e1e8baac448fa9f1175591d3347d619c6a20675995e810bb3786549c6cc730c41a3a87a2eab14a6691a276c73ea7e424b52509e91f0f2ed1d3287191e99494fb790fa5d93d87863a36851f63a4107d4f8cd1f61e23c7d8e9c56231c63c3c8398e4f98655c6c9d861c8686929339ec5e02a929a1566b2068f8e92a23663896bb2bd1a22e46d3b4fb1cc33e88dd344cd571d12345e7a95608ab2546b89f48c87a4cf21266523c32c6c4cd3b4f93b49b1cde7d10f46c9b88f9ec5cde20e63cec31e1e19cc78dd1c12451398be6bc5d262ae468d58827e6e838ab1573781c84559331574396c3c4b50235d0f55c8c6395d9b847d768251cd792a7a31c6bcde5b1711a13e5da24b8aa25918f0196c6d4ae1)
(br 83
(k 9 16 0x38438d4a386468711b246e352891a35aaf311e6a9c643cfb8d846b8cd591a7c5286d9a89f939237090f49c278c71f46aac1f56240ce352843d1d9dc0c80a1e4de8f1b4984687d0968d50b8c4de77033ed3e27454b541f7273eac446cfb3f8792864ea509f9b91b20c6b22c589ee9e8d7988fa4e8ea947da062863679a348d891384a123692a3e7181899a373549de69d55b1c0f6d57993e558ab528d52ac55b864647d1b1233983dc8dab3d2e881a369f13e63a36f32ac27c932adf640cfb9086abcc99aae3e8da6c559aa499d613f37798f32ae9a127372ae7b273687b1c29313641a7c939c2ab1e620cab93936a512638556b58e8528fb70c8c870fb48d069f07b2649f26893becc64f47d9954af30e2294ca47c8fa46e113f2726aad3ac116208f9f703a3a46b1438fb26e7dc6d2640c59c6c59c8d3e49c81c7c1c66b1b26b2355b341571f9a813b3555c7dc249c45a344dc99c7d829b7984dd6260c9dd628e9ca7e99a6ce11374fd1a66c8440e8e2a3034cd2279c7df6cf1c613a4dc59aad832713a1b4b355c7de609b3ae433713f4d93d4dd571f8189d304a7a2c93a72a28c19eaac554a1102d79bbac9fa3e3067abb918b5474599429d1c68faec4e8e34689fb8cb350b549b95681a3e59b3636b7)
(br 107
(k 8 14 0x929177192779a941272779aac9aa6e4967624b277988d71827d4779957277dac45b90f47d1748d1a234718579cd564988d25aab91a556225b231f68f88387a2e244a138646ab31c1dc5bcfd2d91892cb62ee352aec5b97647d1748cbb1c6b736871adcfa47442a5a9516e4dcde919f56240c9b91e639c67f21e8fa6c22e6e4b5c6b752826ea71f3cc9b89b9287b1c29b8fc0c4a9423895b70c8d3ac313659893bed0330d1e136b709b24d624f9869516e16ef33acfb419266187da1e8f9b51d4da966e1f623b033ed36a5638c30ca30d0337a6c618e14186f0de5923e654da94618b13849f246c326acc799254ddd64dd3f50add3ac111f7996649cfb09393a3ef31672355826cab8f86b2ae46f32522529b9bc0c808ab27422cde999bbad6e0b326c9b5b12645d1e4dcdc4fc734d8eb23ef348e5a40d239a9c562cd)
(br 89
(k 9 16 0xa50f38fa6cb716e384b75287f384b74f9049685ac6ce33553e46c8d98f0f4d89127cf31391bc9f9396f2345ca0c3d3b5f13e378774d88d9dc37c5dc21bd6e990d51aa5da665a2dcb5294992e8b12459a29e20686b58e852cb458891ce522cd25a9ca74a38ab2ee4e8b96e99ad97c287214b61e286a7adc708d55bd1c30d524f5c3079182c34b2ee473d8b8619fc48daa55986a924296b843567a968a5c0e52b78f855b04bb0c723ecd55bcc4989189fa39269d608812459a63bec2158227e86eb93a0c47df647d239e9216789f2468fb0d2e53423cb475a8a1bdab3d25a5143cb567abb33e4e1532d29b431274f86ab061e48d773d8b8fb0c32ee7a2d2d596c8c136c130e5b1b83a5433ce1a3a2e18f4745d4a51c55adca3a2f434e92740cfb12d5bc8c38d77170fa3845a9364ab04a196879a8e7b27c914ec6ebe47c91a37471c3172367dc9d5e18e5bc7c81c5c79c9d061474f99efb48c4ed7630e723eca93868f1b8394724e8dac4e102dd3b392cb063b2506a98f21287270d52ae4f1f7990f1264f8cd5596f27759177189da865ac752d3349793b838c7a392f51d6e1693049996d6d1f2a6a3c964e7b24a9ca463701)
(br 113
(k 8 13 0x46d1f28248a02892a420e3e4fe2e3ae4615f3709d9cc0636a112a6a96248cfb4f88fbcc4f91b233b84ac8c46c6c449062944b646b14ac7d0e046cfd1250c6c929071f5b8a129448d3e5589f2ac58a1d2a418a1296028d1214b55623d014f8892548343aa48f8aba1942b78baec177434a937508a794f50adc50c7d3b857e5a7750cde360de7706f4da5c46de625576872362828928576b78f891aac1768dd0d6a529fc50891a54832857680aa490a02a093d404bb50ade2ec31251c5621c525405522a427d0280a953640cfb16e30c4d8dab79b8c30fa4eade031b2422a48dade6f170835bc7d42c7)
(k 9 15 0x87b0c3056e6198e31d56f318e5b8c7305570318261bac30e1e30ceb8b8c71c2c38d91b45ccf09f2ae368baec4de364ce2ec3a1a3c20d6e33c9396ec109d26a8d41b1d5633c55adde648c5853b35077798ab27506a91410c75591f2d87b8446de641add8614a7f0c761aa463956e118e8dadc46cc7708c75b97416f1b808ab31d068d5dc7c09d918938daa43da464e636e161867a47272a4418938da468d5dc1c79892b856a09f55c9d8233c54bcc8d9359ba3e17ca6a9ef393aad8e51c799264f9572713e67c1cc70c74f8cf7097447956398ab31d068d5dbec25ea3ade06176c351c2eebea3ade362dc1b4cf30cbb43d4c202bb51d6f1b878cf2d4c10935b8b7678b713e475215bb044756ecf7993361c3c928a3b047d234559625a8935bb3643030ee13eab6689f2ad8e3343592677206799268d5b8639fc9311db692d3351d329dd871b9b8a3b04bb31c162cf3365e6386d0671bd56cd31c60962cf9bc843cc4aa4b475d89f63c6df611b529334f887c6c87ced2667aec24abb49892aecc74f866c859efb24a176a524c499be36c38382db1b354c75da1c7d8878199a404406668763aac244831aa4aaedf6cf08d1f49d4094d1c54728eaf66896ca443c6cd55d91b2acd50cf9b92e3b9cd8228e559bc60a956af3099a3753379374cd4a25c549bc83a951241c8d901306a26f5a84ecd46a93a819078d9bdc2c306d6189bc852d46c949024e8c18dcfde60da9127e4c848a82cd36bcd1d0c7a399a8381ade3e9b))))))
(br 125
(br 102
(k 8 15 0x13d4d4e28aabc25a715690f46c54c8c87a36930952a6464990979a0566d5107455365a8419371f4544d8a7499fe26d8f215682549187cd4242814aa6d66cf033d5ac79a92b2a2ad908a8a4291cdc2b58e2573553bfe3613b4104c91acb206832d12737927498539231f1549d1e51b9acc44c8c729e372187893ab4991444cc845052a8126a35ca8cad5e2769aab58e71848ad0af4cc844aa042ca4450d5a718aaac4ac73388ab10f39b3cf39b89392763d6d66047cb4559e4fe33cab4dcdc7f839a6d9e22d5628c8b22a7fa5d8e7156855a470907355c3c3fd46499562ad374dc842ae6e4b4e3156b8b324ca6a6b1b2627910f1571b98a44498c6116715589187139cd46795731156633cab487a2a2acc784b5d4e1567f8ab264936bc844888b24c97a8e6356c6c6b8994cd0f15099cd543558318ef432373549c3d96b1)
(br 103
(k 9 13 0xad589673516a29d562529aa8e9d59b846096a2d51a2ac9ab1d5b21139147b6cb5362cd294e5c24b456a72e1928954b45896a5da3413d261cc9b6384d9bc9394849d4dfead90c1c568f320c1bc9390ab4a7468589ccb320c2ecb14686f24d5b2113a54d2f51d5a2147d274ad28439ac6bf254d832ac4162ad4f8baa11765085392679cdd5b219ac2460962274a112a5663e97ab49b9518fac66a2842e8fab10ff70ad426ac74390958a5e31cff3cab4268c63ca76622cc26d8298aa27915a870b5408bb5089b60a541cd5a598ff6587311c56933374dac44389b0eecb58b865a1ff3d1fe3065a951533865ab50a732c9b1cd623fd6a8d126538a75593b26c20d0e4dcd58e13649d4dfead90c3c5d90651c41b1c3990737568f320d4e07358a3431e7631e7e0e6b1a38b19bab4588204fac1538b14398f5f4d8bb30421d42b512a1749390ab45d91612a92a6e735688712a974d88765ac68715)
(br 101
(k 9 15 0x84cf52d2128d91b4b61eb1090aad2f848ab3fe1e1ff212441ce6ea3ac636ad1560c679276c71219abfc53d0f24ca73fe4222b5922b672464ce6b21a1aad5a4b4848738787325ea3a1e36ad031cff4f9f43fcc74f90ead3c8498e63fd0ead55d0d62710ba3fd2a1064d4f2ff13b90b1d5a2d4518870f26926642ad5584b52a2ed6a5d13e4992d7f90f09f96c6ea27d2524d6aa14783d465a1438d8992466f554b55648c43aacff3cab5627f13e5589f48c7fc860e0937fcb4ad8d84b5572127a2665ab187aa44f8ab5689195348dff2183843d2c4fcbc558872aca74f8a9aeca9ab5ff210a756a8e838b6ca52d126a1cd5feb18d82ad2b2d2767f87955c844dea24ecff90831a4cab3fe5ab1878ff31c9092231c612450ea512290aac127472b9ae6392351cb0bfd0eb18aa34306724dd3e2ad5a6b9395142948d9ccf43ca73250d72b64627c9ec8c9bab5ff218382b5573751ca3bfc4688d56c1e3646cab051d26b19689da6e9390bfe1ee1)
(br 99
(k 8 14 0x3fc43c4d61ef3236ff56a1c0fe4dc955a46c9981f6a66353c84a37f887a1c8aa8c59915569272354f2179a94548719e71b2b70f5680e2ad9dc95155189b1f43cd4229d528d12724e87cd5e61bc87ad65d2da53cd4ff28651936a59dab6429f25a529420e30f083a9c7d5a13a47d1aa123ead5181c48550a34af9273784b91a28a5a71176a1166138a2799a8a0c944d29d4a4cdfead90aac509ae24aa55690f25b1b454a192745490a2ad7519c73b4f8599ae9d0d753a348a9273790f4cc29e1e8dd7e6aad55890d7c9b91b1b2a294a8e29e9b272421c65b0f2860fa96c94a793c55e6050edb2d38a84398a322a909cce2ad29dfeb1)
(k 9 16 0xd593c2421dab0f12958c544392a2542ecb48d0de398e2ad58c6c4252a43d154784ac3daa718950951c65ab18da7c2964e27b2784a3635e1e106b3ab48fa9c15b2112b2d87b5ea6ab0b16b94e21cd7a18a1c8429453a36c33d9386a956950912c50e49d56ad15a2b4d73888741935505454a9414d54553a361229cad46c46d5ab108d8da7cd583c8c4d68e1634729e4614256c94a692d5353d7194d6aa549ea9e4e27f431634728ea715a2c4a59293d5393d5154114258d352b278a85392da3c6c0e2875694e4c52d4ab561ef30a96b8799388b90927266a9a1c99b5e5a19c9b1425394d4ac9e2a16293a84438b149c8738ab4589319390e950a9ab4c6a78d896ac45884fc9e7b230832c50e2853e318a12b5414995f91c860eff092a2a90b5d3e4844855a975589bc25153fc8d9e64faec0a556c866eab041accd78789f4ecff838933fc7fa7c56aae43513f8f30d52c4f620c7b7982ecf4d52ba1e67aa52c4c6a71fe0c69579aec38e7a96879a55aa1f52d3cc6f58acc43e5e132b3a38b39d897a8eb316aa7318968e39ec2458a429ec55e6932767f9254b5624965e1fead9084ad144a94a8f1069d21ed59ea7c3c8a725aad5893d0a5ae923295060c63fd0526ad90aae4e43cd71aea51ae1329524a8a96ab1a384ec3e5e930b187a2a0f263276b126642ff14a479aa2944c8d79da565a3550f25f1b1ff213685146c8f3fd5a9f24246c97a6f2184852b8e2af30369334ed5b2153856ac41654a3fca556c866eab4d826e9b35d630f13d4f87d28ea9ab52725126a289b20640a7c939b8ad8d8b329c96aaa4294aad5587d35ca712e5893e55883d0526ad7fc85c2c1)))))
(br 135
(br 102
(br 60
(k 7 11 0x95cd43be7a13623d43659c65a32c4ad4e4d996719aac426c8d5584adaab39e8b316667956ad96c044056a3ac31d3e9b1fecb56835d1f4d8cb26e63a6cd7a1a4f0155863b0c49e02ab202d559d04599862d44d89365ac4c39b84f926b113e49a9c29d3e49acc4db0e3619eb319ead1e6619663cdde27c9365ac58e1bc9191749d0cb78a79e92b67cd42cde691c9d5731)
(k 9 15 0x32c96a6c77838aac976589718e5f156674d8c30a963a7ccf2acb741d0c538b72ad0630ca0863a0e5aab4dc7c779062ad962dd4e46c5396eab156c74dcc45896e262848a996b2d56d70d57598630cc74d996355662dcb306a98e7596aa40e2cf908cf98ab50625b37196ff14e4844fcc536205671b5a8b30c76b9c42454e59adc38aa4328b24b53918f3b38a6d57550e626de665863a6d863ccc72764b5d6d559867ab465b0c1d53e2a5861de54b55e667acc67986819e6b7418659372d3fc9c8c32cc9b9089f30cb798c6d6a2dc5b8712de62a72a64d52baa895d7cb74d66221c48902c7102b7a1863d553b103410e62656b538fa6c123559a95f4d66231c971063f99e86cb2a60e641d0d9614eb791b5c26c4c54148adeea0853388137d6c5bb3ca71024893a7faf8a92dd06b3559344d89d7591f31d8626ceb31c95889205d6d5598b3196ff054caceb59b5440d3665b1c4aceb59a750614e46d96b1468b3196ff20216f019c94315a9c93355908b729e631b5a85bc7c19ec72de862de3e9b04eadd3546d238fa9c2449520895acf0129ebe14f2b41acc286938b849d0d8e0e33153b2c95a4624e8650432d6250e833516280cf43999691cc6c62872384841aa4469ce5ad75598c355662c5e6618ad1e6b330d0614e1272d65ac51a18645cc398c6c4f9862c5972d5a8a99ff2b4c49888d195630916a46a6a565434d6631b11a32cfe2056a0e2b14c50154cb5568f))
(br 88
(k 9 14 0x1e51623b1b798b575a9c3fc9b9e4b58188ecdde69b13623ea68dacc9a8ef4784bcdd364ad1f538ef29d66ab0f30e6eb206ab5382de86730994766ef34d89d2ad66cf09bb5ca72ae0629a2ad5aef13b8e91d9b811679a69f4ad98a9de617cf329c9d91d10b3179bbd66c7098a5b432568dcd51e6b8a1b85361c28f08f9588f55b5c2d440a749ea3a7d60a9a4ca6e6e2d250cd49abb450d3435ea22cc95b5e6a26ca9a3cd7a1cb42adae4d8a12ad1f3d4ab0c4695a48d3b4cc6389355d0dae4d8639dc1e6c73bab424d8ed70b796a627fa6c63aceb6143354544998643cb46bbfc4d54223c9b46c6c95a864252d6baad2a08f8b9aeab11d4c5e6c71438ea6a98c6ddebb0ff9e8e126e5a26f211de485517fcf426c936093226c9338cb4638e14288b98649c6cc7a684b29ab2c6cff4ccc4fa0de4fc6cc72864dbfd5a1c4a723c2ccca389690c34cce2511434f6a26547c7496a5496a6a214989e46a12226cf3314dc33d0d9ead559214c414f1b98d34286771de7d49845e7743237314dd1e063609f5371d1262ce3bd0d1e19d071dd372d5a91b123aaa7a31e8721133a7a7a45cab126c73fe871d0fa6b91f2d13511e49d44ba15649d5424d5751568c723cab25a8ea2a93a696448eaa4d53d11663cb6d22872d4f6e211f1b0e6ab31eb21e424cbe852868b0d723dd673a89c51acb)
(br 74
(k 9 12 0xf33acab13a40d5618daab30a745846cf645a9de613d3d926a77591f1fed733d362369f12b318fad559b044993e2b4b56784fab4b516a8d8d8264f26791aad2d5fe2b52d07956a5acf2353d55b2c4d9c24d52d5484dc1c7f0b52863e8723c22d420df1f4cd56d7a985496b4d1422d4c643bb479a6a294265feb54d890c6cd554cb4c212eab2cd9e0c69d0fed5182132d73f8993fd36a513623ce2ab1013292b32e5a50aa67ac31266184392676a3c2bbbc47c39a86a67991f28646a71510e32d9985f15c398e37da1a4623c870a9909da4f27a9593d4868657a9b5d561db214d41dea2306b32d1de53aac8085d988a1bb642b511713f071de5a4b53576a8421c79c7e424b60222e839cd428d8d88345c9b32c27b23988992ad42a70a17694f4aea626c45a5aa99e9514051ad77f838a9c48cfe4b55283077a18cf1de3e478529fd667910e29d513891b80a35aabb)
(br 67
(k 8 13 0x3ac75850ddeeb6aadc6b94e29d1647d363bcad26c2431f8da9de626cd709b20e3e3567aa7758ef2ce13b538fa6c3cd2326b534f4daa71dea123e0717695b59a194340e7a8f55b040bf4347d3635c48501a189ad4e3e9b8184588d55850cd445d052156bbde6c718e838e1479330bf1b237072968d8a9274b5a9c7d362746393aa913aab6bb0ca9a467990627646906d5838a9a0ca1c051e30c2b4b5234658d841ab58f431538d85bab4a563c7d3648d1b2668da3c3fe468dcc43cdaa8d91ba9c7d4e08946aa4418a726c96a66837f98ea50708e353558a73847146ab5aebb)
(br 60
(k 9 16 0x127779aeab354c332c545664184db04c39bc74295865d846a959626eb3a86ab156c725631e86bb1fe67956cb5688db1c77aec9bb0d424accb3bd0159cd431d1d5297519eb30b367b0d3a3fcab32cc3166cf5a83cd8ea52ac31d664d8c72cd56cf56cc431d362564d9e6c15380c67726649a6e5aa5136b50c63fd3e67ab596136c72b680b54a88d5808c798b3d672f050a629d679aa0594b9ae0ff0159a742ad36a10d535cfe4da9586063538cb29ca8b5dfea5202d55d87987f26d86a523c388c677853a7d3629c9b52aac55893c04ef59b55833d0fa14e4d89d9e6ef26d66c71c2234ef14e6bb86ea14e6bbfc53aad1b428a726d3220d016aaec1016a9fd66658994db0d4a12667956c70994db0c26d32428ef136ff14f1b76aed421264facc19c9755a6c4d8e14993e55a9c0933feaa7d538d559a641267f9dc2b9267d6591f35c798e1499f54e1f4559764996536a50d59e83e9fc9b1662949f26de655bbe5a29c9b3bddaa1608bb1e655976a70c31324f926ef8d91d55acc2ad824dd869b0ef499323fcc32ad362ad1acb5a8539febb08b94ebb09b29cc6cb8d8539aebb15f5551a4db2dfe3cd8ea51162648d5db54638c711aff65a7c5994e6b8c74d95d594528b34fd464e46aac50cb3348bb2cca1aacbe3acbb32c9dacc5d99743398ff4db3d5b21)
(k 8 15 0x256304b579a9cd70c7528d519eb531acc31ccf18e8d56870a354a2356acb029daa99608c72ecc335461a2c35586659772d5486ab0c6b9aabb0f39b9aac15284999e5dbfc1c576d513ec75680b29b2aab342b04659ae18e8535566a90d71aea713242acc8226cb20f53d3b44ccb512a5063a6e3e59845aedae31c49b064e4c51f1374310ab367ab55614e40d36c70e20e2734189d8e71b31dde538ff31d36bb4684d89333d97370b332c468b744ab6a211aad9684d9644cacd82ab07d2ecc34d89b65bfd6a0d5758833bd56c131cc31ae63841b5dfe3b45596e49ab4399368d8daed42097265661768553b046a98e2657632ccf4b879b1c63b2c39aed1aad1966186bb0cbb7f8b36a8b731cc332d2e31c53aec63b2d1aa50995d88daed4e59849bbc8d65ad431dde20c9918ef35b8a735cc71de1cd6e1cd1b1b5da84bb21))))))
(br 90
(br 145
(k 8 14 0x22aa73ac2c54e2856ee310e47d4eab0837787346d270a78dbbd3e1de93c8556474ab70acc45d66252ed22ee32cd5220c90b8d6e20c9092ab370b0c27cb7106ab56898bac8fa62ab5388da7c93aad66cd1311c6838ab41c84e1569074945b81ccbab72962e4c9c283509272a4e12649f59893c5459a3e3b6871712d938c35491b074a870d648d8a92360f2153aec2ac33b0e42146a59887d588409fe55c842cac51a21c5190eff2364551b17a184cc1c20d4b17236870ad8baaddecb)
(br 165
(k 8 12 0x59bcc5d88d6785999eeb559871f1536596632d26052cae4eb379859c9c8755847cad3721c7761c6c4dc9bc04bb4d8a1cdc776588f26ccb8dbfc709363fc59b84b760830cb79ba6cb309ba6d86558ad43b2e3618667c045b99e830e16796ead8f83bb3c41adc495016194347d6e9b097709476199eb30ee4bb2e3b031761c2b32ec10f538db2d2610643aec555318db2dfe1c29312b70acc8e8ff4751acb1277faed9f071760cf47a4c67a8c6683cbbd82ab2562ac43a3ece21cab8f92946c94a1e86bb56875b3ca3256808e141b0c3b8ff4192b384c347aed4215a3863a5dc7c94a3b431568ec04404935599e2a4e1618bb52c9423694a05864b5293b5325287f14b2755cad6606395a03672565463a5b54580d0c8e8ad908bb8d8bb96aa42b4bb9085d906a52ae5a80bbd9717)
(br 155
(k 8 12 0x9b3cc3854e9311d79a7c75890a85c638c79a0635c84474fab14dadc5393649e42ab23a11a5ba5f1545dd6cf106254a35488a84ea5a8f58cac58c6dc2152a12c44055295718a3236454b2798929827d1663ab113340d1d0c64b51d4cd4ca37fc8536c325e77833d0c5196290c75fe25b1d0a96199f2183921162c307fab642ab81857c84479632b12e499465764224c46965631d08d55ab62ecb20630cab1862dd3655c0e3e1decb1deeb11a4fd365bc0e2a0b775956ad15acb8b89f136b726227e764c8cb8ba4c23536f314d3cc994db0c4fa068baae36cd)
(k 9 15 0x11aab30c55b34799065395a164ad65895bb470ab5822ac559c2c11c2c3182b78fc0c3864a518ff32cad90c1c1fe76a426729e3ccaba19e64e38cb72ae3e47d863fcef658599c665cbc81bb455ab5822dd273bc49cf3430af55c7d9b151d648566558ab3ad2b6182dd423fd2b4d12a8d242485c25b87fa54a348556ad5d921242ab202959212ae868d65875956ad18649d56b332d9b1725e30d53282a9aae3e29ea9adc2dd3659997471665b88765cbca39476189b5b85bd4d56cd8d859c9c4ad56ef16649d56f30c328d2e5ba4e2de5ee32a62acf37788d16695a862cd2bafa6c4d966e1a38cd9388fa6ce319aef5bc6e2a11b61a6c2ecb14d8bb2ac9b8dcac418632ae028ab8c21d1da18a3ac65606326657478db2dfe176a93841e741385215dbbc77b2c2c9823bcb79088f58b8c75a362668daedde30c56d44ff14a55bbd960b729576a3196b171cc415ba0bcd564cc2dd86e35d8ef75c7c38ccb378cf30c40aaeb20955da3c385865da8447b2d622accb2cd9b2b8b83353e67a36b311baf8ff41aec2ce364a52b033d1cbbafc6d36c31de8b8bb4a4ff9d848506ff9595f16628f21499866f8db2e0f2d))))
(br 85
(br 145
(k 9 15 0x2354256c84a322e45d06152a1255c625c54c5d6645c4b62ea9385aec312121d0610f4349dc648443c55de26ee314a45cf2833bd420852b50677c8445e4a77ac440d276aa5a8e8ef49d5a795989d2b45563a2aa711e55ab11558e8a57695b210c65b9c22962b3d53b044a84ac5c4389ea34a1ab62f1f4192106b2c51aa108bd0cb749c8d90962ad24e2352d1428fcf62e957185698c951351c72d3b52b093fc98ab6256c216e4695b54a0c19d5293a567a92819d2b1548509a1c5dae3850924e554a146c8438452b04a18acf54ebb09eac23068697162d7057b795ea19af377789bab6120ad1c48da786095b559bcd49baa49e91a8e86756b86061fd214f46721c4851b9a8ad70a9cd77f86bcf52d2349e9da569211af1546d0c9595a4b5aeef8bb2c245060ad81cd455d1b9acc48da2f436585891b424e33513248adc4fa07310ad2456f1f538952b4958c67112b091435693d4ac5dae12b2716248c545bc0c54931489964ac5d66cd)
(br 150
(k 8 13 0x115035b046baee128abbc16266bac66bce2a12958a7a12ab366bce13270e1a68b73bce1acaa638c4a99a77bce820c12ecb7a9b8e1219af380c7c47d0e31d274dd622c59a1832731ca9a1c5691a31cb7a9c8459a9a24e5bacccb23ea6cd80c6c38cd79984a982e30c12c4c7a19c2cb9d8e326e6b98f3308d9089b2b4cb58cae3a0a7a4d8ecb8dbfc528b1478cd2c499295662ccc32ed2a2c52524e7790434a4f310bb6b9c55a30c6b95b290fe36a9420dae52aed42284952568f92b50a0c2858225576ef0ef8da3a19a7f19ab795acca985bd6de6546660e250a3656d73992b23c102cd93acc4a986e309566b5c5690e5dbbd3e2dc599aec7152c32a25ba5628c9516f217189920c952a2716b81474b908b7a0ab490a95debb449370f2669632b23a33447ac65620c89256716baa45295a10ead60bbd9717)
(br 155
(k 9 14 0x212a1428d72853ac31e68f91547e06c1117928ff49c9b8e89b35d8646d0345d8e46d176585288fa6cd74e8e150b0c93a068ba2ac19e9e440cff8a9512be2e8d88bb3c40e3e8bcf58695094a754215b036383853ad76182bd1a5450956c5d96a305192ac3136c70af46b2d521363cd4ec7136c323a4c5061e48bd4ca315e8d2c9176bb2d4a354a50a59e92b35ddac331d4233c8b06bc5d033c88baa7038488d8db2c45c93c25e62148328c8d11220d1b0914e419534d91a798184cd3653a3636c756845d061e5555391f27a6b23b5523a794da140932c9e53647d4ea51274f54a0f32b76a8449a3e3594a33eaa5087fb3d273cab583210e15393609b26a8f81d4c3cc9d5a35c6ba3446a9c79a06ad63917678769c2a111b4753a9b142799096ba55862371d11d478ef6b92aed252214a246eaa2642ca449b3cab42b51581a3635c47abe2e8d65ac4aa91609f6bc9c2b6ab0384814e4d9cea62dde7038f8eb03cd353632cad4068629cad5bc0e2a23c2dde6d71521c51acb8b88f2a449a6c23ca732eaa3035556427d3665d44f33511f2726a47a3636cd)
(k 8 12 0xe359c639c659d3d4316f2b0ef95856b34950932de7aa715a6393d60bbe4f0918e27a6bc85fe1aea1bfe6629c4a8c6e335c79bbcc71e6c1056b5cb379b364f150c12dcef719d6234ad304cd7989396e9592ae3043ab5820de5bab576ef8484551a0c67956aecc71334eb0c49cde26c8d49d025bb3602056a9ea620ca770b044d895405c2c304399b0129c3360256a0ea6c70ad406a6519012ccad101a9a9d9ab781c7c2cc80ab4838fa5620c508ad41966731027f92152a268612171b04958ad29495718ad6baec59b364e182a5196285826d14a4a94650e4221c52c85824252165ab5de1426d1666ba744969649642ad0810e69159b356e1426badcc71ae4a8ef20c5148501568831aca325542bb15a6ba0295b2d1b17))))
(br 80
(br 145
(k 8 12 0x4196703056acc8390947170e377877a64799dea55388d92d6abcceb4f8990798d8969e5aa9f5981066b71cfc1de73759c6a55bb0481a362566bac6860e347cd78bcfc20e421d48335d0e0fad751ca55245c6d0b152cb49f94a35e0627cd74ae2f3d13d959ae9d5b84192d959af172566bc0c2732b9ec1dc2c30e127a7691b2b8b893cb49ebb40aa848ee954fa360e2c45688329d1b0923e6b93d2c64a4853d15d07170b1469522a58707948952b4ed1daa7143618953b48d4fc1e362b4579623cd2a8d0954693d938ad2353d5bc54236865888d9e82e91a52cf5064b44fcf52b177189e92d08b20eff3d8bb8c7093d8bb5c9ea9c585394a9522b73d93c1dfebb)
(k 9 13 0x1171295b88f26cb77588bb5494bcd66cf09924c399369f2de3616f1b4245989f778b35bc5dd645c7793626c9f5996f1b1ded57984da943ccd61073f2e94a43addc6c11625b9014991f16e80c6cadc5dc63bd270d756e5f150d7adc5c498ef405c6455671b79b1c7f8e116f094063e2a495937438395f52d290d7a59d695adc56de61aa7995b862e50c71d3c8f8b73868e839bc2cc9b9088f0ee71588a94ad7c8b92b798c780d2e36c3071bce4e1d631de671c9e2a12971adccf1c6f38f85991f37ac4a5c063615f8da7c31d0612b1bafb0c9498ecf8385b926ad15e27b5f39a3441e3641cd7638b11d51f2512b35ce39388d9c69fafa54294b70e34aa7ebe38d33266a337899294b7a5bbc33ce130d1e30cb7398e1638a571a0e2e1336b92771c549ea0e11a52cf5c6296952968395c5c30e5683c6dfebb2128b92726de63ad1b09d51c0c425e6cf5b879a949312145d1b79a7c45dd6cf2367592620c93296421061b532e33ccd6b76084853e5b91714e455216bcec1526b25c6c90a6d27031212771b153174f88bc6d6ee312149e1220c4b51a549625b9ac8b8b8529628b0a590962938dbcd8e2c44ae068dcd441d0394932799460f33b8ce7d20e9d58a6c4f62e07fce67e754a91f41c799af1751aa48fa2e1013ce2e7d214798d78b8835297642274855888bbcd46b725640e3e8a8f30d74b07996cae2e0af3ba541f4eeb18db858737))
(k 9 13 0xb718e959431aa2ddc72b84860cae2af30b585bc2656c37185296ec12570179858b3c588589fd66c375c7c2c4d79581d562c1455c6ff12b4ed9650c0f2a52c5361ab2147d532b61c1c4aceb5685b8d577bac5b8b76acad664ac9db1c2c656c32762de56c171870a94476669daa4ad186a28a571cad971716610677ab4d73ac588816a8ef5bacd9a12b539aef3031b5d4e7796ee30954f93531890c1d157789d12ad57096eb3608d719ab31d635ce245c7535d5270a558615266b0c305de549c23854a810cd548e12a54a294e156ca4454a952b8d9629c55642ad1e61df292bc20de675addae40ceb53b3457ce17f87fb860e45c409c6ef3e8816b8484a23895c9ba864862ee322a48a8255642ff2364b5fee15688e9159ea8a7d13383a2a18e375535c286ff569030c7154b5aea320e2c8e245cef3e8816babd62cb05b8eed58f8871c458a560e41c83b5483bfd062b47127a90a0c3891f58a55c641c484b183d544389f0ad2c62a878bd0d9628a9eac2ff20ed51c2849fe46cff354d7551ab1f538771528329c1dd6271162e32c270962ff6baed1b23))))))))
(br 128
(br 102
(br 95
(k 9 17 0x46c65c5d0b1f654dd685a1c858b32b636930a323646e4e937d88aab4a3758a2a8c46d4e8aa1c5195a9381831d467509fa4e8324ea32bcea8bd150585b244851714597a3e9ba6c4dcae0611732d145193b058582056a46d148a90f70a0b3720a9d759312aa137aaa05370324c82ace36b71551164d3a86b9c5111615d51b446a681a3c8b921b0a228b3283aa7a1d63a46e2a4ee0a7109a4548da167dd14cb114883ee8b1116471468959c44c4fb8899438c153a2368ec9d0b16f15568f745c88a368fa2f5112181a2e40cb38dd7c46d119691b8a9614468b270eb46e2ae122e9384796c2d2aab075599461c440c455603525a4da293746eaa7541482931a2896c7d1baa995521944d9e449ec28928a958655566e23e889965a815a87123695ac218e226523e5064e9bc153a24f154f44911764a42257179e84790e93c6c8fa375342e5a7122e4ad1b4d88fa36c95491b70a174d12da88874554593a17114ab0c2acb727a2d6428aa1ec39593126293077a0aaa16a48a6c5ba7662c305bd053a5552ab38d839a1c4563e93aac8d86d93a4df648447d5f55a344ad21af8afcdd863dc9321e7697a6c11b4eace6e95a3eb781882aab21089255925aa9aaacc616d5)
(br 86
(k 9 14 0x46d410b71e5662447955c3c1e63e2ac798dbec878b78d89b1f4559466990b247d992282b332c95a6e77b262e1967f9e4cf12b598599e5d6b705b9cc9375b243c818dff2bba89b1c52aab0cb7f895a867955a943ec959e56649cb755b561f3d1d64ac6579a361e54a0b34f9271b3fcab1663acf34993e5b957375a89b10b4323c47d362accfa1943afc0c5b9376791f55bad931d1433196650d3e3ac795b93316f1f23e1e687275589f2dc488f24d8e20f2b30f28b5baae6e4ac558ab65838aad67630b77591f558b733c95b5493aad66659e61e23c49e831f2361e4b70f29ba68f39e89b23e4dbac22d5663bcc559371ba0d0d923ccc714721c6f6786f55926528156795398c8b19ec764a6c18ed579bbc28dfe355e61bcf34983c8ff4155c9df7151373fd1b498ff1670f4f89718efb678f315333d371b1fe63c2d9221f430b331e1e9b1672742d5643c3edfecf2ac1cdd64d90b5189b42c8f9c556c94a8c725c4b9f626cf2cf0eb4badc47c3991e9b759e6c907f2dcd213f2726cb73c93b1f75338aae2a0734d9f4324599e65d3e91b196ff3aaa446d267f8a36496e8916e3acf3236b34f86326cb7559e56a11f759f66318ef30e63faac7f885a8cf3648599bcc77da24759961fe43b1df631d6631de60c69b32c4d86365d0d1f0a642caefb136b3559e54b2d)
(br 89
(k 9 14 0x11f4ad867511161a54454956196e4adaa27c95b0cb733d062748d849d0d276191b67a544453b9689d9ea9419f2b9eb54f30f04dc6d15127a3893c54de454f2a5798f322a8d88a9e64ed53852613670a549ea5aa967beca088d9ecfa2369f24ec31d68dadc56e367b268b716e8305d4487b3e9bd524549bc746196f1f49ca885da0c6d22475411132d09b14d0251d1f2c87b2731522e87a4e3ee3e47e3741449bc87a3e3eceb93a0e8352c14389111c53627b0327b0f49c82bdcaaa0b1b4289b1364d5483889b4509b0513d3c85bcacb25153d38b553a49c4b4d242cf47b87bcf68296cac47d373dd029b13a4890a26f3d25b2b5b895d4c93cedc21e47ba153659529270a9878a98ba4f3d21e8aa2221f3d454f22a4e1a0893c44a596cac8f91f6b9ee4466e35cf70ce37cdebe9b4aaac4f98625452a268a15270a541ed2ac306f1ec631279c95d12a52224a88e9e50a9f15e224ae938d8ef26c4d9e41e4892564e4e536c312b46e4e54b3c584f2e1079a2f3921512a5478a325c3ad1b3b91b83a569f03fa4ec304915552cf9ca244ad3e3184552b41e373920e2a4e195cb51e7d095d162e3bc95c9de628b276192b11b4ae5b27679c2954091f22b2710242870a052b2b0792166e4dd1f4adee9b55849cefa29f4a2aaa1dd074acfa8109b8a9e48d91b9c824d4e4dc6e8a1de1bd376306f4d94f1b8aa25aab5)
(k 9 15 0x10249ad5e624df6af1f642d923556a0c9a29ab0b0c94bbcd5e22a1642aa59a9b26364dd4713d3ed4e1eeb08343c2c23f37282a2c6d6a46d92f35ba6c4696e54e3e2de9e12699d54428c7328c94acc42566224eab372a71f4d89b23431adc4ab26562349b3fcc923ab71166388b2448d319059f9947f992950ff6399271a18b709bd15155bb248ea8a9b8514b7414de36b514a215115a8a52747114a1953a54d2a9b6491f26e8b21e9b9656eab818791274ce6e50e370526eab23646c798a83ba163a2c255c9c2ae871b82ad5d633c5292624d9eaf28a0898a98dfe1949b11b6aa250e2141266e8d9aa9b4984ad1a8310a9367ad42568a3c8938b24da949d093cf4e222a794da559249c4e94a9b63aadf6a714a3cd927d84bd2685bec939054ebcd5e11b1522b270e254bac4e92a454712551a47552f312b0b23e455f62673f47de623f2d85a6d5613aeb08ea750a8ab2447445cddd64dde70509b7989b85aad6ed72167089f2961e7d89b23c9329e9f82882a7c23e0a4bd0b276ff7da955e21e5560aa90ff87822ccb1b23e0aa5618854548888dce58e652aa25a9b26a0a23e972369c89b96b1ccaa90534acb2328f723687896d4e3ec74da95561644d8652250e195271b097329128123622444a4e762252b8ba3c2566345cb221e1624c96a3a8f54bfc516160de3b90e4923d3646c6345d0554b0ca7854a3e564ad0b2a4ca29c95a3ef74daad6acb))))
(br 106
(br 86
(k 8 13 0x43926bf09318c8779b242ce1e4851f4944da6b150c6116fb8acf592a50fb5189ec3c9aa16fb5d90f5b93542d922970b1932116a648a32cc64ccdf71f2427b85ba847db269b1b4dcc438c8abed4638d6e2ac7da8d8e0b33cc3c4f541449323cbed762ac3ec7928d56c723e8d8479e61e2b29abcd2f24b0b7daec559460da6f7185a5417d9b526bf48859ad485946c910e49a16bf57c9c11f0f5d88aad49089b22e2ac97185dc3d1b08b2ee7b157dbfc8fa4a3ed661571b43d6e2d413f3b92f54cc6878f8878dbec08b7dcd50f0f5d81273587bed0b1762cc9392c6d7ee1)
(k 9 15 0x2d4939fec10a5384519e6af508ab16e859e6b51e62754d8db2463bed36ef13a82936528ff46cab12b7f88d8db248dc142669dcf54a27b2b7f9c30f5d8ab2d44e95546d15528a0c7d5ec90ab93c15e63244d8fa19d1b469054ead44d89ea964e47dc225e51a3424e633854a4551b3d7faec14b3d93888a9b2f7fb05f6a71fe46cff57888bdd56254ab7d86314b1724e8baac31a2e3fd2146d1750957370a18dc156e45c52936b541421d157f8ab14af33fe4efb5d91b0b6c551a165354953a277174545d84ac5d57279ea941773d8b8f716f3d8895590897a428d0fb52cf62aff6491b24e8baac7b96a4551b0fb2150cdc8d92a9092713e529f54d4d5ee116a122e93a548ba4e9d9eb244860e85a2e09b5a9f49b8eea18dc1586e3087a4ec322ee14a90f2ed4a05538542c31274ecf249df650a94ba1e4619c34d16e455c293cf41e67a12e952567961c3c70bec51a5e30ce126ebab509bc6c8dc9d861325ac6dc3053e846d6ee10f29eb0c8b91b49cf247d1749d2aab061c9696b53ec9e93d26a9561c3c46d862729e91ba0b0e4e0269e489a0c6dc3054eacc4e8da5d84ec2c274dafb499462341b64a9d4f5c605596f5f4947dd36369d4d8b311a499671b13b2ae4e1be36e308da28a338e4f0b57881a5693a5449d425d09ac2d275789b42d6a6d0ab9382a6ab9ac7e064c52785893d04a2a832512254edb318d90b0ce5bc6c45e7b2705595e6b0f95a75862847d97446d264d5865a9b49e91b8aa35c2bf))
(br 130
(br 78
(k 8 13 0x938a5a9855c9c2acb31d799f646c38c75d6a71079393643d1b15646d6ea775acc2cd3e29c42cf32ca6d4a42d6ed70eb09b5bc75c626c759e649616af136ab24e4fe4a96a3ab76b893bccfb24e286ab8ec6d4ec90ab53883a956629ef32cc29e9ba6d6ee38e86f284ab42dc23ec55c2daec71278f893c3dd608f9ec8fd051283c9e362ad1f1179ca5a20e44ad7390cb355064f0b6b90b2671d10b2ae7299c5c0cc793e90745d1e50c6dc6c31f624b530ab30e4f0f75861922a0c9c30cca30e3f2d18123e4f2585893091938b38eaac0eee32cdd68eadc2466e54d27a0b0e36bf)
(br 70
(k 8 12 0x14523ee713e3ba372713739d5e4dd1b758af0e69f13eab93b0449dd6474b58d8fb11f73d4c4fa3c879f6294e18faac8ec6d76a70a5a992747d175588ebcc4fa3d82d711e47d2745d562c32712d8fb8418e4eab7d84fd46a9c9c55c3d0b758a122eab2dc578a170a4e36bf107318ee0eea58b8eb2bd1d14a57c5c2a5c225b0b45d4b534090f0c71f26717478af15e9f17624d52e113b6095317432b065a22f438ea963646cf747c8f98c9f1ae4f54b1755b2c4754a1474fc6d0b578759aeb75f8fb41c10f075296f1b14a6bc5d76e3)
(k 9 15 0xc133c598c9718ab5fbac5f8fb23d822ad92d70b33fa1642d1e558bf8d87bccc64c5c1dd42379931b71b0c3ed0b1271b5f91f1375fc6d86e10c371a1e43cfb1863ed45398c147957278a861b8e2f3d071b0cfa17e579872115e49d074dd4f50d871b166c1a2cb44c89931e4230e4a38c55c3c7d8f338e5e2ec798c17da9c47956d72ce4f15047b859613f5bb5c5dcedc7179e89b24ebb31c939ce83945399078d887bac4da0f1b6184cc9c7da6d0763acc618c130d1e2a6bb30cb72a70b55893bcc839e661c2d8ed708db0d3b5495331c3067661c6d3643c2ce8e1575363c6dc21dca2a7c3050e4b9ae3bd4c1434192a3e6bb1e16cb1f615f6198e2256e5d8d885b5c41d773b92b8e5a05bd0d571b182eb15626cab6098ef314540a364f439cdc55d0d8606f83c6d8eb30c779855c9dd6d713d27c99aaeee157170ca3bc6e8618655bdc55c6d36cb27630e8646c8da8a156a299176854d850d771712f4deaaa193725e9bd54df1b5bb8e3aa51d6619372ad3638c7190f47e6ac33aeda09993a4abf708a726c57d145396665a0445e7232c9b92a3c2731761b8c1764238c9fc6e4b6d3e870b3c33d5e5289b758eb24e57e0f1b6184c9371b70acc5591b2167bd4d4a46d861271b7590729e83c6e8acb1d63ad6e28b1b61824cdaa10619664d47a648170afc9c9079295e46d456185bc6c51e4b0b75b8e5a10b451d655853937438ddb471937252b22fce35b853d66862a299b691b0a755cce4a891d624ac35994511e499371b658c324a9b24ab7719f63ab5)))
(br 90
(br 142
(k 9 14 0x2acbb1569b20e19e60cdcab938ab819071ec8b96da3cae36b3056aedc638cbb538e309f9db247f9c6bb4d8e32eccf598bb1c65da9c0ef4b4994e4bb2c8d8a51f656718932655ab32e8bb29c4de562755ab332c7393a8d8f39ba6c6489945d6ee335cbc17679974528e33ccfac15385298624cfa5d658c329489186609f5660ab8d9e6b71767926438cf2428513ccfac14d91b38c798c9132b78d8b74ddc616e7955a6c2accb2ec5da6e62ff56c84759663fd9632e0e41c8f275373fd3622ec9718932accb11f759965993e4dcff54b3c4d89f26ecf2add6c956a8c519562acc9539361331b26c4ad1e55b3d662cc18cab52b25c646d3726e4dd36e3618294c32ae663bc639d89933c56aae572d15e2a58611e19556a92354a3fc8faad374b65bdc2ccbb8b926031c7d46819034cbadce26c4490270932eb5b89d26c47d2e81136a91d695a36a59372374bb8a8a81a6426cea4ad0331a2e26cb74ca2425c9d2e96586bf)
(br 150
(k 9 16 0x1ef1b25651c4cafe361e71b71b0c17f0b17f0fa98a3a5f0b71827e8e5bcbe36eb075b3cbb08767bed5a7188dd4c63286979dc3c9ef2b658479f61de8623e56cb0ab2a49f23663a1875265f6ad20bfc3bcb38d9c61671b38e4e54ce352c4d91b568b771cbdd62967bc9ca9b2c7bb8d86192296eb67ab46492161b8c21d3613663618f728d9ecb7f9f433d5e7f9861361dd9630d7e9905d21c9b4f8c317f2750c61cad2ac125e33c87a98ea2fcc32ec9616182af24ec30ef65a1d2f1326096e1665d618cb7fc847f8e32cd5e61bdc49cb761afe3611e3e9f69b07fa5e63439ee4bcee778c33fececb040bad6e2169918d86bf0ef7584a8995fc9d8646d071ed36b388d1428cab16e43aed5a15b2171849933213dca3216876591f23f671de85d2c2656ebf758b716e7fa64445eecb07b2567fab6424943fd46ad1df11a5b24bf4d94307f256375f2372523e2fe3699166959c74724a3dcbf8dd4ca58a5a657f110750ee95a657f0b61cc421d822dc24c832eaecc35085d2168aa8cf7718719748da420f71b7bb0d6646c3ba22ff2ac619454c8979d86098c997f957210ee4bcbc8f877858777f90b3fd3b83a8c46d860ef8da4e76445fe1df1b2772544556f7081a984da5ea1bfc4dc6d1f3190b2364be16ff3b90b47c399034525f1b2adde8765a9409b97946bb30d4225e7bc7c95a5e7bc6d661470b0f7498f759c6c8da3e518872365ebb568eb1863eea71f1f6759534ad870f0438ee93a99030b026a644c902a3a3d863bcb32964d8b35349c6d7ee1)
(k 9 13 0x27cab15671abc5fbac8b9c645d7ec310b5fb8433cc3598eb538c36587310e7ba3d3618257c84f771857a8c3bd0b57a7e811c252d0e2bd3f518cb39dee8f0cf13b45d4acb1ee45d96c3a5c6c909f6e3b69f41d5d65285ba6c45e5e29546e310e5595e52a9d921d6b75f83fc9c2ea5483936f70afc6c41c5deee310b3a9033191baf92b2dd0b8bafd869d06320657e36872a629df6ab145922369f33cb70f218cfac957847a1ccf18218d92ab13a49d5627caba0c2c2dcab3c97f1b7583cc839f6939f9ee8f1765fc6c4990e9b8bf8da85c2ad09b136abac8bf7088f46ca32766193b7fc84659cf2f19626eaf51871996af16e2dd36c190d74fa0afac94a1772f255c23ea9c579362254a18cfacb095759365785d28d4a3eb8c515d65b897bad1b70afd1a25eeb25eff11b38d5e2bc3caac93a5ee319e5b9931b75d64679f55b15)))
(br 86
(br 138
(k 8 13 0x9b9925fc6ce313618d5671921255f647d1b38d763ec8f46c8d9357d936ab1f60f2fb45d5651b8d9222ee310e8baad96a526e2fe362ddc62dcacaad354f42ddc68d8e346d7e1571b63d052238cab14618d5628dc6c910e31896c7cfb4aa361e6fb71aec3ece34392d51b1d4b270b73c9461e72f968b75f8acb8d0346d924dc81b1dcf1d26e5583ed1f318fb47cef4aaac25b2755b8d763ece365831a348f88e9e4919aaac1169959add7e33ca1a4e8faac4995614aab4a8ab2dca32fcaf318b72ad173726e49d43ac97f1b0bf9792f49850cc7275593e085a198d6ee364bac8d8bb0a3479361468f26e86c975893a5aab3045b93d4bd3627aab2144f8c69ba1b25c654d0f13d87cd46492d5581e54e63cbe1f4365829ac9156c7a1a8c998952d663939962952764cf41069522c6089b6498cc7af8cb31e6a93c85f6ff)
(k 9 14 0x3ed969f33c4e91e8db2429df63ec873dd562ace75d8f73ec96aad9614e81a378d11e28dc655cb592a50c981855c0d1b0ab8daec3ed5643b1cfe2ac7daec7d956cb19221df63ed56c7858e710e7baad6e31c63a7c63adc46e6ecf18e31d1b67bece71ee658aca1c14afb3cc858eab147858cb8fa0e4b51ba087dc851b53b2537310bf5b85198c5fa54b317e31966565352dd8e5107db1d0e0feb320c8f9b57e2fcb37b9155627ccf2dc479f649946c9578fb38c3c90e31aac25a950f26d55aec599ce216873cdf621ca355b1c719460f26355b254b270ab2de6e1e60c6a373b249bb3c599419a8633054a64aae3e16eab03bd2d1e7192755b2449d565bafe162dd373ec565825baac90b241ccb35bafe36eb2369b8a9a1d1b32c565478db3df673822d0e51aec43a5a8db2d563ac7581b65b0b49a3c1b64e9fa5a49e16ab0b3558b35b93b51d5349c6d7ee119e7f8cb196cf9a8cb52859c6c27cb37b8799d7353fca53cb0448636c712631dfe4847fa8cf79a94b28cf752cb55624c1c26f1c2939290338493a3eeb9aaac8d9d6b75f8798bf75cdc488a560851c7d762068fbad7eab1334ad76ff14a15727295e626e06c7738ab2066b28c57c48536ab718f765bfc558b726ecf359432872751bac57ce72ae06578931c69f0939bb3cab75cd42d2a59470346d362dce70d651b3cab75c941e4a39d8797f8e332e2e28c7955a95931d))
(k 9 15 0x639822cdce305f606538cba08943947111fe71976dabb1ae659c63c8cb1966526ce34389b1f6e34ab051a1c6c10ef559fe35c8771aec6b99635ccb18efb449361765bbfdc6a30e13cd7631dae31d6629ea1bfcc76589cb0426d0e26d82c971cbe5a30c0a195acdce2bc49d2ac17d84edf6c130e6e73196276fb21d821d72728d868f087b5c26c630c73599a4efb5d9864ecc9276a1c3cfb65bfc18337508539365928479a2ec31ae93a2ec16487fa4ebb12779b05f6e314e4d9116b912186659b542106d711aa7324c3304b222c649966d43859518468d777aec4db0d2aab9e861b5ce31467b932cb13631d4e18e9b225ae2247f26cc7598b33044d96653d1f4ad972d7b86198e8938c7fa3ecb51aac274ab798ab3cd761364e9567915681bdcbb26ea1a06c759b9c7b946494c13789d23ce34f8c332ca71c630dae7918671996f7af85d525a5b0c3dd865db8c3fe427b83291ea9a5b2e2e35c3f91b77a9c9b0a9658c12148f1fdc677bdca355b263aa5))))))
(br 146
(br 107
(br 86
(br 85
(k 8 11 0x9399252bec4dcf15063e18e9b0c94fc9df73b1921e56e9491fa0bccac8875b8912548728ddf230bb9593728ce350df60c971c7c24e6efba992b12263993277989f162874d4b72863dd0a54d3f43b86470922a908932ee7214abb14150d92f30935094148b2dfa1e48f926c9051c7cf2cb2edde2fc35a14931c691a1c5da2d6e1acbb10a47b8c9393c5c968c7a58f22445eb852a22c399e64252c4250f230df2d589214b57e4b41ccf3419386f1e67192639c9df70b)
(k 9 17 0x10b2748593e45d0b3cd4ac71034f8459624fbcd8e27c8ba4d965bcdc598c728cbb5896e4f863b2d0f232764f926295e609f65bbe465b852926bb1474f84f4df3b49b2d2383835916f314ae3126244935b87f1dc6f28477a86919e54a38c70c8d62bb8bbc426e160e671a6d6228e85a3c9d4f94349d0b385260e70b08aa128791839aa68785ac485a9494a1283a5e1632938616935d884a4c9f10938433907458f2a54391542527291de13e49b860ef16588abcc47c2c8aa168710e79845936792c4f328e8785a944d52351e12295238389b49e2a2c458a8448527a09e6169f638939522bc9f85b8c549c218f4785a2c1c2879188f1cc8785aec93885aecca935ebec8b849d2e16425e641c4a9630b7d8f31e75f0a38b8938585b9fa9316e37a6c7ea8e0622ca379d2c51c8c21cb1306123ce16fb4e84ed26fb1d615e3197a937d82ba4de7090a379837bcd264f8a9c84b15bc0c79849addd63ad4628c9f1fa9365c5e6e22e0bb4b85bcc1e48781a169b10e10f3b48df62948f22c919f68779a8d8e1e6a514649d2621c91a7c9da4d970714652d2b50d1626e2a6969328dd7177888ba168b084bed261170979a9c2a62e91907455097d89dbee169f06b4e926b71098f89dc86064ec9dd7e0e1be164245b6770720f0b7da6c45e7610f032b71722ef3af88ba4c8ba7e6e4bc4f90743cecf37da8dc6c91c6858de2448f0e337a2d7a11ebb22eb35890b40ceb2468590b70aec389222073542d6240c45c5d92e343891122e312b8b8eb48acc859371cc28a76068b5b89dab717117a59359dc0c40e6a939c2fb0709b6a6065479fb4b07554e632d207414e95550470a12819ef4b9488b2aa6d71c2d26bf))
(br 80
(k 9 16 0xe12165ba4e4dd2370d3c9b9f69b0c345ce19b9e248cfb42c91d3c9b639f491a76558ab798b14bd3695cb44784a90e4d16e709366d55cf41966f70824d7e5d954ba30cbf20465bc4fa17e5da4cc327a1bc935faacda24cab13e61957271570b968a9aacc718e24d767f0fb48d7665b8479a46b716e30cab85d3c18e772735385861d4cc7819f69b0f12164db1eba7d0e149cda0ff37ae8c132cc3478552146d55cf4478bb7888b1b55638424e0f0b2169b63cb54a3ed0b16649b1c8592342d7eab12655879a3cfe3ed0327ef34da16c92468fa862ae4e47d3611f2785b0c7995f23e9b8198175a16b74ec144f8c71bcf1619923c56e204b721ca32133d09dd861705186f75589f256ab2ec55afc2fea64d48155b0d2a42c85afc85adc84a0a2fe06414bf85b2442d064aebe11717161299370ba591f19317282a5c2d5622f2b286a3a821b6970b5fb0d3a09315e2e42d5ecb10547a52415e2c30818291778aec3cc4db0cf297861c2d033ce0ac713d8a92b276cb8b8a5a82a9a764dc14f785aad4afd1369396e4ad237784edfacb48c4b4f14d8bf25a93d7d2995a46c383891acc5496eeb039aae5a78a46bb2567eb2e2e23c30c5065a935fa744593a7b89d3dcca283273dd150a5a0c869e2435395896b0cc94d8af12350e626d5faae16ed)
(br 74
(k 9 15 0x4ee7ac1182e30815783ea5a369bd621fae32c5761c6912743e8da9689b42d3ab16187b11e6f0de32861a06a5479b48587da7cc32966f2d0de4f8859bd869d60c1441c91c156220e8ba462871776ac44168641ca1c5dda41d177ea9576f1070cf52d8288abbd1742dda2a5fa25a2c4db05085d054afd045953414b616ed085d05fa2c60a9d61877cf491a4e85c1477a2a48d2b246658b82bd04589952b85bb48592b8b8e6fd5daac1c471aa58622e85bb47e9e24150942d024fcfd38a75560fa216e310e3d8de49a46ab3694724d239689b0e2ab42d3b050bb8b917559862ecab918c3246ab85bb562bf136305c657d1712260b8cab9e89d157210853ea5a1ec93a17074eac41d737968a74eb0427536719965f92d27556f182849ca961c1c3ad2355c5c58899d853111e338de104912bd4d2755c2ddac920620e166497e38449c2df64f461994c91de7089f958cafb15e22c919867359afe6e1e6759fa6f20c42d82c909377a16fb10b58885916c324ce2bf4e8bf17e485f6710af455175f9077dc9c41a467d97f0b0e21bd225fbf5c648d052731710a71ac2a98fbaf9052b2afa5b112c271c5ce3271e61c62efd1230fb849067a09d9ec5d093291721296c4656ef2a6a584114a61a086721c57141ba9069e48c2bd4e5620c9348d7e1a4a0a7291295c70b1e64f6464dcfb48e12504a510f2385b8556bd)
(k 9 15 0x3c4c90bf0eac93c55232562ed04b44dd2e16c355884aacb11061366f58b04b724e5b9461bd6248c939bd56c38289b23a76a4c3a90342e528b90b82b0c50d294fe0ab721645d0b7e8fd109b0cfe0aab5fa74499c626f61242e34f838d4b8ea4d621631d4e907488819d671a7ca76485daa49d2bc6393a41d1e50dc69f10e49885959114550571a9df62749da7e3866e851c242d17414f74791742d1642d054e99412d7bc450579915416464148f85d3c1f685a16427b89690a8f58cac49d2d45d0b588af22c7927efb4b6427b890a7e852749182b8d561c29311742dc640cc323c85aacb0b8d16a90b7719865790b4c51155a448e832a0a69b08919f6a5994838b185cb6629d5faf464848d2b83b0c3c586bf04dc1d862be9dc1d960c785a4c85a6d7eb1162618cb8b8a922eb185b25da1865b90b58afc60962c917e48c5fbf51761bc41fac92dd024883ad5ec9246c3788fb1e617e937dc9c649869b1e626e06b70c32fcafae8bf30ed2187274e6c30b58c153a3847082da4e16b124242d621fa9ca5ac770b2c26c26e6e3dc9da59bd62c315e07196e5a4e8f2b16387960bec1163dd3ce322b61799f63cca5a571712382bdd86f118e8883f5e6af24241d1748e0ac3788792152d1863d8298ce594da756245d82c95289fa7c24cca639c72124416c585e72749831e969385ac4799d647849c2cf3638a7222216429f71b2423c77a4d5e1e4c94ac908b22a4e1b099493952e35388b1e4419163bce14ad6139cdcc72423255285b8d3efb2067da1638d0b57885a5a8b54afd7a7d))))
(br 101
(br 86
(k 9 16 0x21291084a450eef048a1d8f0b12945c459373b3782ba2cc743a848e89184852a2ca39da2e28c9b858fb1f65fcc426b3b42d7e18f0b7d8a1beca191c250eb104d9473b858eb06345942af8b88b2866326c48e0e8bbbc75bc4247093f9de15f83ced36e343b2483a5e26f1b0874d9fa778f13bc78bf4de4257f071353be12fb9d8b50a583b24bf3ee161de98b2464c74eb8ba4c57d6221d17b49423acafa1d477d875c8442ac4295473171884da44394afb6382560eaf4740fb4777bade29f0a926e6e3ad6a14285c248dbadf61470920e8b9cc27eaa50cc71b64b3c518f71e43ca3741488639e463a1cf75084d9e4f721687608fd2ce8b9ee63c2c46e063de169b9887ba6c1fb23818fd8ba463a32448cf264cc4498851946d43936b10f73a99231d4a1fa85b1cef4395f33cf731d36a114a47cb13dd3646d0b25b1f48d0ec112baf9f63bc538ce3f8fb2854b564df530961f73d3dd593794b5f1eecf9b8670b13fb1ca71fa40eaa8791a4612ab10e093328e70745e6e2468733e360e73948424ccb0919e48d0e49a664e61629665087b1a8613290cf27ca9a4e0e28465a3c6df622c85a1228f231ce368722e8591751e36935f84f50e0c7474f87d8fb8dd1c7d8de5fced2707788a990f1f13b8f8730915892a51d8e6efb0cf9bc6c294abc8cb3beca343c2d56e1)
(br 74
(k 9 15 0x1427dcecab0ab9dc5e5b0b156ef1239e956e110e379564f84dcf741d363ecab1826f85cb54a182831829f25a5096260b258627cc34d48da6c909e2a975838cfe26f1b4d95785a7c85aec21cc320cfe1f53685b26120f141d1c559e28da7c78a46060d5d068f1962f3970c14648c95586324621e166725aab15585b3d5e09b3e89b96b25d621683a2f4d20e85a2e3dd112045da68859765a830b14451b22ec13e90745d5f50c8bc2e5ac961ad42bc57922a5559e21870b15eef5085fbc4ab13781a0e85b0ceb64bb42ed02165095893927c57a0dc222e42cc347909415c6b15f857a44e12824b4f723eaf9c88bd04e195a9457a5608295abcea4f922b155870c7c27ccf57848d4737ac5c307788872ac33966559773b24685a2e42c40c8d561bc8727cab9dabc9190b529264f90e42d234ad5709153839ee54d0e8292b8b91755b0c518bf2bd2b08148d5f398b87315e51a049da46f183b8542fd)
(br 90
(k 8 11 0xaf33c41d114db0c758f7262c94d92144426d9331618ab41495bdc3bd4331a1d4b2d2068d8a57b9e226cef1def788c741b545578813ad9e26c117a99f73b858859273b10649c5c8777cb54a4b46d107a9a6c24c8336a5aa961a843a88f3bc42cde9b578819269b8e90b2a59e2563de3b2f10e3dcc73b13628e461ee8f1eea38baa4499474395d56457cad1d8bbbc45e6221c28ca9969bcfb9dc2d4a07745e72a3a570b20a20d0e47cf73187ba0f1d4acee9b1464747b98c789d536a9618af11b43bbc22290962a577a4ca720aa920e5492f42cee318478c3475c6b10c6f18291b43a6d927d)
(k 9 15 0xe182a2cf713e09f37c1de2b13245590745c4161648d0583d8cf761883a2c31e0a13eb183d8dc24ad0b0b183c8c83b2612a10a721d563e853b25821ee83a6cfd0cebf030ebe9b819391875f09f24e36ef276fd83a1624c4fabe2ec9588bb2ac27dde7e89f8589f3f4ef26ceaaf0f78191b8390328a4ae53077e84fa1cab85b0c4393e4dbad42ed2761532d0b337bf6829084f92d46e8eb32edc2384779524dd4770cb5f630d0b3bcfd64831e16779524adc32d0c7858f74addeed12d102af3de723de5664bf431cf751c755651d0b1fa51c5798f399093904798e718b33b37a7c549fb1d5889f23683906b30dea38939cb1dc3051525790b3bc47bf47191747aa56260b24fa0cb051f483a564f88941d8f2d24655bb494a2e43956276439570b45c43c1ddaef1561f50e22cc718f5310e4fcf47d09f6095620f536197624d8e6d82861cdc872adda9b063c2d17829f62724fb1cfa31c4e562979412ec8da2e85ce60b533ee5a48c9cbec9589f21e731741e7ae11566390e4a4e1277172ac879e8c741d173243853b8bcdc2ed1654d0221d8f235888b2ccc32ec9c976c72768589bcee2e2130b6394c8b992ab40e0a4acaf2ccc3256ab7bbf542a5))))
(br 113
(br 86
(k 9 16 0xe29d27a7ba4428327488a308745d273c9ee915293125a919c447e829116f2175af423e93d052248e122469125a5ba46eb23e98a962ebb23e3ac9ecde0650616474eb8b896a1c912964e424eb21e4657d237bb0426e622dd763ad82b5156162915b843ac52f528b714624f1797a958ef10b12175320e85a8c2c6071d4d893cbc81a4e41d3649cbacb616a3051c5e5ef110749d0e1372f63893a1d56c110b22d8e42d46b15290342c50617170f19392181a1642c8f8c19ea42ef8baac98898c5de21e2851e642b77591f28f3109b2dc9f276873c89b953aa9fc55a2c9fa8c9d9e6559e483210a745863bcc63c2cb7398c728d4a2dd3615d072075f16f2343893a3e91a1d56b112343887639212c493a468755b0612c90872ac9323eb7a08ab7888b2f48da4c93aac2c6568dade3a24d0b216bd578871228194785af43264e246464d60649e16ab1124890343addd62c49da1693276556165a6464ec45c2daa26b2364a1c4e922b72161a6462165bd54b4c8d2247d2748d0eab84afc18263c5460c1c2c58f0b5292f41c63821d62c796c2c21d070a3a1e0ea76488727d8e9b9891575890b24c12464989fa38c1649c428e7321d63350ab6089f638f326e63a0f3b1834764a6c63821d62c72fe8f0b84884b1cac99283a1297a8e930791bcaf5e9266494a31cc984bcc565225288984aac558912948763c2e4efb)
(br 74
(k 9 14 0x3296ab1106276fd78858a822ea1cf37da9411f82aa50e538eb8b852cf452cb64e24f097eaac9394e2cca76a96ac11d67e884cad3a20a7520a84aec82a45622ac42d065d923090e277a16af6aafc4567a2c4c1968558c19ea964e038a9d8221cab5fa42d50e2176419095f58c16120fb4f9154150e48e2ebb0f182afc7892245d113c65a20a8bbc53aab75b245986f5f9411417bc455628cab648bb4447d99255a44c11827d8a3244539e4f755c9d4a2ac559f6710f30b23e5fa0afd17e42d1155bbd5e1c47dc9c3062e28aa3c8e22ef28e5791f558c95542bd1d7f0b75af44263e4466e1bc3ce2221c6f23e17412232d93854d05234b62e445ee1c4b115e4e952830a0c2d7a505fa915f87749c1de1622e833ccbb93a0479976b1106c15a893cf441e7a444c1969112a53ad521683921304b18bad5921370745c79976648c93e89f32686771923ce42710fdac8fd46c7ea96829113557dee244c9439574dcf784ac60ac3)
(br 68
(k 9 13 0xfa20abb20ac354b5475882a455663888bdc16e91a088ec8cb778c15864748eb0c415228eadc15637d7d2241b557e2dcab4bc61afc26cb778c15929d17631df6648fb11d23efd5daac55b25461fabb3ecc997855b0dee2764ede216e55d0e3a47dfabb1410fe5b8eea0d0de2c382a941d6b7295761eea520aeb6a8a5047de30531a6ca36491726c5b51d788b729559a0c1445de68ebdc18c814e952bf61ad4245118f8939e52d8ba0649ca97d84ebac77a959216e5da9485abc52911246eb4f893c454ec9216fb978a932493a2e9baacc310b5590b7dabe421874123a4b493d062e50493bcd1d88aadee30c85bac1527eaed4a2a50b618b742dd741054d6493618ab1570b2a43eaddd72182895a7442e8e88aa420d4e324834ebaca38c32ac6f95abc49e231d0b35b84b15c9ba2e7b8f7939bcaaa3ab1c7d5658cc7548bbd051157a457ebd)
(k 9 14 0xbb30c30e0ab10da25aab32552d507baadaa2868f91e4e5434f566c38285b91761d1c30caf6acac5b87ba46fd55c757e9d2226189164893abdf64760a0f37dabc8292751df6eb538eb474913ec1ee851fa9d6190548aad66274eb2bc859d683152478c32bd3b2b32488847abd631d08fc55273c84febaa2b2662915faf4758b72a42166f84ac41bd62a56392116e54a44adac58648461a3ab12457a162a530451cf3938af85952bd7d81524dcee0aa5091c153a1fa549074dc144f936f752b0de224224d62bd15e5396e294b12dd36c11ee9395246d0b4151e2c4a3abef7163054db0d6a21254c142372742d62c31615b8afa75aa2c441de30531d4a42c82c1cafa1682add6a9b043b05aa1214dced075a860a957a1e31d4260aa764884a9caf047cac95903446aa833255242cb72a4af1deb148af449ad44990b45d8657d6e20a9120e8e2c485a2ec32de561bc93236c31058d9d6b78e8b09e30564a757e7d))))
(br 119
(br 95
(k 8 13 0x2855aab115709552845eb851d55c8c6a8708891c523434c57a212871fc73554849c2a156822e7355926ad5d849aaabd091122935ec74bb1c2385275588b5b91715f5349ab5671b1278a851d2655ab4488ab24d5a64a8ebd84bec23ab75a8c921245966b723691aad5a22448dc2950de9113a55c444453a3252a51d23095ebac4b53a325aa3556a3ec5185ad5527455786496e4990e55ab44994751af61208755ab4b3a8ebd7584b542d51565194755526bd106519564b496d54fb49ab5c30b)
(br 100
(k 8 12 0x2bc10649ab6122f485926ad57bec12f45c255a2b56e24f11106162ad7dc254e2570946ca10d590ab55ef321252857a16ed3f54229448c252a09dc7e2e85a94509433ccfb438a130457d0b5bdf72139c255aab0f32ad4a3b458a95422621f69f60923091828d956a54aaec4ee660a747d5aab8d87d2741cd5649c25f61f68398f3b0f263aae1616f0b444978af0fb39c84a12c55b0979a6c8596e42d564385595e41c5d4213ebd10b15cf14e88bcc448d5343c457aab4a89f127210838ba1c858938badc8f9214f441c7e2e85aad5aeb)
(br 90
(k 7 11 0x4dc2c385364490b45d422168756bac4f89d90e70c2d360ad5788dab5c29f599561f442d56ad1372f15a870e14fa55d6c11d64ac897d94f41c979ee895984fc6d0b14588bec58844d1622f31621e622ab1e62ce36859f648c49c2d56e1166958439271742c85aad0645d2b4fbad2abd2168da3a588f35b8a312f2dc5d96a854a1174aa7c3c4ad8badc4aaf445d2aab758979b497cb4908ab51ab5c2bb)
(k 9 16 0x4dbb454b545986aadcc74da7424566bd2561229d1e6a5639760a57992310979a3ab39e9e48724623b2359bdd7a891da115a1a9d4a4448dd041e522a50959cc87888f39bc2448e624892388baca092b3ce1285a46e121679a569b888cacf3a09173dc8faaa8791abd7a952423c9c2504b10793de4649c8abad1ba0a4428cf785b857a3aca53840f28dc9d22759c3415d91b42c90c258e12b589ee96c2452841a95d71742c759c32360ab43ccab4a885926e124eb11c293aad5a2be9514e4ab542c4794f90929d2755ab58213652b54938913047990eb116222642ab84ab58e0cb450fa44c543c9473ccca25e7944c241c67a424ca0f39ea5e454a9a6eb0c268e7944acc7981bd234151e4e758af3861609f9b8aba2abc3c8a7328a755bae220ab8889f60cb454c4989351d3e1cd5737889c279073798a55d83990f6d51565a3996129528e48d47122ab75a162c44fb0432b8612ad5ebec2b5562b63622e891668bab5d63547da9455ab58e1fa10655bf52aa50471d6831bd4a3ac58b852614a75c5d563ad6ead5dbc44acad75857aac3996651bae2e2bc56bae1614a4fbec45daaeb0d54f96eb30af26ca5275aa26c93cadda49c2964f211d685a46873dd5aab6087dd1c7da5af310979bf479a0e2aca5156e185b5442de63cd664d9562ae4e3cc7dac4b70529cdf685aae12ad6388b95697cb42ad2a1e655a54b152bf4419173786f0fec7798a53856222ea32c52f4996e484b118ea355ab45793b45d4a2168ba94af55bb576a1))))
(br 125
(br 86
(br 112
(k 8 12 0x10f4739cab13e499ce55b0443962cf2fc6797a2251e146832fc716a84deb2891274deb27155cb49e8bfb08ab0e751d62bb0732cd62cf2feaa650f339d62499562cd9e21c9306d73aad7ea10d5978d525a84a1ece10ebf0875d97ed5a38c1282ab12b1dd76d593c2c46e46418af499664a5461cd2323673acca32369f93f46e8e935f8bf42c3190659b9c39a369f13b0b341379212c4a246d7e4e5555aa4d82304731828311b4aacc90a6651c5a8cb538da4d9f07)
(k 9 15 0xc919254c1d0b0c131e2a9a93716278c550710321d42c70a731e2a83b053641c2c4e651b1e16a509d956a731e6a156bd20e41ceebb24247d0e21c8b5885751d46c785897a9ce72acc708b27e8e51d8f0b1ce6395f28e40e776d42d922a69d4cca9c6c85cb4a9c859f074dcc4648f31c5262b2e717a6abcc50e36ab28e9348824cd53c5926098f3b0c7ac8872c4a3b0d1d4a18e6494aa31aa9383852aac5d922d51e6304e614196a9546c785c9c2ae6e2accf8f95319f4719e3c49f142cfa3d0c738f15868f278abac499561634739d762c4ab1cca528e876396d29c9badf211265590e4f94aa110e31d4ab16489f1219baad821cc8713b1cc8763a7cab1475fa4c6a98e55a6260b24e226ea3b240e6c99bc8467a446794a4bd2343851d8e679949ba8ec939ac431d4a31cbf438bf31ce6a12422ecc7488c733c63a944fa46870c9a39cd626329697a8e2ec39b3cc7909c66a0e6b10e6a510ed525ea393e29d56c113e43b1c24cd64386f2ac9f0de7358b3c3f94e678b1a383554e63a1c97a7e29e8ef327e9baaef606353bcc18ebeab162cf398c121c9ba76ab33d3ec94d83254651cbd59a7c31c635187518cbd59b9c13f3b648d55868e931464891b0e248b557626e6aa8caf6498ef329a5353daf96328c649ce76ab93845cbc274d543d9c5f8bf6a9613557b4713e55871245ab270a39da4e17e43a2c23d627326ca3a3b1e1709))
(k 9 16 0xc10918d848aad7e2458264c9c5d97e4859226d2760bac5897e176b11369f6093d64c2459893a1251e36915f89f1b582e1059956648b36397e9193855a4ec12fcc97582ad424db1c29c9ba3b04bf17e26d42c984a742bcab1f49d538799053ce4e70cb42ae7aa71c24d81b64eab9e8829e69b42c55c9c3b8ab33b865a42ce12ea857620a55a6d273840ab2ac9c83c2c5593e9b82a85821e67d20aa70bb2ae161f52d3f84fc14874da858ea50c12764e5984b64ebb508bf17f0b578c9053a9450a7d821cc9d64cec13e739b57646c9d64cc5362fc82c9c2fe7e8daa4649474f956325ce9b75883b3cbf12b678935d841926cf126bf368bf4e42b93e678bb5fc2e5aa10a7236b3678499d57e7d70ad410749b856a6089b2958e20a9d31c21d524a8889c33d52aec1c3059fa3626d3ab50fa9786d21293a760a0c649c9c64a6ce14ab054e0f351e4e9d0f393a9493bac989e233e0e9b091a0e0a0fa9533e0ee1598ab28c36a4c2a69383a6c1f52229ac94a855a44608fac94ec244a96a41c43927474ad42e15fb5451c60b24891927d0c73ce422acc260a944989364a8e71938f3106eb5489f1aa93a428309329455a24953c8cb09708933ac49a443088948a94426c28dd1c2bc91ac926a39c44192a13b93a5e9b86723e8e794489f24c8dd1e0ee159849946e109d29ca97595e2248f2169570cac24d4784a4e5490916649a25c249ce138a4424e4e2acaf8589121c7d54b257ebd))
(k 9 14 0xcf31cc97e88d93ae74dc0c6389333d6a0c752a8c9d99e9b64c2c4999e5a8930a17ea95e246cf173aec39c9304aac5fb235d93b3f4325262d5ce9b8189308b31ec63f6a69b1065188f1539dd5526af14617a7ed1d5508b98aaa4a4a9c6e82ad49b86160714e92a50bf448b84515c2254a1275fa8b40c476a61224aac4b5285c217a4a9ec8b5484eb54b54dc6c1ad7a11647ac52a23c584fa38bf53a3b4b54d88b26d29548a2bf435c9c515aa7eb85432b12ba09554ae8a4b47092d0fa38d557b4546e8f0b61afc4ad863559e8289f1059bb0d6a1db3b091253478da56c35f86197667cac94a7703738bb39c95b3c3b4d67b9214b65613e29450bb4ce3b4eef7142cf8db0ebe15ed5176a50a13c53657b3c7696a5f939918b53c52995876a84b523b05252bf8db0d521822d5762d4a11826f2fd273b16a78a0a354b53c656cf16a6a9e26782d6bef70939ba73052bebf8db0e4e0c3738c35fc0c7897a5f851576a5739872b05d97e7317e91588792bd7a20a50b1c7884aa0af139cca2c49551542bb52987237e83f4bda28c32f6720adaaab30917a9ed145ece676354bda5c8c6a8ad2f44268ed55f8bd2b4fd7385492ad5294ad7892119ef729a91a8e955acac2556a272a98cf27e9652e8e27e9ab53ea3a24c9109f4aad57a2d454d26bf56c6dc2b3))))))
(br 152
(br 119
(br 74
(k 8 14 0x2ac65a3685911559d6c906bc3d56246ab5f8f124e6baad76fd11b5088735d625a89b24445e1296b5d562d48b9aeab5d89d2ad7e1625ab2c8daec8d89135e2e1af5385aad92ed27a1b4eb26e5a76844a7aeb14e85a6d3a38428e162ce369b5fb545585999c9d46dc219d0f2362ce1f5527af17588baad0b217091571b768a32cca2aec2fd7521e22ab0c228c45de2bb4c87da8c8daec5192eab88a944452342d175188da7d17598919538bcf55648c55c2d7eeb0eb27566185111c556d7968a521ef32ec47de614ea591aadfabd2163ed4e51891a7c27c939ba361eceb6ac3c5e94a28e9dc3d26fb59865a6459af4c911775a162ce369f10e4f926e15a887a4c991d685a36bd14ec910b5190f59b557ecd)
(br 80
(k 7 11 0x11b49afc4c976a51c69f21e5dadc16e5fc2c5b97f1711b5b97f4d3e843d0ec722e87adcbf4e8f710b43b1c10687858a58badc5561687936bf96b54162cb5291f848b32dc3cd6e870c752ac4bf87bf4214a5156cb8493717695cb4aea8b238b8c90a5589665ab2c489362654abb8d8cb09b10ad755b248d8d755aec4dafe16ed)
(k 9 14 0x2ad7e9d035e16ab64bb421e21679a6d92b7428b32dc499175bafcc9a2b349693d14e2370f212fb59b350a48d2f21ccd152558a714e55cacc932afe8abd27a888ab4393d166fb3259a32c46d665d9e491a5a1e61eab1175d91155b2405d28eeabb8bbc63a23a6bb1c7ba363ca5acb76832cf3639e471976f10f34ac65c8e225bd3d21e1eab7ea9420c2949779bee1e3ec7090f12e49bed9ab31414b50eab5e88728c0f6b387b358e3ad1742c5052295aac85bc466c3d6e3ac4eb8c45d0e1c6a57baad921faab14659b342ad7ae113a2ce369b5fb545e8959931ba682adee43b2c4394621eb75fbac499115589924cab21e1623695c442fcbb36c2d6e9b96895b2c4ae2210ecb326360bf2ccb464d2e169b768ab2ec519372adeecb1c63294e38d6e55a6c5fbae3a42c33c5c658bd5983c9d7174996f37052b2e2e8f0b74d99623a87a4d671b049ace1e8b94b3ec51926bf85b559ab51965f858afc4d996c97687699459cb45f94ec911b5b8649d55221eb723628d8ebf4c8c93ed63551f65f85fc2d9345668fb43c7da1e653252d0cd0eb46e1e8553866c3c66c6d66535112657f550b328e5a3ed9a1c5115fd157a2cca31da43e3a43dfac7031cf30f7eb2c8b97ac9528879f678a9c87885a6d92b719a13acd879f678acc28d2228d323c4c94eafdaa42d17136498b34fc6c45d0b519922cc9b4f843ca29b5b90b7085ea2e83a8c8ba363851ecd9c8cb2965fbac4f92b5ba6e232d1c616ebf75847ac4a50c68ba4d971d246888872f6161d6b38b90b45d0f1c29d3dc5393e499371ba6b556a7d)))
(br 113
(k 9 16 0xc9156a31866496ef71e245d927d1625199625acb559e24d4ab2dd7e32d3b13e9b0a79d8b755c0c6593752c5c8b8c650ca355bfd92ad07bbfcc3a6a72197071970b0b12ddd632d4a61c5d4230c7b962c919258b2c58ce4fa42c5d996ff20e85a6d5a294c312f28cf77fa6c2ac9990a5e7b8bf8184b20d378badc618c30f77fb2d361368198d175b9f47f8bb32cfe176ff5b8c94dab63ab51553c5234195f3c4a8c8d4e9b9372fcc93c4e20f32355444932bf08dcdd0ac93c49097e29cfab55b88f2fc4457f371522d5469ca228314a909115fa24a29c4838c785821d4641c2eaa1068708385a8d4aad96af452a46618a513d4b54aad658bd16249d375197648caaa5b1f65ab55626ea542c156cb528ab2de6f1f176658f7618c72ec9eb2d4b2350852c8c2957a618ad65c2de24ad0b1af352068586baae6aad02ae3f5581844d5616bd5fbf42dc55aecbd9699211764a749b9072d0b755bf5462d446e9ac9978a088396aac4b556c30ff95ad44455625aa52ad865352d5bb25ee156bd216fd19296a2216a4ecb616c307ea5b470b72ae5b2b4ec257e14e42d46fb1324e8a748899aaafc859378b88bcde9ab516a5f89b26e9d5b91b2fc27612b753b24fa10f2d4f47b896aec14a8796ade2e85aac859075dbec758f77fad449e2e85849936439075349c4ecf56e15b96a6e41c5d461214dc1d09538871ef2d4f4e2c92162168316e31a9c3ed0e21e5a7184afd5a24e85aac25a8385887246969c475cdc838badc45e7a48c85cb5379081c5571746deec311742d3761afd42d5)
(br 107
(br 74
(k 8 15 0x43c8392330c91aac55bfe1f4326e2a6bb55c9c5f85fac53a30c54d4b7daedfe49ca548cff54d392a6ad445570b21e8b8c94e89f45c8bbcc4f97e3cd93359b9274449da470f45c54e4e9186148e1e8b84ad0fafa6d278890f03390e9bafa4f1145ce2184710f250ce76f11148d653c94aaad4e172d109858b348e1e0c30942c85a470fa091143d0b21e88a4448e12879c5933555b342ae567f9d64dca1aac6187f65976ff91830e4ebf24eab8892719613d4cbc57723838788f15d9d67f1764b55678c9e2e2a2bf17f2d18624cc35fa74132bb91992ff08fc253349e82287659191faa893d34938c245ea7390ff5da6493c465aab85bb479861afcab858bf4dc54e16ab3c63e2f43ce6e96aac81afe2217b0b17a25b335dbfc25b335d8894acbb2fe161ff3d09e9bcf19dacd96ab16f5589b4cc2ae7b2b7fb0e1efd)
(k 9 16 0x3240d65fa65661accd10661afd5225b110f24ed235f8714465b0f11196c2ca997efd5587e9e4870c787b354ebd0b36689f1fe4b58ea921654845c742fd172d388872fdfaab5e9d4243375583fd375b9e61e2ad9226e5994ebd192b7669093fd0742dda2ad0f7ea147d9562ac88bfd069b89b885bed8f2d668ff1fe639e4539762dd113c8832dccb518cb7baac5e956c90834c97628d5630e1e4acbb8bbc63a45c96c2c61bc5da18e791374b6228593d21e1eab10f5dbc5faa517e42d0f6191f087559865bc3d0a0f796c2c27aab65855b2d8643a5f0f5292342c8587b9765fc2e6a7524617723839238592312355c2e6a851968b8ff116ab85a95daa108b378398df0f558859ccf3438eb3cc49c0c5e98e51d2f4ad1652d2b3bc2c559262ac458ee9385d6cbe10f4590f49af4fd24685bb42c4ab4b881bfc81adcab4590349c74e243d033ee6e2aced3f43f90345881a46633cc754e18e389970b21665a6e7fc3c878bf43cff21eab3c4e29b9971d24631cab858ab878a9384fd12655c2cbe2fced176f1216ab21e859fa76b1c6391624cfb5d946ff3890f40cfb9b8ab216ed3f4789571d65d54ea43cfb32453996ab12385bb4558b787bf46585b9e61e19a9e9233cc3d564dc3ddfecb648ab10f75b242adfecb78c750a43ced4b45596679a0621ebb2ae161572d116499763f5570f0cd55c2eb65f2067dcdc5d8bb3ee1e324fb81a9c42c3caae5a42dda3263a216ab0b3558ab66c3dfacb528759670f31c63b2c1456263bec214c64590f10e58c2d8e55448d059a43c8787184d5484d0596ab16243d0b40d0e42d2617c8590baa9c556bf1563fd7617f0b43d8e2470921efd65a840be9b9d46390b559b43cd8e43d567166891aad038eb266aad))
(br 125
(br 106
(k 9 14 0x2f52b5913644976424e15ecbc87831a5418c873cd925d5d88888587bfce15ecf42ac8315649c3d7a2256a10938aad92cd08324d6a2aca363a845e9c2529464f493cb41be0e70b3c849c2bd4a81bcce41d063a887aa4e12132719f0730a544b50925b0f41d2a7124e33e0e1272787a259ab321629c93cd442d0638cb61e29e3618e1ff2d5d9c48790b8fa0e9632426d772d16646d27534938ff42d0f2d5dd2d2a48d2d3244fcee0ef274ac2d464dc64a5479a3632612a70712544c91b2d50ea75d88764cd65e177230f35388b2747f94b2d4a8ab32496916bb43c3e7a264c90a764927969c446d9f0710649893598631227f3847155c3c519561567163c2d9aad1c242ce13e90f25b0b5085eaac9d25a83a1ea124e8590b2ed0e3349121d2755851e129ac3d1b49d26ad38849c2c970a326e5a26e222ce1e1bc7b24c8784d1c91a172724685845b8527074a831a1c888a1c3d273992791aac26e364bd4784a4d4ebf)
(k 9 17 0x1ce9b29487384ab1274c9c256bfc42ca5ab5fe21ea11373fe42ad70b3c529537fb2c4c84aa6d6270afc1f484a0e954c8e2708709c485a557e42ce11c214b7fc2ce1418758a1aadfe8b28ce2750a34182b82bbfcd2a3859c2a50a37f8ff28e4e54c78a9458a96ff85a555abd09d23d663250a2c426552bf23ea7126b3aa83257aa71325e8a764afc67ace8a19e8f24c9b0b3678a95e993455a808383a37455e96aa70ea48c5ec1d0ba296abf0a29c43ab857a26c5a8ba31ceaa93859e21e8dd7c1be4620de72720e8db854ab34484392613693648649c4e15ea9c24dc24c848a8c935e821c9388a751b08729e234564afc379c24446f222f35293721ea749d261271b1359bc3c9bc44888854e471384df0767acc15cafa6e6e1274d939376584891f49d9218e1f3d2be324e270a4f2b046d1fa6a227909e339c5929b5390f2221ce3e87a9ce749d7eab4a90f0c94aa748f91f49e1229d4349e1eab0658f348d8e9916649c7f42d8e65ac44de1e8da4c598939b906cf0c785aacea26459b3c932ad6a264cf21642ce2ab4a90f50d2718f0b3854b2d10e29cc7678a74dcc75589baacc790855c9cc785838c9c91d4c64a4e29e473724ec78492711f5599f371e620d9e42c18c4399c73b1c7d56c7878e715b63996871538f83990e71adaac4d966cf12a658e2932467399e0e2730e20829547d513c98d561566d0a2649c526a78dcd55acd))
(br 131
(br 101
(k 8 11 0x12643a949b095d1616730c34d9522569dd9e16ff25a3fd9215a972be8bb254a1861f5fea91867fa6d6b1d18e384f214a619cc4f94ac74b84ab0d7e15285a9454936c35ab342d6362c4ad19a7f90e95918679ccc70bb13e49ab4b58dbc53646c326375548c8d9fe63cb45089f26487568f75abc616ed0b1284639fe78ab4ea43c56bc41ccc7246ff589234f986a142870bfc4f99e47d2370bc52a252639e44b55a971161165dc8dfe43ce6126b163a854afd)
(br 89
(k 8 17 0x33cbf0ca247453a90afd17e2852239cbf4d8b128586ed17e618e73c5c2bd19e4b97ecd2464ad239099a08b70c8c9308b5090f4ad3ac35fb543f5862f478a94669c2d5a5831a95760b567d2e0617eed33c5faf4cd2947097e6699e9d3c42fdc233d9ad513e7349c3f50a5292d6a8d59089d2d44eb557e3b54566b0e568308e9fa8b9183f936ed3f606474cd1c231c5c9f22e9305ec84bf49850a94b57bb0c789423dccd5ab3e37370cf215da5e96a24673bf54a485aa19f0f0a94499e4fad59aa713224ea55e873aecbf29467a6dda23ee733c4c9c224447de2a55e8f15dc8dfa33c508e145d7f1b083528378f73d3f5c3236a824ebd919bc49c9d5e9aa7b0fd919478796a9f0de1ed6acf668ed3f4709fb231fa96a8a3b491bf52d4e87ec8d0f11639cb5ab2b1aa0de67c3c7ba7e5a76c6d8695)
(k 9 13 0x3259e9b0649cf1b678cd4588eb24c74dc0c919161da7ec8c7396a64c76764d85ebc476b2476a5a31cbd334c9246edaa9c464896bfc2965a52ddaf15ea0c3c57a2aaff3b5929585a8c0ea45d234abb443b54488a33b4f2a57894233c3b52a931aa52dda875a8ed3f49b0499fc9b76c6c4984dbb491bf54af1021eab237ebfdce39c2967b2331c146fd3b54af119e998ed4b61653d5710f4b91bfc3fccf99843bc6162646391b5506bb076a545892643ab44dad44a89356b5576257452551d0a95e8bd276c951b34475cefd0ed3f5ce9b8189315a5ea8c7685e95564a8d9a12d5095a936a9c4568e15a84dad4ad6aa0c3f5c266864b34fd10e78bb4d54da561613aed041d1552cd08354a8abd246224715e90b236a2aa59a769d451d369b895a6d06b51363b4fd4dd42d510350d164d89d514d51fa7089b4e9ab1f9592d25a7ea74d585864b34d58da5586bf)))
(k 8 13 0x64b3c40e6a3dd3670aac87a5a2b55664a945599e8b8c92aca5256c385852aa455a6c3c55230d367d2b63ab5097569235f90e2d56242c31d5a9711754a16b55284aa5c236755492abf0994aad58609b42ceb552d4859c2a518e4f61e5dc7b9bc91a1e07350f2549c2295512a70b968a0a6e21e47030ce3795758caf0f9aa5556cd18e52881aacf14a8ab5a8aa8f2ab2d4c90ab4da844399e55ab66a2c4a51326190e1329b30d42b52aaab13955a36788a6afd2b96a54504f156b1e16ed09124687136439423dc55488f2ab568b1186a110e13654cc743d555667ab4ea43c43c1cc9b21ca35556aac61884d550f55a84f14285899e61a3c67bc4968a9a1e164dd238186727691a9c61a5e1eab4a84493756aac19d561f48963c3c31d2e55cb43991e29c9521cf75588763a854afd))))))
(br 158
(br 80
(br 113
(k 8 14 0x1091763ac46b5d7e65aac48e869aa7c35c9b21e12c9132288832e9664fadc5b8609fc6ba6c27d06b73c8c11828d1827f4a895182c9136cb43a947da064545596f091765596ed70cb21e865bb0e3e1455da34b7096c1c9daca8ac30bb4696ed713927485548cb2ed1a2756eeb075a9d0735d7625abb3f8eb5ba964635c32539619c4424eb35d768d1924e4bb61aa4619ae57c6d0e33375ade2f052825f885294955d822d4a29576116cb61c1e4616ed717135e0ac31566196f0920a9192d5d8bb1572d4dd2365a963e1febb2fcb72462465d4ab0c919763fd2365a962afd11775875ace4e29c2962eab648af5f88aa2eff1618289f8a873266714de2eeb5b85bdacb09d7230a93d921459370716e938b7418b79bc54649fe156719384fcfd521072b0794f90eeb5bc5d86d5)
(k 9 14 0xab10e559364dcab70a942ec6d26d4a32586848bb70c142ac9b84bb429761529863248ba961230c19c8729ec7230a94692a55c8752c5dc2fd16e2dd661ecff2dd7625485295562558630d2910f5d9669911a4a8ff42aae1212b0914b2d8b8f31fe2cd6e2fc5d99695558cb1569561c3c2ecab0bac34a8c30f2cb52c5dfa19245d4a40d3e2cd6e6185b91b1755cdc79bc62a2ccab156c309555c242a5571726a4290332cbb30c32ddaab4a861c3d372a620c878baad4afd16e619e2244e1196ad07b4a90e3c90aa555c5481873274c9798951cc20d369d6197648cf3558b31b4733c43691a7eaad97058fb5c35cc33fd2a528855145152d65a96524ac8197661d0e1228abb9384aa4681afca2909428af35d093fd2a52aec22e4656cca20cd74284ca2e835282e9453fd3270cac438ff4c9c3234ab0c9193e324c3234ca30c8bc250a1ff230e648dff173852a1378b9cc28ab195e4643d2359ca46182ba7c2ba2e46ff52b2dfa0a527e46bb15b2ee46c3059986fd529c245ce60c37e88335dc32378b2e0a0cf48d5e529c2b3127384a2ab2709c43f68a70a0c939c29595895bf4516569b49c95b857ec36ac1c27d1a50ca6c9d2635e6a32dfe1e27fa7c93936990cb1cd3e8d5789bc25922ec579fe13e45bfd96873cc6590e4aaad4a28e6b8b329de655b0494956bb0ab3fb2417660a366628a731e62ed3e8f06d528bb27d1aab93c548aa12176e705d94ea560bcc79992ab938bb70c7c32cb32ed4a0c13fa945f9768d3993a21ca735d2755855b2c55aedc3238289ca747904ec9d56c911f43dd61e67b24c48aac49ace4ec12fdaafb))
(br 86
(br 125
(k 9 15 0xe124e156d73fe1e30612951de225c2a519e558ab90815e831c28b28dff21838ab2c42ad4ae11621ff350f39b9fe55a95c327135295e66789ba7e2169b5526e93a7f350b253a9556385357fc86124b44b52755d044d4a5558937fc861ecd1c249c66cb60e26a64bac1febb2fd23413c61ed50c14dd4a20ca37f90919eeb1e6d7958eb192d709e31bfe664dc7fa9c29ec2d7918e71fe9587fb5e6695276324a53fe66294c995a9c5299a3fd9e2946364cdc7898224496ac4c1324f18f8378eb355934d54c6ad1e56060aacff52d4c7fd36436d4d93314b2148c418a54a9093c596970eb4ee1e91a9c19a716a92378d1c4856155923718cb11aab325e2d70cb58a6627ea735e46ffa188d3fccd0f222d637593f6b9feb126e6a9534dd5632dfe1fea72fccb334a3411d6669ae9b9c621ecb2eccd7fc866a27c27c27cc6d72f5e2335ab231aaf30bf918874ad37848f348daeab778a324ce72826099a64aac55d345592629de6a0b542957a6492655a461829519218d82a779b8c90863668af20c3f8e2a32ac636489f89131d3576ff1462ad223fc935355e122ab24d7e2bd92f114e3c5662c5564fd09518f15787917a6a863469c4b15d8e715f235f86a9c43cac59a0f29f24c498c635d3e8d0f2a560d864f15)
(br 113
(k 8 13 0x177231627f9ae52c5c529962fcf18f8ab2fe12fd057977233260e176ff3ae2ed51557f93942521658236aa52c25822f4bb32c50d5629d7665bfe4640c49957355f81ae55c255142ac445cab52b049a8779650b21649e31d17e3fc1571f1f4f2eb918cb1566588d5e96f231274ad1f5b83acd7baaacb791afd221d66baad230bb759ae578f3590a75d9965b8833bccb1de9394349cef5d965561d66ba4f232dd7e91a091d5044685bd563b231265ba46bf326422ec8b88735c6baec18e7665a5e46a50bf3cc65a1e1252895234a76b8f34db245052393909439361e54aab608798ab7791f5bc745d96e2dcab3cd92d713e559262ad921564f94ebd286c9156bb918795bbac3ccab1d69315e24557235e8eb5b8eb64c9de315)
(br 119
(k 8 13 0x256bf11f758af485e6c914a9a92d4eceb8f8afa0c9d8d794d0c8faaea5a5b530c9939aef395aac4a4f165870a2c2ce5278b2e470723a156c98489d1161ccd7659d7371ae24cc9256ed84aad2a32c94c8cc9096aeccb90893c8d2d60aad4a1572712d79b849195648592eb6ac5c5d849baccb3ce6e4251d55855c8c66bce5235ceb0b30f2eb6ab34919e62fccb559233ce5232cf384a468232ceb3cc52aad824ec66bcc9185b936cd79ca44ec529af238eaac4ed56668b775b56421963ad6e3ac55b2d0b1d78c3c878990d78b8d791b2c197172f5260bd3c97e735bbae6e19af30915e859a5ca1966795bbadaa24e2c6126bcac49e82f324e8fa2eeb050d7e918e84894347cf258af4a1afdd6585af235582adaebb1566bb2c5584f87955b5d9723020cb35ed1d3e559260636ba7c2bcc650cf2bd919235bbade315)
(k 9 16 0x1fa70a2a28caf25d4b171d639b3c4c863588bf4390f6794b2910ef11fa0c7513c49b2963a1da52d0c81a6c52bf61210a51244b1282415844ecde9190f9a9c59a4dc58cde43c8dc2ab04a99717a990348c45d4a29d6f0f94821355454e6b722e4fb2c2dd7e2de1eb313e22abf5bc0c4b84dc2592f39b81e61ebb1365891a484b164b2dfe296cb17637c3c79c55e24847f8c979c251519a14e65dd4a197efd0f25fd452210a6326c8d58842a6cb790891c55e30f03b5fa9529515488254e68d58c5d5621ea710391a1ecb14e4aa74599363cdd645d973716e196873cc79b245d966b78abc4959e62147955535247159b831c8d090639d9e62de471553923424a096278c55174a837a470f1fb1765aae3ed70d55f8d53c53e678e1738bd2646693e5ea149ba944e9e29519a2966f70b56462f4cd11d6099e66c3c708e15e98222c9b66b9c439ce4ed264252abf1c2d5818e71274888352c8c3f6aa73bfc48dae7fbc478923939237fb55764748eb3d17276708b38b926679947090a43c70c8d4b291fa7092348592ff1ae48dfe70bc59707))))
(br 74
(br 113
(k 9 14 0x1f64594349d772324258951389831707f9d66bd7d1a2ac919e6af246eb77c4448c918bb64c860e3acff0695d8bb305d62a455c9d8652cb62e15e2ecbd75987230ff21d765ebec779d648d1f45d7661aac77986bf1ee9688325b5f3edfe11f4395f8baec8fa2eab7588fa1c47d53172ad86c988b5425aab2fcf18f895b0c5dbc47f8ff35e568faac8fa56bf88858b2c46aec23ebb32d5e61c4646fd09122e1fa4dc4556c30ef2455649c6bc45f6bb09b88b248b8d7798bb1e69da5c318bb46b5e464ec4b8b21fc9b6bbcca1a4f176486ba4ef37db054a3cd230a79193eeb3fcd71927f891b2475afcfe3fcd746d0c5f93b3fc499ae4894af37d921305923241755ef3788af264acb045d8c16bd8647270f148e4e15627d5f2313e91bc5d6ef5ec547d86baf6062833317664d44648c955c24439e623464bdd56d70399bed61065d5d858b2596c38f82c5925dc249c84599642562559c5925db0c4891a324bb54bac46b5e2e584559f66588d5d9512a3619dabc2a4b8bf5222ecfd5889f0f2c938b0ca8857cdcd62a49cd44fa4e5f651e86eb16278891a8b5e4705)
(br 119
(k 9 16 0x14ab314619a529af23599bc2f566f30bd6b8bf598cd21288af5f6931825e8c1222bd9197e0af4bd7b117d8cd648b30cb59982a512b28de61270909d9e72d4f927117d8a375af66e730f33ac2962e9db2cbb878cb17abb3cd923041ce12579af11079b8612cd1275e9274f9e7157da3c3859a0f6f31672ce22eb222fb5ea7432dfa1f63ee46af3849185d9472f15f2328e48c829f8abad7af10e1378e13d835abccd4f856c8b91abc0f6cd59c3de6445f610ec11e22cc9f7d8a728e9f91af4608222909e4f19da7d670f15e13f0f59c5dd6d51ae1ae8bc4576053c7cd752aec578b1848a56bb2dfa4ad231af0f0bb325af171170c9399af2b65c25da2228ba4e3c51123f1775b25aa0f3709ae75926528759c2f10913867238abe47151e695922589c30922e153849af377d8d7798eb8f84895e4dce70912d39b5e561ec31abc8b94eeb15e428f6d791c457aab)
(br 125
(k 8 14 0x18cf335cab099a6d277faec2091acb24e4c8cb26e7679b043c4ab8a9fe0ab33992bf2228ab5d1a2c4f1304608935054d9b871535567f8412fde315939c2bd053bcd82649334dc60a6e244b155c9e2a18315157271ce3255709182678cb30506e18f8398c94e9434e55691156b11d649c53d14e64eb045f87b60b8647050bd9b9fe45433a5b0f558cf2ac9c99c84b24e243c5297a1c557154890717a499ce2cd9e79cdc1266720d5eff0852c92b1e66bc250f324824e50f3cce2ab90895c84919ff0723e938ff9592779c25c21ae79abc9190e10ec9738d749afc7997a3cd2667acc648d721e6bafd1a54857a344cd4e9b87919daec94daae22cd1565f9d670a0e41c70c163e33448d445997ef119a5f9832d878c11822ad66eb17aff09b648ab5f92b4e50f59b3622d5)
(k 9 14 0x9d891399bc75b3c0de97489922cd064d4e139b0c1c2bf177050a975b262e67852a0d0f14ac961a3c3254a21e1c593053b448bf5863b458bf6120cefd7093920c3c9417ba4491c3d9aab1c2f10738de43a2c9b6685554391a2c9b1da6697a385ab2b6186ac8d760d590c0c4f98630ccf8788f92d4868ec35f8ed3f4e173867c9ce178cac5e8d5528631bc9f5792b6183ca7c1ecc6d52f59a1e2fd3546186f3dc15c32359866a0ac314a66986b317e8289132461d5461ace6e7319a7e992ff070c8e0a0cf70c7c2c5c3237ebc5970717e6485998717a9857b2cb30b165870af5666f16665a7c5e992f322e768bf5eb0e6e17a294bd2c51abb09b528bd4b992c37f88a88d3f622f30c92f4918e6cd3f41cdda7eaeea70f084c44b14689da13117ec5c245174458632484aecc37697a66bfd56166265762ed570f0ab87bf515788cb065c1523599bc4dbcc1bd360e70565b0c609927084d8f70558870bf43d9370561a742eccb589056489b79bc428c3d8ae32cdeb39d9114143f4bb39854bb45dbf5130fa996114a66a34a9386462f4cd324669fb1117a64c15e60e6b12a48893741522fd8baae3e256c30c37ea0a9d19291bfc25691bb57647d230e191c14fd65bc60ed7))))
(br 119
(k 8 13 0xed2229d0b38bb343ae22bd02ad0f516231d4257a2f487adcc966a14579664dd6e14eeb15efb2ec7da3c3ed236b90e2bc915f835e469bc743ec565af2b88c249123e79a565d46bd8646e13caad7b150eb2dc4dcf2b332cbb87843859cdcf2bd132798f3848f387b35f6484799765ec459210b4110e23a9bacc31b5cf3110f223a796baec8e9fa2471d88b2464a1e3f5156b8f78eb2d56a50eb88887bac88bed7a2228ba1eeb5b888a1efb5f82763cdf70fa0b343ce2ae112d1e57a88a2e2f4cd87bad66d5)
(k 9 14 0x3f5050ab30c81b860aa91322a586cd21e0e137accc39b8b322e475eea955a942f60661866b0c61af68a829aa2744ac8b9c32361b342fd234164e70af482861cddce22c66d2c7098666cacbb41a9403c9c4836199b2d958cd38646d5598c90e146c14ed054b0cca7fb3420ab39b8c97fa95970711d3857a3245994ebd668c93f42ad0648d0f53864956b79baf42de1e2dd92cd428f30ff64b3423453adc7fb85561d655adce19baf62a0f33ad92244f1246e161a740b74e9571fa08b748af60a324829c29d0bd20675adc444f2c3878c332e0a30d93370cb2ecc38788bb0d92ff05e986599be6e384b318d4e0e15e93c54c5cb31051e57663418a32cca9658ff3dc4dcbe4554353863659e656ab52b5c1fed7156a75d996156648e165a945fa760a29491105579227138459926bf152708ab1cc9a1051aa2242aac8abfd0610aab22a82a34a93866ed710e578ff1c6861e457c8541938a8c8c84c7c2bd5138c9e0aa75e824d6629d7a6510f498bd59a1470865b855e245210a7319e727212e159a9449d5e59824e4eaf2cc468e2a75ec559a0715e94b27334e10b3939c2bf17670a3e192671929d9389117e668bf9399c4da2e2a10e5ebfceb88a9daafb)))))
(br 86
(br 170
(br 131
(k 8 13 0xa32fe46fd2362fe46ed0f112a4394671cee3e14657bfc3fd96e1196cd91ce47099a14b23212bf76ca4849c242dff210953063638cd59182561651bc4c12c54a4ed231c70b6b9432c5230a3788551f4a558c2cb6865a949fdb617217f8659c638e46b130448e8721848c9246d50fb91a163259e19e648e2a37fc8448cff518cf48d663ed9622ccb0e2a385ac59b2d07e9c3094866e1cf290c14f9ce67cde563fd235d8e748c5fa4c33cc15a97eb38d8ff0c9334bf8dd1c2c59e33e364251b486473718e4f99e2c470afd273b658908e7668935fc6cc70bf335cf298181af3b6488d91ac44d9de4f9fe26e8d91c85c71d)
(br 125
(br 138
(k 9 14 0x26759212710c7519235fa442ad7ec112a1e68b28c318d723538519167d424e2b103ec8dff212729d8cd9988733499b1d062668739c2acff99b5d2a3343891ac910e2c487484a2484c6ff0b10f23eb04c60cab133496a5538a31824259eb14841bd9e324a555b366e192f111a52b04958ff9d91f0c72b5392928f1b3fce233459b3c66a4e6eb127e9bc86da9b0cb31d622ad370b12fe3678d1dd6244c114e63a6e4a4e2b18488718e65992a312abf18e4a4c629d372093732ec2b14845e992192c74f93b498c77989ba7f23559c5ae32c38b1c4a996388950d6cb1c706b17f8639572124418c7fb2c2ad8e2ad17373fac4588ff1374592eab192585fec73a9c59b430f19f893276a5b393f7f8bf19a8314a7fa542952a4eece4fb2d2e07558a66ffa3851d3f4cd3b3892d65b3509039ac4cd28ce21cc96a8d96ff6392115691122425629513e266912c58ecb09cd3d562429f2428b7f82c5ff4351d33639c5af0b0ab489824dd6213324de34715723758cb31c78a5491a8c1e5561e54b211337993385929a38ab91ac5ae31ca52363cd1e1bc870de8b63ac59aef)
(k 8 14 0x12905fc24e2236ff2568da47092127fb1cbf4890f0b238c25c21c47f98e2674f4fd570b18e33ca8aae071f2124dc45c2c9bc2556214849c58e13238c2dff2119e19d568f8f2486130f13218e539fe999085398c3c8e69b5887f904a89652219e21d564994e2adff210a71ce135138c6d9b350e219ab1a1a6a18e58a949094758b5c162529958e31daacd12a22d9a78831cab3f1967d2941cd3238b3642ff0fa2c4ff3a82fcbd779f475208b21fe8332d121fe32af424d7ed538b861618258d1c60a4258a4c49b5c4dc7d90bfc60962a514a216ff4c84d92e499c4cb58b342c4ea17e7d17e6096275208779967d1de9b996752c9373fc6697ed5448ab17666bfc5d99a24d7ed538b861e294558a548d8e14b378af0b7fa641d4e2b13042944ace6751966e559477f89ba2424d9a2ac9321d7e716ab86132d))
(br 119
(k 9 15 0x1562dc9593f91aad7e4aca30e35b92651cbde219655c8e424ad1b0b78dbc4bf19655c8d6217f1b0b131d97232465abcd9a2ac55cac31d4247d56f3129659634b451cfd57236b897a7c932aca9a6e9786317e7338e56b70b77193755c8dd7151c617ee35b8c97988e9aeb148439afd56135769218eb249d96ebf0cd2fd265b91516290c755679cde361c6b71594b6a647676ab8fc243ac475e2cb4f850d9675d1c17f373c63a948bf236373b49846e4224d62bb12b8aa3a4865aeb5b9210eb18f1b9aa5a90a575f14a488e65398e1e5ae3b45f9cc9346cec4b5ae2fd2d75863c251d8dd4d5635ccb3ac75a3a4752d7088aa3a794b5aeab9189b9631d18e60c242c63a6ab848d814e6eb74db35e70f1da0e66a98ecd9a8eb424f11d684c841f4439d4715199a24c43d1d7ee1968bf4b4558b75f8913c4b15ebac9498ecd11ad78a8588e35fc246ab3494956d7958e13b46b9d632c5a9929b28d9b350d73ad09909e22f4cd70cb63f0b)
(k 9 15 0x19b2912b2b851a958f0b066d4d038d8e17883f6470963a1c8a8818de918e850cfd258de910a53b686859fa7314e4b98ea9a6c769fa96a1e1212afd7084dac4e12448192c3198ea30631fd4e4b89915d8e11b9a9b452b1d0f5366aac8784d9d66521e739b8eb426362c44dc245892ae155b3c1921c556cd1e315798bb156cb17613e5591ab165c75fe4a427c46ade2b370c98ebfe06046a9d964b576ff206598b32ee527fadc9d9fe4b6461fa2565abba985eac42bafd1aab8788a99b2917626c9f65bfc0ae9587858a54bf46aae1609b81adcf3091aeccb87a1616f1d81ca42eccb85b1c5b9e6f11462866384818cc791a34485094b65638647538784b4da242969cd2b53066cd4ed39b1e16ab8fb5c242588c12fcb775c2646065a84c197c54608ab25acb58c740c65ed4c8d5ba6b217f832dfe2ddd72f0b7759357fa13218182dd7f15031a7c9326cb7649212c51a2dd7f098d86b91d5bafc8ecbc3f6123f42949197ade2a2c4979fc58bf45f88558ade3b6911d485fe15cb73fd47156d785d4c242ff35e168486bcbc5596ebf4862a16f2116ebf21229ccb2adfeb18ea36563f452c542ae2aeb1fa12b3b48c5e992f30bf46aacb78ab5c7989128d565ba071d22a7e88d3f64617ed585883122950fd4893643b2d560c6835bc263ee3))))
(k 9 16 0x84a16fb70ca5211418490b42484a171f6b8a542c3264285b5c8da5290c25deed117091b2ce352c7e72294e3065962a58bbbc22ecb1432352c7e52fd0d70ab6585390eab14ecf7db3419aab658cd7db863e334e33bc28e8b21ec62ac937fbee3647c4adc6335de6bc8c93895b254166bee17351d6a09e218c872ae4648c8b96f370a31628d91aaca0bc48b95625297284b4aac948b155a364622e79d35e32b6b8bf286eb14246b5c7588d6b94af1196505e214acb91c7c608ff2ad46196a116eeb0c146b5e5e16ed716eeb156468c12accb5a88d1d542ff9085ec8cab1ae930e66b831a648d75add7f377190924e6bb0455c7c50dd632cc72adae1aa712c59b23256529414ac19649d7e87a3a464bd235b94b43759331972b48daef112322e91956cb6b89317e534f2b728290a95d61472f11a579d6bf848588ea4cc8d9b377793349c27d9649d8ea126a711273c831caaab355420d755b2c84b1cbd38a8c4fc49d1d4307132d4231cca22d1b390aa32d4b357f867c6c8b19f3526e5d9964dd9f4d7585593e31b2ca1aec32e8ea19274ad37a69e4638935dcfc18c9346b05aeb125650cd71d66bd0646286a0c8d4793873956eb35e6abf1235e93e498b320c934fd435292326ecf758a53cca1c2c9ba4e2ac9f2969e12eab27c879fc8dae26b234cc45a7e33cbda9cddff210265573f5a83ccd4e226e658de32cb32ae6a7958b35f715))
(k 9 16 0x30d0b063a6d4a4b5c31518626d4a18721137293e8c722ae146c14a18c38192d8587f30c8726c96c2e12ed1864d49527296a35c284bf4304c2968b14685d90f61a5485afdfa26a712350b25a588969ecab4a8b75f9371c455a55870f0ab46c55da10e429829b2dce118e8d0b742c5b957435286598679a17210b726d33293e8f31965d96e812122fccb81ca42eea68a92384a7eab19642d56c746c142acc3878ab30cb7849094b616ed26a96863a8c61a5672fd8fb5c30d3985885b0c3eadc3e84d96ec196a948d8a8a52062de4627cc32de367d0b7819099189f2fc4c94ac718eb78da343d8cb378b750d4a2165ba6461d34fa2fccb31c6396f090b78a8b784b5d1b1f82890c0c619d691857a36368fc14948af9091a18695121619fe3ae3e8396c2daa1865fcac619fe4de13230956188310561a55ae84c7dfae31d67085fbace1878968faeb3847191a17670cbd324b438d0e8d60a962a324bf17e909f4579d62fdc32d25a2acb725abf7085bcb5d70f6a86bcb46bc3c4dd292acbb6bc5447e160b749967378d8bb2ac5f9ce57097684bdaf1523f097ebbc778779973b528a942d86090cad970b7f861c6c42dc66bc846b9c28d8292917e8d24617f45859fe242acaa49b12a5fc2d863bd4b2d6a8bb26c8d3bd450c38da462cc5fb0e8648dde3fca55155985cb432cea5a94510346c257f297692d13b9cc7c384c30cb1cce382abe721cce33545c68ac30b11f596ff96863cb54184c8dfb07)))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [124] [134, 104] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15

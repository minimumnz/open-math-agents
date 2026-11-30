import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2`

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

def rootR111 : Nat := 0x2000000000000000000000000009100000000000000000000000000
def rootB111 : Nat := 0x4000006000000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([134] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 94
(br 130
(br 137
(k 9 15 0x29c53922579d278a4ca08e79491f10b8ab9c52ba5022447d116a8c8c3a506a578a8c8d891a44e92969b89122e8ae7408931fcfd07f48adde2b320e41d5e244a32bc41a956e2369fba54ee316e538a0ba5c62443f916e90b629d1694b9c0fe8b528971fd22f159c3c0b645a4d6624c24cb64588b1eea6b3408b710740a4c2465ba643fa949332845a9445a649724e84a4d02b37484fd5e937d88b24dfe4fca513f3da3627eff45a9c4fdfaaf71b5c0e7418f6813fd2e0a54fe168324c6b90b52a2d6e46c6b236529ec51551304d63c4c5529ae8b53821245c8c8f8facfa2a04e307d91862cb54af110271cfd4624c49cec49bec49a2c4ecb624df64589729d271ecb1212e7a2a045b8a79ac6c4b91d5293d1274148bc566f31264c8937d849ba45b94ef38d857a25232cc438af15eb33b9af53077a9a4615e43c2c43b3ca29239fadd06246a337ba43b8cf25f4554d0e25e936bbec3b96e53bcd021bc91a1cb710e4556e2dca72be46fd3cdc60fe95106106874a88ea0d26af1ae2350e20c32a356e990a2a77f81ecb34892aaf22e4890743a8c4bd2343a9c59a0e20d0e3fd4e5ba65e2bb)
(br 125
(k 9 15 0x1374cd2321639c55c2d5f2706f919663f55e49d56cd15e26ae755bfc528cd598438c2cd0e73790f0951845bfc42d170914a234c249b35574712324c42dfa39d1e39dfe8310e4989da5f1937b8d5e1dc7ea5485a0c73cdc51473cde127323c4392685b8d4651d2f23212c6393b9ccf1c6935991f232970de7fcdc18e664fc6335a172711b46666859355163ee71827e8e24788ca4ec112e44bf68b472327e88751d372328fb9e76246fd1c59a2528cb9dfe50435b9d0b93d55569111e7187bb8d370694a895225fa24c499cc999ce9baac9a91937b8ce345578952cc830833de473723c24d671b112224b348aae4e2bc4a906126772cca399e839b9cc4a9068f1061ad2aab848932428cb8c224ba38a0c0af21e8a34a134344aadfe9f16617cf9559211561573d7cc9d4a12a41d1459c6ca3a4eab12e3f547519475587c98c8d315263f59f378489f9174538c7c91624e6f24e7f3711f7e89393acc969ce4b8599f271246fd9b88f20e4eab668b12364de428c8713064eab7fbcc4f91f41dfa28a950be27ce627d1e305673e45f55a464e27c1567ca1e8e2ae4e830559ce8e9388943a561211aab27c870c14a967418b12fc9c24e7e27c8da2c1dfebb0735884792624d2ab15d8e354c419ec979538590b4bd376286f42c9fcbce2935788b28e0e2939b9cc20e4e3ce3624e6e8f2428c9064643898b2149bfc91841cfe321171196888c8e2a1cc9fa6e8b9092315935cfc3d94b358db8d3e1fa93a2493a7e5f113372ea24d5e4ec94a5a90d0d371273f368acc852d449c49389ba86713f55e951113f66e58511918fd93a0d56d7)
(br 113
(k 9 17 0x5b9bcab125428fa2468dcdd071ef2537a7c4f9ee5396ef3246225565d8499f44c9d2389be3626eaa9f4558de892369188710eab8f91f3dd0737a442de3e83aee76af0b320d6e46459cf443d1b599233e4b35bc942263659cdc1c5f28d13f929bd3e4dd1709d9e566494710de5f1e685a0e7eb708d20c6f7ec1d4648cb31e62cdfb37143aca4b170b2449250e33d59add560835b94e4dc85a0d469927e505598daa32523651916e9528c524ab716e55c7c4989dcdd232369d9bc834fc1c9191f15641cfd6e20e0f0b57c7449446c653e20c83a8c43e5e9da46a712637acc85a7c92a6e85a1e91a3eab7e89baac2468dbde4a1567f156fd9bacde6cd09f3586f20c919e641a9c9b883236b69f4591522a254a791c649f890a468da2c1d761293a4c22428ecfd233a51a88cdc91a2a4754b3d09eaaa6d9f89f8ac6556ff2069fa36216835287f1fa5b88b37a644ec8b37a4d6610749ced1b10649c2d5e4dc3de4645d6c1bc92c1c5a9193cc8cf646491a0e95494d73b1354b5070b0aca54ada4a4a9e48d91846a2c599ce6e23283ced471673737c6d3e48c818f716e43c0cb73b1154fdfe818ff87a2c97839c8d3e5b9374d5e71b538919bc43d23ad906990f67fa548d93d7fa9d7625485a2485943465ff1508d8b88d2563e85cb4a194374c3c8ea3292844c3e6e254898fbf556d7)
(br 121
(k 8 13 0x15659cc59b8c5ada86a709fc9d0924e8f558b723c5ba1224d4793aad669111655862a2d1b0fe93aad4e18aa323620d16a728685a4eab4788ea4e4592d22e773746c5b87f93aad66a50a5558ab479271267b87f9d89345cdc93c6c9b8a0a456e51e4eab59b3485852a4c40acc8b9b83d94a9f122b38d91b14a245667cc9c51d4b0b55b5c5591e4dc1ad5727598ab23c8d93b9bab630686a706b558fab3848cf23c4de3a2148b25c45b3cd2a77f89f08153b0422d4e41a6e97236b324649c93a4566ab6bc6423d4626f2725d662cc6b27e59c9d56091a8cde8dacc539eca88b393aad4a1dcada3c4b8d68dacc133a897c73d3c9fc9d1eab6681be36b3112245669faadaf1f)
(k 9 16 0xb724a7315e1cc816694526e4192e8148bf413f3b1ec8b5295b1aca76bba4928e64f87b6bbdc489d24b448d160ef10bf35966166fd92943122b73c48e8b311a6b48bf63e424a511d53bfc4752ed774aac122e74dc49d177c84895ec13e4a573d0d1e334af115225ce16f257ca457e3e4e908927f4374bfc50dce8f9d2a511a7cb354e08ba1a24a56b87115e52c94f114ae91d26693b16ef927662ba54b0f0a592892a6eaf1253cb35ee78844abc4490aa574a7c2dd7e1c455c7c55c95f21571f78a445594a1bd3222438a147f4f89f7bb5d671b09123a8383883abc41d5f1d2457e49447521838832fe4b530bf7b9d3296b839d4b2509192afc949e233d1e3c48f48c7c528fd3dc8f127a0bc52266a3b07518425827c884b9d4b250913a6323e47ca464abf08f8e86b23d231f12a49ca1c264a47dfa08f8da95d2d755c2c5393759855acd9a2adfe11f51884c951f55a3c5191f0db2542556bf0ab92acd2242ce726e558ab73c649ba4a4ddd30923229d163a556ff418a72cc5994ec10a7468ab489fefd1432cd560b35ba442cd6ea57c840a9ca3156910c547966a573c941ed6650c46922b712548bf5571f8e852adc4dd6e11b197fa9c4ecb12964a45c7c9833b1f28b9ba4c4ed3749894ba4f95bacdaf0323648d197f919495661562371d425f32511b53ba6863e4ab474558ab4a839c8d4f090ab4a94eaf8f91d10b479d278878c8c47c2d06af24699bfe0e11a478256172555be455a160ff41a647f9569591ba5aebb)))))
(br 126
(br 85
(br 127
(k 7 12 0xb133466b5c8ea6a4d511087d567288be52a1ac8f5886ba5cf948c9ca3b5566caca18d7a583a8f2e358cc48a8489764ba3c3c92aa735e9625d1529c91a62e358825458d554f231559189f8ab8d9b1922e4dd2b0f244cc63a8c91711b3716e43b8c9aa9e46e9)
(k 9 14 0x17266cac4c5724c59ae31c6d713193a565553191bbc515374ac4acc5724c53712b2b66c0c11b452550f0ff37718cd2bc8714e4b95515e9543ac4449554692f1d91c7c47d37a284ad4ca2a342566a9f2c5720bf3990f4704b9cd2a58cde122a69726e4bc3c5151a2347b4ad1d9a4241ed314acd5aefb25638e3e35c2fdae66cae1e11f5bafc4763ecd8185197e93a45092aa8fabc539552563ecd91be423cd78f87cabcd72c46b8b15c88f2824ba059a474f9504a0cd522b39591f2325664ab91159b9255f9374663e24a9159b36064ac3bcd7431722fd220f29723292a459ab302f8d695ac84895a2c66a92d65722561254492d659b1f09566ba6471713747d462c259c94a3112495f2959392526ea32544acd612e957d9ce124d5250be3d92ea324ab11094b91145d312fa4e955c91922f2509788a2e956b84c61e38c4f967378ed542448326aaa3ec91c7c3ee468132d144891b3510250523250977d895c447cc7c8fc5cbe3e64e0f99ba831145dae9566bcc5790e16ecd0b76692384ba4589d28f9582dd238ea1293cac8ea125064f250915b845a070f43841ae49193cc57e1627486766cac669d32519a10f675ccc5c64c466a1298cfc2fc8798a1212b2312a41c559b472aa98c9df6474cd2e4336b610ead245733513a1ac91afd224c51f251112b931424cd3392733496c24aaa5a78cc50e958f91f2aa4b5414452a892228fa4af92aa5064a505f7150834e82f90741488b74551224e831ccb1a7699acea9c44931260fd064b4e7474acc5af0b))
(br 125
(k 8 13 0xbb1762456627439a7d07091458c832d153584abc4f91341841a7d66b909333c62a8a4aa7c27e8a8784895c24919764fd155e2cca36688712e41b3c8a88310f419c6794aa7d7219a4fe5e9311e5c91571a7daf110cd23e95d36222e4f122691a4f418a85dc4cd7146545114aae44187b4ac265a16249afc78aec43849a443dae4879fa8c1e57235d069f988af35c4fae44997624d5e2ed465f13e2fc8327d4635d5e7b22657972cf9ac2c25d462cc59c6446a33090ae14659d144ecd4ee4bc4d221621e53eb30be22293accaea31139895525f6528f458c8952775513f4588911425139aa5d7215c9b8f67725c0af3749d4624d1f15d2eb36682e4e397c644bc45aef3)
(br 95
(k 6 9 0x22e1331714539932b7958489cc37a7646b314635c4ec75262de561aeb74452345c0c5b8af23a489ae9d15ef14983dae45cc741de8241eaa4797241d3178a45470b)
(k 9 15 0x22de671adc0f650d1345ae5e61d27b1d28b71a9c1229d838cd8f853a0443a7626a323e83a262ab072a3137f8ff44dc6bb14e29cd749822d4f230f645b3de61233da9dc628b133cce3518cf41d1338c539074abfd762970344c296b733e0633e27110878999a40c5dc4d9f231135184fd2d2b5990733cb35dc5c33d4e22d2b719134ad76ff12745d461669d35c5996e5389f6bae4538a767bfe96262a31163da9ccf0a0a752213b1d59572b389bcd071911d40848cd7175c83dd5e66973171ae28ab95b8f7233398bc4c7b92244d5e26e751944549a32aaa816689f5cc8d6614659ae4ff11106ba2c5d7229c20d4e6ba2dff1981839c240cb3759b3453966778b32766b1ee3eb914eff11f2cd024e88b7f8474ca46d1446cd5731309544daf2d1ae19d435c88f35c97a566b7f89783ccbccab9aa9091727fac42cc429ad7248c4c7f8b319572f7a287344c9da264ed46b9034d0d16ff4ac65e6970d75b89891588ae48c88d9c94b214b198bfd4e44c9f0cd44d06b71fe22c5884466355495353c9ed72a779848d317f8b9262cd35cf33d8d73cc8a88a9e662ff45a9dc63a44e92e1e73754c9ab3ce33ca4454d6e8bb5c4ad134b89f9b9c6cd12f5b99e2769a9e4f64e88a9e53e2aa9abcc799bc9f4bae5660b347c251335ce3232898ad29d06ff5dc3c1c6b71e68590b4ea8c52cf2b325e51c752248c8ab8c41c2d5e1472338c5b891c1d470b0a797842c654647ccf4abcd7219e22d4e95bcc45e564cc95a0c74c8e0ebb7f883ce51d093246828eacc59aec4385b10e8310f23519311472322a98a0d6e20c5bc8d5f0b0ad29caf5dbfc989315384ba8c9f916b710a62acd2212ea31163da9cb35cbce26f1))))
(br 138
(br 125
(k 9 15 0x13512f190978989758ca45c90f35c9ed1d2a13ea513eb935e6e514eb2e458493a390ecd35ce207d1c4954fa76af0f612a734fc245293ed76285f9472314735e822fc9721e87a989721cd758aac28c939b8a34ad0fa38d791a7ddf1109fa3947438a310eab668ab4a5ae4dd4314796a8a59e825506f27c8724e7691de45897e2ad9b610d7499373c53e51449bc68e1464393f6191893294b0c8d573d938b09453c67b2726ea29e29f15e5f9453c547231ae9b84aa5c87a98eb49c9eb5e46ab77be47ca522ec254ce4786b4b8955d9a4419721e52a9f15e255562bcae588514f9c66a1cc9320c1e4b54a962bb27eb38c60f33d7c962ab1621e2951c4839e94d90a7e4e44c2b55e534ad2555669095558ad45926b113d485353888b38d7241d2a2428b1e48525d069f8c88724c22690a4ea6af1064a8bb2aaaf90a7d8aff1668989f2ad0628e33ea7754a8eb14713568e209fb0a0c33506ab113a2921388bf2c52144ec2b32aa5568a3889f334a0a8ef9b0a8e4e3fc44d661c54625448a6a71559ff6b1135793e255571b8c85052975a26b30e2b095aaf62b9c4245cac420cb938daf214f8739cc6bc4c3991666b8c83a4e6ba4c528d79a8d78989566a0d5e24c4ca0c2a7317fa5435ce6499de4aac41fe78d3d5343c4d7641c44d22e735c5cac46ba4d7e2aacd11e448ad2249a335062bcd72529aa44cd38d6c668831cc39d364e1224d0722294b552b50e1355fa444fabc90a2daeb93bc849319a8aaddd4721290a622c682d7a188483cdd66347135a78989ce8ed7889192c48cc269a95558559555ccfc3e95a53c5ccfd0941d9c27e762e663070ab4a69e9fb9c5053158490d567e2e43cbc53f27156295e23bc96d9c3c9e3355cd1d470b)
(br 120
(k 8 13 0xbf95accbb38d13038a9d9e256a723eb31671373bac2cce32ec28d8aeb8b85058a51c4c5794e14e8b25d66eb73c1c5292b47dd623ae35b8b0bac5f8eb9ecac5596e97a7ae3939234ac1c6919e67a5f92351c744f5572725a4dd1f518a39797e5ac9313f470afb0c8e7aeb77be448d763ae0e4f46294f5389bfc5c85c5354aaae56254af2dc41a8dc614751b9c2861f4a5aaabe4226347295468383855cc52f10698a3a47498bacf223b4357a8dde12a0eb4c4ba8348aac8ea4c759723bc8c9deaf22d228ea8d7e15ab715a24cb2b0abc919ce20ca7b9e3aa30beb08b0adca341aee270b)
(k 9 13 0x20cbf2cc66cac59c4c44d66c506694aab95c2c22e528d94784848aaca366c644654e26f0355845a9c45a169f0f24f827e7a795dc3c1069f8593f11e3e92a9f5dad447491a869f9e844c84950833f8e2cd9b88f2454d42c9f12757a5632ab71bfc0795987953b9d8a45c538a097e3ca0566e783889cd4c584828679539374c44c53f43558a727caf5ab8dfe122ab122a324ad713155b8c41883102a373883102a35fc1c5f9cf1385bac7597625e29e46eb4b8eb5a8eb5f8504795c9d6848b93ad622fcb18ec0d561d65dad4bf04fa8cab75c262e2ec38ca38ca0c49843a0d46478938d8af28dc6b5106244b109147502af498aac743dae546bf153446624b498a86eb28f09282aaabc98aab1d51857d0487126d7588a3abc4a68698a32496822deaa915faae16ef21e334ff5a88da4d7e14666a94ff558336467faac2adae2add6bf3885ab3ce725a29682ab0ab758bf8dc94419762d4bf27ae75993d1125352d4ac44a555cac7fa5e25a9514a7fa473d55b8e4e1572340d1b23625c6b97e892829155c7c6697e6b9762128d9e4cd2fd66424d71ac48b341e48fd5522bf55cac24679489460fb2f5ab8d6e20cbf38c5f883668a54aaac14a8f38cd755884a457f25858bf28cbb17e2fe362469719ab52fce6eb1d697b8c47dd649c8fbad0b48d4648d62254a1aaa5564a915f893b8c296a68fa4e35e2eeb0489b4832bdd6294916ba3b239eaaddef9)))
(br 124
(br 146
(k 8 13 0x9ba2e45d26529fc4f5e65645665a52cf62e3acf388c9c8f88735e4625679b5c959e73784857ce51b07975a374115e8da8b2314a6b8d79e8d72963f2d8bbbc2bcd710659a44f245d2321303438a551adc939ae42458b5d265b856906a352893a8e829188716f1f0aaa950e5bbbca781865a875296e2548720e46d7a5c2c2cc8711b59bdc8590a308d2a352871adc46d5627dc6ef11e93c2d5e47c71c2c8f8a308351d1c51c7e2e10eab106a385bbdd6b50ab52852aae1214f09758eb28c8f94aab2ce4e2363cd57095bb9c12346e3a16eab959ce1246cef28eaac2d5e47d0949c55a12ef09da3c2dd6127033ac55c247596655c9c55bbc46d031128da5691c2556b710923d464e8b755c2d223acb324eab2dc212934e8b724d2355c2daebf)
(br 142
(k 8 11 0xb71e2e341c819fe5bcac7885fcad07a28ab2fc599462dd571f28707aa9c42956e1fe78cf5c640ce3839230b7aa96a790e7559033fd6ecd1ce5ba0675956bf95a0c3c5239583f91aeb21ed711f38b36aa5554a16e334b17fa232b1ce46c1c75a869396e2deab1f5aa9c55946162ab28dc63cd1b14655b8c849feeba187fd14a28739e2a352e153d93866bcd1b0cd79945555672b146e35bcdc4b51b41c5d89735c9155c3eaa11eab223230cb2d3c555a283c5d645d2355a8d4a5345199b3911f75c456aef)
(k 9 15 0xe704e8e61cdfea7758b757c8359c3c88966fb14628de6758af7d8446568fa352755a548791743d11a0a9429cb741cef4c6360b71c5672b1d6ef8b8fb88d14599373bd2e558ef8891f056a1d46ef858b73bd071665b9570f162568b122d570b6b841d4655ce59a20e991f609f75a35df1126e95a0e1dec1848eb3ec77bce2265a293720e831c6b742c3c9123ed1b38cfaef1f6558a32ccab9b90742d0628ddecd1064dc88a0d1a8591f1473113e49c2c55c3c27cab28e631177bad6a02b66efb39a8c514e6bb1f624efb1263ee22ef39aac27c7da3e4466ef35192742d2347c38a22fb55b345f8bb28cab8f94349df61f51f4450b71856a8c3d926bb1318ba228d9e271a7c498ad918fb88aaddeeb1565d9c67d820dd68722238e467da7c84a4c42622ab778fb20c83d5448d5671cac919571f85abc24e163ec5fc2d3a3ac88bce6e216fb719232470f24e77c5d0b256938b3aa7314ae1677c4556d74a8b3156e335c95a0c59c3c2ae1f431661fd5616a7da4c3facc79a8c47912ab9b8af1f6a32ad2a38c2ad9b2b3ed0741c9c2373759879cad062248371adc15aa3788a333556146f10e6ab4a834b8c4f8d7aabec66cac579470741c2c1f685a0d5e5b90b15a45d0b41bac21e161e73788bed4620cd72b4a32229555bbd4b2d)))
(br 120
(k 9 14 0x14eeb226f3094a9dd63ec56c4c1a51aa75dbfca297226690a5e97798fb2cc2149998a9427c3da9de6718e73cd2355842c8566b91f65f853bccb338cfb90bae1e28c7799e93abc4a8772547da0e4e0e94192aab106a398a94555277d9231f657b3e3210aa398ae415731719de2ec358f6af12aab082a38fbae162aceb2ec47891aec10a6b5c89734bcd4f1913d254e9559175d9d72b0e98d820d4ae98584baacaf1d69f2ee4213f5597ccf2422bc9f74a5e32fb7fcd414659ab448ca5116b356b9c519d63143faccb752bce262952311a4f84fbacbb4a94a2cca310e57aec57a7d8b1713b46422e26c5598599474308b59b15d6e7838cf05f9f52707049b14953ec9c20d5e4c50748d76098ab50ea32bd8b130c52e2958387d2563e3ccad12abb898c512351cd29598bac1069d27e6a5d5351d64c64633d073ad312ea7c21e46ad4aae41269544d5e23e49df689bcc4a4faad518950ef3985f3fab55641c95c9c90877a64a392745de66951cc47995e5bc4d06a585cb41bd352dde644ce9918a72ed9e123352d5661e65b8b759c4c1fd6671ba54a1de7914e73c4cbf14ae9758bf38cef15f1319e759213a449afceb5508fc8ccf5787497eef758bf28d7335146758eb419de24e26b511f11f96bbd4627ea1a568314655bbdd20ae739dcaf0e941ade26a58590b11e53893a9697a9cd6f31063ad4e4c4eb9a8bb2629192eab12333de65149ecd5d6a735cac1565da0e562be6e14b232ec9a89aa2e86eb53ba422d4e49891a62a75dc4dff1d)
(br 132
(br 150
(k 9 16 0xb3106bb0bf858739af134ad66f7089c5c2562eab5d88d20c51afc28c5ba0cd7a59435faae16ef1132e4839a839907370f68d2761d22ecd74a90eaba987bcdd0f51c49ced3e97bbc51d2635cf635e5e25491a349d4fb1622304e923293a6a9f232938b333ca59aab5ce1ec41b3c8886bd344193e6bc44f660a5457946254ad5592b43d4741a945289320d114eb1616fb106898899af114a8ad11d519564f9fe8612a5ccac3ece939cdc20cad67a2e73c4e6a28c8724cab21e9584a9ceb63ecab20e8e9f04fa8d2e0e649ab4890bb29a548355c5dde4a49d62815355a549d6bc945352b1f041d2d5628d7eef0bf6bc4e16eb2568b892acc92b5c3bd4a928fb62d853a4acfb05b9f54652873a953b1307da5d465bbbe8a26a9723c35d063ece63ec8f35d169f18a20d4ab719e4ed2e20dd6295f6a32325b9275288339e4a1e483564f727e6a15a7962ace6e2942b46b9966a4ad4a8311e0ff272dd666bc94529d61ce5647895a6e7349df61168d42dae950974a841a8d4a6bbbd56f3)
(br 146
(k 8 14 0x77c2c29cd79189d2459e13a911464fae566f31de26acf42c859e5d62165bae48e93ead9d73709f5b8ad9ecb93ad4e13acd13a912e5667979c3c074c8daf0b758eb0e941969a18c18cc2dde29cb31434794749cb7599df0f0b1538a5478489e4b1135a793ecd598a72cd6e295df370b1245671916677a4648c48ace32d779aac778ef75849946f715651bbc2adae246ab13a8328e8eeb85afc2cdee0b33c9434ee331d818bf2cca391f8e9139a85f906ab28c9fa19fc11d3ba8e3e14641d1d7f0b758eb075d9d47130d675935988ab3ae86a714342d4a4dd9e8f0ab48851cec9da44eb3189dae4ab5bacde6e7)
(k 9 16 0x22e7f903738ff7d8e7166fb7992a1570f3ece752827df613efb46c442a6a7758af1d6bb7dbfc8783d94a9f28cb37dbcd8b3d1e673a6e28b377493777874b14f23a4ef056cddd6146ad739df4515a14eeb74b151a3bce9314819de28c56ac5e674d16331d1de08d74a0cb335cff758951e459c748d798ef113226d785bad7e25689bac44d2e2569ba26634198a0eb56a9c539831346bcc4ddd65f9564dca314e41aad1ae991855c2c27d663fccf538ff41cad1307b1d68d5387b59bcc107318584ab05761ecbb28698aade620c41c5d0b75bbe1e2cc599d6286a72ce1e08da2a6ea31d6318eb46916a709d244c6b379c4dce10e4592eb90936b92eef21e91a0c878cf85a5e91d3c4b8e77597e2ec4bbccd749c4c3dcce758f349cdc4788f2468352891c2d020ca62907114e83bc4c859e6ef26e89a1691a0c6bb150a512864a84aa945141888d4c73c6c67ae47b926678ab2cc51194af3724e3a64683318f70f67310a4aa7c20d4b0b12ef377839a36f30a594c2c3a506ff146598b30d7429453f3762da43d8f759a167390b6787999f4719ee78d8b30b34fbcce713e49906cf9b862bac97216cf7f9e47482434fa6a46ab106a33d897d6c79a7e573152e2ac7327c254835dbfc56b9dd6126ad13eb90871cd3e8367a35f6246ab2ec85873c4d66f708328c93106c185bbc7b8a69eccf858b9514a3c6dce10649a5c49b3dfefb08b2ad2e2acc125c41b3c3c9ee28d0689acd221f69527a51bbc8313a408971cec14a89ba36e7256834287b62a9ce61462154e7b0ca1aca342a5c56b3c42acd721567b3043045ca1506b315752cd6976bbce3335)))
(br 136
(br 125
(k 9 14 0x48cf31561573341c64518b52555643cd78c9130f61653eaf04fa0d5eff08b214974f94ad762cf46b97227c4693f3fa284fd2c5dac4f34a91335c58b356a2e4d722627d723cd9a2c5ae950d79899ab522654d4b15747b682ae8ea58aba9db455907611464ad54aaa5858ab27685a46af28c3cd465d8eb4f95f451761d69f2ee9679a5427d5e5dc9f4bc5593f47758ab6b9e6b515e21d5627cf351a95de44c5d8732468309539ced3eaf0894984b9cce34f849906af52b5d8b2d09733dfe26e7fa7d2b083679541c4954fd155e1ee5525c7189f8dcc5ae28eab14610621c674ad1c4ab5d567b1fe2acc61565f44c3ca551a97147559261ede6b3668559464f887afc9f43845aacaf27dae7b1564facc578794fb3c969de4b533318ab1573346a5d720e6458a33dd1e28c8b3b9065110b559334850620cc55999c8d84a9069f3186562a4c21e766ba264ac9793f3744cc62bc89a8dde20c519958b2d52856e5e99a7c4bd3e47d7638e1e8712f4f95387a5c599de19c55a1c9f3885f956751566710ebb27d2a2cc46916ab28c39a5c4aa7d7213f2b41d1c439264cd5646c41ae4e34fb5dd735)
(br 121
(k 8 13 0x71a7c9888b26a7b5c9d6a713527d9a1ecb727d72b31fe6b85193e8b1311ed4e679669d5c93709f5c9d679254cd87a0c27d823ae1e0a38ed54359163bd46aa8a78fd14c591a3453a2644d6e44c3d9d70f9a90f14a6bcb5de23b450faff0f77fb5ca287b2349f9aae632971464b92b2267d7f849d4f2b1355392f1f14e4bc4dd627c29cb78993751c750b5291f4dc41adc1c51e4f89f93acd9a2cc46e3aa726e7fa5c2b72b466367fa6e9f6bad4476562cc59c7dd623e77a5ca323f451c6750f24a8eb51877a548d4bcd44650b2dd17255c82dd471d12da396f0b5291b12a4b4f32b42c8c9de97096bbeb2529212c4aaa4a2367a798ead5ae2169526a9e859cd66ee321642d4a21693cb56a0f3410716b9672d9acac4689bc9d1e12e8d0cf0b4ac7c388b10b358a3e7f938e31c74735e16166935bc959aab)
(k 9 15 0x276468584fc3dc71d16620cb55d84fa0c8d71cb416ab73154a2ac11b3d55a168316f2b0a5559662ac9d92c3d9a29485c95af030ab719ae5f86bc96161268989f4197271cb45d92620d0f2e53f2709da59294184ea0caa9538ea8d7f0b83bac43dc62bd7617f250838b92638d3f2d75846c8375ad46baacbf14a75c3c1ae52c4c53b4743aac41a7dd7251562462756b139ca3617629556e92fe1f1d06b9d69f28d1a52c57c4c44e32a3418932ec20d4a75a8d6a24c54e3aa35f8a52ceeb4745b88343cc4d755cb61635c28c43d0ea72add62dc4188385ad41fc41c2e96ab529af251261e56e5f90b246eb51852964b155c7606ef13571813e8395a0eeb5a80839aa9e56eb0a9bae6a4f9354f5764c53d1d62c6633555b8e1e42d1340c3c93a83982e38cbfc7183dc6466a6f354956629ca3066c4d66979c86697219b378dacce34f885a4c48d3ee313e91acdaef7)))
(k 9 13 0x26afb25a838d781c5c83828ca7116b7a2b3606294cd14b2b7db9c29493d54bb7dc2c5b85290b552347187155ad4719f63ed76c59e8106ab91b5c55b8c759c7371771315e24c4baacaf56852d553e5dbee6aff0a373a2e15aa338cbb9a84d55ae71cf0712d0df452362568b3573bec38e270b579350ab77c2dae27aa6ad535051d16060959aaadf6e713e519570b668e727c27d0a3ecab5a8e313ebb62cf47d8a72bdc625cc12bc11b3f2fa0d5617cc133d77357fc6473855a941c6cd559d70f1665bb5c3142ad1241add4a4ad0f66b9e060ef34abc4196a262935f84ecc556d716a28d7e38cbf08920e62ef55bac17e935793e20d464ac8355b3424ca320d6a7389da3c832361fc9d87bbd56a585c944fd0628e462ee1e2469fa8d7e246d71419a92691bac2761ea0a95562ece33ac8590b39d5e13e832fdae75d54232b373d14518bf256e75790f2fdd6c509d22ca373a960e08d8ca1ee321eeb089a649f0f2a787aecaaa321e47190653d54c21e491c64a59e92b4dc948a738e435524250e733546aadff1d))))))))
(br 130
(br 82
(br 142
(br 101
(k 7 12 0x45c46bfc23c935a8cf18e93182a75583a912ab252a8bfc55ccc479669354867c3d0346c8193d8dbfd363fca1d44a8b1ca8ac454d1740d1e639751af51c64788f47d821bc9f2ad032870f47d36f91175587fb061e938a7126afc5e3646d0b2168da3c50c558ba1e45e36abac841902c111646d828d49c57c2e521ff2742e12e9)
(br 113
(k 8 12 0x1519da3622e44d0d56b50774f63616ca6d46761254f6a31755acc13e53cec53c6c9e8a7a1aad6a63a3463851bcc9b9bcab5989ed343b94e46daf255aa6c44d014956a63c2c4dde6c52262d48d112599bc538fa4696c89a06809ee763fc4fe4b1f0a8cee7f1324b034d8b387b20e7eff1d22264b1f07f449071724b0355892c252d151566264b6033f858a72249b2262ab3f92a86534244de5ad65559b9dc4c9233d2024f4732ea3636b7)
(k 9 16 0x212e93c42a325599272dd4353aac1825ac949fa2f01a18c71f3253a49fa03430c7aaa87374d854e4a9b3a426eaa74cdc7ca0274d0d4e23c9b16a63a9dae05bd3d3d53bd43793755932126b528e9fa4eab29b374f4bb010a9aaea21756f51d290cf34d45e228f597cc944dcde26ea955ba5671b0c12dd560c7a7accd71564da9e3fdae831ae234c5a7819ea2ab8fa9dea2dc4d8b320c9b5bca420d6e2dd1755d4445d5620c6f18eab4d929267595bbe4a198a4796f315664db9e4b031ae4fd271276bd3c7f8b755d0d06236d7252306a34f53826d835909fadd3329183219b859b1c6296eff07f6ba6f1b1ae6296e59a64478ab22d1b5392718a5bd353d6b846eb2a6cdd665d093d9cc5157435393631daec1809554f43344d89da2d6e6daa94b4ed3faeca422c9b9b98e43c478b74dccd2755a37591562dcc541855ccd3f46d362ceab4bc53d1b679273f5989b09b29d6e93aae8649d2346daf519293f2cc29ea27b2029b8a8a7f2529e522dcb378a6c47936538a75b92726d822447f1ed66ab8fbcc94a3e20ce7838d720c4d96e6baac8f8aba19aef3050eb2a0a3c9b5598ee79288f26c51b1c6b93f5598ef32868fbc6030b0f6216b731c739e6a7458af236cf0d73b8fac7499411d32916e810775bbc49da1642c5ba89162669fc2ceec7518e95145b9cf410b78d9e673d44a088b46ea239d322dc7f74a044991624c8b73b1c219263f89d9fd6ef1598748b3305e642c831828d25d6e2dcb373a042dd32545821832974bfc26451c7c45ba56e2dc49b9d66f10b77892524a546ce4773b1d3713)))
(br 102
(k 9 15 0x9f1166588d55bfc2ae4688a36f3081a169b2cc879ae53aac4d90b87b2df214eab7385ba6c37acc3e566ab02dd1b574d846a6cb355cdde71f08dbe566116ff718f965c1c7384ed8e9fcb46298e1ed673521e8d8b71623dacec32979c4c2365066e9b5589aa4e5f1573759893a3c93acd964552748c919419384caae43554181571f44d1ba0b1c939f2b34891b4b420cc596c24b698aa287b39e6a314a7db65b1108355832cdd6611a3fcdd8f217991526a22a3dcd4c596c445195e49d1b55d048d9fe6390b55c85aefb0e34f8b3a38206069b2cc4db8dae13641c2d0308385d1c6388f20c81a6d570f73841ad446c8d9b56a9b04d906d75a8e362a8c3b906224814dadc418e39787f588e346d3e4a547236d72468dbdcf6b311e07f32a4d421ed66c71522ccfe31cd73d8831029b85836a3c9b73aade7250af2dc91156698d869968f39088f26caf11b45d56b33142ae3e2ae363fe4235a6831c53906aba6c84639c62dcab156c7998b72ccab8da4e2ae3f4116e2ae9b2d2e88dacc8dadc639ff2142855bece32362dc7db16674d16d4d91b15e655491f2cd6e3ce4f450fba9a4e5b89f2347b79cb62222ee316e59956638b331c85aaece1ed2f9fbce4b01)
(br 70
(k 9 18 0x45936f314e478e30ceff45b2c24681a2ecb7a8ab749c649df63ece34f871a6c7aa3e46d2911e5392341cf5d2ab1fe5052d11f3d7a96d0ce8dd0423dfe55cf5d2cb878e326c71a3e7d97c718ab4788f93c9f4dcdd131377aa267da0c47a862ae3ea77986116455859a0a6a5d20e2ae232d19646df632cfb1e665c6d1e45c99c6d5644d1746dc73d80853a0c3da364fb8c479e21edc6a31fe788539b4f18d91f46dc69b1434051f7893d27aa7369274fd2d41aadaeb5202136ff8187891194a2de6c50f324cab8d99646ca6c0c94a42a6a5af311b79b8e6e38c719970f156d78f90b38ccb8387992129f1bb697c28cd75889b55cdca6896bccd788a54cb7d83b8a89f4c5518c545bcc45b5e26c720648d035591b3a44ccf350e37014d841a870327a46e02f3538ab20642c77809e69b8f820e5222e6f0325296a363c5464191b45bcc3692342d06ab6b86b906a30d7948d796a469798e8b12974a024b488ca5e663a6e264dc4191f2370188d1489a3e29b0135e37411099ba264dd13b6ca42c91758caa8192347c4dc4e7e0be5391780cedee47e1226e373d13e44de622ea31fdae46d1380cb5c6b71ae49822d6e3158f1318ed7798ff46c20cff45b3c2267725516c77d91f4046bc0c485fe8fbcc6392d46daefb0b779894bcd017f98f134d89ba028f1d27986d80a6c749277da0d563a43fc89ca53d74c3c7fa7c5591749d1e485357fc0596c1)
(br 150
(k 9 16 0x12541c7cb2c84a0f0b216e30c1316123e64efb10906f39d4620e4f07859074947a849abc2e9fe4b1b5990710763a36f56591b1e20b337c95f33b425c62229b26f350cb589215a9834331484c2c32e83277da7c4948faacb304d916c759c4dce2266386f2dc9f28e3f9ee36b313659a46ab28e678ab31d3654b2deb0f1c6445f62de3607b5b863d4d571b7a87cacccb20e65c2cb39f2fb9394316e47a0f0b15e30556fb24a5bb8c5a56a60885d9d56cb03faae4e8396e73ace760ca63cbc60d4d0b25e858e359e76b70b7112b3408b3788459374f1665d63b9e270111644d362c438c8f20d464d9573f1f671a7d6a3ec7da0c8593e9b0fe41936ab6089793f373c489b8d8a2024968627e6e9b47c85c4c9f841cfe167c84dcfa9fced3ee35b8b120292b8c276859f546216a131517132762a66a85a4e2168b27d8afb6391b05b96cfa31cff3b25e589cf1326e56c837aa3e27ce73e4458fe690fe4191e6d92863cbce78993c548fe28c44d8a8b11345a6a909fe5e1259396ea31fdf2226a91f6a32268b7387f589947a92539e76899ed66f31e2638b78d87b898f98588f216c77d8b31668b085a2d6e1f27f5999442d6a8f1463e4fe5bbc424e4e44d273f84fa2c7b62a16c77984fad426e809f46d4d8feb315e8583ead536b126e8090e3f90b418419fc44cf6a344addc60b541c9c1b58e1ec831c6a19b56a9b0e33d9f2b71162026d63836a0c895ac2d56d7)
(br 158
(k 9 17 0x1d2b319649df69f03eadd360ff2f2c49f1ed66f31162dca8bcd3616e7b22c509fd66d721e7b845a9c83276b326e06041adc73b15163da9c14262cdc9bc3e4a9b129515371f79823ee779a9c39de69b1eeb38d91719f0f405964a47b98b2347c27e6e7b9cf1b146578a2a0d3e27ce759c9df6730cf39cd78190f22e8dc049f6591f19e73c6c3e5264ed3e2cdcf277d88fa4e8d9ce4f86d3dad492a3e8d93b46cfb93acc3d93e73b15e68f16e62a02236c5106b7252879ae9b8188325e29cf64fad44dac4404a22e962b7798c533c24e99b1506af7d89b27c4d91e49d2f8092349d513dd06b513e48c4fc9d06af65bfc588851464f9fc404836593ea91061ec9f428ff46cf73e8f31ee9fa36d736a6d6a40457a7cf306f4d86d3fb5d66091a0df6af3cd8a2c49f10a20cda3dcfa9b041c0caa47d23246ff44e7e44e1224491a0d017b9ec5893e3dc6d6ee306310e43cc6731126f1663cd827f7c8731fdce167351829b1c68f91b44adcf614e6b9ec57a0c15efb41c9c60a6c45c7dc9d067f3485b9cc419fc54893a0cfe690fe548b347c8db5ce35b9ec809e62dd2741b9cba29c80a3c8321e2a67f1ece735e361ceb514e47d0ec1a1a6c8d8ff418ffa08b33d9cea911b38cf648c91a3ef338cd77c9ceb70f33ed063ccfe11b1fd66fba0853bcc29de67db05f220cb373c9cdaab)
(br 62
(k 8 13 0x13e798b716f119984ddc67da7cf31322de230197d145b98e3cdae5999642e0e4ec79aaaff35df721236196ff9b887906e332d0b838ff20c90a36f37d90b23685c1c90a369fbec87a06799f7376b8b710b5ab5cf389ca44dc91a4efb44c79c7e8a0b79bc0c2c66ef31237fb2c859962dcb379c7c2c66e639fe31de631daefb908832da41bccd715e24eb34190b65d54859f635de643d971f1962dc58bfdc620cd77d8b309b49d665bbe442ac5e674cdc2ddd24dc45cedae276b319c5b963092962de9e91a2de71394d742dc9f3ce6e8f87d997271c6d7216f110b38ccb7490b49df70911b5bc062a11f5498a5bccc629624551b4fcdc65c9e223cd071ae31de6fb1e2638cb7fc06434d)
(k 9 15 0x2033b35d271ae80bfc35e36b70fb499963eca96788379813b59c6e02799067f559a438ccb3ee8e1f6659c6599be0238cfb6b871b1ca728c92a0290acde72f0ab8f8ab2ccfe3ccff54892bcd8a0b335e37251571f0d792a02e35b9ec3c5013d63649d1b237011e229d8e16aa72cc62b5e37257992322c5a8df3b16a37c6dc6658419fc889fec57da7c7da4a1f6aba391f1c72579a0238cc724293aadaf0b1139787da1f3b44e3e12663841b055659bec43ca39ee83318ff3dd52cb9384ec963bb8c599e6276b324eab26e6e40c93bcd4f1f29e8590b15659c9cd7ad92742c85a4f5541885304a90c1558f359c9c579e697b166efb1361d2b745885cedae2133b1824590bb0d2de713948a18ab2de6f031fe87b2c9bbcc8196655996156c179c7c4dd275995e39d823fcab2cde62adaefb90838d6f03276918e74ee075510971d1c6594344d1613663c4c4da86cb38e130f0f189894ade062ddc655b5c498f7598931ce58ace7631c59b14f614e599aeb725e1bce79d8eec54586bbc453a2c949c70913f50dae9dbdd362a473add2755bcc99865c9e8e1967195709a1871a44f39d89dca457a3ce331cab6bc2e4a38cfb26ccb1f665936cf24254925486863ee4eab143908b32ae4a2ae4ef30ab9288bcec65bfe0223693aadaf530cb7f83ee4eab2dd2245d1b3fe0341080bee4246e4a8f92347c9dc95524852324af36291f0d78190935dc7255b9ec719662cec64868e196ff808e33edae42426d6a59c85e72f09b7d9c624a7dc25e6127272dc8da6daeb124a2ac3ee4e83aa8e93ee8e3ec2dcc784c95e622eab809216bc2e9a6d)))))))
(br 102
(br 85
(br 89
(k 8 12 0x9b11d3fa4e3aa3c9ba8e3ecf3938f58ba4ca1a6a24c9f93a0425c8b3a8929546ba8e8b9e422e8f25e3e75ba9371518fa32711024dceafd4963a1e67da5c3ee8e9b1f64dd2779a4cdab1116498fb08f93bccd223af35882ea3c93a7e8da4cda23e9b99c971378191d8b880bccfb93941476369329e9ba2ceaa908b2e88f94792dd50235c31d3749e82f3368fd1e67d97506a10930e32334891bf502494fd232549a4da24e3ee6e80d348f845e826d4766efd1018e9c4ea2a28ca3f03236f52068fb8c3f64687a364743fd063e1ac9f93bcc4dd27a0becba91)
(k 9 15 0x5544993641a3e80c2c73aaa16aaab9e4a8fc0c47843ac5362c5ae1aeb5808a788d5aa6c8f8fbcc859fe19cd729d6224c33a348ca3d6ae3093c6c80c7e820fd48a0241d054d8c88d21c8b20e42fb24a3fd033ee763ed259994f202fb8d90b40c7fb8c35de681c9435de7011338d81c533554064220c4468f338cbee7e7b122107095085551a489ac58a86320be53a345fa463e35d1f798830daa12867ea9dc6086830d23d93720d1abf13246a86cb08d5086b41b5c1e64e5ba9dea26435d328d1338ca44858c746a0c35e426d0839f919a3871075aaa0d8e4fdae7b7dc8c40caac6d22123037e8b146448b9e3e264b571a02404d713623daeb1036ac441d05aea1106a0883aaa6499933859cea094154e024058e917dc54266a1bd62e1eaa79182d5371f7987fd0c7fd54d708d7fc640e28d2056b0147dc626701080cce2a8c9534fe3e8f0913cd018f8808b579cfe669b7da5c659365386bcb53538848d1aa70491c4cb40a6a9b206879e68f8f9f611f371366590743404469011029aa82f347891a354f1f3ed6a0b78dc048d85f20e4efb17e5396f1f0a8c7e3a2468dbed1f9a9c48e91da8bf52245d1b1ae2fcd71ac83a1c8c1e639cdd3647957584e25395143d965846b29e471f2368f8d73ce4e1ac8391bed32f9))
(br 91
(k 8 13 0x45a52404d74098e1fa87a028112e469cec74dc4c7b9f21f29b8d8a313680c4d8f0b26e899134c88d20c44d1a9111ad753841d0d130f99bb5d2650d1f44c44d16910f9a1a269ba0c7c87ca2e6ed75191f4dc35c47dea47224f740cfc9b91373c54097378fbe537031161ae3e06b45a5c4b86b5188d9ad0b458ad9ad0b41cfe264dc44a7c41a6422e6ea36b91f4a44692e2a281c7df33723e47c973e65227e972245063ef99ba0446862a3e6b9b67e2344b4fb372831f7cc6d36f323a4f9e68d8f33e42eca47b87b819cc26cf245901495ee811e6c71f227e4f1b488f3282475e7371231b1223cd2ec75489b0f792a7c9331c498f34dcdc518734d91b4f9bc3d6b69b832c7de626e94a5a1967ef389a5d62b3)
(k 9 16 0x246837d88389b1c5a849d6b1b598e312571b1c25c80891b8d1b929edaeb513b26e6e49d1e13662a4f251275a923018d840922d723701222316373771acde69f0fb9f8fb1f73f09fa4e06a76283ec8f7993ea35a850bec7da269b1f2839138e906a31f624546990a18ca267da4d7e20f0b44c3a902fb57b9c478af719361f6975988f22a9b658cb197072167199625d022349791847a8c9b246e3246b313647b2cde1c6b31c689a3526fd023516a77188d2648f24d96ff8e83da9c9b0a13d91e4db2c2769726cde26cf6b38781bc81214631ea7ba6e36b323218e7fd460e1bdf241cb348c83a36919bdeacb21e918a3a47198384593737167257b83da9c8ca0ecb7fb8d3e465134943e6773742ca312526e9381a169b1231371b7a91b7bacc46d374d893a3cff27e2aa718acdd26fb236464f627f2f24b3b4d88c9edfe4fc24e7e7156d3748df6e36b92526e3d88ecddf24dd2e9b1450ee25e7f5b8fa4a48d3f898fb226977193f48c8fa3af99ba8c246d7928d7116e39b891c843dd3c91d6c4854145cddf6284a32829324622c6b9fa5e26c712624ae34dc25e9396e4a8995f4766e9324a5066e9f3c87b0afd464a9494f3dc9fa0a0444d2536a4d421fa38c7c4d8909b5f737247134bacde6b1)))
(br 70
(br 85
(k 9 15 0x182f317f0114e17e63be4cf1e6c135c7c638c7369f217c63afc8360bec799c631cb753891ba41ad8291c7d7e38d1f39c8da07470e960a0460a4c2328fa030b46e7e6391f81add371d21e28efb6094e08f9bbcc48e1e48c7c48b8c23c9b608e24abecda26c74afc4dc7ce313671cdca78e863982f32064de46e916ee313f49d3763891d1c39937371232760bed07090f34d8f313750de66d4754e1fb234199614f430839bc0c18e914754f2326a94a4648cc1349238eb2dd22871b182458a1a6c8f9fbcccb808909378ea241d2694756a9726e9ea029088316a6d8c8bb11ea1ad63b3f0695150943917232bb48c8dc648d332122f90944884d7583270c73d99f1b060cdde626b2349d374ceaa1a603210ce50c4dd224d99c9a0ce9b21c91388f310ebb4a863a445a98ef32f8609a491808672ec438ceb541cfdf6ff0937d90147de647c96c5dc61e6a9c6c426a71f0953ce3e8dcfcf63ccfb1f638e3ebb11ba091b9e8b74465a5363ab54490f23ef33ed2e47c5ba030b22ee324efb7c847d379f99c3c4cf3546441c244667e4663684d3414ebb13f41ad4d229c8ba7e3d88ca233f36e04aa29c53aec36906bf48cf41326b8f89920df626b5b2548374cb49b9062ec38d539ead54f1d91b5c35ea629cd75d96e32e2e49c81c7c81c6c35d7665c5c51d4f8d93540e3e7ba689991da1c5c8fbcc3ce42fb252908b78fa3b034b8938814d4b78f89aa9d3714f272de362fcd732e2f4d1625b9c48793729e361e6a1c6c8fc0d6e997c8878e950e2ecb1338fbec1f665d466703678939454586bcd527b18554cc6d3c6373d0b750eb226f552ab4390c742ee3e5864e1c45f89f6ba547da0ccba1cb646f5)
(br 91
(k 9 15 0xf328cbb0a35f845cdd062ed1b53c74419226393720ce70911622c45bccbb53bfc47d761264dd16bf29c22e6e838188b1fe9ba36a70a75dc7de6f508fc063620c78a323c63e80c761646d1f23f3711f4063a46dea813c490a364752180890cde32ff7991911d94a363a483399197fd0c1f31b7acdc0e69184a3b1f81a6c789fe8da161fe8db052323e27c8b9b9e2f926e919fe8d91b8093728e3f3f798a73fc26c30527433887b3e523538f54650729126418c145860c651f4dcde06d70d74987d35d1629d7611660d75032024f5518ecfd36126919828b1165d89faee3a1228b1829faee82ff035d7645d463a81c6c5d8bb3b82a4fa87d751622e072920222de61facf305235dd14ca12e20c8b519f44992951b5c911823b91628af3b3a0625af31829b9fe8dc767e9b4089b25c245768b89145c8c24c8b7985d1ae41a657625f3d1772d475373f78897244798f335a8c8b13f79916831069186b20d9ebb19e5052d878c18ea6d8f132467c8bb0e28094f3b9f89929e3642d1f40d1b1e681a329ba3e74a033f23e133378da06f94d89711da8a5a4b577232022651f314e98e91d2be8ebcc4cc04fa2826d25c8e9ed233f8992f4cc8b937909014de3a892068ba5c3d97723054c04f65d87b2ed222031923280c849ba26a1a031d4dcfdfe1f47c9379fa6ca726e9f9f291824e52913688ca273f48d06a10488e69f918a325c74a449b9fb161246d0328246e3a59d1796a244b62f231378193784850c5c9f96be43586713cf640d1f26f1b4d86b1ed462275f48c835d89dc0d1747c538f71b14f232dcfdaee3)
(k 9 13 0x71c760214f1d83901425f6247073ec7da368f31deabb1136398210e954044398f130f57c87198cc791a9d760e335d2e23a91a36f57cad4538405fefb38d123d48ec0493bedf2bb040c24ff7d8ff6bb053ef32268e844de29b0f13ce268ea8d6a6098e26e5394641c251310b519371d5fb9c29e3a41cfb7f89128e266081cc8f799f621ef112e7311d4062e8f65bd414e7b799f621ea765bfd6a1371d0837dc2448e0e48df63c59632c47c7c91c1d4650936f513383863a0f1b20f2323694a43337dbfc12691508a126d0226ca17f8358eea908348936a163c4d76cf17e7187fb3d3623691bd59613784b8c7f88f11f3d7ab2c7c99e9b8784091ef51367f88f7aa9c4da46252f52269b4087da2c9088b94a6dfecf1c625537116ff7d9373edea1f63ea6626c7798f53fc8726c84879a46997a8fb26648dfb077fa543ed077f88bbe499b3d23126919ff077ab2c3d99e3f60e246c738c7d8fd264faff438cf4dc4d763cc24e36639237fb2c28ce224ca39b8bb20e63a8c5460e938981be0e31e4667a8c22e0e93659f428ce238e6e20e9333c24e0eff659cc859e6718933cce33fe7e38c9ba06933cdf246c79a26a1bfd9e9b8e8e311e7f86d475c69b102478f371a8c44c94a3b0349afc7d8a78c90729c4b612977188715b29e46f307d84a5a7b5191938d0342d1349b1c41dc691848d32f91b448c934465b074a8ff89aedaeb1)))
(br 98
(br 91
(k 9 13 0x24c9b09b9b83da6e3624c534a29b7f828a7c97719f45788ea9cd72467f91b6bb8d3e23ae34ba042ecd7899c62cce34b8d71254dd5ee34f88b3c46ba1244cfa4dc9ba0cbae3518acbf44b6267d088c4cfa25c6f20cda812421fb594264a3fc84a4299a7ee38e9d536890719ec44d254d90b6ba4c6ba127a8ff3d69a7525aa68f32ee4e81369093d47f9596b9eb4d09f7991b3c4ff5d9c73d2e9132a2a0954574a2232e39fc25faa128247d3744e52226f118ee79287fc648da1626cb3798ff71d069a3e8a6a6c9498e8dacc3a67e3a52ee38e913226ff2068991644d034d967372b22b35d4fe4a5353f8c92544e82e37e87b1370b0f32269d8d64b6949c35e4a4ecff8c8ffa0a4f4d22a949f42fc9a1c73f48c1dd2726ace4a0ee20e4e4d608aeca42ce4f5974c74539414653629e4646471a27418a89b24ae320d133d8e34b8e344d2759bf5029123e6091b5990125e25d3ee37f891bcce36b93d13fa08c726cd796a7a551417ea44809298593d739f6261665193e7d2363ecb5ea1fe8dbd48dc045998f1f045936c159c2cc83609ae4dcfde7370c1456528d84fea33d7f8b320c9b63c4ca0a465992345444d373f3786bcfd064bb8e3a99)
(k 8 14 0x7198e31e46a323e718f53fdf621cc789aec2cf415449ba0e3a1071d91a9c0939b99ca70fac789896ca5ea0c789a6f4118f0118e9ba0c6389fa6e6e6f8eacc4196a5d94e0ff8ca3b2f23b330b56bc6c7d91b6bcfc638b5719093d54e2364f67e38e5ab56bc8cf62ed1227a26e8cad63aa718efb1422056ad76087d1ee1fe6e5aa6c9159a7c59827e4049160bed5e93122b3938a727ab307d96896acde69389849c0c091aa87d80a4d5efb7f86093648a9caf11552e26b31e69f08aa6cf35391f40d1359a663ae7))
(br 90
(br 142
(k 9 15 0x27c93103539c6ab32c8d834a9ce3559974317665a3c1fd2624c8f588f308159c6cbb4f8cb1e614eb38dd3d1f11227c8f1fe9738d0c5388f2cc6089f59a9d0223ca744c9c2ccd2a955881a3624cbe8106b40a256ef51c6598b338d0b418b71c6714b87191340525859acb349838e8642e3eab0a389a3e50d1f71add1242c7f89350e36718e785aac3e4ff65a1671ac51eaf1e63cd2e28d6e14342e2a1e6719fa3c46d0b2de9a38a25561671b42c20676859598db8c42c8f3c892a033f40bcd3ed708dcfe4a26e929e4929d53e3d49fa9e46e6ea391f1e73735cde39d264f5fe6914d9b88192c7cd4e4a75558929d56e24b3f05b9b5e74d24af958a6c658f93ccff4d865a5d9e1c6970e21c73f534ea9b5b8738f933d6e5d071add0641d962dd199bd352641c8cb8c85a0c1fe510d68138859c6c6bbcc7fb8cbb011368dcdd3e7d)
(br 62
(k 8 13 0x3cc9393685c0446c83c2c26ce658502fb38d5e46c40a36f37a8b31e271a33232327b6b890a32f32edfe9f07d92371a7d5e43c91a0ebb1f2f37a8f3898cb2264cd2983871cfe7abb7f81ed2abb08c9edc69f0f3479c6a311b1037f9c73f3d88da6efb3fe2a9b6bac43ed3e3ed0b80839d0301096d753f40bce2644c948fb32ce3431e623d295d997277a8cb2ec23d76b11e63cd52999edfecf1033e5364051349827cf979a068dbd426c7b81a1679b5ce61e6f51e6d70e742de713408f31266baec3d90125313288bb3cd1558a6dfe2169f23685c04405364053d5d93d22a90c04f6ff1e627e7b80c4c4187b5190b2c48d8839f9ed364f52d2367b4fb5dc6b7)
(k 9 14 0x85c041c6b7a0c4c8c8fb90bfc4d892c2c42d570157885aadaf591e6176659154fd36ff5887dbfd9e1217dbfc92b5d566916e206f9559432dc304d2ab9091f1832708189ade82f509b156cb1565bb8cb320c59895719f69f5784be32bb3cc60a7d451d22549b7d9433ed9e3a507232e33ed3e697f885c951913626dc6b112a1438da6d191f70b36aac09b8593f25acaddae32c7f2dc5d8b779c7c26ca923679c9d5635cbb3cd6e27cab13e559fc7895627e36b72ec95eb4d0f32ed0e28ca29ea9b0f242b8d6e07fa168a1e442c6dea731aee34f8a325c8ca54799f6256362ecfb7f891bfdc69f10646d363d47dbfc67c9c46d3693b5d2a2b29b2467fd0c6b9ff2744aacd221c5ba146b9237a8cb2ec9b7f8d771d7c718ff5da1e27eff79ccc6babd6215e7ab3c4b9265648dbd536b70f509724df6ff6784fdf6ff1524cd1b43e86f50f34992b2723246d36d7559a43cd365789fbcc4daedfe254818e39fa369b6bac4da4fc8a8ab2f99e13f4aaac91a7c3db3caa2ac930e95387b719f69f34bfc0ff418cf4aae2fb38d3eaf2469f8f1938f18d8955589f0aaa15bb5c7fa361fc4fc9d9e49c93a5556142518d74fa156ef52ecf43ecf30b771a6e262ad0b38c7491b42e0e42c9b0ba717d835a054571a7ca2c055e3ec8f46c2cd232eb8c38d2a12b0725c4d9b6dab109f79883225c6b708f254ba10b71a4af31114a91144becd2ab6b91b1f648dae47902f30734aac4659f6478fb398f311ebb32e4ecf1e68d841bcd02b713e35c60967474d8919a5123cd1b3ec37a47274a8691e7411f619c872068693d4c23e4e25c872de86f9368930f68f254a1a4e9f2eaadeb2d)))
(br 74
(br 88
(k 8 13 0x1e68b1c66babc2ad0e3daec398cb2edfe2ece36ba1447d762edae3cc65abc27cee31cab438cf22291c1ce6bb939090fb5dabc398bb3db5e162047b156cf1ae1cde6974d90b57c32cf31d2bb39bd46792e9b1d27d874a0576af0e6318de24cfe42c7f1533f92e713db5c7b2d039b2cab38c93aed5e2ec63bce261f72f49d211e65dc64799773d7f84da166906f7ca2224cff90db5ae25a32ce39ec3c92a5a3ee9af32365592d5358ed7849b40ff65a7c9310241d3e3d87f49aed42232e326c1fe71a6e1e2bd3ecb378cb07b7ac3c31e164db5c499eabb5f9f438c9b32cbb3ce26246ab07337956cb246e315648cab659c69f1027188f5f8e347d451f72755aed5e38c33ea2799771341c658e34f9e62ad235dc65fe3ccbb1f65fd7c798bb8f9c6f921e799b47d9c679a5e12fd)
(k 9 15 0x27ac10fb7f91f1f2fb7a88789aec109478937dabd822bc89a6c418fb80a4d7ee71f6719ea26c4b5024b5264dbec48d1b57b2cf36087f87dabc48dc67dc24f5968fa790ff60871c24f51f671abdf2a15da7c44d264d844cf6f332c9b608f311f1f41c40849a858f1310744cf61ed4249d3e31d36f507b50bfd7642c2050649936fb0ffa68fa3e492d4dfa2867daa6859cc85bc4ff1f285a05060f549c74cb435bf506810f591bc53ecb1237e8fd7d8931d4813c89f205423c4898d2ff1253ed13a99f285a0506bb57b3c12750d76d7244c608741c2445a3684b5e161c6ff5490b152891f6cf10b7490b7dc555e1237a9236b92735c7d9aeff5d9472ed0135d5e6907faec44abe4e4da647a9ae1eca9152a0844a9cfb4fc9d761521ae7da7ce793a247d9cf151f6cf579767a47c3ee7f270e71f70b57c8449e2319136859ce0f393c7c9f99e91d0cd734c94928f535e367d8ffa1880bfcf5548fb1223ecd2ff0fb3ccd3098c8f51f631de6693e64e45d27242d717e63c26174d03e523271f291bd47d9ce7cc247da46d75f8ff4641f6ff349f3275dcf4da0f33ed8e20c875dc243a493bed3e42e0250c7ca1691c7ce324efb5dabc3ed3e48cf95f87d9e69733d8e06d348ba4cc9c91aa576f52467da16247271f69b42d8e1f32724a7dc2d76d7968fb0be378ce9fafc8cbfc639f24b87b22ef9418fb42c48c8c34b1cdb0911f859f613b8f9a50b24e8ba0c7f819e8f438b9277da7d961258bd0ce33ec1ce2e48cf943c7d76af23e799f65f8fb49454dc71f5db5dfaab))
(k 9 14 0x8f46c3791e5526c46e46a913f80aec136995997631d529f07f26d6620c3dc4d76cf23679879a8c9b9b9034187b8985d9671d54889a6ca3202b317679a369f103949fe26cb38dc744a5e62ce36f94cadc518cf4d9f62dc9b09328dd22a4b74c97c27cd77d9e671ad81325b799f6a32865496e8b0f367a6e6e2dcff48c96c3c38932f32a31d898bb2462ed267f9e44790e51cf69184ee0ebb49afc598cf4d8679c4e9a89bd96b109ec6d6621ca75d88dacc8daec14f1b31cff5d88dcf582f34f889a6c4faec32c9b53b059e31c7fc848f91f89d04266427d13726e6f20e4e09b9bc7c63c960613e733c6461f3258dd3413e8d94273142ff3c4a21fe27c7b8d9e2a12e87cc0c2edf32322691bfcf12024fc6d333d5b84597665bfc73242a68cb28648c939392346d6e7324667bfe7a7d58889aec47dae1ee26b30a15d8e30f16bbcd669f1fecf0f304fcfe32e37f90b13b4fe32e36b8176b691d446bcfe2626e813fc91b8e123c5131c6ff5491548c1c73d6bc7c1acb31669fb5e8285c4d32b717679822e46e33e8fb32ca723c659667d94e49879cdcda7304f94e4bc8ebe25cdae38484ba26f3246e320e28626bb1198a8a127e462860ecb7fac5fa85)))))))
(br 124
(br 102
(br 85
(br 125
(k 8 13 0x42431e3614588c8ca2c6ebe8d25a26f2d889530739febf2b18e57cce2a1159fa6ee78d9018fa6c10f2d8786739cc78d8a524c499fe919c4959fe2b4315a25a99cae223fc2f8ad4a9615b55538b9d378d9410ff4b9ce47c571fe6ead29e8fce45b54553dce0e67f9bcac7f8939bb5e2a0839b9fc256a71f2ce4b9ae20ccb63cce1f3525a4fe2a4548795a41cb6ce48d0f4b425483a7c55ae0e687c7c2da712b66a2b54b2d1ae4ceab1563c2c4d52d8792d4f44b44a9e55b3515a4192b4d848b0cd61615b4146ca0d0c2d66a2b499a0d844183aa0d5a4ad362b27)
(br 143
(k 8 14 0x15d5448d12246cf421c731fe8685cb414ee78889b2b47128296b2e1656439cdc4694aa712e4c9223c91a9eb2e1f35272123b09e67a2b69a9688121e990f29fa369126a5ba4eada0c544790226cea4b5353887113996a04a09d5354e9391c4b748840c9d3528296add322053548c4cadd1af509e9bcf2968a353c95a1ecb1fa2a70f4ae6a7321e95911585af235f89199c8bcad0135d5e950439e5362947526a2770193a051e22267202b726e65a028f1eaa74692d1e74d1758796179cd52a23c952a64a935479e55ab51019d90391891b1c338e6d7206a990991ddc32d0254d4a91a1ce7a19390f23889b54ceaad24665a666a09165c0cf315a4c88115e754a89729d2231ca74687543c8dfa2561cea6d70a52bb1c2b8da57a1e162b4910f5368aa9908da456621c7f53a9442c81cdd014d8f5389231370353a356f55)
(k 9 17 0x43d1722ef325a9a96f231272f8992950648d2b0b084a1eb7418955f9033cd1e4dd27598f36b8e73ccff45c96a467116e7fa0c8d9fe951fe51535454e23fce7418d739d2b833590f45c7396e799667111e1115aa3de62230343d1759cdc798e716ab7819fe83137878677fb2cfe3ccff1ae49cd77fc251524e738f32cd6f1b0d79195f07f20d4ab759c3c478952dc6ba34e616ab33fc5eb6103aacdc8d87187a6eb70551e52d2bd6e831ce5566e4b87fa349b49d6a57a3c4b622d71599ba2ecb998529fa48c798a8aa91b29167539ac3c49d0fa988aa6a7326ab3af91d4553550c4d6be9b9cdcf1b14a3f6467384c9cc3ca6d6f03135aa8aac0d233391b47452c2686ff5383fd072745c43d3614b2d4542d5024c94a46d5506b70739a8be4b4b09ff353888aaae8b9ccbf4ab5e172b09f9ba4649c99a4650cb79ba570314391a4eff8a846adc5f96653c9c4da6a23e4e46cde360b52366e6592b4d12a2351e9927a4acd7969c62e09d2365a4ce6a71136539350ab2d479236ba64254992de6ba365a2cd3a31cb711e8d8dce61ef50cba28cb9e89cc5c13aa59ec3e560f388d153d93848d548d13617f174688d5b9419392728647a35119bd16361c4959378da6c4de3695adc9e91ba0c9e2a256a1ad5550a296b277994d55637378e91125626e95c9e22f32562ce76998b5294b7a1c3c2229b2366e2948d5b88f93c6c14ad7878d793c2e5b01)))
(br 91
(k 7 11 0x22a994a61e2657e20d01096a4e36ef5ac2c46c8b4ad4e6b8991ae9323a809aea35f943252d74dc399ff2b4192923a94a342062a7908f9ea814cafc539eee72028e9374a4e6b54dc0c26f2b9187b40c4ba6e20e532b2ab1b879175facc7792b3d50647ca2cac95c8d2e236b323e7aa6e1e26c52c451f73896a3a45e8a273378dbbc42d1195a0c4451d9b911959378f8ef11a3ecac3ecdc46a5b1f8da6d6af3)
(k 9 16 0x3ec137157d8eb23a759157da8d7e2571104d4f68fa35d6a70fb79a8d6a2228a8ea455362229b4cbed5ee7196095a0dfe63b2e1e7395e48c7ecdc45e562b67679a3626f354ec3d662862365646ddeeb0839bbcc21481a28f30fe43d372b9b8505158094f27096c05ee222759ba6e36b35aa7c26c45d044592234cd52d7d8ff1234b5de970c746dde85bed9648ce70de419154b443a0e162168377bed5e48cf31261be7624e93319350cb2779bed6610b21d06fb026e532b47cef75a9c3ce6e21679c063e42e0e45d0b3cdde22b0128a96bcdf6a308f7d88fca48e9f61fea795a3e6321c4b51d47c5d1a252a324c44a1e1645c49a2443a0c4b5458ba3dde2768f2029bc6c94c2d36cb2567d89f0818098e4e22f2b256f31e6fb3f947236f708da7cea2368e9d46f79cdd36b35aa94658cb1ead75183fe568eb2ca335d4e22eeb0f538875c5d119bbcc1fea7758711373a90afd59c8d2e12b1cd4eeb10b6ba6c0ee3e90c634f84fccd03479363d53d3fc2567b7fa9c9b46b2c4d53a4d9374f89f3cd2eb38789b04dbce6e42cf377a8c21e555fe8d21eef75a9c1437fa354e51877c5cff4792626f154450b43d36cb5a84b5e683a8c79a569b2060a24c9cc8ac7dd6a773879cb5150ea79c6c48cf3518a36392759d6c2cca324c48dae879e6f596885a86c75c47fcf485a87398a8a30ae49acc59a1e2cc8aa2d5ac722aa998e7fb5e6a7127a9aa2a7f88b26c454a2a37388ab5d26166498af091371179cdc43d1b9a831d172328c938abbc8a8ff46d159ca1e22c8a9fe872369356b2df6b1)))
(br 122
(br 70
(k 9 14 0x710e2870d732e2ea3246879f612aa16788da548dbec4ac3c41cee8d9ff234f83fe7a51a6414e439af0f9a9fe4b53d91a5556bb11bb692f0bb20e2ea3948a323621e1e33ca383ce446d3e45d465d9684d9972f117a19238394d4e66ea38ead446c55bcc5d95723358ab0ab8b8c787bcc8fc0d0e47c6b8ab8f88335e6f1711f96a132324629c9b8fc0d46b70a791893bec399e70f9e8cb0eb2accb8bcdc27ab69c6122eccb8dbec41d43a29039ec8e52176fb05dc6df691c24274e22eccb428bb32d330f9a84dde6c72dc6ba8c1178d9cd2abb0bb8ba1ecb0bb7d9e632cd78b84daec4d956cb87a0e711235d88f91e6baeccb8b89b35ccb0b739a4665dc61e9996865d2c659514f54f0f25a2ad079bd349684d9970fba9c4b8a663ab110726b0f43a0646c81c752609339b2e2e23a4cbaccb2ee462132747d0325a8ea6a4cc3c31c498e7372b89bc0ebf1b0e64dc80c7e064752d65c5c9e9355153d22e6bcb51d38896c5d3323558489331b13647d2355c0d6ebf)
(br 91
(k 7 10 0x7fcf47989b9ff3d2ea84176ff9ec3c1470310e51bcd2e2651b1062666f035f91b1264d9070313784895cb62e87a36f3509f41e69b4b8b312d58bcd4211f818a7919b441a8d56a50a72ae462ae364045fa0c4197e1f5371d8192d136b122e4752d8fa8de6b5)
(br 119
(k 8 11 0x4b542c112ecb10f438876591751ad414632d271d5a91d3acbb5f917878a315e51b2e46b121e43d9643d76236bb28a43d3a8dbad6a9f21e4f52d5290f5890f5d853c6c51c748ea5a5dc5d0f5abcc9194a45d23202bf0716b926bb0f248d2ab512a51a965a079cdd2351ad63a3043cd0eb514a1152fd2727a6893295239ea54da42475c5ca59624057f1b2a621c57a185398f538d9354f5e70f28a96a7a286bf87c8d3aab)
(k 9 16 0x459766593d1764993e43cb5f64b88723a935fac41af5348e5a31cd715f45ce635e46bf4eaac2ce2e19e52acc1e67a8ea5ab187867acc43d1b9889d94a5ab17d91722e935f879c7479c5c6592d7d9e70f0b34f93741d174989f29de71b5a91d2942ce2e2fe361d4a58f88dd3d2b25b1f8ea755610f598cb3ec8ba2a87a047da1e875ab3c0eb4ec3d665d8fb46d6a9f1268e8bf12ab52e8972d48d9d6bf0bf459670f25a8dbed3a28c9317e710935fa545f9f63fe1ecb3eac43ccfb6096a2d566a51022fc7d9664757e8122e933fd3a1f6a352aae867f17e4b556156f33fe3a0ab4a85fbecf34ec8e122ac31d3afb2fe362cc7fac45d8ff589562c44c8e2ab96a54599828e8c715665b065a3fa945897e2c4418e220d234cafd56404a720c8e9067f59a761f350c7598952c576162f3182eb10f3e83fa0ca5968cf4eacc3fe7a33c9f24e5abb508f33aca2a6e7f88dace5e9f1d6575663cceb51a94798a329dd64942365d96a5576b15a84aaeceb5f859a945d8bb439fe2cde63fcf335d26b126e3fd2a57484a2b4d1332d588959794511549cdcff9ea7df62fc1febb36cf44d5772d294a68a6a54a5968a32c63ab522e87a3a35cb358883079378feb335e960f2b39e90f21efb23b1b22e3594f235fa7557271562be36aae062ac9ea6eff0bf4098e2c495a39fe16a9528cb19bbee2a0ab5ac0c5abfe3a2c47da1c5abcc509f6cf1e64dc80a3b5381aae3e4dc27cf22ed2a58bec528a758ad413ab19baac4dd56bf8d85a8fa9f13acf2ac5299e4f89f5d96a950da4e879c7d825d854e5aab5aa1c21d3abf07d23a96a74e24cac61e9b))))
(br 126
(k 9 19 0x5b994950af1765bb5e16196955144ab5e2e254859c6799964aac4b7849171073fc57c5d964551759a7c4253e32e2e7f90979ac4455c63fcd781917425e6b79ba8438c5089eb8cff56b2c212ff4a92f1fe71a5542bb0e64889d57acd3e2cca285997679c9545254e632d0e28a9e91643b2cbb7f93d2ed5ea10e31c6bb29e1210ebb7fa35623fc1c74584a8479966455c62cc85b8cbb50ab47f83dd0653cacefa2a356f231e612aff33d960cf56a1c955d83c93a9f09d3cb3d664541ff4b26f2f98895976ff9ea156e16631d9643895acccb39c2433cf39b93a9b0a745d96ff58c3c5d966216e31fecb0ea41d2342d2aaf091abc83bfd2abb1254e88bb5d0ab34f91f2ccbb678f338c98c2c8d10e2ee46495e671a16ad5bbc42ee1232c47aed2a4ad0313649c2d3a5bafc9e92745d23778a2cf44dac4849aebf9584d9af1d1c691c242fdaf358f85fcac7790945c45e46bf95d1447d8e0a795c3d1f5992312b47daf0b5fcd423a849e4b159884c8d0b4ac566471d5f8f30b379c5d0b6bc953a23e87246a3032e3e91cc5091631daa9d4959c6918ff8ea1627aef09b3fd632b87927474d78fcd46b91d589233fc34b5e7b1524e28c9b8e8f3048d65971f42c43c8e123cd172970b6bc955a246bf23e44479cd61e9b091ab63e47d2b8ba1e45d2714e7323e875d89acac43c2c3990f235fc2411f175d92371bfc91a6e48dde48c91c5c93c2e4a0ce5f8a18b9ce5638d0b0875d9233b4263eaf2162a72d879258b8811ec878f9312227fcad1f4491f22e7fcac98a3e4d656a1c2ce64450b5fb5d2aab)
(br 90
(br 142
(k 8 13 0x6793e4dc2351f1f55bac599565babc20701207257388faad6e9b1c66589b9de931c677a7dd624d272dd5e1e6a7126cb2cd4a39c71adc7992614e9bbfce34f8ff38d6e794dcbc40c9bbce961e68f0c63facc8b9e6e39d8ef2a246a3c9b9de49d1771a0d5620e8ba34ef659271c6b73bd5e11f1f1378089d92c9c47d3780a348b91748d3e49d1755bbdd63cc14b1f79a06e720679add36a323610380bad1a40d6ebf0bb38e0e26d23223555387f24c5594e2ac91a9e5683a3429e568fa6d9611aeb23e9b16e4dadb3907fa349b6589b79c466e32c658751e556af11e28c9f24cfaeb079c466e87a6dde23ca732c71956498ab47abc81a6e4ab1)
(k 9 16 0x46c4195b0309d16eaba591ba0c2c6592779a06858e31ee93bcc3ce3eab1277bacc45d013cd1226c93c2cb2a34ea9446d3638c8baadde2951b52c7192656d5616156efa2840a7ca51671b38c38e830b93abc88856b051b28a988a352a744e9564e2951b4453613a2753e49d2355c44a589d2b68e47d5628d4b1777871a7c51aad2325212743ab55614b1f3bd3b4b2fe16eb07dbfc859deebb688592f7f93975db432c9b97a94da087758877fcbc93935759fe1c6eb3fe5e695691f15efb216cb3bc9596d9c8fb948939fe75cdc9399e58bee9b670eb24c9b5896ebf13e5ba3e3ac78a6e5614a4993eeb77a032f3ec544adde2dc4452a58aae1e27cb713a87126888795baae1643c7b841c2d47171067d9968713387946ab1c63dd663cc71c2cfb518fb28d572716628c65bde0211eb13dc92a8cb23ec51acde63ece31c67da3c1fd46b34fced4a404889018da6c558e34fbbc92907808e395c2c7792b8b89f839111de3dd6f1b80d1427c831de937d89ba369f24a31a95663ec8923c8355880cec632c48da16b721680aadc72757812e47b3c71a7d2b2b47c20e1f3714b0116628d9e1769558851a2471a548f20d564ad3e202a35289f2ad170a352c0455ab525444ab270398cf41c3df61969719ebb12a41a7c73afe562fcbb32c47aad178f89797f0f47c93aaa95c46028d07d5b497a4aa58a92b0e795d7e2239cf323eab87a6c4390145d462571746c8bb8d3e23e871062eca64795a9524647e2ea355bbc2ad4a2ae025f8799464daae3e0a28ba7c4064e4c62eab718a311771a7c47a3e988832b50eab77c2dd72d))
(br 86
(br 138
(k 9 15 0x38c67bec1af353fd56bb0ff879e23fd5633cf12acff7db2c47d3739d9e39cf1212759ae93bed3e0f31d12627e93a6efb1971f9aa466955832cde39a4418df6739566952a8c265664dc212fb9b9e248d1771acc48dde1d68ec8dc648dfecb4f8fb1ce7da3cff678ff10e3cc8c93927499ff4d032cb33cda4759ae7fd04d3351463fd233cc755638cab2cc558ff2ad3638c43aaddecb52845c8c48de2bb1ff0308e9e6564760647436a9646ab13748d42475e20da871e556e35bcf432dfe2dd29196c73fd2e48d1f0a548d8f251365bcdc9192651bbc5b94a1de9f1de8791849936b79bb8d4211d77b2c22dc6a50d75d91d71adde226c4ae5226d8eb373cbc42d1b92885c24eb658eb4b88fc251d55867bac8d89b136b78184dc24ff658cf75a84498eb9a9feab9b86bc2cb73bc759de9721222e3aab9188ed0d1f166559d67f95352a3b552d33d8789b09bacdd72b13675c7dce09b1ccaa32cfaff25a8d9370e73f90f472a87132cef3ebac2acff31caad70ef6388b31c7fa1d96a514396895a6e18c751aeab21c97a1db66aa6943252a50de49d36aa534cf2acff9ec25f6b1)
(k 9 14 0x1074dc55c04918ef87ac45b87fade5e39c9324681aad462567f9ae75a5c919feab1665d996234ef55c3d6220d3726e659df2f0de7f8ef25c4b8ff55a364632c77c8cff87ac4eb550719fe8d9183c9632b4042353758bfd5609b798ab4ddd7013fdce1e477846aadaeb187cd4599e222ccb46879a2c968933291a975892318ee73c4ab11a23556cb51a94216d726d624f92646d6e12679c6c79b1d4a18ef309b79ac465a4c8da2e79a7c6595e758754db3c425e62ce36424d781ade6e216c72cc28dae32d0eb127c5dade46051acd4a3dc7b9aef30a58db8c8e8a5a44936baed6f1778863bcc4f926eb1d64266a22f2b14a8bbae4eb30f384a3631e069b11d4249b818f72950926de6b773859c6c3c9ce968eba0c7c295365bc0c9e8f1a6a3a23eef758ef25a49c9cb76b8939dec132c9528d4b1716e4b49528d4a1c677a1ccf28dd62c53310e3c8df4b116398f32d6b8aca94719af4193c2c5667a4a8cb5183ca6cac92673588a196f030b14dc6d1f73835eb2e34ad1f11f4aeb30b968871ae5bd2c1c66a5ba175991c255725))
(k 8 14 0x38c9b5b83ee52a158878a8c4e66e73885ce5f6b113260a1e738efaecbcfa22e55bbc4ed9620cd771b043053671897659672f0e73ed6613e42d072735d6ea31968f8639af0b13e6bdb5f692ac65a1f6c113e8b9ceb32dc2dcb33be462dc9b2cdce7dd144ed1765893bec4db9d668f3fc21d825b88bb04b310eb7509f6e306d43946ab9e8b316e8d3c426c8bbc56638c45936f35b891bbce30468cb1771a0cc711acb55a8c3bd6e3cd4e4d9962dca329e4626e53ce43aa763bde7114bac63aa5))))))
(br 115
(br 142
(br 82
(k 8 13 0x1e6a72064b602b30c15595e5390359853c0ceb172b383879a9c7f88b819e640c2caacf341cac819d70720e2a4b51e28b80accbb2110775826d57251324ad56a78191f425e6cd2168190342c59996123c40f6b988bce3e276b926eeb83845d0321681bae868f19e19e4cd0e1681a6c9d9d62e617070ee6389b7987775c7c1bd3233e060decf0f71f79ace02a304db1e0642c8b26dfe5144c99e164832cc9bafc0c49936ff0c74de72166eba2a36314b731cb396bce225446296e6384759d0426d8e59cb44dad42dd062dcc7458cf31d26116c7275665d0af22e6e4e89d5c89b22d8ea3808af31c45adc22d6e2633b63a6ca1863a649ca62f345e16a30759dd325b936b378c4c25689b1566256ab7f84c9570b2cde2e9)
(k 9 15 0x59c04e94f9013a5562ac550e95596e65a28b70f251aac2ccca93928a324c3fcf2519d2ab0c7245664d956b78a82de0216675bc62674d1444d3626d661fe81cf4e91164da7b135bc553210116f1335947450cf3ace9849fe3060335468ab2069b12726e02b31034d849c250159cbc2dd162bcb74981e62ab733d3640567130ab7f9134dba4eaad0eb7f889a0f4513b25818a92dc5b95646ae5e615679c951f23f2341e1241dd22dc42d7e579035ba645bab62acd0998aa021828ac4c2fd830111757c1c74a2680a6e161269112726d32132c7276270159859a64318ea29d1a1265d0a0cdcbab326ebf4cc05d62b4bf25226d1a46d4b3ac468f29b4ca9c1e5558088b2749113a3ca6c89bad26b31322448b5388b18e91598cd12239afc31d5a45532794dade0646c4dc4c5bb3429d821367944d66226a775c05e6c5049c4c5ba269b818eb0b74dc4dfe514559d626e26ff0a32dc46e2693af8b33a99e2972b5589323492aac16e792fe4a899d5370317226e6e1d65ba8ccd8f89f11ea311ecd16652d1eeb26e4a24ca329c9b2ce26f3888b326cff1730b1364684dcc4b33ad27137889f0eb47aac758fa931d65989fadd3626d215592f484bf1e27f8eb9bc4d26750f342d2642cf3518af27d6628d5644d3714351a7cab75a042e5e651823cf223ec135ae55624cbf28c5c957032223c946f34d8a72ac26d4e50d5679145226f1539ac3c4551cece15a8f29e76a3136518e6bf75a3602b5))
(br 102
(k 9 15 0x257030fb9185bc0c57bec13655ade072552d042adfe11b3918e55c65f7352162adfe2ac994fc28d7e53c8e0683ca43ee5a40cab3ce4a3ecf31f679a952d0b731c8f0da9b565e72558846cf5551e62b4f358c965220c79a262acaf11ab97d9ec899131727b3a48ca46ff7da5c3ed8e57a966b09098a6e0626cad7d8878a78ca27031364a9065f95e26c4db1d5a628ad15385abc5698ec55289b226ad58bee82226ff0e916a26ce556146c718a85926af11e4d95a4a93941aad4a1367508b6387155ab562fb9a851c1c53a0e89bfc137375596a1135aa6d5a256ab1064dadd0226e8f29c89a569b589074ac629373744d330394c544ae3626a6294af74ae2644cbf3fd0785820e8a8acdd071314dc3c2fc9b9fa462949faae4a2dcab131a38b72c4f25aa6e2b2b81816b5f2657f2b13595bfca284956a495729f5188d4ad7f07758c71314558eab085aae6213649afc989318caae8a126bf0953992641a66ab9a9d42a4b12958e10687264a9ab69f89b8a84f1528ba29d55e4547324c5b5374d9455c9d45297263a0d57390a93a9321339abac995f899579312d420e16a510698cf4256633509b2fc9539aa642c81a6c83a7c55572b7d89ba941de27454948f93f7dad4b911e4d88f4c65624f454943ae83358f93d0afad67f450959fa560eb3125d73357daac2ac9aaa48f95858cc497296264fca928e85a94c507f4cd5345098a9e955587b52cd5f6c71314d8a5968a516a6294b3d2b68d91b4d8a545d16262d4c529450537458f8a327c9b12b41936a592adde711)
(br 138
(k 9 12 0x10112b257131262dd36753eca427afb7f8af2164dcb495a6b3d75c44758fb3fd363ec7dbfe7a13efb9689f24c7da8c819137fa6cfab107d488ff1424193648c4d6e9a8af09eabdf6ff8892d5047fc4532c5098a57033fc4a9064dbee220956398afba0889a6c9590b7d91b216af25e95a37550b36296e65b6c44fa2cc7fb1455adc5bad413ec57d9272de03410cf23d1b106ab7d8fb7f8fb2ce03359e8f1049d46b3758b331c4096663cd627010b1889419398a2c5138585992a41d9c9cc4e6afb96a94599d23ecb311646d092bd260d6ff3c536b78992f15e7fcf442c8b26d6e136f1598b326d8f1309b2bdd224c8b12257916b31fe9b89ca5321f73d13659cbca309b22d8a5b8a310e3a8fe9b6388b26c9359c4c062a6cb363c4e020c74dc4dfe0ca8309b89946c70c7899d2b37dcd54a0b78994a24cb74dc0c31cb3898a32cd4a4dbec466822c28da6efb9abac89926559134dbfd62ad)
(k 9 13 0xaf16e59c24329422cc83799ee23cc72ac1666d63bceb226ca310eab0f33f936504a0a1ca1a8e168f0759dd471f146b38090743d1378a948393542cab6794a33d3626d66b1085c1c89a56266b9256eb4f8b944e16fb09328c4dadc26d2652ace26f388844d7222644e8aeb0ab28cb32eae5033523e51a26608ba23eeb1470b1464d96713a0a94a2895cd50b758f357c40972cf0f33eadcb3899134ac24e2629656b393c46021372b1624ad0f52c0c09b5bc4e5221e89a754af108fd65d6137430da8f2cc759672d20675a161470b10eeb9a87f42c9baca754b011562ae165b9314fd3644c79bae7a44cf3226758b379c9c559e70b969131d73511f75a270b226859d623cb379c9d3b1192ad43ecff1172565181c954a3fcfb9a89ec0c5995efb9489d096bae0e8596f2916e3ad4e10f75a9e6a8d020cf39c95b13969071d649c4e4aa57889d087758eb1ee13a26502b331e26a596d041e73f2cceb4e847c4dd164ec4d4eeb469130f32cdee3fcc789ab48990b3ac8fbec9c9831343a749d90e798832ccc789cb54b3580879a9ca505790efb3ce8a21c7d9e6f71e71352a74578899454b252062dca7295e6578fb40d2b2364ebce26095a6d6f033edff3d029603134d8204a5266031359852a1c52859a6603137d87ba940fa9918ea55996f1379cb622c5))))
(br 103
(br 126
(k 9 15 0x45c455e27dc2c579fe2cc7888346aedeb2312e3d43fd56bb19650d1f3c61620d0b7dabc0798fa6e1e48d1f42d56405f6b94a8fb24a898f18f9f6af21e4bcf77da26b34e8ff1371323e89878a1cc77daec4d95e43d177a87b1ee9b98efb89acd323fc8f9f626e26c71ea425f68f8ff136c789aec50e1e32e2e24f0b45e021570b1764f5572309b78bce3e1e71f48df648c2a5764e53665c3c6392e4dbee26b946cd45d9e203d93679878e955acc1e4f11d2ab59a653a0ea9b0bb26e26132bb7487928ce91d2758ca0c79a269d8799d53665a5c348ea32d4610648c8d0b74aad5a29cb7081d65eab9045ae5e65d9372f16e91a6a2ec4051965a44ca23eb77aa8c85996e904dadca8aedfe4e87aa8c133512a6b3cb4fabb21e8ca6d8e4055123232cbba899454487d6536f55cc4d1b1d040cb326cf2b98784dae5f62cc113599d632831969723eab04dc4d664d55510632d155e19572fb4e81969f5c95e8313657827e3240bcc4fb2d72971454dd5e25c831e6418f29f09f4197426c9f3c89b4b8af41a0572fb04dbed3e18f1f85aad2b1105ca7d9631cb91114d5963da75663fcad11d7aa75362ec53b2c4d63e274ff89a6c20e899aca75190720e899dd7613547516ff2e5972309b8e88f26c79a2665a0626e3aff3a879ae52b1946856a1e0f2ff2349d8ea6c1fe8b8cc0c475ea8f87b898953d44acb4b38813fd2b194dbcd2e0df2d0e7354544d9771323e89a32f31099a9ea424f52784bc245dbd5d231c978ac8c4f9354e88515e3cd72954bc45f611a889fe15e9523c7aa362ecb0a1a5acb9283999cc78fc2c2559659865bfe33030b946895235965987aa354f2309b172958890922ab912ef591bed56b1)
(br 122
(br 142
(k 8 14 0x9d1c47fa06b709d0b92dd0665936a589cb44c962136b91167593665a5d4a25cb907b26cf2b316625d36b14ec3c0cb59936b187a064ac239035bd0ca732c9b12d3f8b745acca324626cb787ba54aab1765993a08b87acceb52bc41170f799134d86b6588989b87bcc87c0d6e48c459964dc3d623c432d3e31d370f5d8cb3ac95a46ff23e3a5970f23e91c0d568d08f5887fcacf30ff4992e2c53b1313e1f4cb4992b2ad4a44cab2ec4eb2d63433f89f24c182832264241d46a511eb19389314628cab52a256e52d3750c43eeb3d21e89d6483a1e2e627511435564251c55bfcb79485bc0d132870fac8b9274ab1fef12270fa89c47fa074d1fe8394f47d43818b989ce51ab5)
(k 9 14 0xf13ec40d6f2311a4c52f3c52d2356f1725a43d3e274c713a5ca6e5e2e4518f15990f40d1640d56b791892a753d22675cb455d0c55a5eb70cb879019ea5a8d8b8fb212f31035b90946c8c9599640ceb3f878acd6e46c5e9aa526e1673d8782accb46ba4b79692da6846c85fe14d84855d654390a343e93a46909a6c9c59976b791848e4296c4c928ff9889ba355990c3c8984da9aa19b9134de1e49ca6a364626c8d535f70979ac44290f2556243c7fbecab528ab48c91a26fb0a15892a20ca12ad4b0f22ef12e8bb097abe2687a0487ac4899f64bcb1409362cc9f227173fa965a0b32c6467dc242c65a2ccb1509f71304fbac9b32cab609724bd663ec9b09b55b2cb358c3d3a2563acab26c55b2e1eb10f3848ab32e2e106eb3ccaa8831ce86cb879f632ca71f696a6e26b9123849514244a9332d8791f32e2e2e47da5ac789aed1b351422ccb73e819cf73f96f4d22644d0679cb56a146b51e27dacc59895c4d6b2f0b33ecb5899ed3a27489936b30f1226fb3eaec7885dc8d2d3eadd322ac44d667f26c7d9562067daac7daccfe40d2b5b95c558fb244559672b3ccfe3cd3610941aad1340c5acac5abcd6e69142226f35a9e27dcbd4a284ab0fa4ebec27556b51f62856a44cb5136fb3eaec4ea5a2273707d5bc8d425a9097dbcd622ec55a46cb23e9192b1571f7dc0c162f39b895a0c75a9e462ecb10f34b92155936b97dc247d87b946b52c5962c496a46a35dc1c539363ec835a8a326d6e16a53b2c9b9589d4dd231725898efb16e63cb5e648cb38ee63bec4d89b50841995332d5dc4d1b29))
(br 90
(k 9 13 0xf70bb1d65ca7e965884393e2769f40ae441a56a59a8af2e51385bec7d9d612efb2ce26f3145759723ac49cab2eae50242d4a24e5ba162e9f43da5e4fa1623c59a7cbab916e59d2b93a6a85a962301256858cb27dee27627cb39588385a9489a3e4791949c4fa754eeb1665389ba3cb34f87b27cb34eae5e605994e4fbcd7208f5ccf52d75c443acba36a5aa580887bad2921e256b383a95e32525246d0b529131424bca45ca17112264a496cd4fe44e16a503eaedfe57ac5f6162ff0ff938fb14b3d4b4ad9a98c94a22712270b75c5423d0b8888f8c8a711eb17f8a5a3c97897899d48989ba3c8351a949b85f1cce21468f2ac733fd5a27cab60a36024ecb3495370ff539373fd0624e54ae5672b1464b91f1f0935b8835387d4bc4c4dd261f53e1729ba7c973a89ba3c7314e2ebfc3c9822eae51a24ca5859cf447d666e5d0eb9ba8d4b01798ff12b41996598cb9797424dd646a166b080c7ccb85a8de31d)
(k 9 13 0x949d642ca179a94659362569b79ac501041d3c4dcde3225a839591326d2b0a3a28973a9351474546c66020b18ccdc4b88323d1b2b12e5593746c7c26e933fe3255c05d628a0e68d9acdc42d0628d1b0703ac4d0f4d8a74dc83758256758ca0d762568308d91a9c75cdd56ff7490940463c4c46c8d0f1561632b47e1280bac286cb7f89ba350714e658cb55bfe461433ad4e4da2665bfe1ee9085cac4ae02b390850e1659c05461378daccff42dd2f152c7413626d42b12165588b4252d4bae5d618e58ca44a9422c67a0ff132c65b350951829712ac73493e1168716d14cda9758a6c1f56222d7218257a0e0e27698a551363c2df625eb91f69194674accb716e5cc2c2ce42519d31d7889bca45dc3d1942c858ff9a9355289ba5cab8e9134dd1912f23233033fd62eb0997f890a961627c63c2c7f93e31e16999a8af3a4578fe4da17130599fc9b89857748c721e16a59484bc644fd36ff2130b2a66389721e4610ebb2ac4ba6c4392e639cdff350cb226993f90e4783fa1d364252f2958bed5b15))))
(br 121
(br 122
(br 88
(k 8 14 0x29a94c24438fd3b96e4a4c72d88f1314a28dd7371093bc9b669fa12b8bc2446c4e5a971415988b89b94a42eb12e7596741819174de12475317faac8da428e899cdd2112e75d06062423ae835f47626b523a166a9166b708b5394655bbe0616f2d24e5865b2911a285462857653967218987729ca113a55acc55cc5fa2dc7eaac595fa9716e14e972adfa1fb655351a570bb3b8ab6b94f5f84c8c5464a4f5379084c9f459a749bb366219b2109b5aa46285672511b31d421de53c6cc73c8599369d136cd246fd1664794e5d55cc43b917478b729536494fd59cb6b21d68d3344dcef66cc459bf44d96689cb42dcef9196725a087794f2314eeb0ab7794e4dcc41fd3a4b87f26d56b38ec3c3b9ae6384b6b2a0c861e27e2e4c7ac8ff31e83210b34cca62618f2119a9ea5a7ed64294b393d34938b9baca612fb)
(br 82
(k 8 14 0x21e7d9573d19489a4244c5d28e52b518e43d17558a3a690916b1394cb4549212e5137798a44c62c25f62e4c713b358790f28d219691312d4a50e51a6c43aa56a7b12d6397228c9385d32acdf61ec9b08b53b14c70bab350826d4eb91de24a891b5369d534538fb5991351ca56b2f202062cdcc72ea86124846097262c25f62744e9733d16677cb45c93a96cd61e9f12d808b78483b94e99b1cc59a8c72dd131233ed0a871560b695a0cab5b97420e068488331626a394a343fd565a8b326259a9e1e16646c3c50cb33f91aab1662349390ad4ba17262a9c96a5c116b72ea3429d66b58984e88d89c8c31e272d05d8092d4fc9d89ad5471d)
(k 9 13 0xcd284244a9152b966aac6b9668b9427d866ace1e236879ecb913e9d059c3e821fab94fb35562d481a27411464e8b50b981d047b66aae5281079878b93fc598eb51a056a14660a5c46c4dbfcfa3fd1228d02b55b93d28c286c11aca34489326cf228d02b555c745c9764b9d62ec4ba4675c3e821729727290c8ceb8e91b11f485729714e48466c257323095154cd5cbac8f8a3425174b83366f03758b933647290cd486063347597425ddf2d246fd87880a5b4d12da6974fd8bd042a2b50a714ed73cd2dfe146b57593914f2191c755621289a5c20e06336122ec62a2e27231424049fc846391755cb5122e445c4c87a264fd2d8fa6c6b4b903117213f489cb6474116a22f2d4dd4609b7fad67e44c89d04b2aab2191c756e8d10f53887a74ab6090f3ec7dcb4fd24644dd68d5d8808fb8992f44e1e9d5990f22687b0445d1e44cfb7faec3ed0f4eacc4f489bf4909468d3366e06d5092f3d3348095b90a35feb719a2dd018f8953361e1669d11e4b56e8d3362eaba087d8bb8bbfc33420e468d5b96703096a5d6e08b2865b233ed7612e93bec4bcb56713948485feb7044d527ea756611f44e5aa31ad6e970eb6296e2357612d1b59c3c242b746aae3a99)))
(br 126
(br 88
(k 8 14 0x8f6393e2154e91a2c1727fcc54e7b26c5c89f668b74dacc989661238c91198b1c4cacd0afb2122557231df69f8fb28a4ab8c8b9c6254eebb116b7113334bea307b2868b5ca9e468d0c71363ea476589923464aacc5fe24b2305b8c9f626c739b89591d36124c448d8e48ecb2566a842cd3a0d7234689b3fc95a3e08b59d166e988919c43fe3a91cdeaacd3a89896691ab4ac871a2c879189b07b2ea3c24e2eb3a0b364a10e3dc2491bfc849233394d48d16b94aaac43d194dc5666eb78e92338cc7516261ee9b1ce124ad37137137f88fa474512384d559a18f1314588b344adee29b1923e35a3450e33652224ae135591ae444531465163d92335bfd0a10e3ece7092aa103114688b9574d8cae52a97)
(k 9 16 0x9199ab924e4d8f16b97245d0f66acc3fcd72ec3da16b94a8fb2844fa16b9093c953eb366aac35c75598c7146972cd5a628719670f66824c9b25e267504d902b3224f2c50b326e1ecd5b848c9734ab425d2356a8c1949ba027559898a024dd01aa9d55226e2ab379fa464de6275568810974099572cd55c746692a598cd1194c50e7b99a53b140f28c9ed2ab9172b3418cd2cc1a52ab94b82a50a62a0c166755486942a5d6e08b26c4dacceaa91669d1de335f64c466cad376b8ff5d919091dbc8cccd3e85a045d5ca5557111c65d871a567dcd572246bb44866b8cd712ab94b895bfd092228ca128eb5c48e1238dfebb0ef4acd712e91cf66a2475524f4d1af3d11e8f9f74508735cf645cff4252f354aae46b9237d87dd347dd1447e471d11d47d2e3ed1f91cd572cd5583dc4da5e32ff0d2246a14886ba2c4cd72266bb34438ff3e9ae5159a224a290a9711fa2853cf6ab235cc4405c9ae474589891d149fa475566c756e8d1133ed0e23a89a5dae4fd9a1139aa3a9721689a3b31066cacfb419172356842d117db34254cd8892b4c63ad75589f92e91c4ca110a66b5c8794589cc42ac41a5d9a3347d0fb5512389a3f4546c4451847e4745899231573166c756e44c87a228e8fb12af189cc4719f610ec711b171f650a2e27235d898c4d170b717d110f31d98c3cfb0bb2dca78988388879335138ec8d8a5144b68a879e31d1e243e823ec791f6a2d04f189838cf30f2acf18ea44889373c6268ea6c9a88bd054245d5645d1d78b5d6699))
(br 102
(br 136
(k 9 16 0x9f0a322e266ba3eb70b35492b47c2148f9968ab35b9131af2b095a3c95a6d4ab12cc52ade5a9705ccc5c626d6e1364bac4a51c69f59c3c5184a9ec3da958e5c8478d74da956228a7b0c596994b159bec959f692a6e26e8f529254dc4d91ea551832aa49b1fc9b8f68f598938ada064a95acc8d8eb1ed2a25d235c92d80893a46b99292b46c9b9bb5d3e1acd7296858a525e568314a39a6d6eb52624c447a621375f5b52759cdc26c8f2ce831f11afb1624e859cdd1f3ed5247c63bed1a65a29310fb4dc41d0552b31411e4ea46ae66a2564dc45cb5ae4b536b71160cb2d3f8654b4f62032d8eacd4a49c9bc753d12759cb425c9b6b89b5994d4d446cb446cf51f2b1354f4b387a46234972cc46a6c93a3e831f04fd1b3daf89e9ee6a85bed6a4d44d682692043ae6a26e91c7c9fbee8a8d1ae8f90b7d90b40849d1f2b1634ba4675c7c21c979fbec3d93f46e7a4ae5ad746ad408d1ee572d6b83daa451e6e1ac57a7a350b7db1d2a24e8f1669d04fd6aa09b51e0e28f22c7b59aa435cb34f88323cb3548a0c7c20c7b5ab5d2a6912311e32d05721ed2a47c8f0b79fb5cb35aa0428e6b9ec9f9b53624e7911e4988f5499566b11ae5b847ad63a21cd731cf61370f1af2d85a964aab)
(k 8 13 0xb924a0d3374963ab312e46adc42e4a106389724a86b9ecb392a044187b25d728d9a85ccac598136e3569d48daacdc2cd3b258eaac4acef28485bed8e21695559133bc2ae567fa0d6e10f4dc9f1ecfea114d8e90649cb71ec5ba4f1d92aac6287b9abed66a51f63ed4a26e89a965a09b718ca2354b373be3a2cc878b30da9b9ba46a10d7137473d838cdd2708f4759a46ab92ac43ad6a1034511b45e72b55588fa5d6e01564a81598b335dd628c40a5d6eb50b7206822a4b7234eb3291f16f2b49ca68eb2cd6556cdcea504568714091b3f2868f84d91b3f9b9674fdaeeb5aaae3a2ca469552363a4ac9fa571d96aac9ca7a27d0b1ae7b9289bc963ab527a1de6291b1b18f21a6bed4b01))
(br 98
(k 8 13 0x1ecb323259c048085db06128d06b936b59790951c747b843a754e609662ec893051a1ee60bfc3fc7bc6cf64753d60b5d6b1120218291a34899fe85bc65208da7e9b1fe7d9e89f26e5ab50c72254635c48dae7338c9fbfe7a8d888b33050f0a39184ad5d43e269b60a3428d1226d82b58eadc3048ec8d1a21cff35df61672d80a648993d2268387894ab456cd427e6f3d4b54226a872cc96832ab66a12448ab652a37d81cd6e29c53c4d165182754f3d87a344b4c74a90e0f63bd134dccb2d51bee222748d0c78988b2352f1cc9d31d472d8088ba3f0108fa8e164e4ad89cb48992f87c95e2a5)
(br 90
(k 9 17 0x1450eb40cd4858b389a941f49b08d3eade264ad1375841cacef256898a3779f48f21677bec3d93eb35287d2569b0fa23e769f0254d2efacaac27c9b224d2468a326cfab71063bcbe0f68f9d883106ab5ba95af1104bd3b0f528b324eeb10b4e90b13f3daca96022749b23e598b34fbac4d96e4f85d27a9f9b499a4f590f21ed2b2d55b5c5493693a1635c59c9d4142cba1d68f1d6d724eb30f629dd659a753eb90b1a38b19f9ee0f658cfc47bde9a2cc7ba9cb117247a7c9a9ee7a23c47b5cb396885c7cb34ea96232508fa8e16175fe2cca32469fade262cea74943fceb5396f2b167372567791b6b8d755846aad1b5b875a9c46b5c59d2b538b39b9de4cd3f6ba7c26cfa1ccff1aeab46adcf33d15646e7a2cca727c3fcbeab09b8d88329dfeb795c846b8939239fb5e4a48dde1aeab2de3e4ec4793f6baac9b9ba8c4dd1e27f374d925137376b851a945289d4ba6dde0f28dd352311b95bad4eb11364b94e2ccd71d6a75284dcdc9fbfd1b5bc4e22204a5a36d726cab06ba7cea1724daac4d9ae9f46b044b84b9ac479e51a25d3611a479744d91a7905d4451a40a8dae11ab926c3c8f62345d4448135b5d3e146d71823aa6d6f3f11a35e96519270ba4bd02175ff4314b53cac468f25188d2065ed74fbac5b88326d822acb31ae5bcb49e87daccdc1567f5994f4b2e9371666bd2c6ba6eeb25a1be6f3f51a96031d)
(k 8 14 0xab21625b0b558c75090b8089f78a9414a4dacd422cd56b11662ccf21d52e2cc975b91928c4dd662ce4a790aacde4275559230d78ca566b28ceb256719aec1468b323424d66ab1559b9de166aac8cca975889f24cb7182599d65bc642ccd6243371827596735494f23ad46ab80835bfc7f9011d713a2a645d8d727cab6386bc841b67e9192f135b9d5e231c26d6ea322289ac4588c75496e38e1238c15f45a9d62518a35bc451b2318e2ea263bc719df1118e5ba35630f09b9fd0b29e562dc44b1dde4ac63bbc35e5b012e891bbcc70e344832d553135d06b751aac35d8e4cd2b2866b895a867f59c064206b97516c703b975521045d3facc4193635cb30ca46a9c20e7f0b45ade2622c9d31cb722e9387f9ba3eb323e2de270b51bc54b1d))))))
(br 127
(br 85
(br 102
(k 9 15 0xe9088a95d2446823d51946c0c4760274bac122b731c639b67e2dd4a0e9858d6b731e472b1414652b0b14662b378182c527192034375a3c12152ba4f522b198188ed0c58c64485354696219d42f514a106b53f4f513e41cd51a234a58eba64611da1c048e820d439fa06b546849d6c9ad0d631975a9c9d846506c740e5626e95c4447c754a24e5044c92329a1bd62a474235432b1fa9394e27c6721e86f511a4748ea358ee991b2c295158588ca13354745891af591b5c29e3a485114749a96393c567a23afd1354b94b1195893c4446a7b1745450e4f1d8089acac5a9117591d2662a52cf61e050a9dfb2b0a54762b3d9188ba43013f425ca59ac244d5ae52c44aa92e2354a3a64675c742871d389552844a51d4d6c684d0cfe284d77ec566e16b1d13a3ad2b1129aaa884a7ed79a874d054d475355aa341c66a13b47bae2211e757eac632e322a1fd192424cc2c8da691b1eb2146442d5e4c841a658e1d447b5c9f916ad58c5682464106c7246d73d92e2bc8352c24134959c87b2870b18e57d054a106c74c87511e49b5c479264592ead58c566a162b523646a3263d15150c7233473a93338e1e958b5266b916a956b93f1ae63ccd2b41cd622fb)
(k 9 14 0x10126b3d075959c66bc8475ac4538790e39b9233ad0675308759567a0a763c8ceb0e39bb051ae91ae29c9b2344ad0620ca7918af4e53f26f0971adc38e7a46b2dd2a5222a58234ce2ecace325671b5e4258ad45364e0bafb908255c6b9282b79e86b8aa8796bd35f62aae38ec844fdf68eac43ecd20ba798e836a1c5d528fb475633d5a8e33eca0a16a50792d5199a93e1c66596e691965b8fe45a96823c40b7a7941a19a5c6798ecf4659ae24e9903aae53da7aab1d7186942c63a64a08c722e16a57dc844d94e12e4594c9b90922d2a31d967324df6b156c544f4e9a085ccc47192e20ca791ba63a25c3aa3a38e6b310e343c8c91c556235ce927a74b2c1d53510f2365ac53a2473d1239a891cd67a1732358cac29e469e87558c648b90991a3227e91d563a48e6ae9469312566388acf527588a2c651b4122e8a91729c9eb8c2c4c246ba6473514d4fc9f885ae69a8f0a3c0d3333cc6567192b6bc452afd03d93b351271aefd5d93b414c83da76520e95acf47491b9e89acf6427b2462e52a40445a0715197179e9430b732e7b17748fb21e959af3d90d054a2d445465c8e82fd065c3d1b98a469d5888ba37010a791cd47496235c46daf238bca47d89ac6eb61f653a2d1b91c851a35c52d1b2b26214a60ba686cb2626ba9e9585a94b3d2c465ba6871b12b236425884790653ad44694e33b2e7b031966b93552d212c4e953c8e3af5))
(br 88
(k 9 15 0x839d7451d7351d69719603ca9cf665cf5c70f04add68f65ad4528e34b9d649a7afb1194b94a7d825e3291b8c5695e65926fb9ac2448d1a4b88ca5ceb6687488b25dc70f5296b1d1434d94e6593927c4993ecb668a125d5a15a66c660e26c4d9f53d13f4d843849a1e7ebb27c4fabcfa21e7ab51134589aa328b6588f07d8c8de8b1163ace6875d8d74d93f22c84916cb49ab413556b1d1621c8b23d9635d26cd7dc5445536215c645429e7626ceb316590338c5dc1c29d9632c41d1641d0e6b5dc8d1a22683b8c839178ab2c7190398a0e40e2ab2c649a9138ac3c2ddc629c3ea7c45abc46aca38d139aa1d962264ab8c4595ecb17d772350853937030b74292a0d617e329badceae34bbf45aa3a87822a8eb5d6a475154c61e9b8192914e5062a1369d2666248d1b0f24698833a6d3141d239488f26e1e24e3ab56592947495a66476274126689c3c508a12f8fd2360e23596255af235d90f46c8793e6b92341d762ecd749c84638cb3a9ae48d075dca44a4fa66c55f6f5)
(br 91
(k 8 13 0x4547896b1d35c8ca6e2d4ad4762611b196b87ac3c3f4f546a9c232fd3d51ad71196691d234997e84cc3dea8345c0c1433c54ae98e92b7e8959ea3f4f574c3c235fa3dd8b191154851b3dc8d7aa3ab58191115b1509ec54da24d0146895ad4f12568d94bd4233453d51a88bf43163221ec53c86b4b91a1064688325ceaad1164ba95e24cc88982934a56b1d89a6c629fa234b518a7e9213a5ea83958c524695bf4216468e890c8d1af55391523ab53148ca56fd0b595841a649ea3646f56b82655b150a19e92148d1a94bd4455234191a88bf423291ab4c5418419d5e230422c834cc8d1a2349326d6b1d89aec28442c41aee46ad8a826537150a0cf62a424978ec8c50a2235cbb4684da363b196291510aa091a1d28d8ec8c4b98a27e752151b197e815a932e86ba031352c548597628aaaa827545e02485134dc756ae3)
(k 9 13 0x2427a8b5304c58abec8e8b58ab8c8e9153d61e7d91543c88a428abecf16292146c90a7b154756a9b0f521e1e3ade21d31d285821ea7491d89a6c8e9133362ae304751b01669d2eb5a82052e469e29b08321e1e039c7686e9919e2eb62a9c41de22d4455e2c5758cd4544a58a42e2aa123a2270b8aad5c62270b3d420c49907112230154821d071585b344f6128a8f64052626a889d43362a88866d552b90d3442dd32910b93a1d06c57dabc44d3626c15b15475371378891c841fe6a252a0ab617132424d626f526a2831585b3490a2a4a90115b153d6269b7db1c3d4ad08bba63a7aa361e0af9ac244a5c64da17155084d612ad216af09356a4e15f2144ccd85c546089d4a55246bd5f62bc3ed064d53d47c448ba229ec049e8fb668839a88f21e164dc54878891ee859e89d22a909b5361ef214691b4569a2bc26e56672068394bd424c8f2e89b26ea5a4e2629c932028f66c756acb))))
(br 91
(br 133
(k 9 15 0x5a98a56c4c2ad4a234bf23614b3135d56b588bbc4456a2ace352c04468e315b1352bc4888b125226d57115a8a12c55a3a5112c59a3a4a11c6b5096a1cad779d2ab52c944b54a15e4d94b3f5a9d210f2fd233ad548797f252b4878a35fb14558ab44ad420e1e26d6a4c55510743121a08a1a24426868396a8c918a1a2e1ee955a95de0899d29b369d428d1229a8d29a3a8d2894dad4107437784b662e304ccb66220c77a1bbc4d8ef1f5188b898a0d32a31329b8988308b147211524886f45cfd56ef14645d0622d371374a95e31d10f4d894932cd5f887a6c5a94a836b9c62844b626990992c5422e61e3a556ad2621371b588930ea9b2ae3ab5020e82e35a874a6e1e10e41d0c4b5438ea8c287558eba556a50798784dc6d6a204a30a394a657ecd7791d22648b1444d3644e3a05f20e62e33bd134cab41471da1847662e971874c749684ca8ce98ecc5de0ea28d331d89a95e31518a0a363973130b944d1ae3918d71258a92b639729b87846a6d7e23e74c745495a47d22888d74ad1f4cb3441a0219a832e45cc7c6ba3f01aaa355605f26e624c626990e922b1356c75e2fd)
(k 8 13 0x25cab136899aeb50b54d8975291ac508aa0e6e08d55cde1e26dae2948d11541a645aa6e56cd4041c71d4b81b6833d4b448d4674c75560830da41a6e628988da6dae1371b2ae3b035a895b8c28dae1468d52c0d8aef2268d889a074546c29452cb52e46b8d8a0b99fc05030516b7234b97eb366bdc2a4ea2c4549d6462fc2a4cb458988aa6c83132bf8191f0b33aaa4995589b0d74cacc6b972335328312b2669d90695c650f5ca5c399032c572bf428d74ac778cd9592b6bc0c09b80cfc359164da5e8b1311f55896a3b1347c89cad2ee31723e8e311d7191d559771fa2855ae6ab2346889a5c4dafc12d3ec4ccd4b8d75fa658afd))
(k 9 14 0xd726289851cf6ab6bbeceb15643d3a27cd77b8af1c66d136499132bc81b5cf624ca5a1e8f087b5cea9b52a75d256c9435dee0d743a94528549d50f126d73dcd5f632c87bbc294af9abee12cd10f6694a24cab5a82adde89ad5d6295d31d1075a8d72fd3111e5f9af1944c5a97f0775863a4626c8b879093acd72471d55ab421d8e28cc791a1ecd1265191e45cd78d86d47556b57784fe5236a1c83a4eaf156d70cb1729f8381853e7d439ae1428b63a945593e116b909b5c9566d12965a950e146b98381b652bb6b8ab28c4c46d4394b2d42429a6d84a268b63ab421c9b5c856a1c49b5d56264a30871bd5a8b63b35f7150cb27cbb4a90913ecd13a71abc7189d31d968718e51865aed0e8d918bb26c264a198b8c4d8e34fb2e1e2ecc7246cb2125ca1415f532e5965d836c251363a544f8e32e50e38cc72f84f8ea87172c73dcd40f2875c889a2d8f157d87b24c262874d9269d12622b1343b1c4d844d2343a5576b95f865cc4474e221d972323e31c8fa1d279185527448cbead1967598cd49388f9ed238489b49cc711f3d8da8798a544d61e638cd4743dcd44dd068e938c71358499a8791c9422e624755a26d2b15afb66c5556fd)))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [104] [134] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15

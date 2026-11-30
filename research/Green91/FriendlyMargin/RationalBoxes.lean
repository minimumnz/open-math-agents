import Mathlib

namespace FriendlyGaussian
structure Box where
  lo : ℚ
  hi : ℚ
  deriving Repr
namespace Box
def Holds (s : Box) (x : ℝ) := (s.lo:ℝ)≤x ∧ x≤(s.hi:ℝ)
def point (q : ℚ) : Box := ⟨q,q⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def recip (a : Box) : Box := ⟨1/a.hi,1/a.lo⟩
def div (a b : Box) : Box := a.mul b.recip

theorem holds_point (q : ℚ) : (point q).Holds (q:ℝ) := ⟨le_rfl,le_rfl⟩
theorem Holds.add {a b x y} (h : Holds a x) (k : Holds b y) : (a.add b).Holds (x+y) := by
  unfold Holds Box.add; push_cast; exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩
theorem Holds.sub {a b x y} (h : Holds a x) (k : Holds b y) : (a.sub b).Holds (x-y) := by
  unfold Holds Box.sub; push_cast; exact ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩

private theorem upper {a b c d x y U : ℝ} (h : a≤x ∧ x≤b) (k : c≤y ∧ y≤d)
    (ac : a*c≤U) (ad : a*d≤U) (bc : b*c≤U) (bd : b*d≤U) : x*y≤U := by
  have one {u : ℝ} (uc : u*c≤U) (ud : u*d≤U) : u*y≤U := by
    rcases le_total 0 u with p|p
    · exact (mul_le_mul_of_nonneg_left k.2 p).trans ud
    · exact (mul_le_mul_of_nonpos_left k.1 p).trans uc
  rcases le_total 0 y with p|p
  · exact (mul_le_mul_of_nonneg_right h.2 p).trans (one bc bd)
  · exact (mul_le_mul_of_nonpos_right h.1 p).trans (one ac ad)

theorem Holds.mul {a b x y} (h : Holds a x) (k : Holds b y) : (a.mul b).Holds (x*y) := by
  unfold Holds Box.mul; push_cast
  constructor
  · suffices e : (-x)*y ≤ -min (min ((a.lo:ℝ)*b.lo) (a.lo*b.hi)) (min ((a.hi:ℝ)*b.lo) (a.hi*b.hi)) by
      linarith
    apply upper ⟨neg_le_neg h.2,neg_le_neg h.1⟩ k <;> simp [neg_mul]
  · apply upper h k <;> grind

theorem Holds.recip {a x} (h : Holds a x) (pos : 0<a.lo) : a.recip.Holds (1/x) := by
  have p : 0<(a.lo:ℝ) := by exact_mod_cast pos
  unfold Holds Box.recip; push_cast
  exact ⟨one_div_le_one_div_of_le (p.trans_le h.1) h.2,one_div_le_one_div_of_le p h.1⟩

theorem Holds.div {a b x y} (h : Holds a x) (k : Holds b y) (pos : 0<b.lo) :
    (a.div b).Holds (x/y) := by simpa [Box.div,div_eq_mul_inv] using h.mul (k.recip pos)

theorem Holds.widen {a b x} (h : Holds a x) (lo : b.lo≤a.lo) (hi : a.hi≤b.hi) : Holds b x :=
  ⟨(by exact_mod_cast lo : (b.lo:ℝ)≤a.lo).trans h.1,h.2.trans (by exact_mod_cast hi)⟩
end Box
end FriendlyGaussian

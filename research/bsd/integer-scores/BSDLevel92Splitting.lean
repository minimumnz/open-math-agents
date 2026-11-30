import BSDDiscriminant23Counts
import BSDLevel92CubicReciprocity

/-! Reduction for 92b1 to the splitting criterion in Serre, On a Theorem of Jordan, §5.3. -/
namespace BSDLevel92Splitting
open BSDDiscriminant23Forms BSDLevel92Theta BSDBinaryTheta BSDOddThetaCoefficients
open BSDRankZeroIsogenyClass
private abbrev E := short (-1) 1
private instance : (short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
  norm_num [short,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

def HasRoot (p : ℕ) [NeZero p] : Prop := ∃ x : ZMod p, x^3-x-1=0

theorem theta_value (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) (sq : IsSquare (-23:ZMod p)) :
    (Represents V p ∧ BSDLevel92CubicReciprocity.theta p=2) ∨
    (¬Represents V p ∧ BSDLevel92CubicReciprocity.theta p= -1) := by
  obtain ⟨v,a,b⟩ | ⟨nv,a,b⟩ := BSDDiscriminant23Counts.counts p h2 h23 sq
  · exact Or.inl ⟨v,by norm_num [BSDLevel92CubicReciprocity.theta,r,a,b]⟩
  · exact Or.inr ⟨nv,by norm_num [BSDLevel92CubicReciprocity.theta,r,a,b]⟩

theorem trace_odd_iff (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) :
    Odd (E.LFunction p) ↔ ¬HasRoot p := by
  have good : (BSDShortCubicIntegers.delta (-1) 1:ZMod p)≠0 := by
    norm_num [BSDShortCubicIntegers.delta]; intro e
    exact h23 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp ((ZMod.natCast_eq_zero_iff 23 p).mp e))
  have h := BSDLevel92PrimeParity.elliptic_trace_odd (-1) 1 p h2 good
  simp only [Int.cast_neg,Int.cast_one] at h
  refine h.trans ?_
  simp only [neg_one_mul,HasRoot,not_exists]
  constructor <;> intro h x eq
  · exact h (-x) (by linear_combination -eq)
  · exact h (-x) (by linear_combination -eq)

theorem weakBSD (splitting : ∀ (p : ℕ) [Fact p.Prime], 16<p → p≠23 → IsSquare (-23:ZMod p) →
    (HasRoot p ↔ Represents V p)) : WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  apply BSDLevel92ParityComparison.weakBSD
  intro p prime big h23 sq
  let : Fact p.Prime := ⟨prime⟩
  have h2 : p≠2 := by omega
  rw [BSDLevel92CubicReciprocity.theta_parity p prime h2]
  obtain ⟨v,h⟩ | ⟨nv,h⟩ := theta_value p h2 h23 sq
  · have even : ¬Odd (E.LFunction p) := fun ho ↦ (trace_odd_iff p h2 h23).mp ho ((splitting p big h23 sq).mpr v)
    rw [h,show ((2:ℤ):ZMod 2)=0 by decide,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (2:ℤ)∣E.LFunction p
    rw [Int.odd_iff] at even
    omega
  · have odd := (trace_odd_iff p h2 h23).mpr fun e ↦ nv ((splitting p big h23 sq).mp e)
    obtain ⟨k,hk⟩ := odd
    change _=((E.LFunction p:ℤ):ZMod 2)
    rw [h,hk]; push_cast; rw [show (2:ZMod 2)=0 by decide]; simp only [zero_mul,zero_add]; decide

end BSDLevel92Splitting

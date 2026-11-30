import BSDLevel92ParityComparison

/-! The classical prime-root formula for X³−X−1 and the two binary theta
series of discriminant −23 suffices for weak BSD of y²=x³−x+1.
See J.-P. Serre, "On a Theorem of Jordan", §5.3. The root formula is the explicit arithmetic input below. -/
namespace BSDLevel92CubicReciprocity
open BSDOddThetaCoefficients BSDLevel92Theta BSDBinaryTheta BSDRankZeroIsogenyClass
noncomputable section
private abbrev E := short (-1) 1
private instance : (short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
  norm_num [short,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

def roots (p : ℕ) [NeZero p] : ℤ := ∑ x : ZMod p, if x^3-x-1=0 then 1 else 0

def theta (n : ℕ) : ℤ := (r V n-r U n)/2

theorem theta_parity (p : ℕ) (hp : p.Prime) (h2 : p≠2) :
    (coefficient p:ZMod 2)=(theta p:ZMod 2) := by
  have eu : 2∣r U p := by unfold r; exact_mod_cast BSDBinaryRepParity.rep_even U (by norm_num [Reduced,U]) hp.pos
  have ev : 2∣r V p := by unfold r; exact_mod_cast BSDBinaryRepParity.rep_even V (by norm_num [Reduced,V]) hp.pos
  have half : r V p/2-r U p/2=theta p := by unfold theta; omega
  rw [residue,←half,Int.cast_sub]
  simp only [oddHalf,if_pos (Nat.odd_iff.mp (hp.odd_of_ne_two h2))]

theorem trace_parity (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) :
    (E.LFunction p:ZMod 2)=(roots p:ZMod 2)-1 := by
  have good : (BSDShortCubicIntegers.delta (-1) 1:ZMod p)≠0 := by
    norm_num [BSDShortCubicIntegers.delta]; intro e
    exact h23 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp ((ZMod.natCast_eq_zero_iff 23 p).mp e))
  have tr := (BSDShortTwistCoefficients.prime_data (-1) 1 p h2 good).1
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul] at tr
  have char (a : ZMod p) : (quadraticChar (ZMod p) a:ZMod 2)=
      1-(if a=0 then (1:ZMod 2) else 0) := by
    by_cases z : a=0
    · simp [z]
    · by_cases sq : IsSquare a
      · rw [quadraticChar_one_iff_isSquare z |>.mpr sq]; simp [z]
      · rw [quadraticChar_neg_one_iff_not_isSquare |>.mpr sq]; simp [z]
  let b := fun x : ZMod p ↦ if x^3-x-1=0 then (1:ZMod 2) else 0
  have convert (x : ZMod p) : (quadraticChar (ZMod p) ((-x)^3 + -(-x)+1):ZMod 2)=1-b x := by
    rw [char]
    have e : (-x)^3 + -(-x)+1= -(x^3-x-1) := by ring
    rw [e]; simp only [neg_eq_zero,b]
  rw [show E.LFunction p=_ from tr,Int.cast_neg,Int.cast_sum,
    ←Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x : ZMod p ↦ (quadraticChar (ZMod p) (x^3 + -x+1):ZMod 2))]
  change -(∑ x : ZMod p, (quadraticChar (ZMod p) ((-x)^3 + -(-x)+1):ZMod 2))=_
  simp_rw [convert]; rw [Finset.sum_sub_distrib]
  have one : (p:ZMod 2)=1 := by
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two h2
    rw [hk]; push_cast; rw [show (2:ZMod 2)=0 by decide]; ring
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,one,neg_sub]
  congr 1
  unfold roots b
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl

/-- Only the split good primes above the already verified cutoff are needed. -/
theorem weakBSD (root_formula : ∀ (p : ℕ) [Fact p.Prime], 16<p → p≠23 → IsSquare (-23:ZMod p) →
    roots p=1+theta p) : WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  apply BSDLevel92ParityComparison.weakBSD
  intro p hp big away sq
  let : Fact p.Prime := ⟨hp⟩
  rw [theta_parity p hp (by omega),trace_parity p (by omega) away,root_formula p big away sq]
  push_cast; ring

end
end BSDLevel92CubicReciprocity

import BSDTunnellParity
import Mathlib.NumberTheory.SumTwoSquares

/-! Binary forms of norm pq for two distinct primes congruent to 3 modulo 8. -/

namespace BSDPrimePairBinary
open BSDTunnellParity

private theorem odd_coords {p a b : ℕ} (h : a^2+2*b^2=p) (h8 : p%8=3) :
    a%2=1 ∧ b%2=1 := by
  have ht : ∀ a b : ZMod 8, a^2+2*b^2=3 → a.val%2=1 ∧ b.val%2=1 := by decide +kernel
  have he : (a:ZMod 8)^2+2*(b:ZMod 8)^2=3 := by
    calc
      _ = (p:ZMod 8) := by exact_mod_cast (congrArg (fun n : ℕ ↦ (n:ZMod 8)) h)
      _ = 3 := ?_
    exact (ZMod.natCast_eq_natCast_iff' p 3 8).mpr (by simpa using h8)
  have H := ht a b he
  simp only [ZMod.val_natCast] at H
  omega

private theorem divide_norm {p : ℕ} (hp : p.Prime) {a b x y q : ℤ}
    (ha : a^2+2*b^2=(p:ℤ)) (hx : x^2+2*y^2=(p:ℤ)*q) (han : (a:ZMod p)≠0) :
    ∃ B u v : ℤ, (B=b ∨ B= -b) ∧ u^2+2*v^2=q ∧ x=a*u-2*B*v ∧ y=a*v+B*u := by
  have : Fact p.Prime := ⟨hp⟩
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have ha' := congrArg (fun z : ℤ ↦ (z:ZMod p)) ha
  have hx' := congrArg (fun z : ℤ ↦ (z:ZMod p)) hx
  push_cast at ha' hx'
  simp at ha' hx'
  have hf : ((a:ZMod p)*y-(b:ZMod p)*x)*((a:ZMod p)*y+(b:ZMod p)*x)=0 := by
    linear_combination (y:ZMod p)^2*ha'-(b:ZMod p)^2*hx'
  have chooseB : ∃ B : ℤ, (B=b ∨ B= -b) ∧ (a:ZMod p)*y-(B:ZMod p)*x=0 := by
    rcases mul_eq_zero.mp hf with h|h
    · exact ⟨b,Or.inl rfl,h⟩
    · refine ⟨-b,Or.inr rfl,?_⟩; push_cast; linear_combination h
  obtain ⟨B,hB,h1⟩ := chooseB
  have hBn : a^2+2*B^2=(p:ℤ) := by rcases hB with rfl|rfl <;> simpa using ha
  have hBn' := congrArg (fun z : ℤ ↦ (z:ZMod p)) hBn
  push_cast at hBn'; simp at hBn'
  have h2 : (a:ZMod p)*x+2*(B:ZMod p)*y=0 := by
    have hz : (a:ZMod p)*((a:ZMod p)*x+2*(B:ZMod p)*y)=0 := by
      linear_combination (x:ZMod p)*hBn'+2*(B:ZMod p)*h1
    exact (mul_eq_zero.mp hz).resolve_left han
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (show ((a*x+2*B*y:ℤ):ZMod p)=0 by push_cast; exact h2)
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (show ((a*y-B*x:ℤ):ZMod p)=0 by push_cast; exact h1)
  have Hx : x=a*u-2*B*v := by
    apply mul_left_cancel₀ (a:=(p:ℤ)) hpz.ne'
    linear_combination a*hu-2*B*hv-x*hBn
  have Hy : y=a*v+B*u := by
    apply mul_left_cancel₀ (a:=(p:ℤ)) hpz.ne'
    linear_combination a*hv+B*hu-y*hBn
  refine ⟨B,u,v,hB,?_,Hx,Hy⟩
  apply mul_left_cancel₀ (a:=(p:ℤ)) hpz.ne'
  rw [Hx,Hy] at hx
  linear_combination hx-(u^2+2*v^2)*hBn

private def plusRep (a b c d : ℕ) : ℕ × ℕ :=
  (((a:ℤ)*c-2*b*d).natAbs, a*d+b*c)
private def minusRep (a b c d : ℕ) : ℕ × ℕ :=
  (a*c+2*b*d, ((a:ℤ)*d-b*c).natAbs)

theorem classify {p q a b c d x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p%8=3) (hq8 : q%8=3) (ha : a^2+2*b^2=p) (hc : c^2+2*d^2=q) :
    x^2+2*y^2=p*q ↔ (x,y)=plusRep a b c d ∨ (x,y)=minusRep a b c d := by
  have hpsum := odd_coords ha hp8
  have hqsum := odd_coords hc hq8
  have hap : a<p := by
    have ha2 := Nat.le_self_pow (by decide : 2≠0) a
    have hb2 := Nat.le_self_pow (by decide : 2≠0) b
    omega
  have han : ((a:ℤ):ZMod p)≠0 := by
    intro hz
    rw [Int.cast_natCast] at hz
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<a) hap) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have HA : (a:ℤ)^2+2*(b:ℤ)^2=p := by exact_mod_cast ha
  have HC : (c:ℤ)^2+2*(d:ℤ)^2=q := by exact_mod_cast hc
  have Hplus : (plusRep a b c d).1^2+2*(plusRep a b c d).2^2=p*q := by
    unfold plusRep; zify; simp only [sq_abs]
    rw [← HA,← HC]; ring
  have Hminus : (minusRep a b c d).1^2+2*(minusRep a b c d).2^2=p*q := by
    unfold minusRep; zify; simp only [sq_abs]
    rw [← HA,← HC]; ring
  constructor
  · intro H
    obtain ⟨B,u,v,hB,huv,_,hy⟩ := divide_norm hp HA (show (x:ℤ)^2+2*(y:ℤ)^2=(p:ℤ)*q by exact_mod_cast H) han
    have hnorm : u.natAbs^2+2*v.natAbs^2=q := by
      exact_mod_cast (show (u.natAbs:ℤ)^2+2*(v.natAbs:ℤ)^2=q by simpa using huv)
    obtain ⟨hu,hv⟩ := binary_unique hq hq8 hnorm hc
    have hu' : u=(c:ℤ) ∨ u= -(c:ℤ) := Int.natAbs_eq_natAbs_iff.mp (by simpa using hu)
    have hv' : v=(d:ℤ) ∨ v= -(d:ℤ) := Int.natAbs_eq_natAbs_iff.mp (by simpa using hv)
    have hys : (y:ℤ)^2=((a:ℤ)*d+b*c)^2 ∨ (y:ℤ)^2=((a:ℤ)*d-b*c)^2 := by
      rw [hy]
      rcases hB with rfl|rfl <;> rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl <;>
        first | (left; ring1) | (right; ring1)
    have eq_if (r : ℕ × ℕ) (h : r.1^2+2*r.2^2=p*q) (hy : y^2=r.2^2) : (x,y)=r := by
      obtain rfl : y=r.2 := (Nat.pow_left_inj (by decide : 2≠0)).mp hy
      have hx : x^2=r.1^2 := by omega
      exact Prod.ext ((Nat.pow_left_inj (by decide : 2≠0)).mp hx) rfl
    rcases hys with h|h
    · left; apply eq_if _ Hplus; exact_mod_cast h
    · right; apply eq_if _ Hminus
      change y^2=((a:ℤ)*d-b*c).natAbs^2
      exact_mod_cast (show (y:ℤ)^2=(((a:ℤ)*d-b*c).natAbs:ℤ)^2 by simpa using h)
  · rintro (h|h)
    · simpa [← h] using Hplus
    · simpa [← h] using Hminus


/-- Exactly one binary representation has second coordinate divisible by four. The other
second coordinate is two modulo four. Both coordinates here are nonnegative. -/
theorem binary_classes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p%8=3) (hq8 : q%8=3) :
    ∃ s t : ℕ × ℕ, s.2%4=0 ∧ t.2%4=2 ∧
      ∀ x y : ℕ, x^2+2*y^2=p*q ↔ (x,y)=s ∨ (x,y)=t := by
  obtain ⟨a,b,ha⟩ := exists_binary hp hp8
  obtain ⟨c,d,hc⟩ := exists_binary hq hq8
  have h1 := odd_coords ha hp8
  have h2 := odd_coords hc hq8
  have hu : (a*d)%2=1 := by rw [Nat.mul_mod,h1.1,h2.2]
  have hv : (b*c)%2=1 := by rw [Nat.mul_mod,h1.2,h2.1]
  have he : ((plusRep a b c d).2%4=0 ∧ (minusRep a b c d).2%4=2) ∨
      ((plusRep a b c d).2%4=2 ∧ (minusRep a b c d).2%4=0) := by
    simp only [plusRep,minusRep]
    have hcast : (a:ℤ)*d-b*c = ((a*d:ℕ):ℤ)-((b*c:ℕ):ℤ) := by push_cast; rfl
    rw [hcast]
    omega
  have ht (x y : ℕ) := classify (x:=x) (y:=y) hp hq hp8 hq8 ha hc
  rcases he with he|he
  · exact ⟨_,_,he.1,he.2,ht⟩
  · exact ⟨_,_,he.2,he.1,fun x y ↦ (ht x y).trans or_comm⟩

abbrev Axis (d n : ℕ) := {v : ℕ × ℕ // v.1^2+2*(d*v.2)^2=n}

private theorem mem_binary (n : ℕ) (v : ℕ × ℕ) :
    v ∈ binaryFiber n ↔ v.1^2+2*v.2^2=n := by
  simp only [binaryFiber,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  refine ⟨And.right,fun h ↦ ⟨⟨?_,?_⟩,h⟩⟩ <;>
    nlinarith only [h,Nat.le_self_pow (by decide : 2≠0) v.1,Nat.le_self_pow (by decide : 2≠0) v.2]

private def scaled (d n : ℕ) (hd : 0<d) : Axis d n ≃ ↥((binaryFiber n).filter (fun r ↦ d ∣ r.2)) where
  toFun v := ⟨(v.1.1,d*v.1.2),Finset.mem_filter.mpr ⟨(mem_binary _ _).mpr v.2,dvd_mul_right _ _⟩⟩
  invFun v := ⟨(v.1.1,v.1.2/d),by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp v.2
    change v.1.1^2 + 2*(d*(v.1.2/d))^2=n
    rw [Nat.mul_div_cancel' h2]
    exact (mem_binary _ _).mp h1⟩
  left_inv v := by apply Subtype.ext; apply Prod.ext <;> simp [Nat.mul_div_cancel_left _ hd]
  right_inv v := by apply Subtype.ext; exact Prod.ext rfl (Nat.mul_div_cancel' (Finset.mem_filter.mp v.2).2)

instance finiteAxis (d n : ℕ) [NeZero d] : Finite (Axis d n) :=
  Finite.of_equiv _ (scaled d n (Nat.pos_of_ne_zero (NeZero.ne d))).symm

theorem axis_counts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp8 : p%8=3) (hq8 : q%8=3) :
    Nat.card (Axis 2 (p*q)) = 2 ∧ Nat.card (Axis 4 (p*q)) = 1 := by
  obtain ⟨s,t,hs,ht,h⟩ := binary_classes hp hq hp8 hq8
  have hst : s≠t := by rintro rfl; omega
  have hF : binaryFiber (p*q)={s,t} := by
    ext r
    simpa only [mem_binary,Finset.mem_insert,Finset.mem_singleton,Prod.mk.eta] using h r.1 r.2
  have h2s : 2∣s.2 := by omega
  have h2t : 2∣t.2 := by omega
  have h4s : 4∣s.2 := by omega
  have h4t : ¬4∣t.2 := by omega
  constructor <;> rw [Nat.card_congr (scaled _ _ (by decide)),Nat.card_eq_fintype_card,Fintype.card_coe,hF] <;>
    simp [Finset.filter_insert,Finset.filter_singleton,h2s,h2t,h4s,h4t,hst]

theorem no_squares {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hp8 : p%8=3)
    (x y : ℕ) : x^2+y^2≠p*q := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have hfac : p ∈ (p*q).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have e := Nat.eq_sq_add_sq_iff.mp ⟨x,y,h.symm⟩ p hfac (by omega)
  have hnd := (Nat.dvd_prime hq).not.mpr (not_or.mpr ⟨hp.ne_one,hne⟩)
  rw [padicValNat.mul hp.ne_zero hq.ne_zero,padicValNat.self hp.one_lt,padicValNat.eq_zero_of_not_dvd hnd] at e
  norm_num at e

end BSDPrimePairBinary

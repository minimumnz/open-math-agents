import BSDOddPairQuadrant

/-! Hecke marginals and the one-prime imaginary period for odd twists. -/
namespace BSDOddPairHecke
open BSDCuspEvaluator BSDReflectedCusps BSDJacobiPeriods BSDFivePairQuadrant OMACM8
open BSDOddPairQuadrant

def mass {p q : ℕ} [NeZero p] [NeZero q] (u : ZMod p → ℤ) (v : ZMod q → ℤ) : ℤ :=
  ∑ x, ∑ y, u x * v y * imPair x y

theorem mass_symm {p q : ℕ} [NeZero p] [NeZero q] (u : ZMod p → ℤ) (v : ZMod q → ℤ) : mass u v=mass v u := by
  unfold mass; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  simp only [imPair,add_comm (pt x) (pt y)]; ring

theorem mass_linear {p q : ℕ} [NeZero p] [NeZero q] (u w : ZMod p → ℤ) (v t : ZMod q → ℤ) (a b : ℤ) :
    mass (fun x ↦ u x-a*w x) (fun y ↦ v y-b*t y) =
      mass u v-a*mass w v-b*mass u t+a*b*mass w t := by
  simp only [mass,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

theorem mass_cell {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {r : ZMod p} (hr : r≠0) :
    mass (fun x : ZMod p ↦ principal x-χ p r*χ p x)
         (fun y : ZMod q ↦ principal y-χ q (1:ZMod q)*χ q y) =
      4*∑ x : Cell r, ∑ y : Cell (1:ZMod q), imPair x.val y.val := by
  classical
  rw [mass]
  simp only [← indicator hr,← indicator (one_ne_zero : (1:ZMod q)≠0)]
  let f (x : ZMod p) (y : ZMod q) := if χ p (r*x) = -1 then
    if χ q ((1:ZMod q)*y) = -1 then imPair x y else 0 else 0
  have h (x : ZMod p) (y : ZMod q) :
      (2*(if χ p (r*x)= -1 then (1:ℤ) else 0))*
      (2*(if χ q ((1:ZMod q)*y)= -1 then (1:ℤ) else 0))*imPair x y = 4*f x y := by
    dsimp [f]; split_ifs <;> ring
  simp only [h,← Finset.mul_sum]
  congr 1
  have sub {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (g : α → ℤ) :
      (∑ x, if P x then g x else 0)=∑ x : {x // P x}, g x.val := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (s:=Finset.univ.filter P) (p:=P) (by simp) g)
  change (∑ x : ZMod p, ∑ y : ZMod q, if χ p (r*x)= -1 then
    if χ q ((1:ZMod q)*y)= -1 then imPair x y else 0 else 0) = _
  simp only [← Finset.ite_sum_zero]
  rw [sub (fun x : ZMod p ↦ χ p (r*x)= -1)
    (fun x ↦ ∑ y : ZMod q, if χ q ((1:ZMod q)*y)= -1 then imPair x y else 0)]
  apply Finset.sum_congr rfl; intro x _
  exact sub _ _

private theorem im_distribution {q : ℕ} [Fact q.Prime] (hq : q≠2) (r : ℚ) :
    (∑ y : ZMod q, imAt (r+pt y))=cmTw q*imAt ((q:ℚ)*r)-imAt ((q:ℚ)^2*r) := by
  apply Int.cast_injective (α:=ℝ)
  push_cast; simp only [im_correct]
  have H := congrArg Complex.im (BSDSplitHecke.distribution hq r)
  simpa only [Complex.im_sum,Complex.sub_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
    zero_mul,add_zero,pt] using H

private theorem scaled {p : ℕ} [ip : Fact p.Prime] (m : ℤ) (x : ZMod p) :
    imAt ((m:ℚ)*pt x)=imAt (pt ((m:ZMod p)*x)) := by
  have h := BSDHeckeCusps.congr_num ip.out.ne_zero (m*x.val) (((m:ZMod p)*x).val:ℤ) (by simp) 0
  apply Int.cast_injective (α:=ℝ); simp only [im_correct]
  apply congrArg Complex.im
  rw [zero_add,zero_add] at h
  convert h using 2 <;> unfold pt <;> push_cast <;> ring

theorem row {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hq : q≠2) (x : ZMod p) :
    (∑ y : ZMod q, principal y*imPair x y)=
      cmTw q*imAt (pt ((q:ZMod p)*x))-imAt (pt ((q:ZMod p)*((q:ZMod p)*x)))-imAt (pt x) := by
  rw [BSDFivePairHecke.sum_principal]
  change (∑ y : ZMod q, imAt (pt x+pt y))-imAt (pt x+pt (0:ZMod q))=_
  rw [im_distribution hq]
  have h₁ := scaled (q:ℤ) x
  have h₂ := scaled ((q:ℤ)^2) x
  push_cast at h₁ h₂
  rw [h₁,h₂,pow_two,mul_assoc]
  simp [pt]

theorem marginal {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hq : q≠2) (w : ZMod p → ℤ) {e : ℤ} (he : e^2=1)
    (hw : ∀ x, w ((q:ZMod p)*x)=e*w x) :
    mass w (@principal q _) = (cmTw q*e-2)*(∑ x, w x*imAt (pt x)) := by
  have h (x : ZMod p) :
      (∑ y : ZMod q, w x*principal y*imPair x y)=w x*∑ y : ZMod q, principal y*imPair x y := by
    simp [Finset.mul_sum,mul_assoc]
  have tw := BSDFivePairHecke.twist_permute w (fun x ↦ imAt (pt x)) (ZMod.prime_ne_zero p q hne) he hw
  have tw₂ := BSDFivePairHecke.twist_permute w (fun x ↦ imAt (pt ((q:ZMod p)*x))) (ZMod.prime_ne_zero p q hne) he hw
  rw [tw] at tw₂
  simp only [mass,h,row hq,mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ x : ZMod p, w x*(cmTw q*imAt (pt ((q:ZMod p)*x))))=
    cmTw q*(∑ x, w x*imAt (pt ((q:ZMod p)*x))) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring,tw,tw₂]
  linear_combination -(∑ x, w x*imAt (pt x))*he

theorem single_even {p : ℕ} [ip : Fact p.Prime] (w : ZMod p → ℤ) (hw : ∀ x, w (-x)=w x) :
    (∑ x, w x*imAt (pt x))=0 := by
  have hn (x : ZMod p) : imAt (pt (-x))= -imAt (pt x) := by
    have H := scaled (-1) x
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul] at H
    rw [← H,imAt,← evaluate_neg]; rfl
  have H := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x ↦ w x*imAt (pt x))
  simp only [Equiv.neg_apply,hw,hn,mul_neg,Finset.sum_neg_distrib] at H
  omega

theorem single_three {q : ℕ} [iq : Fact q.Prime] (hq : q%8=3) :
    (∑ y : ZMod q, χ q y*imAt (pt y))%8=4 := by
  have hsum : integerSum true q 0 = ∑ y : ZMod q, χ q y*imAt (pt y) := by
    unfold integerSum
    rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ jacobiSym (a:ℤ) q * coord true (evaluate (0+(a:ℚ)/q))) q,
      ← OMABL.leadB_sum_range_zmod]
    apply Finset.sum_congr rfl; intro a ha
    rw [BSDFivePairFamily.character]
    simp [coord,imAt,pt,Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
  rw [← hsum,half_imaginary (by omega)]
  have H : halfInteger q 0 Zsqrtd.im ≡ ∑ _j ∈ Finset.range (q/2), (2:ℤ) [ZMOD 4] := by
    apply Int.ModEq.sum; intro j hj
    have hj' := Finset.mem_range.mp hj
    have hjq : ¬q∣j+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hc := (iq.out.coprime_iff_not_dvd.mpr hjq).symm
    have hv := im_mod_four (a:=((j+1:ℕ):ℤ)) (n:=(q:ℤ)) (by omega) (by omega) hc.isCoprime
    have hz : ((j+1:ℕ):ZMod q)≠0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
    have hs := quadraticChar_dichotomy hz
    change (jacobiSym (j+1:ℕ) q * (evaluate (0+((j+1:ℕ):ℚ)/q)).im)%4=2%4
    rw [zero_add,BSDFivePairFamily.character]
    change (χ q ((j+1:ℕ):ZMod q) * imAt (((j+1:ℕ):ℚ)/q))%4=_
    simp only [Int.cast_natCast] at hv
    rcases hs with h|h <;> change χ q _=_ at h <;> rw [h] <;> omega
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
  change _%4=_%4 at H; omega

end BSDOddPairHecke

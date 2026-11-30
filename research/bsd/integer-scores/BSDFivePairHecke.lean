import BSDFivePairQuadrant

/-! The one-prime Hecke marginals of the two-prime translated character sum. -/
namespace BSDFivePairHecke
open BSDCuspEvaluator BSDReflectedCusps BSDJacobiPeriods BSDFivePairQuadrant OMACM8
open BSDEvenPrimeFamily

def mass {p q : ℕ} [NeZero p] [NeZero q] (u : ZMod p → ℤ) (v : ZMod q → ℤ) : ℤ :=
  ∑ x, ∑ y, u x * v y * pair x y

theorem mass_symm {p q : ℕ} [NeZero p] [NeZero q] (u : ZMod p → ℤ) (v : ZMod q → ℤ) : mass u v=mass v u := by
  unfold mass; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  simp only [pair,add_right_comm (1/8) (pt x) (pt y)]; ring

theorem mass_linear {p q : ℕ} [NeZero p] [NeZero q] (u w : ZMod p → ℤ) (v t : ZMod q → ℤ) (a b : ℤ) :
    mass (fun x ↦ u x-a*w x) (fun y ↦ v y-b*t y) =
      mass u v-a*mass w v-b*mass u t+a*b*mass w t := by
  simp only [mass,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

theorem mass_cell {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p≠q) :
    mass (fun x : ZMod p ↦ principal x-χ p q*χ p x)
         (fun y : ZMod q ↦ principal y-χ q p*χ q y) =
      4*∑ x : Cell (q:ZMod p), ∑ y : Cell (p:ZMod q), pair x.val y.val := by
  classical
  rw [mass]
  simp only [← indicator (ZMod.prime_ne_zero p q hne),← indicator (ZMod.prime_ne_zero q p hne.symm)]
  let f (x : ZMod p) (y : ZMod q) := if χ p ((q:ZMod p)*x) = -1 then
    if χ q ((p:ZMod q)*y) = -1 then pair x y else 0 else 0
  have h (x : ZMod p) (y : ZMod q) :
      (2*(if χ p ((q:ZMod p)*x)= -1 then (1:ℤ) else 0))*
      (2*(if χ q ((p:ZMod q)*y)= -1 then (1:ℤ) else 0))*pair x y = 4*f x y := by
    dsimp [f]; split_ifs <;> ring
  simp only [h,← Finset.mul_sum]
  congr 1
  have sub {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (g : α → ℤ) :
      (∑ x, if P x then g x else 0)=∑ x : {x // P x}, g x.val := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (s:=Finset.univ.filter P) (p:=P) (by simp) g)
  change (∑ x : ZMod p, ∑ y : ZMod q, if χ p ((q:ZMod p)*x)= -1 then
    if χ q ((p:ZMod q)*y)= -1 then pair x y else 0 else 0) = _
  simp only [← Finset.ite_sum_zero]
  rw [sub (fun x : ZMod p ↦ χ p ((q:ZMod p)*x)= -1)
    (fun x ↦ ∑ y : ZMod q, if χ q ((p:ZMod q)*y)= -1 then pair x y else 0)]
  apply Finset.sum_congr rfl; intro x _
  exact sub _ _

theorem sum_principal {p : ℕ} [Fact p.Prime] (f : ZMod p → ℤ) :
    ∑ x, principal x*f x=(∑ x, f x)-f 0 := by
  have h (x : ZMod p) : principal x*f x=f x-(if x=0 then f 0 else 0) := by
    by_cases hx : x=0 <;> simp [principal,hx]
  simp [h,Finset.sum_sub_distrib]

private theorem real_correct (r : ℚ) : (rawAt r:ℝ)=(value r).re := by
  rw [← correct,← GaussianInt.intCast_re]; rfl

private theorem real_distribution {q : ℕ} [Fact q.Prime] (hq : q%4=1) (r : ℚ) :
    (∑ y : ZMod q, rawAt (r+pt y))=cmTw q*rawAt ((q:ℚ)*r)-rawAt ((q:ℚ)^2*r) := by
  apply Int.cast_injective (α:=ℝ)
  push_cast; simp only [real_correct]
  have H := congrArg Complex.re (BSDSplitHecke.distribution (p:=q) (by omega) r)
  simpa only [Complex.re_sum,Complex.sub_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    zero_mul,sub_zero,pt] using H

private theorem raw_period (r : ℚ) (k : ℤ) : rawAt (r+(k:ℚ))=rawAt r :=
  congrArg Zsqrtd.re (evaluate_period r k)

private theorem raw_half (r : ℚ) : rawAt (r+1/2)= -rawAt r := by
  have H : r+1/2=(r+1/4)+1/4 := by ring
  rw [rawAt,H,evaluate_quarter,evaluate_quarter]; simp [J,rawAt]

private theorem scaled {p : ℕ} [ip : Fact p.Prime] (m : ℕ) (x : ZMod p) (r : ℚ) :
    rawAt (r+(m:ℚ)*pt x)=rawAt (r+pt ((m:ZMod p)*x)) := by
  have h := BSDHeckeCusps.congr_num ip.out.ne_zero ((m:ℤ)*x.val) (((m:ZMod p)*x).val:ℤ) (by simp) r
  apply Int.cast_injective (α:=ℝ); simp only [real_correct]
  apply congrArg Complex.re
  convert h using 2 <;> unfold pt <;> push_cast <;> ring

private theorem reduce_shift (m : ℕ) (r : ℚ) :
    rawAt ((m:ℚ)*(1/8+r))=rawAt (((m%8:ℕ):ℚ)/8+m*r) := by
  have he : (m:ℚ)=((m%8:ℕ):ℚ)+8*((m/8:ℕ):ℚ) := by
    exact_mod_cast (show m=m%8+8*(m/8) by omega)
  rw [show (m:ℚ)*(1/8+r)=(((m%8:ℕ):ℚ)/8+m*r)+(((m/8:ℕ):ℤ):ℚ) by
    simp only [Int.cast_natCast]; linear_combination he/8,raw_period]

noncomputable def translatedTrace (q : ℕ) : ℤ := if q%8=5 then -cmTw q else cmTw q

theorem row {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hq : q%4=1) (x : ZMod p) :
    (∑ y : ZMod q, principal y*pair x y)=
      translatedTrace q*raw p ((q:ZMod p)*x)-raw p ((q:ZMod p)*((q:ZMod p)*x))-raw p x := by
  rw [sum_principal]
  change (∑ y : ZMod q, rawAt ((1/8+pt x)+pt y))-rawAt (1/8+pt x+pt (0:ZMod q))=_
  rw [real_distribution hq,reduce_shift,← Nat.cast_pow,reduce_shift]
  have hs : q^2%8=1 := by
    rw [Nat.pow_mod]; rcases (show q%8=1 ∨ q%8=5 by omega) with h|h <;> rw [h]
  rw [hs,Nat.cast_one]
  have h₁ : cmTw q*rawAt (((q%8:ℕ):ℚ)/8+(q:ℚ)*pt x) = translatedTrace q*raw p ((q:ZMod p)*x) := by
    unfold translatedTrace
    split <;> rename_i h
    · rw [h,show ((5:ℕ):ℚ)/8+(q:ℚ)*pt x=(1/8+(q:ℚ)*pt x)+1/2 by ring,raw_half,scaled]
      simp only [rawAt,raw,pt,mul_neg,neg_mul]
    · rw [show q%8=1 by omega,Nat.cast_one,scaled]; rfl
  rw [h₁,scaled]
  simp only [pow_two,Nat.cast_mul,mul_assoc,pt,ZMod.val_zero,Nat.cast_zero,zero_div,add_zero,rawAt,raw]

private theorem twist_permute {p : ℕ} [Fact p.Prime] (w f : ZMod p → ℤ) {c : ZMod p} (hc : c≠0)
    {e : ℤ} (he : e^2=1) (h : ∀ x, w (c*x)=e*w x) :
    (∑ x, w x * f (c*x))=e*∑ x, w x*f x := by
  have H := Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun x ↦ w x*f x)
  calc
    _ = e*∑ x, w (c*x)*f (c*x) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [h]; linear_combination -(w x*f (c*x))*he
    _ = _ := congrArg (e*·) H

theorem marginal_general {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hq : q%4=1) (w : ZMod p → ℤ) {e : ℤ} (he : e^2=1)
    (hw : ∀ x, w ((q:ZMod p)*x)=e*w x) :
    mass w (@principal q _) = (translatedTrace q*e-2)*(∑ x, w x*raw p x) := by
  have h (x : ZMod p) :
      (∑ y : ZMod q, w x*principal y*pair x y)=w x*∑ y : ZMod q, principal y*pair x y := by
    simp [Finset.mul_sum,mul_assoc]
  have tw := twist_permute w (raw p) (ZMod.prime_ne_zero p q hne) he hw
  have tw₂ := twist_permute w (fun x ↦ raw p ((q:ZMod p)*x)) (ZMod.prime_ne_zero p q hne) he hw
  rw [tw] at tw₂
  simp only [mass,h,row hq,mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ x : ZMod p, w x*(translatedTrace q*raw p ((q:ZMod p)*x)))=
    translatedTrace q*(∑ x, w x*raw p ((q:ZMod p)*x)) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring,tw,tw₂]
  linear_combination -(∑ x, w x*raw p x)*he

theorem marginal {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hq : q%8=5) (w : ZMod p → ℤ) {e : ℤ} (he : e^2=1)
    (hw : ∀ x, w ((q:ZMod p)*x)=e*w x) :
    mass w (@principal q _) = (-cmTw q*e-2)*(∑ x, w x*raw p x) := by
  simpa only [translatedTrace,if_pos hq] using marginal_general hne (by omega) w he hw

end BSDFivePairHecke

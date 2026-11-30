import BSDInertPrimeDescent

/-! A residue test at primes dividing both coefficients of a quartic. -/
namespace BSDRamifiedQuartics
open BSDQuarticDescent BSDRankSampling BSDCongruentDescent BSDInertPrimeDescent

/-- Clearing one common prime reduces a primitive quartic to a zero on
one of two fourth-power charts over the residue field. -/
theorem residue {p : ℕ} (hp : p.Prime) (a b : ℤ) {u v w : ℤ}
    (hc : u.natAbs.Coprime v.natAbs)
    (hw : w^2=(p:ℤ)*(a*u^4+b*v^4)) :
    ∃ x : ZMod p, (a:ZMod p)+b*x^4=0 ∨ (b:ZMod p)+a*x^4=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hwp : (p:ℤ)∣w := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow ⟨_,hw⟩
  obtain ⟨k,hk⟩ := hwp
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have he : (p:ℤ)*k^2=a*u^4+b*v^4 := by
    apply mul_left_cancel₀ hp0
    rw [hk] at hw; linear_combination hw
  have he' := congrArg (Int.cast : ℤ → ZMod p) he
  push_cast at he'
  simp only [ZMod.natCast_self,zero_mul] at he'
  have chart {c d x y : ZMod p} (hx : x≠0) (h : 0=c*x^4+d*y^4) :
      c+d*(y/x)^4=0 := by field_simp; linear_combination -h
  by_cases hu : (u:ZMod p)=0
  · have hdu := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu)
    have hv : (v:ZMod p)≠0 := by
      intro hz
      have hdv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hz)
      exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (by simpa using hdu) (by simpa using hdv))
    exact ⟨u/v,Or.inr (chart hv (by rwa [add_comm]))⟩
  · exact ⟨v/u,Or.inl (chart hu he')⟩

def Pass (p : ℕ) (a b : ℤ) : Prop :=
  ∃ x : ZMod p, (a:ZMod p)+b*x^4=0 ∨ (b:ZMod p)+a*x^4=0

instance (p : ℕ) [NeZero p] (a b : ℤ) : Decidable (Pass p a b) := by unfold Pass; infer_instance

theorem dual_test {p a b : ℕ} (hp : p.Prime) (h : PrimitiveQuartic (p*a) (p*b)) :
    Pass p (a:ℤ) b := by
  obtain ⟨u,v,w,hc,hw⟩ := h
  apply residue hp _ _ (u:=(u:ℤ)) (v:=(v:ℤ)) (w:=(w:ℤ)) (by simpa using hc)
  exact_mod_cast (show w^2=p*(a*u^4+b*v^4) by linear_combination hw)

theorem primal_test {N p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : (p:ℤ)^2*a*b= -(N:ℤ)^2)
    {x y t : ℚ} (hx : x≠0) (he : y^2=x^3-(N:ℚ)^2*x) (ht : x=(p:ℚ)*a*t^2) :
    Pass p a b := by
  let d : ℚ := (p:ℚ)*a
  have hd : d≠0 := fun hz ↦ hx (by change x=d*t^2 at ht; simp [ht,hz])
  have ht0 : t≠0 := fun hz ↦ hx (by simp [ht,hz])
  have hprod : d*((p:ℚ)*b)= -(N:ℚ)^2 := by
    dsimp [d]
    exact_mod_cast (show (p:ℤ)*a*(p*b)= -(N:ℤ)^2 by linear_combination hab)
  have hz : (y/(d*t))^2=d*t^4+(p:ℚ)*b := by
    change x=d*t^2 at ht
    rw [ht] at he
    field_simp [hd,ht0]
    linear_combination he - d*t^2*hprod
  have key : ((y/(d*t))*(t.den:ℚ)^2)^2 =
      (((p:ℤ)*(a*t.num^4+b*(t.den:ℤ)^4):ℤ):ℚ) := by
    push_cast; rw [←Rat.mul_den_eq_num t]; dsimp [d] at hz; linear_combination (t.den:ℚ)^4*hz
  obtain ⟨w,hw⟩ := OMACM8.cm8R8_rat_eq_int_of_sq_eq_int key
  rw [hw] at key
  apply residue hp _ _ (u:=t.num) (v:=(t.den:ℤ)) (w:=w) (by simpa using t.reduced)
  exact_mod_cast key

def signedDivisors (N : ℕ) : Finset ℤ :=
  (N.divisors.image (fun x : ℕ ↦ (x:ℤ))) ∪ (N.divisors.image (fun x : ℕ ↦ -(x:ℤ)))

theorem signed_mem {N : ℕ} (hN : N≠0) {d : ℤ} (hd : d∣(N:ℤ)) : d∈signedDivisors N := by
  have hm := Nat.mem_divisors.mpr ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hd,hN⟩
  rcases le_or_gt 0 d with h|h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d.natAbs,hm,by simp [abs_of_nonneg h]⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d.natAbs,hm,by simp [abs_of_neg h]⟩)

theorem signed_card (N : ℕ) : (signedDivisors N).card ≤ 2*N.divisors.card := by
  unfold signedDivisors
  have H := (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le (s:=N.divisors)
    (f:=fun x : ℕ ↦ (x:ℤ))) (Finset.card_image_le (s:=N.divisors) (f:=fun x : ℕ ↦ -(x:ℤ))))
  simpa [two_mul] using H

end BSDRamifiedQuartics

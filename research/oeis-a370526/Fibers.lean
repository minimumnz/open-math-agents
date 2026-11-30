import Projective

namespace ThreeFree.Curves
open Polynomial

/-- Ordered parameter and unit multiplier, satisfying a fixed output congruence. -/
def RegularFiber (P Q : ℤ[X]) (s h : ℕ) (x y : ℤ) :=
  {w : Fin (3^(s+h)) × Fin (3^(s+h)) //
    (¬ (3:ℤ)^h ∣ (wronskian P Q).eval (w.1.val : ℤ)) ∧
    (¬ (3:ℤ) ∣ (w.2.val : ℤ)) ∧
    (3:ℤ)^(s+h) ∣ (w.2.val : ℤ)*P.eval (w.1.val : ℤ)-x ∧
    (3:ℤ)^(s+h) ∣ (w.2.val : ℤ)*Q.eval (w.1.val : ℤ)-y}

private def highDigits (s h : ℕ) (v : Fin (3^(s+h))) : Fin (3^h) :=
  ⟨v.val/3^s, by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^s)).mpr
    simpa [pow_add,mul_comm] using v.isLt⟩

private theorem digits_determine {s h : ℕ} (a b : Fin (3^(s+h)))
    (same : (3:ℤ)^s ∣ (b.val:ℤ)-a.val)
    (hi : highDigits s h a = highDigits s h b) : a = b := by
  have he : Nat.ModEq (3^s) a.val b.val :=
    Nat.modEq_iff_dvd.mpr (by simpa using same)
  change a.val % 3^s = b.val % 3^s at he
  have hd := congrArg Fin.val hi
  change a.val / 3^s = b.val / 3^s at hd
  apply Fin.ext
  calc
    a.val = a.val % 3^s + 3^s*(a.val / 3^s) := (Nat.mod_add_div ..).symm
    _ = b.val % 3^s + 3^s*(b.val / 3^s) := by rw [he,hd]
    _ = b.val := Nat.mod_add_div ..

private def code {P Q s h x y} (z : RegularFiber P Q s h x y) :
    Fin (3^h) × Fin (3^h) × Fin (3^h) :=
  (⟨z.val.1.val % 3^h,Nat.mod_lt _ (by positivity)⟩,
    highDigits s h z.val.1, highDigits s h z.val.2)

private theorem code_injective (P Q : ℤ[X]) (s h : ℕ) (x y : ℤ) :
    Function.Injective (@code P Q s h x y) := by
  rintro ⟨⟨n,u⟩,hn,hu,hx,hy⟩ ⟨⟨m,v⟩,hm,hv,hX,hY⟩ he
  obtain ⟨hlo,hnHi,huHi⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  have low : Nat.ModEq (3^h) n.val m.val := congrArg Fin.val hlo
  have hn' : (3:ℤ)^h ∣ (m.val:ℤ)-n.val := by simpa using low.dvd
  have eqx := dvd_sub hx hX
  have eqy := dvd_sub hy hY
  rw [sub_sub_sub_cancel_right] at eqx eqy
  have wedge := output_wedge _ _ _ _ _ _ _ hu eqx eqy
  have nm := digits_determine n m (parameter_congruence P Q _ _ s h hn hn' wedge) hnHi
  subst m
  rw [←sub_mul] at eqx eqy
  have uv := scale_congruence P Q _ _ _ s h hn eqx eqy
  have eq := digits_determine v u uv huHi.symm
  subst u
  rfl

/-- Uniform cardinality bound for every regular fiber, independent of s. -/
theorem regular_fiber_bound (P Q : ℤ[X]) (s h : ℕ) (x y : ℤ) :
    Nat.card (RegularFiber P Q s h x y) ≤ 3^(3*h) := by
  classical
  have hc := Nat.card_le_card_of_injective _ (code_injective P Q s h x y)
  simpa [Nat.card_prod,Nat.card_fin,show 3*h = h+(h+h) by omega,pow_add] using hc

end ThreeFree.Curves

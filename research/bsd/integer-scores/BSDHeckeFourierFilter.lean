import Mathlib

/-! Filtering a convergent Fourier expansion by the p-th roots of unity. -/
namespace BSDHeckeFourierFilter
open Complex Real
open scoped BigOperators
noncomputable section
abbrev Q := Function.Periodic.qParam (1:ℝ)
variable (p : ℕ) [Fact p.Prime]

private theorem ne : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

private theorem phase (z : ℂ) (n : ℕ) (r : ZMod p) :
    Q ((z+r.val)/p)^n=Q (z/p)^n*ZMod.stdAddChar ((n:ZMod p)*r) := by
  have h : ((n:ZMod p)*r)=(((n:ℤ)*r.val:ℤ):ZMod p) := by push_cast; simp
  rw [h,ZMod.stdAddChar_coe]
  unfold Q Function.Periodic.qParam
  rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1; push_cast; ring

private theorem orthogonal (n : ℕ) : (∑ r : ZMod p, ZMod.stdAddChar ((n:ZMod p)*r))=
    if p∣n then (p:ℂ) else 0 := by
  by_cases h : (n:ZMod p)=0
  · simp [h,(ZMod.natCast_eq_zero_iff n p).mp h,ZMod.card]
  · rw [if_neg (mt (ZMod.natCast_eq_zero_iff n p).mpr h)]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

private theorem qpow (z : ℂ) : Q (z/p)^p=Q z := by
  unfold Q Function.Periodic.qParam; rw [←Complex.exp_nat_mul]; congr 1; field_simp [ne p]

theorem average {z : ℂ} (c : ℕ → ℂ) (v : ZMod p → ℂ)
    (hv : ∀ r, HasSum (fun n : ℕ ↦ c n*Q ((z+r.val)/p)^n) (v r)) :
    HasSum (fun j : ℕ ↦ c (p*j)*Q z^j) (∑ r : ZMod p, (p:ℂ)⁻¹*v r) := by
  have all := hasSum_sum (s:=Finset.univ) (fun (r : ZMod p) _ ↦ (hv r).mul_left (p:ℂ)⁻¹)
  let t := fun n : ℕ ↦ if p∣n then c n*Q z^(n/p) else 0
  have filtered : HasSum t (∑ r : ZMod p, (p:ℂ)⁻¹*v r) := by
    apply all.congr_fun; intro n; symm
    change (∑ r : ZMod p, (p:ℂ)⁻¹*(c n*Q ((z+r.val)/p)^n))=_
    simp_rw [phase p z n]
    rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,orthogonal]
    by_cases dv : p∣n
    · obtain ⟨j,rfl⟩ := dv
      simp [t,pow_mul,qpow,(Fact.out : p.Prime).pos]; field_simp [ne p]
    · simp [t,dv]
  have inj : Function.Injective (fun j : ℕ ↦ p*j) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos e
  have h := (inj.hasSum_iff (f:=t) (by
    intro n hn
    have hd : ¬p∣n := fun ⟨k,hk⟩ ↦ hn ⟨k,hk.symm⟩
    simp [t,hd])).mpr filtered
  simpa [Function.comp_def,t,(Fact.out : p.Prime).pos] using h

theorem old {z v : ℂ} (c : ℕ → ℂ) (hv : HasSum (fun j : ℕ ↦ c j*Q ((p:ℂ)*z)^j) v) :
    HasSum (fun n : ℕ ↦ (if p∣n then (p:ℂ)*c (n/p) else 0)*Q z^n) ((p:ℂ)*v) := by
  have eq : Q ((p:ℂ)*z)=Q z^p := by
    unfold Q Function.Periodic.qParam; rw [←Complex.exp_nat_mul]; congr 1; ring
  let t := fun n : ℕ ↦ (if p∣n then (p:ℂ)*c (n/p) else 0)*Q z^n
  apply (Function.Injective.hasSum_iff (f:=t)
    (show Function.Injective (fun j : ℕ ↦ p*j) from fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h)
    (by intro n hn
        have hd : ¬p∣n := fun ⟨k,hk⟩ ↦ hn ⟨k,hk.symm⟩
        simp [t,hd])).mp
  simpa [Function.comp_def,t,(Fact.out : p.Prime).pos,eq,pow_mul,mul_assoc] using hv.mul_left (p:ℂ)

end
end BSDHeckeFourierFilter

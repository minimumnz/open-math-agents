import BSDPureCubicField

/-! The full ring of integers of ℚ(∛2) has basis 1, α, α². -/
namespace BSDPureCubicIntegers
open BSDPureCubicField NumberField
open scoped NumberField
noncomputable section

def element (a b c : ℤ) : R := a+b*root+c*root^2

@[simp] theorem coe_element (a b c : ℤ) : (element a b c:K)=elt a b c := by
  change (algebraMap R K) (a+b*root+c*root^2)=_
  simp only [map_add,map_mul,map_pow,map_intCast]; rfl

theorem norm_int (a b c : ℤ) : Algebra.norm ℤ (element a b c)=normForm a b c := by
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,coe_element,norm]; simp [normForm]

private theorem six_dvd (a b c : ℤ) (h : 216∣normForm a b c) : 6∣a ∧ 6∣b ∧ 6∣c := by
  have h₈ : ((normForm a b c:ℤ):ZMod 8)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans (by decide : (8:ℤ)∣216) h)
  have h₂₇ : ((normForm a b c:ℤ):ZMod 27)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans (by decide : (27:ℤ)∣216) h)
  have h2 : ∀ a b c : ZMod 8, normForm a b c=0 → 4*a=0 ∧ 4*b=0 ∧ 4*c=0 := by decide +kernel
  have h3 : ∀ a b c : ZMod 27, normForm a b c=0 → 9*a=0 ∧ 9*b=0 ∧ 9*c=0 := by decide +kernel
  obtain ⟨ha,hb,hc⟩ := h2 a b c (by simpa [normForm] using h₈)
  obtain ⟨ha',hb',hc'⟩ := h3 a b c (by simpa [normForm] using h₂₇)
  have both (u : ℤ) (h1 : 4*(u:ZMod 8)=0) (h2 : 9*(u:ZMod 27)=0) : 6∣u := by
    have d1 : (8:ℤ)∣4*u := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa using h1)
    have d2 : (27:ℤ)∣9*u := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa using h2)
    omega
  exact ⟨both _ ha ha',both _ hb hb',both _ hc hc'⟩

theorem coordinates (z : R) : ∃ a b c : ℤ, z=element a b c := by
  obtain ⟨a,b,c,hz⟩ := coords (z:K)
  let A : ℤ := 2*Algebra.trace ℤ R z
  let B : ℤ := Algebra.trace ℤ R (z*root^2)
  let C : ℤ := Algebra.trace ℤ R (z*root)
  have hA : (A:ℚ)=6*a := by dsimp [A]; push_cast; rw [Algebra.coe_trace_int,hz,trace]; ring
  have hB : (B:ℚ)=6*b := by
    rw [show (B:ℚ)=Algebra.trace ℚ K ((z:K)*α^2) from Algebra.coe_trace_int (z*root^2),hz,mul_α_sq,trace]; ring
  have hC : (C:ℚ)=6*c := by
    rw [show (C:ℚ)=Algebra.trace ℚ K ((z:K)*α) from Algebra.coe_trace_int (z*root),hz,mul_α,trace]; ring
  have hn := Algebra.coe_norm_int z
  rw [hz,norm] at hn
  have h : 216∣normForm A B C := by
    use Algebra.norm ℤ z
    apply Int.cast_injective (α:=ℚ)
    simp only [normForm,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,hA,hB,hC,hn]; ring
  obtain ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc⟩⟩ := six_dvd A B C h
  rw [ha,Int.cast_mul,Int.cast_ofNat] at hA
  rw [hb,Int.cast_mul,Int.cast_ofNat] at hB
  rw [hc,Int.cast_mul,Int.cast_ofNat] at hC
  refine ⟨a',b',c',Subtype.ext ?_⟩
  change (z:K)=(element a' b' c':K)
  rw [coe_element,hz,show a=(a':ℚ) by linarith,show b=(b':ℚ) by linarith,show c=(c':ℚ) by linarith]

theorem unique {a b c u v w : ℤ} (h : element a b c=element u v w) : a=u ∧ b=v ∧ c=w := by
  have he := congrArg (fun s : R ↦ (s:K)) h
  simp only [coe_element] at he
  exact_mod_cast injective he

theorem product (a b c u v w : ℤ) : element a b c*element u v w=
    element (a*u+2*(b*w+c*v)) (a*v+b*u+2*c*w) (a*w+b*v+c*u) := by
  apply Subtype.ext
  change (element a b c:K)*(element u v w:K)=(element _ _ _:K)
  rw [coe_element,coe_element,coe_element,mul_elt]; push_cast; rfl

theorem root_cube : root^3=2 := Subtype.ext (by exact cube)

end
end BSDPureCubicIntegers

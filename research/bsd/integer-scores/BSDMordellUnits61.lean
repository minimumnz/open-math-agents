import BSDMordellDescentClasses

/-! Descent on the imaginary coordinate of units of ℤ[(1+√61)/2].
The units (39 ± 5√61)/2 generate the unit classes modulo cubes. -/
namespace BSDMordellUnits61
abbrev A := ZOnePlusSqrtdOverTwo 15
def g : A := ⟨17,5⟩
def g' : A := ⟨22,-5⟩
theorem product : g*g'= -1 := by decide
def Classes (z : A) := ∃ v : A, z=v^3 ∨ z=g*v^3 ∨ z=g'*v^3
private theorem neg {z : A} (h : Classes z) : Classes (-z) := by
  obtain ⟨v,h|h|h⟩ := h
  · exact ⟨-v,Or.inl (by rw [h]; ring)⟩
  · exact ⟨-v,Or.inr (Or.inl (by rw [h]; ring))⟩
  · exact ⟨-v,Or.inr (Or.inr (by rw [h]; ring))⟩
private theorem left {z : A} (h : Classes z) : Classes (g*z) := by
  obtain ⟨v,rfl|rfl|rfl⟩ := h
  · exact ⟨v,Or.inr (Or.inl rfl)⟩
  · refine ⟨-g*v,Or.inr (Or.inr ?_)⟩
    linear_combination g^2*v^3*product
  · exact ⟨-v,Or.inl (by rw [←mul_assoc,product]; ring)⟩
private theorem right {z : A} (h : Classes z) : Classes (g'*z) := by
  obtain ⟨v,rfl|rfl|rfl⟩ := h
  · exact ⟨v,Or.inr (Or.inr rfl)⟩
  · exact ⟨-v,Or.inl (by rw [←mul_assoc,mul_comm g' g,product]; ring)⟩
  · refine ⟨-g'*v,Or.inr (Or.inl ?_)⟩
    linear_combination g'^2*v^3*product

private theorem smaller {a b : ℤ} (hb : b≠0)
    (h : a^2+a*b-15*b^2=1 ∨ a^2+a*b-15*b^2= -1) :
    (5*a+22*b).natAbs<b.natAbs ∨ (-5*a+17*b).natAbs<b.natAbs := by
  let f := 2*a+b
  have pos : (1:ℤ)≤|b| := by have := abs_pos.mpr hb; omega
  have hb2 : (1:ℤ)≤b^2 := by have := sq_pos_of_ne_zero hb; omega
  have h1 : 37*|b|<5*|f| := by
    have H : (37*|b|)^2<(5*|f|)^2 := by
      rw [mul_pow,mul_pow,sq_abs,sq_abs]
      dsimp [f]; rcases h with h|h <;> nlinarith [hb2]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp H
  have h2 : 5*|f|<41*|b| := by
    have H : (5*|f|)^2<(41*|b|)^2 := by
      rw [mul_pow,mul_pow,sq_abs,sq_abs]
      dsimp [f]; rcases h with h|h <;> nlinarith [hb2]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp H
  dsimp [f] at *
  rw [←Nat.cast_lt (α:=ℤ),←Nat.cast_lt (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs]
  rcases le_total 0 b with hB|hB <;> rcases le_total 0 (2*a+b) with hF|hF <;>
    (first | rw [abs_of_nonneg hB] at h1 h2 ⊢ | rw [abs_of_nonpos hB] at h1 h2 ⊢) <;>
    (first | rw [abs_of_nonneg hF] at h1 h2 | rw [abs_of_nonpos hF] at h1 h2) <;>
    simp only [abs_lt] <;> omega

theorem of_unit {z : A} (hu : IsUnit z) : Classes z := by
  induction H : z.im.natAbs using Nat.strong_induction_on generalizing z with
  | h n ih =>
    obtain ⟨a,b⟩ := z
    change b.natAbs=n at H
    have hnorm := ZOnePlusSqrtdOverTwo.isUnit_mk_iff.mp hu
    by_cases hb : b=0
    · subst b
      simp at hnorm
      have ha : a=1 ∨ a= -1 := by rcases hnorm with h|h <;> first | exact h | nlinarith [sq_nonneg a]
      rcases ha with rfl|rfl
      · exact ⟨1,Or.inl (by decide)⟩
      · exact ⟨-1,Or.inl (by decide)⟩
    let z : A := ⟨a,b⟩
    have hg : IsUnit g := ZOnePlusSqrtdOverTwo.isUnit_mk_iff.mpr (Or.inr (by decide))
    have hg' : IsUnit g' := ZOnePlusSqrtdOverTwo.isUnit_mk_iff.mpr (Or.inr (by decide))
    rcases smaller hb hnorm with h|h
    · have hi : (z*g).im.natAbs<n := by
        rw [←H]; convert h using 2 <;> simp [z,g,QuadraticAlgebra.im_mul] <;> ring
      have hi' := neg (right (ih _ hi (hu.mul hg) rfl))
      convert hi' using 1
      change z= -(g'*(z*g)); linear_combination z*product
    · have hi : (z*g').im.natAbs<n := by
        rw [←H]; convert h using 2 <;> simp [z,g',QuadraticAlgebra.im_mul] <;> ring
      have hi' := neg (left (ih _ hi (hu.mul hg') rfl))
      convert hi' using 1
      change z= -(g*(z*g')); linear_combination z*product

theorem unit_product (u : Aˣ) (v : A) : Classes ((u:A)*v^3) := by
  obtain ⟨s,h|h|h⟩ := of_unit u.isUnit
  · exact ⟨s*v,Or.inl (by rw [h,mul_pow])⟩
  · exact ⟨s*v,Or.inr (Or.inl (by rw [h,mul_pow,mul_assoc]))⟩
  · exact ⟨s*v,Or.inr (Or.inr (by rw [h,mul_pow,mul_assoc]))⟩

end BSDMordellUnits61

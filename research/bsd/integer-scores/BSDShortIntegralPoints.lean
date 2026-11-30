import BSDMordellCubicIdeals

/-! Primitive integral coordinates on a short Weierstrass equation over ℤ. -/
namespace BSDShortIntegralPoints

theorem powers {x y : ℚ} {a b : ℤ} (h : y^2=x^3+a*x+b) : y.den^2=x.den^3 := by
  let m := x.num
  let d := x.den
  let z := m^3+a*m*d^2+b*d^3
  have hd : d≠0 := x.den_ne_zero
  have cp : z.natAbs.Coprime d := by
    by_contra! H
    obtain ⟨p,hp,hz,hp'⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    let : Fact p.Prime := ⟨hp⟩
    have ep : (d:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hp'
    have ez : (z:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr hz)
    simp only [z,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ep,zero_pow (by decide : 2≠0),
      zero_pow (by decide : 3≠0),mul_zero,add_zero] at ez
    have em : (m:ZMod p)=0 := eq_zero_of_pow_eq_zero ez
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp em),hp'⟩) x.reduced
  let r : ℚ := ⟨z,d^3,pow_ne_zero _ hd,cp.pow_right _⟩
  have xr : x*(d:ℚ)=m := Rat.mul_den_eq_num x
  have er : y^2=r := by
    have H := Rat.mul_den_eq_num r
    change r*((d^3:ℕ):ℚ)=(z:ℚ) at H
    have nd : (d:ℚ)≠0 := by exact_mod_cast hd
    apply mul_right_cancel₀ (pow_ne_zero 3 nd)
    rw [h]; unfold z at H; push_cast at H
    rw [←xr] at H; linear_combination -H
  simpa only [Rat.den_pow] using congrArg Rat.den er

theorem primitive {x y : ℚ} {a b : ℤ} (h : y^2=x^3+a*x+b) :
    ∃ n : ℕ, 0<n ∧ x.den=n^2 ∧ y.den=n^3 ∧ x.num.natAbs.Coprime n ∧
      y.num^2=x.num^3+a*x.num*n^4+b*n^6 := by
  obtain ⟨n,hn,hx,hy,_⟩ := BSDMordellCubicIdeals.denominators_of_powers (powers h)
  have c := x.reduced
  rw [hx] at c
  have xm : x*(n:ℚ)^2=x.num := by simpa [hx] using Rat.mul_den_eq_num x
  have ym : y*(n:ℚ)^3=y.num := by simpa [hy] using Rat.mul_den_eq_num y
  refine ⟨n,hn,hx,hy,c.of_dvd_right (dvd_pow_self n (by decide : 2≠0)),?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast; rw [←xm,←ym]; linear_combination (n:ℚ)^6*h

end BSDShortIntegralPoints

import BSDMordellHalfOrder

/-! Integral three-descent on the generalized Weierstrass model of a quadratic Fermat twist. -/
namespace BSDFermatIntegralDescent
open BSDMordellHalfOrder BSDMordellCubicIdeals
noncomputable section

private theorem denominators' {x y : ℚ} {a b : ℤ} (h : y*(y+a)=x^3+b) :
    ∃ t : ℕ, 0<t ∧ x.den=t^2 ∧ y.den=t^3 ∧ y.num.natAbs.Coprime t := by
  have hden : (y+(a:ℚ)).den=y.den := Rat.add_intCast_den ..
  have hc := (y+(a:ℚ)).reduced
  rw [hden] at hc
  have hprod : (y*(y+a)).den=y.den^2 := by
    rw [Rat.mul_den,Int.natAbs_mul,hden,Nat.Coprime.gcd_eq_one,Nat.div_one,sq]
    exact (y.reduced.mul_right y.reduced).mul_left (hc.mul_right hc)
  have e := congrArg Rat.den h
  rw [hprod,Rat.add_intCast_den,Rat.den_pow] at e
  let a : ℚ := (y.den:ℚ)/x.den
  have hx : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den:ℚ)≠0 := by exact_mod_cast y.den_ne_zero
  have ee : (y.den:ℚ)^2=(x.den:ℚ)^3 := by exact_mod_cast e
  have sq : a^2=x.den := by dsimp [a]; field_simp; exact ee
  have cu : a^3=y.den := by rw [pow_succ,sq]; dsimp [a]; field_simp
  have hd := congrArg Rat.den sq
  simp only [Rat.den_pow,Rat.den_natCast] at hd
  have ha : a.den=1 := by nlinarith [a.den_pos]
  have hpos : 0<a := by dsimp [a]; positivity
  have ha' : (a.num:ℚ)=a := by simpa [ha] using (Rat.mul_den_eq_num a).symm
  have hn : 0<a.num := by exact_mod_cast (show 0<(a.num:ℚ) by rwa [ha'])
  let t := a.num.natAbs
  have ht : (t:ℚ)=a := by
    rw [←ha']
    exact_mod_cast (show (t:ℤ)=a.num by simp [t,Int.natCast_natAbs,abs_of_pos hn])
  have h2 : x.den=t^2 := by exact_mod_cast (show (x.den:ℚ)=(t:ℚ)^2 by rw [ht,sq])
  have h3 : y.den=t^3 := by exact_mod_cast (show (y.den:ℚ)=(t:ℚ)^3 by rw [ht,cu])
  have hc := y.reduced
  rw [h3] at hc
  exact ⟨t,by exact_mod_cast (show (0:ℚ)<t by rwa [ht]),h2,h3,hc.of_dvd_right (dvd_pow_self _ (by decide : 3≠0))⟩

variable (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]

def num (n t : ℤ) : S k := (n:S k)+(D k:S k)*(t:S k)^3*w k

private theorem common {n t : ℤ} (cop : IsCoprime n t) {P : Ideal (S k)} (hp : P.IsPrime)
    (ha : num k n t∈P) (hb : conj k (num k n t)∈P) : rad k∈P := by
  have hdiff : (D k:S k)*(t:S k)^3*rad k∈P := by
    convert P.sub_mem ha hb using 1
    simp only [num,map_add,map_intCast,map_mul,map_pow,conj_w,rad]; ring
  have ht : (t:S k)∉P := by
    intro h
    have H := P.mul_mem_right (w k) (P.mul_mem_left (D k:S k) (Ideal.pow_mem_of_mem P h 3 (by decide)))
    have hn : (n:S k)∈P := by simpa [num] using P.sub_mem ha H
    obtain ⟨a,b,e⟩ := cop
    have h1 : (1:S k)∈P := by
      rw [←show (a:S k)*n+b*t=1 by simpa using congrArg (Int.castRingHom (S k)) e]
      exact P.add_mem (P.mul_mem_left _ hn) (P.mul_mem_left _ h)
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  rcases hp.mem_or_mem hdiff with h|h
  · rcases hp.mem_or_mem h with h|h
    · exact hp.mem_of_pow_mem 2 ((rad_sq k).symm ▸ h)
    · exact (ht (hp.mem_of_pow_mem 3 h)).elim
  · exact h

private theorem mapped (n t : ℤ) :
    ((num k n t:S k):K k) =
      ⟨(n:ℚ)+(D k:ℚ)*(t:ℚ)^3/2,(D k:ℚ)*(t:ℚ)^3/2⟩ := by
  have hw := mapped_rad k
  have er := congrArg QuadraticAlgebra.re hw
  have ei := congrArg QuadraticAlgebra.im hw
  change (2*(w k:K k)-1).re=0 at er
  change (2*(w k:K k)-1).im=1 at ei
  simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] at er ei
  change (n:K k)+(D k:K k)*(t:K k)^3*(w k:K k)=_
  ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,pow_succ] <;>
    first | linear_combination ((D k:ℚ)*(t:ℚ)^3/2)*er | linear_combination ((D k:ℚ)*(t:ℚ)^3/2)*ei

/-- After multiplication by a field cube the Kummer element is integral and
generates an ideal whose prime exponents are all multiples of three. -/
theorem ideal_representative {x y : ℚ} (pt : y^2=x^3+16*(D k:ℚ)^3) :
    ∃ (z : S k) (I : Ideal (S k)) (r : K k), z≠0 ∧ I^3=Ideal.span {z} ∧
      (⟨y,4*(D k:ℚ)⟩ : K k)=(z:K k)*r^3 := by
  let X := x/4
  let Y := (y-4*(D k:ℚ))/8
  have hd : (D k:ℚ)=1+4*(k:ℚ) := by simp [D]
  have hp : Y*(Y+(D k:ℤ))=X^3+(k*(D k)^2:ℤ) := by
    dsimp [X,Y]; push_cast
    rw [hd] at pt ⊢
    linear_combination pt/64
  obtain ⟨t,ht,hX,hY,cop⟩ := denominators' hp
  have ex := Rat.mul_den_eq_num X
  have ey := Rat.mul_den_eq_num Y
  rw [hX] at ex; rw [hY] at ey
  push_cast at ex ey
  have eq : Y.num^2+(D k)*Y.num*(t:ℤ)^3=X.num^3+k*(D k)^2*(t:ℤ)^6 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast; push_cast at hp
    rw [←ex,←ey]
    linear_combination (t:ℚ)^6*hp
  let z := num k Y.num t
  have hn : z*conj k z=(X.num:S k)^3 := by
    have hz := congrArg (Int.castRingHom (S k)) eq
    simp at hz
    simp only [z,num,map_add,map_intCast,map_mul,map_pow,conj_w,Int.cast_natCast,map_natCast]
    linear_combination hz-(D k:S k)^2*(t:S k)^6*w_sq k
  have hd0 := (Fact.out : Squarefree (D k)).ne_zero
  have ht0 : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  have nz : z≠0 := by
    intro h
    have q := congrArg (fun z : S k ↦ (z:K k).im) h
    change (((num k Y.num t:S k):K k)).im=0 at q
    rw [mapped] at q
    change (D k:ℚ)*(t:ℚ)^3/2=0 at q
    exact (div_ne_zero (mul_ne_zero (by exact_mod_cast hd0) (pow_ne_zero _ ht0)) two_ne_zero) q
  have hcop : IsCoprime Y.num (t:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr cop
  obtain ⟨J,hJ⟩ := BSDMordellConjugateFactors.span_cube_of_fixed (conj k) nz hn
    (fun _ p a b ↦ stable_at_rad k (common k hcop p a b))
  let r : K k := ⟨2/(t:ℚ),0⟩
  refine ⟨z,J,r,nz,hJ,?_⟩
  have m := mapped k Y.num t
  change (z:K k)=_ at m
  rw [m,mul_comm _ (r^3)]
  ext <;> simp [r,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,pow_succ] <;>
    change (y-4*(D k:ℚ))/8*(t:ℚ)^3=(Y.num:ℚ) at ey <;>
    push_cast <;> field_simp at ey ⊢ <;> linarith

/-- Every Kummer class on y² = x³ + 16D³ comes from an integral unit when the
class number of Q(√D) is prime to three, for squarefree D ≡ 1 modulo four. -/
theorem unit_class (hc : Nat.Coprime 3 (NumberField.classNumber (K k))) {x y : ℚ}
    (pt : y^2=x^3+16*(D k:ℚ)^3) :
    ∃ (u : (S k)ˣ) (v : K k), (⟨y,4*(D k:ℚ)⟩ : K k) = ((u:S k):K k)*v^3 := by
  obtain ⟨z,I,r,_,hI,he⟩ := ideal_representative k pt
  obtain ⟨u,v,hv⟩ := unit_times_cube hc hI
  refine ⟨u,(v:K k)*r,?_⟩
  rw [he,hv]
  push_cast
  ring

end
end BSDFermatIntegralDescent

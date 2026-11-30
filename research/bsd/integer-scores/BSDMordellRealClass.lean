import BSDMordellOrdinaryDescent
import QuadraticNumberFields.ClassGroup.Minkowski

/-! The ideal class group of ℚ(√111) has exponent dividing two. The Minkowski
bound is less than 11. Explicit norm-square elements handle primes over 2, 3
and 5, and the prime 7 is inert. -/
namespace BSDMordellRealClass
open QuadraticNumberFields
open scoped NumberField nonZeroDivisors

instance sf : Fact (Squarefree (111:ℤ)) := by
  constructor; apply Int.squarefree_natAbs.mp
  change Squarefree (3*37:ℕ)
  exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,(by norm_num : Nat.Prime 37).squarefree⟩
instance neone : Fact ((111:ℤ)≠1) := ⟨by decide⟩
abbrev K := Qsqrtd ((111:ℤ):ℚ)
abbrev S := 𝓞 K
private noncomputable def e : S ≃+* QuadraticNumberFields.Zsqrtd 111 :=
  QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one _ (by decide)
private noncomputable def w : S := e.symm ⟨0,1⟩
private theorem sq : w^2=111 := by
  apply e.injective
  rw [map_pow,show e w=⟨0,1⟩ from e.apply_symm_apply _,map_ofNat]
  ext <;> norm_num [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> rfl
private theorem norm_pair (a b : ℤ) :
    (Ideal.span {(a:S)+b*w}).absNorm=(a^2-111*b^2).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int (K:=K),Qsqrtd.algebraNorm_ratAlgebra_eq_qsqrtdNorm]
  have h := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one_apply (111:ℤ) (by decide) ((a:S)+b*w)
  change QuadraticNumberFields.Zsqrtd.toQsqrtdHom 111 (e ((a:S)+b*w))=_ at h
  rw [←h,QuadraticNumberFields.Zsqrtd.toQsqrtdHom_apply,QuadraticNumberFields.RingOfIntegers.norm_zsqrtd_toQsqrtd]
  simp only [map_add,map_intCast,map_mul,show e w=⟨0,1⟩ from e.apply_symm_apply _]
  simp [QuadraticNumberFields.Zsqrtd.norm,QuadraticAlgebra.norm_def,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  <;> ring

private theorem bound : Qsqrtd.minkowskiBound 111 < 11 := by
  rw [Qsqrtd.minkowskiBound,Qsqrtd.nrComplexPlaces_eq_zero_of_pos _ (by decide),
    QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one _ (by decide)]
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤444)]

/-- An element in the square of an ideal with the smallest possible norm
generates that square. -/
private theorem principal_square {P : Ideal S} {α : S} {p : ℕ}
    (pp : 0<p) (leN : p≤P.absNorm) (hn : (Ideal.span {α}).absNorm=p^2) (ha : α∈P^2) :
    (P^2).IsPrincipal := by
  have div : P^2 ∣ Ideal.span {α} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  obtain ⟨J,hJ⟩ := div
  rw [hJ,map_mul,map_pow] at hn
  have hN : 0<P.absNorm^2 := pow_pos (lt_of_lt_of_le pp leN) _
  have hle : p^2≤P.absNorm^2 := Nat.pow_le_pow_left leN _
  have h1 : Ideal.absNorm J=1 := by
    by_cases hj : J.absNorm=0
    · rw [hj,mul_zero] at hn; exact ((pow_ne_zero 2 pp.ne') hn.symm).elim
    have hle' : P.absNorm^2*J.absNorm≤P.absNorm^2*1 := by simpa using hn.le.trans hle
    have h2 := Nat.le_of_mul_le_mul_left hle' hN
    omega
  have htop := Ideal.absNorm_eq_one_iff.mp h1
  rw [htop,← Ideal.one_eq_top,mul_one] at hJ
  exact ⟨α,hJ.symm⟩

private theorem linear_mem {P : Ideal S} {p s : S} (hp : p∈P) (hs : s∈P) (A B C : S) :
    A*p^2+B*(p*s)+C*s^2∈P^2 := by
  rw [pow_two P]
  exact (P*P).add_mem ((P*P).add_mem ((P*P).mul_mem_left _ (by simpa [pow_two] using Ideal.mul_mem_mul hp hp))
    ((P*P).mul_mem_left _ (Ideal.mul_mem_mul hp hs))) ((P*P).mul_mem_left _ (by simpa [pow_two] using Ideal.mul_mem_mul hs hs))

private theorem two {P : Ideal S} (hp : P.IsPrime) (h : (2:S)∈P) (hn : 2≤P.absNorm) : (P^2).IsPrincipal := by
  have hs : (w-1)^2∈P := by
    have eq : (w-1)^2=2*(56-w) := by linear_combination sq
    rw [eq]; exact P.mul_mem_right _ h
  have he : (2:S)=(-27)*2^2+(2*(w-1))+(w-1)^2 := by linear_combination -sq
  apply principal_square (by decide : 0<2) hn (α:=2)
  · simpa using norm_pair 2 0
  · rw [he]; simpa using linear_mem h (hp.mem_of_pow_mem 2 hs) (-27) 1 1

private theorem three {P : Ideal S} (hp : P.IsPrime) (h : (3:S)∈P) (hn : 3≤P.absNorm) : (P^2).IsPrincipal := by
  have hw : w∈P := hp.mem_of_pow_mem 2 (by rw [sq]; exact_mod_cast (show (3:S)*37∈P from P.mul_mem_right _ h))
  apply principal_square (by decide : 0<3) hn (α:=3)
  · simpa using norm_pair 3 0
  · rw [show (3:S)=(-12)*3^2+w^2 by linear_combination -sq]
    simpa using linear_mem h hw (-12) 0 1

private theorem five {P : Ideal S} (hp : P.IsPrime) (h : (5:S)∈P) (hn : 5≤P.absNorm) : (P^2).IsPrincipal := by
  have hf : (w-1)*(w+1)∈P := by
    rw [show (w-1)*(w+1)=5*22 by linear_combination sq]; exact P.mul_mem_right _ h
  have branch (u : S) (hu : u^2=111) (hm : u-1∈P) (hN : (Ideal.span {32+3*u}).absNorm=25) : (P^2).IsPrincipal := by
    apply principal_square (by decide : 0<5) hn hN
    rw [show 32+3*u= (-3)*5^2+5*(u-1)+(u-1)^2 by linear_combination -hu]
    simpa using linear_mem h hm (-3) 1 1
  rcases hp.mem_or_mem hf with H|H
  · apply branch w sq H
    simpa using norm_pair 32 3
  · apply branch (-w) (by simpa using sq) (by convert P.neg_mem H using 1 <;> ring)
    convert norm_pair 32 (-3) using 1 <;> norm_num <;> ring

private theorem seven {P : Ideal S} (hP : P.absNorm=7) : False := by
  letI : Finite (S ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp (by omega)
  letI : Fintype (S ⧸ P) := Fintype.ofFinite _
  have hc : Fintype.card (S ⧸ P)=7 := by rw [←Nat.card_eq_fintype_card]; exact hP
  let f := (ZMod.ringEquivOfPrime (S ⧸ P) (by decide : Nat.Prime 7) hc).symm.toRingHom.comp (Ideal.Quotient.mk P)
  have H : (f w)^2=(111:ZMod 7) := by simpa only [map_pow,show f 111=111 from map_ofNat f 111] using congrArg f sq
  exact (by decide : ∀ x : ZMod 7, x^2 ≠111) _ H

private theorem all_small {P : Ideal S} (hp : P.IsPrime) (hne : P≠0) (hl : P.absNorm≤10) : (P^2).IsPrincipal := by
  letI : P.IsPrime := hp
  let p := ringChar (S ⧸ P)
  have hN : 0<P.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩)
  have hpn : p∣P.absNorm := ringChar.dvd (R:=S ⧸ P) (by
    simpa only [←map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem] using Ideal.absNorm_mem P)
  have prime : p.Prime := (CharP.char_is_prime_or_zero (S ⧸ P) p).resolve_right (fun hz ↦ by rw [hz,zero_dvd_iff] at hpn; omega)
  have boundp := Nat.le_of_dvd hN hpn
  have hm : (p:S)∈P := by rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]; exact ringChar.Nat.cast_ringChar
  have poss : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    have hpl : p≤10 := le_trans boundp hl
    interval_cases p <;> first | decide | exact False.elim ((by decide : ¬Nat.Prime _) prime)
  rcases poss with h|h|h|h <;> rw [h] at hm hpn boundp
  · exact two hp hm boundp
  · exact three hp hm boundp
  · exact five hp hm boundp
  · exact (seven (by omega : P.absNorm=7)).elim

theorem exponent_two (c : ClassGroup S) : c^2=1 := by
  have h := Qsqrtd.classGroup_mem_closure_prime_ideals_le_minkowskiBound 111 c
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨P,hP,hN,rfl⟩ := hx
    rw [←map_pow,ClassGroup.mk0_eq_one_iff]
    apply all_small hP (nonZeroDivisors.coe_ne_zero P)
    have := lt_of_le_of_lt hN bound
    have h10 : (P:Ideal S).absNorm<11 := by exact_mod_cast this
    omega
  | one => simp
  | mul x y _ _ hx hy => simpa [mul_pow,hx,hy]
  | inv x _ hx => simpa [inv_pow,hx]

theorem classNumber_coprime : Nat.Coprime 3 (NumberField.classNumber K) := by
  rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G:=ClassGroup S) 3 h
  have hh := orderOf_dvd_of_pow_eq_one (exponent_two x)
  rw [hx] at hh
  contradiction

end BSDMordellRealClass

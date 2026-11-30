import BSDFermatClassRank
import BSDMordellDescentClasses

/-! Principality certificates for small primes and their powers in quadratic integer rings. -/
namespace BSDFermatSmallNormIdeals
open QuadraticNumberFields BSDMordellHalfOrder
open scoped NumberField nonZeroDivisors
variable (k : ℤ) [sf : Fact (Squarefree (D k))] [neone : Fact (D k≠1)]

theorem norm_pair (a b : ℤ) :
    (Ideal.span {(a:S k)+b*w k}).absNorm=(a^2+a*b-k*b^2).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int (K:=K k),Qsqrtd.algebraNorm_ratAlgebra_eq_qsqrtdNorm]
  have h := @QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zOnePlusSqrtOverTwo_of_eq_apply k sf neone (show S k from (a:S k)+(b:S k)*w k)
  change ZOnePlusSqrtdOverTwo.toQsqrtdHom k (basisEquiv k ((a:S k)+b*w k))=_ at h
  refine (congrArg Qsqrtd.norm h.symm).trans ?_
  rw [QuadraticNumberFields.RingOfIntegers.norm_zOnePlusSqrtOverTwo_toQsqrtd]
  simp only [map_add,map_mul,map_intCast,basis_w]
  simp [QuadraticAlgebra.norm_def]
  ring

theorem inert_two (hn : ∀ x : ZMod 2, x^2≠x+(k:ZMod 2)) {P : Ideal (S k)} (hP : P.absNorm=2) : False := by
  let : Finite (S k ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp (by omega)
  let : Fintype (S k ⧸ P) := Fintype.ofFinite _
  have hc : Fintype.card (S k ⧸ P)=2 := by rw [←Nat.card_eq_fintype_card]; exact hP
  let f := (ZMod.ringEquivOfPrime (S k ⧸ P) Nat.prime_two hc).symm.toRingHom.comp (Ideal.Quotient.mk P)
  have H : (f (w k))^2=f (w k)+(k:ZMod 2) := by simpa only [map_pow,map_add,map_intCast,Int.cast_ofNat,map_ofNat] using congrArg f (w_sq k)
  exact hn _ H

theorem norm_four {P : Ideal (S k)} (hp : P.IsPrime) (h : P.absNorm=4) : P.IsPrincipal := by
  have hm : (2:S k)^2 ∈ P := by norm_num; simpa [h] using Ideal.absNorm_mem P
  have div : P∣Ideal.span {(2:S k)} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr (hp.mem_of_pow_mem 2 hm))
  obtain ⟨J,hJ⟩ := div
  have hn : (Ideal.span {(2:S k)}).absNorm=4 := by simpa using norm_pair k 2 0
  rw [hJ,map_mul,h] at hn
  have ht := Ideal.absNorm_eq_one_iff.mp (show J.absNorm=1 by omega)
  rw [ht,Ideal.mul_top] at hJ
  exact ⟨2,hJ.symm⟩

/-- A generator of norm ±p^e with trace prime to p selects one prime above p. -/
theorem prime_power {P : Ideal (S k)} (hp : P.IsPrime) {p e : ℕ} (hpos : 0<p) (hn : P.absNorm=p)
    (a b s t : ℤ) (hnorm : (a^2+a*b-k*b^2).natAbs=p^e)
    (hc : s*(p:ℤ)+t*(2*a+b)=1) : (P^e).IsPrincipal := by
  let u : S k := (a:S k)+b*w k
  let v : S k := ((a+b:ℤ):S k)+(-b:ℤ)*w k
  have pn : (p:S k)∈P := by simpa [hn] using Ideal.absNorm_mem P
  have hp0 : P≠⊥ := by intro he; rw [he] at hn; simp at hn; omega
  have prime := Ideal.prime_of_isPrime hp0 hp
  have trace : (s:S k)*(p:S k)+(t:S k)*(u+v)=1 := by
    dsimp [u,v]; push_cast
    have h := congrArg (Int.castRingHom (S k)) hc
    simp only [map_add,map_mul,map_one,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at h; linear_combination h
  have sep : ¬(u∈P ∧ v∈P) := by
    rintro ⟨hu,hv⟩
    exact hp.ne_top ((Ideal.eq_top_iff_one P).mpr (trace ▸ P.add_mem (P.mul_mem_left _ pn) (P.mul_mem_left _ (P.add_mem hu hv))))
  have uv : u*v=((a^2+a*b-k*b^2:ℤ):S k) := by
    dsimp [u,v]; push_cast; linear_combination -(b:S k)^2*(w_sq k)
  have huN : (Ideal.span {u}).absNorm=p^e := (norm_pair k a b).trans hnorm
  have hvN : (Ideal.span {v}).absNorm=p^e := by
    rw [show v=(↑(a+b:ℤ):S k)+(-b:ℤ)*w k from rfl,norm_pair]
    rwa [show (a+b)^2+(a+b)*(-b)-k*(-b)^2=a^2+a*b-k*b^2 by ring]
  have mult : P^e∣Ideal.span {u}*Ideal.span {v} := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,uv]
    have he : (a^2+a*b-k*b^2).natAbs=((p:ℤ)^e).natAbs := by simpa using hnorm
    rcases Int.natAbs_eq_natAbs_iff.mp he with h|h <;> rw [h] <;> push_cast
    · exact P.pow_mem_pow pn e
    · exact (P^e).neg_mem (P.pow_mem_pow pn e)
  have principal (w : S k) (hw : P^e∣Ideal.span {w}) (hN : (Ideal.span {w}).absNorm=p^e) : (P^e).IsPrincipal := by
    obtain ⟨J,hJ⟩ := hw
    rw [hJ,map_mul,map_pow,hn] at hN
    have hj := Nat.eq_of_mul_eq_mul_left (pow_pos hpos e) (hN.trans (Nat.mul_one (p^e)).symm)
    rw [Ideal.absNorm_eq_one_iff.mp hj,Ideal.mul_top] at hJ
    exact ⟨w,hJ.symm⟩
  by_cases h : u∈P
  · apply principal u _ huN
    exact prime.pow_dvd_of_dvd_mul_right e (by simpa [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using fun hv ↦ sep ⟨h,hv⟩) mult
  · apply principal v _ hvN
    exact prime.pow_dvd_of_dvd_mul_left e (by simpa [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using h) mult

end BSDFermatSmallNormIdeals

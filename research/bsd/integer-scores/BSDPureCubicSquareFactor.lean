import BSDFermatDescentLabels
import BSDPureCubicUnits

/-! Removing an explicit divisor of the right norm from a primitive
linear descent element leaves a square up to one of four units. -/
namespace BSDPureCubicSquareFactor
open BSDPureCubicField BSDPureCubicIntegers BSDPureCubicResidues BSDPureCubicIdealParity
open BSDFermatDescentLabels BSDPureCubicUnits
noncomputable section

def unitFactor (negative twisted : Bool) : R :=
  (if negative then -1 else 1)*(if twisted then (epsilon:R) else 1)

theorem norm_unitFactor (negative twisted : Bool) :
    Algebra.norm ℤ (unitFactor negative twisted)=(if negative then -1 else 1) := by
  have en : Algebra.norm ℤ (epsilon:R)=1 := by
    rw [show (epsilon:R)=element (-1) 1 0 by simp [epsilon,element]; ring,norm_int]
    decide
  have mn : Algebra.norm ℤ (-1:R)= -1 := by
    rw [show (-1:R)=element (-1) 0 0 by simp [element],norm_int]; decide
  unfold unitFactor; rw [map_mul]
  cases negative <;> cases twisted <;> simp [en,mn]

private theorem square_norm {n : ℕ} (hn : n≠0) (h : ∀ p, n.factorization p%2=0) :
    ∃ a, n=a^2 := by
  obtain ⟨a,b,eq,sf⟩ := Nat.sq_mul_squarefree n
  have bp : b≠0 := by rintro rfl; simp_all
  have an : a=1 := by
    by_contra ne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
    have H := h p
    rw [←eq,Nat.factorization_mul (pow_ne_zero 2 bp) sf.ne_zero,Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.factorization_eq_one_of_squarefree sf hp hd] at H
    omega
  exact ⟨b,by simpa [an] using eq.symm⟩

theorem factor {D : ℤ} {z c : R} (v : Data D z) (dvd : c∣element v.k v.s 0)
    (nc : (Algebra.norm ℤ c).natAbs=v.g) :
    ∃ (neg eps : Bool) (w : R), element v.k v.s 0=c*unitFactor neg eps*w^2 := by
  obtain ⟨t,ht⟩ := dvd
  let I := Ideal.span ({t}:Set R)
  have hn : (linear v.k v.s).absNorm = v.g*I.absNorm := by
    rw [linear,ht,←Ideal.span_singleton_mul_span_singleton,map_mul,Ideal.absNorm_span_singleton,nc]
  have tn : I≠0 := by
    intro e
    have bad : linear v.k v.s=0 := by
      rw [linear,ht,←Ideal.span_singleton_mul_span_singleton]; change _*I=0; rw [e,mul_zero]
    exact v.ne bad
  have nz : I.absNorm≠0 := fun h ↦ tn (Ideal.absNorm_eq_zero_iff.mp h)
  obtain ⟨s,ns⟩ := square_norm nz fun p ↦ by
    have H := v.parity p
    rw [hn,Nat.factorization_mul v.sf.ne_zero nz,Finsupp.add_apply] at H
    omega
  have di : I∣linear v.k v.s := by rw [linear,ht,←Ideal.span_singleton_mul_span_singleton]; exact dvd_mul_left _ _
  obtain ⟨J,hJ⟩ := BSDPureCubicIdealSquare.square tn ns
    (fun P hp hd ↦ (describe v.primitive hp (hd.trans di)).1) (by
      intro P Q hp hd hq he h
      ext z
      obtain ⟨a,b,c,rfl⟩ := coordinates z
      rw [(describe v.primitive hp (hd.trans di)).2,(describe v.primitive hq (he.trans di)).2,h])
  let : IsPrincipalIdealRing R := BSDPureCubicClassGroup.principal
  obtain ⟨x,hx⟩ := (inferInstance : J.IsPrincipal).principal
  rw [hx,Ideal.span_singleton_pow] at hJ
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hJ
  obtain ⟨sg,vv,hsg,he⟩ := square_classes u
  have te : t=(u:R)*x^2 := by simpa [mul_comm] using hu.symm
  rw [ht,te]
  rcases hsg with rfl|rfl <;> rcases he with he|he <;> rw [he]
  · exact ⟨false,false,(vv:R)*x,by simp [unitFactor,mul_pow]⟩
  · exact ⟨false,true,(vv:R)*x,by simp [unitFactor,mul_pow]; ring⟩
  · exact ⟨true,false,(vv:R)*x,by simp [unitFactor,mul_pow]⟩
  · exact ⟨true,true,(vv:R)*x,by simp [unitFactor,mul_pow]; ring⟩

end
end BSDPureCubicSquareFactor

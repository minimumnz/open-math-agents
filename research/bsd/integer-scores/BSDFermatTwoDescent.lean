import BSDFermatTwoPrimitive
import BSDFermatTwoUnitTest
import BSDPureCubicResidues

/-! The integral descent element is a square on every odd squarefree
Fermat twist satisfying the prime noncube criterion. -/
namespace BSDFermatTwoDescent
open BSDPureCubicField BSDPureCubicIntegers BSDPureCubicUnits
open scoped NumberField
noncomputable section

theorem square_of_ideal {D m y : ℤ} {n : ℕ} (hD : Odd D) (hc : m.natAbs.Coprime n)
    (hz : element m (2*D*n^2) 0≠0) (H : Algebra.norm ℤ (element m (2*D*n^2) 0)=y^2)
    {J : Ideal R} (hJ : J^2=Ideal.span {element m (2*D*n^2) 0}) :
    ∃ v : R, element m (2*D*n^2) 0=v^2 := by
  let z := element m (2*D*n^2) 0
  change Algebra.norm ℤ z=y^2 at H
  let : IsPrincipalIdealRing R := BSDPureCubicClassGroup.principal
  obtain ⟨b,hb⟩ := (inferInstance : J.IsPrincipal).principal
  rw [hb,Ideal.span_singleton_pow] at hJ
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hJ
  have hprod : z=(u:R)*b^2 := by simpa [mul_comm,z] using hu.symm
  obtain ⟨k,v,hk,hu'⟩ := square_classes u
  let w := (v:R)*b
  have exclude := BSDFermatTwoUnitTest.exclude hD hc w
  rcases hu' with hu'|hu'
  · rcases hk with rfl|rfl
    · exact ⟨w,by change z=w^2; rw [hprod,hu']; simp [w,mul_pow]⟩
    · have e : z= (-1:R)*w^2 := by rw [hprod,hu']; simp [w,mul_pow]
      have hneg : Algebra.norm ℤ (-1:R)= -1 := by
        rw [show (-1:R)=element (-1) 0 0 by simp [element],norm_int]; decide
      have hpos : 0<y^2 := lt_of_le_of_ne (sq_nonneg _) (by rw [←H]; exact (Algebra.norm_ne_zero_iff.mpr hz).symm)
      rw [e,map_mul,hneg,map_pow] at H
      nlinarith [sq_nonneg (Algebra.norm ℤ w)]
  · rcases hk with rfl|rfl
    · exact False.elim (exclude.1 (by change z=_; rw [hprod,hu']; simp [w,mul_pow,mul_assoc]))
    · exact False.elim (exclude.2 (by change z=_; rw [hprod,hu']; simp [w,mul_pow,mul_assoc]))

theorem square {D m y : ℤ} {n : ℕ} (hD : Odd D) (hs : Squarefree D.natAbs)
    (hn : n≠0) (hc : m.natAbs.Coprime n)
    (noncube : ∀ p∈D.natAbs.primeFactorsList, ∀ x : ZMod p, x^3≠2)
    (eqn : y^2=m^3+2*(2*D*(n:ℤ)^2)^3) :
    ∃ v : R, element m (2*D*n^2) 0=v^2 := by
  let s : ℤ := 2*D*n^2
  let z := element m s 0
  have hnz : s≠0 := by
    have hD' : D≠0 := by intro e; simp [e] at hs
    exact mul_ne_zero (mul_ne_zero (by decide) hD') (pow_ne_zero _ (by exact_mod_cast hn))
  have hz : z≠0 := by
    intro he
    have e : z=element 0 0 0 := by simpa [element] using he
    exact hnz (unique e).2.1
  have H : Algebra.norm ℤ z=y^2 := by
    rw [eqn]; simp [z,s,norm_int,normForm]
  have hN : (Ideal.span {z}).absNorm=y.natAbs^2 := by
    rw [Ideal.absNorm_span_singleton,H,Int.natAbs_pow]
  obtain ⟨J,hJ⟩ := BSDPureCubicResidues.ideal_square hN hz (BSDFermatTwoPrimitive.primitive hs hc noncube eqn)
  exact square_of_ideal hD hc hz H hJ

end
end BSDFermatTwoDescent

import Mathlib

/-! An ideal with even valuations away from a finite set is a product of
distinct members of that set times a square. Generators with the same
odd part and ideal class differ by a unit times a field square. -/
namespace BSDIdealSquareSupport
open UniqueFactorizationMonoid
open scoped nonZeroDivisors
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
abbrev TwoClasses (R : Type*) [CommRing R] [IsDomain R] := (powMonoidHom (α:=ClassGroup R) 2).ker

structure Factor (S : Finset (Ideal R)) (z : R) where
  mask : S.powerset
  root : (Ideal R)⁰
  eq : (∏ P ∈ mask.val, P)*(root:Ideal R)^2=Ideal.span {z}

theorem factor {S : Finset (Ideal R)} {z : R} (hz : z≠0)
    (parity : ∀ P : Ideal R, P∉S → Even ((normalizedFactors (Ideal.span {z})).count P)) :
    Nonempty (Factor S z) := by
  classical
  let I : Ideal R := Ideal.span {z}
  have hi : I≠0 := by simpa [I] using hz
  let F := normalizedFactors I
  let E := F.toFinset
  let U := E.filter (fun P ↦ F.count P%2=1)
  have sub : U⊆S := by
    intro P hP
    by_contra h
    obtain ⟨k,ek⟩ := parity P h
    have hp := (Finset.mem_filter.mp hP).2
    change F.count P=_ at ek
    omega
  let J := ∏ P ∈ E, P^(F.count P/2)
  have j0 : J≠0 := Finset.prod_ne_zero_iff.mpr fun P h ↦ pow_ne_zero _
    ((mem_normalizedFactors_iff hi).mp (Multiset.mem_toFinset.mp h)).1.ne_zero
  refine ⟨⟨⟨U,Finset.mem_powerset.mpr sub⟩,⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr j0⟩,?_⟩⟩
  change (∏ P ∈ U, P)*J^2=I
  dsimp only [U,J]
  rw [Finset.prod_filter,←Finset.prod_pow,←Finset.prod_mul_distrib]
  calc
    _ = ∏ P ∈ E, P^(F.count P) := by
      apply Finset.prod_congr rfl; intro P _
      split_ifs with h
      · rw [←pow_mul,←pow_succ']; congr 1; omega
      · rw [one_mul,←pow_mul]; congr 1; omega
    _ = F.prod := (Finset.prod_multiset_count F).symm
    _ = I := associated_iff_eq.mp (prod_normalizedFactors hi)

omit [IsDedekindDomain R] in
private theorem mask_nonzero {S : Finset (Ideal R)} {z : R} (v : Factor S z) (hn : z≠0) :
    (∏ P ∈ v.mask.val,P)≠0 := by
  intro h
  have e := v.eq
  rw [h,zero_mul] at e
  exact hn (Ideal.span_singleton_eq_bot.mp e.symm)

theorem class_square {S : Finset (Ideal R)} {z w : R} (v : Factor S z) (u : Factor S w)
    (hn : z≠0) (hm : v.mask=u.mask) :
    ClassGroup.mk0 v.root ^ 2 = ClassGroup.mk0 u.root ^ 2 := by
  let Z : (Ideal R)⁰ := ⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr (mask_nonzero v hn)⟩
  have e (k : R) (a : Factor S k) (h : v.mask=a.mask) : ClassGroup.mk0 Z*ClassGroup.mk0 a.root^2=1 := by
    rw [←map_pow,←map_mul]
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    exact ⟨k,by change (∏ P ∈ v.mask.val,P)*(a.root:Ideal R)^2=_; rw [h]; exact a.eq⟩
  exact mul_left_cancel ((e z v rfl).trans (e w u hm).symm)

theorem same_class (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {S : Finset (Ideal R)} {z w : R} (v : Factor S z) (u : Factor S w)
    (hm : v.mask=u.mask) (hc : ClassGroup.mk0 v.root=ClassGroup.mk0 u.root) :
    ∃ (e : Rˣ) (t : K), algebraMap R K z=algebraMap R K (e:R)*algebraMap R K w*t^2 := by
  obtain ⟨x,y,hx,_,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  have E := congrArg (fun I : Ideal R ↦ (∏ P ∈ v.mask.val,P)*I^2) he
  simp only [mul_pow,Ideal.span_singleton_pow] at E
  have ev := v.eq
  have eu := u.eq
  rw [←hm] at eu
  rw [show (∏ P ∈ v.mask.val,P)*(Ideal.span {x^2}*(v.root:Ideal R)^2)=Ideal.span {x^2}*Ideal.span {z} by rw [←ev]; ac_rfl,
    show (∏ P ∈ v.mask.val,P)*(Ideal.span {y^2}*(u.root:Ideal R)^2)=Ideal.span {y^2}*Ideal.span {w} by rw [←eu]; ac_rfl,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton] at E
  obtain ⟨e,h⟩ := Ideal.span_singleton_eq_span_singleton.mp E.symm
  have hne : algebraMap R K x≠0 := fun h ↦ hx ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  refine ⟨e,algebraMap R K y/algebraMap R K x,?_⟩
  have H := congrArg (algebraMap R K) h
  simp only [map_mul,map_pow] at H
  field_simp; linear_combination -H

end
end BSDIdealSquareSupport

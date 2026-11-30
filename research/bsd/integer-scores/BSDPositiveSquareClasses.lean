import BSDCubicDescentCount
import BSDShortCubicKummer

/-! Counting positive-norm integral representatives in field square classes.
A unit whose class misses a subgroup supplies a disjoint coset. -/
namespace BSDPositiveSquareClasses
open BSDIdealSquareSupport BSDShortCubicKummer NumberField
open scoped NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

def cls (x : 𝓞 K) (h : x≠0) := proj K (Units.mk0 (x:K) (by exact_mod_cast h))

omit [NumberField K] in
theorem eq_iff {x y : 𝓞 K} (hx : x≠0) (hy : y≠0) :
    cls x hx=cls y hy ↔ ∃ w : K, (x:K)=(y:K)*w^2 := by
  have yn : (y:K)≠0 := by exact_mod_cast hy
  unfold cls
  rw [←div_eq_one,←map_div,trivial_iff]
  simp only [Units.val_div_eq_div_val,Units.val_mk0]
  constructor
  · rintro ⟨w,h⟩; exact ⟨w,by rw [h,mul_div_cancel₀ _ yn]⟩
  · rintro ⟨w,h⟩; exact ⟨w,(eq_div_iff yn).mpr (by rw [h,mul_comm])⟩

omit [NumberField K] in
theorem eq_unit_iff {x : 𝓞 K} (hx : x≠0) (u : (𝓞 K)ˣ) :
    cls x hx=cls (u:𝓞 K) u.ne_zero ↔ ∃ w : 𝓞 K, x=(u:𝓞 K)*w^2 := by
  rw [eq_iff]
  constructor
  · rintro ⟨w,h⟩
    have e : w^2=(((u⁻¹: (𝓞 K)ˣ):𝓞 K)*x:𝓞 K) := by
      change w^2=algebraMap (𝓞 K) K _
      rw [map_mul]; change w^2=(((u⁻¹: (𝓞 K)ˣ):𝓞 K):K)*(x:K)
      rw [h,←mul_assoc]
      have e := congrArg (algebraMap (𝓞 K) K) u.inv_val
      simp only [map_mul,map_one] at e
      change w^2=(algebraMap (𝓞 K) K u.inv*algebraMap (𝓞 K) K (u:𝓞 K))*w^2
      rw [e,one_mul]
    let v : 𝓞 K := ⟨w,IsIntegral.of_pow (by decide : 0<2) (e ▸ ((↑u⁻¹:𝓞 K)*x).property)⟩
    exact ⟨v,Subtype.ext (by exact h)⟩
  · rintro ⟨w,rfl⟩; exact ⟨w,by push_cast; rfl⟩

theorem count {T : Type*} [Finite T] (odd : Odd (Module.finrank ℚ K))
    (S : Finset (Ideal (𝓞 K))) (z : T → 𝓞 K) (hn : ∀ t, z t≠0)
    (pos : ∀ t, 0<Algebra.norm ℚ (z t:K))
    (fac : ∀ t, Factor S (z t)) (inj : Function.Injective (fun t ↦ cls (z t) (hn t))) :
    Nat.card T≤2^S.card*(Nat.card (TwoClasses (𝓞 K))*2^NumberField.Units.rank K) := by
  apply BSDCubicDescentCount.bound odd S z hn fac
  intro i j h
  obtain ⟨w,h|h⟩ := h
  · exact inj ((eq_iff _ _).mpr ⟨w,h⟩)
  · have sign : Algebra.norm ℚ (-(1:K))= -1 := by
      simpa only [map_neg,map_one,odd.neg_one_pow] using Algebra.norm_algebraMap (S:=K) (-1:ℚ)
    have e := congrArg (Algebra.norm ℚ) h
    rw [show -(z j:K)=(-1)*(z j:K) by ring,map_mul,map_mul,map_pow,sign] at e
    nlinarith [pos i,mul_nonneg (pos j).le (sq_nonneg (Algebra.norm ℚ w))]

omit [NumberField K] in
theorem mul_unit {x : 𝓞 K} (u : (𝓞 K)ˣ) (hx : x≠0) :
    cls ((u:𝓞 K)*x) (mul_ne_zero u.ne_zero hx)=cls (u:𝓞 K) u.ne_zero*cls x hx := by
  unfold cls; rw [←map_mul]; congr 1; apply Units.ext; rfl

def factor_unit {S : Finset (Ideal (𝓞 K))} {x : 𝓞 K} (u : (𝓞 K)ˣ) (v : Factor S x) :
    Factor S ((u:𝓞 K)*x) where
  mask := v.mask
  root := v.root
  eq := by rw [←Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr u.isUnit,Ideal.top_mul]; exact v.eq

theorem disjoint_coset {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (u : G) (hu : u∉H) :
    Function.Injective (fun p : Bool × H ↦ (if p.1 then u else 0)+p.2.val) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  cases a <;> cases b <;> simp_all only [Bool.false_eq_true,if_false,if_true,zero_add,
    add_right_inj,Prod.mk.injEq,Subtype.coe_inj]
  · exact False.elim (hu (show u∈H by
      rw [show u=x.val-y.val by rw [he]; abel]; exact H.sub_mem x.prop y.prop))
  · exact False.elim (hu (show u∈H by
      rw [show u=y.val-x.val by rw [←he]; abel]; exact H.sub_mem y.prop x.prop))

end
end BSDPositiveSquareClasses

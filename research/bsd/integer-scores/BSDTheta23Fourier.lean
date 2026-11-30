import Mathlib

/-! On pairs of discriminant-23 residues the quadratic theta phases form a
24-element family permuted by normalized Fourier transformation and translation. -/
namespace BSDTheta23Fourier
noncomputable section
abbrev K := ZMod 23
abbrev Plane := K × K
private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def quadratic (x : Plane) := x.1^2+x.2^2
def pairing (x y : Plane) := x.1*y.1+x.2*y.2

theorem shells (t : K) : (Finset.univ.filter (fun x : Plane ↦ quadratic x=t)).card=
    if t=0 then 1 else 24 := by
  revert t; decide +kernel

private theorem sum_linear (ψ : AddChar K ℂ) (hψ : ψ≠1) (a : K) (ha : a≠0) :
    ∑ t : K, ψ (a*t)=0 := by
  rw [←AddChar.sum_eq_zero_of_ne_one hψ]
  exact Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun t ↦ ψ t)

theorem quadratic_sum (ψ : AddChar K ℂ) (hψ : ψ≠1) {j : K} (hj : j≠0) :
    ∑ x : Plane, ψ (j*quadratic x) = -23 := by
  rw [←Finset.sum_fiberwise' Finset.univ quadratic (fun t ↦ ψ (j*t))]
  simp only [Finset.sum_const,shells,nsmul_eq_mul]
  have h : ∀ t : K, ((if t=0 then 1 else 24:ℕ):ℂ)*ψ (j*t)=
      24*ψ (j*t)-(if t=0 then 23 else 0) := by
    intro t; by_cases ht : t=0 <;> simp [ht]
    norm_num
  simp_rw [h,Finset.sum_sub_distrib,←Finset.mul_sum,sum_linear ψ hψ j hj]
  simp

theorem shifted_sum (ψ : AddChar K ℂ) (hψ : ψ≠1) {j : K} (hj : j≠0) (y : Plane) :
    ∑ x : Plane, ψ (j*quadratic x-2*pairing x y)= -23*ψ (-quadratic y/j) := by
  let b : Plane := (y.1/j,y.2/j)
  have e (x : Plane) : j*quadratic x-2*pairing x y=j*quadratic (x-b)+(-quadratic y/j) := by
    dsimp [b,quadratic,pairing]; field_simp; ring
  simp_rw [e,AddChar.map_add_eq_mul,←Finset.sum_mul]
  rw [show (∑ x : Plane, ψ (j*quadratic (x-b)))=∑ x : Plane, ψ (j*quadratic x) from
    (Equiv.subRight b).sum_comp (fun x ↦ ψ (j*quadratic x)),quadratic_sum ψ hψ hj]

def phase (ψ : AddChar K ℂ) : Option K → Plane → ℂ
  | none, x => if x=0 then -23 else 0
  | some j, x => ψ (j*quadratic x)

def fourier (ψ : AddChar K ℂ) (f : Plane → ℂ) (y : Plane) :=
  (-1/23:ℂ)*∑ x : Plane, f x*ψ (-2*pairing x y)

def invert : Option K → Option K
  | none => some 0
  | some j => if j=0 then none else some (-j⁻¹)

theorem fourier_phase (ψ : AddChar K ℂ) (hψ : ψ≠1) (i : Option K) (y : Plane) :
    fourier ψ (phase ψ i) y=phase ψ (invert i) y := by
  cases i with
  | none =>
    simp [fourier,phase,invert,ite_mul,pairing]
  | some j =>
    by_cases hj : j=0
    · subst j
      simp only [fourier,phase,invert,if_pos,zero_mul,AddChar.map_zero_eq_one,one_mul]
      by_cases hy : y=0
      · subst y; norm_num [pairing,ZMod.card]
      · rw [if_neg hy]
        have fac : (∑ x : Plane, ψ (-2*pairing x y)) =
            (∑ x : K, ψ ((-2*y.1)*x))*(∑ x : K, ψ ((-2*y.2)*x)) := by
          rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro v _
          rw [←AddChar.map_add_eq_mul]; congr 1; unfold pairing; ring
        rw [fac]
        have h2 : (-2:K)≠0 := by decide
        by_cases a : y.1=0
        · have b : y.2≠0 := fun b ↦ hy (Prod.ext a b)
          rw [sum_linear ψ hψ _ (mul_ne_zero h2 b)]; ring
        · rw [sum_linear ψ hψ _ (mul_ne_zero h2 a)]; ring
    · simp only [fourier,phase,invert,if_neg hj]
      simp_rw [←AddChar.map_add_eq_mul,show ∀ x : Plane, j*quadratic x+(-2)*pairing x y=j*quadratic x-2*pairing x y by intro x; ring]
      rw [shifted_sum ψ hψ hj]
      have eq : -quadratic y/j= -j⁻¹*quadratic y := by ring
      rw [eq]; ring

theorem translate_phase (ψ : AddChar K ℂ) (i : Option K) (y : Plane) :
    ψ (quadratic y)*phase ψ i y=phase ψ (i.map (·+1)) y := by
  cases i with
  | none => by_cases hy : y=0 <;> simp [phase,hy,quadratic]
  | some j =>
    change ψ (quadratic y)*ψ (j*quadratic y)=ψ ((j+1)*quadratic y)
    rw [←AddChar.map_add_eq_mul]; congr 1; ring

end
end BSDTheta23Fourier

import BSDTheta23Fourier

/-! The finite weight-one theta phases for the discriminant-23 Weil action.
Each nonzero column over F₂₃ labels a vector, with a quadratic character
recording its scale. The S and T actions send columns to the usual S and T translates. -/
namespace BSDTheta23Scalar
open BSDTheta23Fourier
noncomputable section
private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def chi (x : K) : ℤ := if x=0 then 0 else if ∃ a : K, a*a=x then 1 else -1

private theorem number (j t : K) (hj : j≠0) :
    (((Finset.univ.filter (fun x : K ↦ j*x^2=t)).card:ℕ):ℤ)=1+chi j*chi t := by
  revert hj t j; decide +kernel

private theorem signs : chi 1=1 ∧ (∀ v : K, chi (-v)= -chi v) ∧
    (∀ u v : K, v≠0 → chi v*chi (u/v)=chi u) := by decide +kernel

def gauss (ψ : AddChar K ℂ) := ∑ x : K, ψ (x^2)

theorem gauss_sq (ψ : AddChar K ℂ) (hψ : ψ≠1) : gauss ψ^2= -23 := by
  rw [gauss,pow_two,Finset.sum_mul_sum,←Fintype.sum_prod_type']
  simpa [quadratic,AddChar.map_add_eq_mul] using quadratic_sum ψ hψ (j:=1) one_ne_zero

theorem twist (ψ : AddChar K ℂ) (hψ : ψ≠1) {j : K} (hj : j≠0) :
    (∑ x : K, ψ (j*x^2))=(chi j:ℂ)*gauss ψ := by
  have e (k : K) (hk : k≠0) : (∑ x : K, ψ (k*x^2))=
      (chi k:ℂ)*∑ t : K, (chi t:ℂ)*ψ t := by
    rw [←Finset.sum_fiberwise' Finset.univ (fun x : K ↦ k*x^2) (fun t ↦ ψ t)]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have cast (t : K) : (((Finset.univ.filter (fun x : K ↦ k*x^2=t)).card:ℕ):ℂ)=
        1+(chi k:ℂ)*(chi t:ℂ) := by exact_mod_cast number k t hk
    simp_rw [cast,add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum,
      AddChar.sum_eq_zero_of_ne_one hψ,zero_add]
  have g : gauss ψ=∑ t : K, (chi t:ℂ)*ψ t := by simpa [gauss,signs.1] using e 1 one_ne_zero
  rw [e j hj,g]

private theorem shifted (ψ : AddChar K ℂ) (hψ : ψ≠1) {j : K} (hj : j≠0) (y : K) :
    (∑ x : K, ψ (j*x^2-2*x*y))=(chi j:ℂ)*gauss ψ *ψ (-y^2/j) := by
  have e (x : K) : j*x^2-2*x*y=j*(x-y/j)^2+(-y^2/j) := by field_simp; ring
  simp_rw [e,AddChar.map_add_eq_mul,←Finset.sum_mul]
  rw [show (∑ x : K, ψ (j*(x-y/j)^2))=∑ x : K, ψ (j*x^2) from
    Equiv.sum_comp (Equiv.subRight (y/j)) (fun x ↦ ψ (j*x^2)),twist ψ hψ hj]

def vector (ψ : AddChar K ℂ) (u v x : K) : ℂ :=
  if v=0 then (chi u:ℂ)*gauss ψ*(if x=0 then 1 else 0)
  else (chi v:ℂ)*ψ ((u/v)*x^2)

def fourier (ψ : AddChar K ℂ) (f : K → ℂ) (y : K) :=
  (gauss ψ)⁻¹*∑ x : K, f x*ψ (-2*x*y)

theorem transform_S (ψ : AddChar K ℂ) (hψ : ψ≠1) (u v y : K) :
    fourier ψ (vector ψ u v) y=vector ψ (-v) u y := by
  have ns := gauss_sq ψ hψ
  have nz : gauss ψ≠0 := by intro e; rw [e] at ns; norm_num at ns
  by_cases hv : v=0
  · subst v; by_cases hu : u=0
    · subst u; simp [fourier,vector,chi]
    · simp [fourier,vector,hu,mul_ite,ite_mul]
      field_simp
  · by_cases hu : u=0
    · subst u
      simp only [fourier,vector,if_neg hv,if_pos,zero_div,zero_mul,AddChar.map_zero_eq_one,mul_one]
      rw [←Finset.mul_sum,signs.2.1]; push_cast
      by_cases hy : y=0
      · subst y; simp [ZMod.card]; field_simp; linear_combination (chi v:ℂ)*ns
      · rw [if_neg hy]
        have aa : -2*y≠0 := mul_ne_zero (by decide) hy
        have e := Equiv.sum_comp (Equiv.mulLeft₀ (-2*y) aa) (fun t ↦ ψ t)
        change (∑ x : K, ψ ((-2*y)*x))=∑ x : K, ψ x at e
        simp_rw [show ∀ x : K, -2*x*y=(-2*y)*x by intro x; ring]
        rw [e,AddChar.sum_eq_zero_of_ne_one hψ]; ring
    · simp only [fourier,vector,if_neg hv,if_neg hu]
      have term (x : K) : (chi v:ℂ)*ψ (u/v*x^2)*ψ (-2*x*y)=
          (chi v:ℂ)*ψ (u/v*x^2-2*x*y) := by
        rw [mul_assoc,←AddChar.map_add_eq_mul]; congr 2; ring
      simp_rw [term,←Finset.mul_sum]
      rw [shifted ψ hψ (div_ne_zero hu hv)]
      have e : -y^2/(u/v)= -v/u*y^2 := by field_simp
      have ch : (chi v:ℂ)*(chi (u/v):ℂ)=chi u := by exact_mod_cast signs.2.2 u v hv
      rw [e,←ch]; field_simp

theorem transform_T (ψ : AddChar K ℂ) (u v x : K) :
    ψ (x^2)*vector ψ u v x=vector ψ (u+v) v x := by
  by_cases hv : v=0
  · subst v; by_cases hx : x=0 <;> simp [vector,hx]
  · simp only [vector,if_neg hv]
    rw [show (u+v)/v*x^2=x^2+u/v*x^2 by field_simp;ring,AddChar.map_add_eq_mul]; ring

end
end BSDTheta23Scalar

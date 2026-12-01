import SensitivityCriterion

/-! # Geometrically weighted sensitivity scales around the graph order -/

namespace FriendlyGraph
open Finset Real
open scoped Classical

def scaleDistance (L j : ℕ) := if j≤L then L-j else j-L

/-- A sum of geometric weights on both sides of one pivot is bounded
independently of the number of scales and the location of the pivot. -/
theorem scale_sum (M L : ℕ) {q : ℝ} (lo : 0≤q) (hi : q<1) :
    ∑ j : Fin M, q^scaleDistance L j ≤ 2/(1-q) := by
  classical
  let left := (range M).filter (·≤L)
  let right := (range M).filter (fun j => ¬ j≤L)
  have side (S : Finset ℕ) (f : ℕ → ℕ) (N : ℕ) (maps : ∀ j∈S, f j<N)
      (inj : Set.InjOn f (S : Set ℕ)) : ∑ j∈S, q^(f j) ≤ 1/(1-q) := by
    calc _ = ∑ i∈S.image f, q^i := (sum_image inj).symm
         _ ≤ ∑ i∈range N, q^i := sum_le_sum_of_subset_of_nonneg
              (fun i h => by obtain ⟨j,hj,rfl⟩ := mem_image.mp h; exact mem_range.mpr (maps j hj))
              (fun _ _ _ => pow_nonneg lo _)
         _ ≤ _ := by simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) lo hi)
  have l := side left (scaleDistance L) (L+1) (by intro j hj; simp [scaleDistance,(mem_filter.mp hj).2]) (by
    intro i ai j aj eq
    simp only [scaleDistance,if_pos (mem_filter.mp ai).2,if_pos (mem_filter.mp aj).2] at eq
    have := (mem_filter.mp ai).2; have := (mem_filter.mp aj).2; omega)
  have r := side right (scaleDistance L) M (by
    intro j hj; have := mem_range.mp (mem_filter.mp hj).1
    simp only [scaleDistance,if_neg (mem_filter.mp hj).2]; omega) (by
    intro i ai j aj eq
    have h := (mem_filter.mp ai).2; have g := (mem_filter.mp aj).2
    simp [scaleDistance,h,g] at eq; omega)
  rw [Fin.sum_univ_eq_sum_range (fun j => q^scaleDistance L j) M]
  have partition := sum_filter_add_sum_filter_not (range M) (fun j => j≤L) (fun j => q^scaleDistance L j)
  change (∑ j∈left, q^scaleDistance L j)+(∑ j∈right, q^scaleDistance L j)=_ at partition
  rw [←partition,show 2/(1-q)=1/(1-q)+1/(1-q) by ring]
  exact add_le_add l r

noncomputable def weightBase : ℝ := 17/16

noncomputable def dyadicRate (L j : ℕ) (T : ℝ) : ℝ :=
  (if j≤L then weightBase^(L-j) else (weightBase/2)^(j-L))/T

theorem dyadicRate_pos (L j : ℕ) {T : ℝ} (ht : 0<T) : 0<dyadicRate L j T := by
  dsimp [dyadicRate,weightBase]; split <;> positivity

private theorem sparse_radius {n k : ℕ} {r : ℝ} (hr : 0<r) :
    (classRadius n k r:ℝ)≤1/r+2 := by
  let m := ⌈1/r⌉₊+1
  have bound : classRadius n k r≤ m := min_le_left _ _
  have c := Nat.ceil_lt_add_one (show 0≤1/r from by positivity)
  calc _ ≤ (m:ℝ) := by exact_mod_cast bound
       _ ≤ _ := by dsimp [m]; push_cast; linarith

private theorem dense_radius {n k : ℕ} {r : ℝ} (hr : 0<r) (hk : 0<k) :
    (classRadius n k r:ℝ)≤2*(n:ℝ)/k*(1/r+2)+1 := by
  let m := ⌈1/r⌉₊+1
  have bound : classRadius n k r≤ 2*m*n/k+1 := min_le_right _ _
  have floor : ((2*m*n/k:ℕ):ℝ)≤(2*m*n:ℕ)/k := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr
    exact_mod_cast Nat.div_mul_le_self (2*m*n) k
  have ceil := Nat.ceil_lt_add_one (show 0≤1/r from by positivity)
  have mcap : (m:ℝ)≤1/r+2 := by dsimp [m]; push_cast; linarith
  calc _ ≤ ((2*m*n/k+1:ℕ):ℝ) := by exact_mod_cast bound
       _ ≤ 2*(n:ℝ)/k*m+1 := by push_cast at floor ⊢; linarith [show (2:ℝ)*m*n/k=2*n/k*m by ring]
       _ ≤ _ := by gcongr

theorem dyadic_radius {n L j : ℕ} {T : ℝ} (ht : 0<T) (size : (n:ℝ)≤2*(2:ℝ)^L) :
    (classRadius n (2^j) (dyadicRate L j T):ℝ) ≤
      4*T*(1/weightBase)^scaleDistance L j+9 := by
  have rp := dyadicRate_pos L j ht
  have q : 0<weightBase := by norm_num [weightBase]
  by_cases small : j≤L
  · apply (sparse_radius rp).trans
    rw [dyadicRate,if_pos small,scaleDistance,if_pos small,div_pow,one_pow]
    have unit : 1/(weightBase^(L-j)/T)=T/weightBase^(L-j) := by field_simp
    rw [unit]
    have nz := div_pos ht (pow_pos q (L-j))
    linarith [show 4*T*(1/weightBase^(L-j))=4*(T/weightBase^(L-j)) by ring]
  · have cut : L≤j := by omega
    let d := j-L
    have eq : (2:ℝ)^j=2^L*2^d := by rw [←pow_add]; congr 1; dsimp [d]; omega
    have coeff : 2*(n:ℝ)/(2^j:ℝ) ≤ 4/(2^d:ℝ) := by
      rw [eq]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_right size (show 0≤(2:ℝ)^d by positivity)]
    have rat : dyadicRate L j T = (weightBase/2)^d/T := by simp [dyadicRate,small,d]
    have inv : 1/(dyadicRate L j T)=T*(2:ℝ)^d/weightBase^d := by rw [rat,div_pow]; field_simp
    apply (dense_radius rp (by positivity : 0<2^j)).trans
    simp only [Nat.cast_pow,Nat.cast_ofNat,scaleDistance,if_neg small]
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right coeff (by positivity : 0≤1/dyadicRate L j T+2)) 1)
    rw [inv,div_pow,one_pow]
    change _ ≤ 4*T*(1/weightBase^d)+9
    have lower : 1≤(2:ℝ)^d := one_le_pow₀ (by norm_num)
    have h8 : 8/(2:ℝ)^d ≤ 8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have form : 4/(2:ℝ)^d*(T*2^d/weightBase^d+2) = 4*T*(1/weightBase^d)+8/2^d := by field_simp; ring
    rw [form]; linarith

#print axioms dyadic_radius
end FriendlyGraph

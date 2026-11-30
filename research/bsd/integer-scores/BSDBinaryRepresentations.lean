import BSDBinaryTheta

/-! Finite representation numbers are the Fourier coefficients of the binary theta series. -/
namespace BSDBinaryRepresentations
open BSDBinaryTheta BSDHalfMomentFrequency BSDBinaryGaussian

noncomputable def shell (F : Form) (n : ℕ) : Finset (ℤ × ℤ) :=
  let R : ℤ := (2*n).sqrt
  ((Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R)).filter (fun p ↦ value F p=n)

noncomputable def rep (F : Form) (n : ℕ) : ℕ := (shell F n).card

theorem mem_shell (F : Form) (hr : Reduced F) (n : ℕ) (p : ℤ × ℤ) :
    p ∈ shell F n ↔ value F p=n := by
  rw [shell,Finset.mem_filter,and_iff_right_iff_imp]
  intro eq
  have h := coercive F hr p; rw [eq] at h
  have bound (x : ℤ) (hx : x^2 ≤ 2*(n:ℤ)) :
      x ∈ Finset.Icc (-((2*n).sqrt:ℤ)) ((2*n).sqrt:ℤ) := by
    have he : (x.natAbs:ℤ)^2=x^2 := by rw [Int.natCast_natAbs,sq_abs]
    have hn : x.natAbs^2 ≤ 2*n := by exact_mod_cast (he ▸ hx : (x.natAbs:ℤ)^2 ≤ 2*(n:ℤ))
    have hs := Nat.le_sqrt'.mpr hn
    have hh : |x| ≤ ((2*n).sqrt:ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast hs
    exact Finset.mem_Icc.mpr (abs_le.mp hh)
  exact Finset.mem_product.mpr ⟨bound _ (by linarith [sq_nonneg p.2]),bound _ (by linarith [sq_nonneg p.1])⟩

theorem expansion (F : Form) (hr : Reduced F) {N : ℕ} (hN : 0<N) {t : ℝ} (ht : 0<t) :
    HasSum (fun n : ℕ ↦ (rep F n:ℝ)*Real.exp (-frequency N*n*t)) (series N F t) := by
  let k := frequency N*t
  have hk : 0<k := by dsimp [k,frequency]; positivity
  let f := fun p : ℤ × ℤ ↦ Real.exp (-k*(value F p:ℝ))
  let a := k/(2*Real.pi)
  have ha : 0<a := by dsimp [a]; positivity
  have sm : Summable f := by
    apply Summable.of_norm_bounded ((summable_gauss ha).mul_of_nonneg (summable_gauss ha)
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le))
    intro ⟨x,y⟩
    change ‖Real.exp _‖ ≤ gauss a x*gauss a y
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,gauss,gauss,←Real.exp_add,Real.exp_le_exp]
    have h : (x:ℝ)^2+(y:ℝ)^2 ≤ 2*(value F (x,y):ℝ) := by exact_mod_cast coercive F hr (x,y)
    dsimp only [a,f]; field_simp; linarith only [h]
  have tot : HasSum f (series N F t) := by
    convert sm.hasSum using 1; rw [sm.tsum_prod]; unfold series
    have hu : Summable (Function.uncurry (fun x y : ℤ ↦ f (x,y))) := sm
    rw [←hu.tsum_comm]; apply tsum_congr; intro y; apply tsum_congr; intro x
    dsimp [f,k]; congr 1; ring
  refine (tot.tsum_fiberwise (fun p ↦ (value F p).toNat)).congr_fun fun n ↦ ?_
  rw [tsum_subtype,tsum_eq_sum (s:=shell F n) (fun p hp ↦ ?_)]
  · symm
    calc
      _ = ∑ _p ∈ shell F n, Real.exp (-frequency N*n*t) := by
        apply Finset.sum_congr rfl; intro p hp
        have eq := (mem_shell F hr n p).mp hp
        rw [Set.indicator_of_mem (by simpa [eq] : p∈(fun w ↦ (value F w).toNat) ⁻¹' {n})]
        dsimp [f,k]; rw [eq]; push_cast; congr 1; ring
      _ = _ := by simp [rep]
  · apply Set.indicator_of_notMem
    have h := coercive F hr p
    have hv : 0≤value F p := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    intro e; apply hp; apply (mem_shell F hr n p).mpr; omega

end BSDBinaryRepresentations

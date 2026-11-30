import BSDEisensteinRectangular

/-! The explicit dual coefficient sequence for a periodic Eisenstein lattice sum. -/
namespace BSDEisensteinPoisson
open BSDMordellPrior OMAJ0 OMAF36 BSDEisensteinRectangular
noncomputable section

def scale (N : ℕ) : ℝ := 2*Real.pi/(Real.sqrt 3*N)
def multiplier (N : ℕ) : ℝ := 4/(Real.sqrt 3*N)
def series (c : ℕ → ℝ) (κ t : ℝ) := ∑' n : ℕ, c n * Real.exp (-κ*n*t)
def rawDual (N : ℕ) (ψ : Weight) (m : ℕ) : ℝ :=
  ∑ w ∈ leadF_Q m, OMARN.leadN_T N ψ w.2 w.1 * w.2

def dual (M : ℕ) (a b : Weight) (m : ℕ) : ℝ :=
  multiplier (2*M) * rawDual (2*M) (rectangular a b) m

theorem scale_pos {N : ℕ} (hN : 0<N) : 0 < scale N := by unfold scale; positivity

private theorem primal {M : ℕ} {a b : Weight} (hM : 0<M)
    (ha : OMATW.IsPeriodic2 M a) (hb : OMATW.IsPeriodic2 M b) {t : ℝ} (ht : 0<t) :
    leadF_G (2*M) (rectangular a b) t =
      3*series (fun m ↦ (leadE_latticeCoeff a b m : ℝ)) Real.pi (4*t) := by
  have h := leadF_hasSum_theta (N:=2*M) (by omega) (periodic ha hb) ht
  have hi : Function.Injective (fun n : ℕ ↦ 4*n) := fun _ _ e ↦ by dsimp at e; omega
  have h' := (hi.hasSum_iff (f := fun n : ℕ ↦ ((leadF_lat (rectangular a b) n : ℤ):ℝ)*
    Real.exp (-Real.pi*n*t)) (a := leadF_G (2*M) (rectangular a b) t) (by
      intro n hn
      have h4 : n%4 ≠ 0 := fun h ↦ hn ⟨n/4,by dsimp; omega⟩
      rw [rectangular_zero _ _ h4,Int.cast_zero,zero_mul])).mpr h
  rw [← h'.tsum_eq, series, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [rectangular_four]
  push_cast
  rw [show -Real.pi*(4*(m:ℝ))*t = -Real.pi*m*(4*t) by ring]; ring

private theorem dual_sum {N : ℕ} (hN : 0<N) (ψ : Weight) {t : ℝ} (ht : 0<t) :
    series (rawDual N ψ) Real.pi (1/(3*(N:ℝ)^2*t)) =
      Real.sqrt 3*(N:ℝ)^3*t^2*leadF_G N ψ t := by
  have h := leadF_inversion hN ψ ht
  have hs := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr h
  have hq := leadF_hasSum_fiber (fun w ↦ OMARN.leadN_T N ψ w.2 w.1 * (w.2:ℝ))
    (s := 1/(3*(N:ℝ)^2*t)) (hs.congr_fun (by
      rintro ⟨u,v⟩
      dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
      congr 2; ring))
  exact hq.tsum_eq

/-- Both Fourier series use the same exponential scale. The second series is determined by
a finite sine–cosine transform of the original periodic weights. -/
theorem inversion {M : ℕ} {a b : Weight} (hM : 0<M)
    (ha : OMATW.IsPeriodic2 M a) (hb : OMATW.IsPeriodic2 M b) {t : ℝ} (ht : 0<t) :
    series (fun m ↦ (leadE_latticeCoeff a b m : ℝ)) (scale (2*M)) (1/t) =
      t^2*series (dual M a b) (scale (2*M)) t := by
  let N := 2*M
  have hn : 0<N := by dsimp [N]; omega
  have nr : (0:ℝ)<N := by exact_mod_cast hn
  have h3 : 0<Real.sqrt 3 := by positivity
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  let u : ℝ := 1/(2*Real.sqrt 3*N*t)
  have hu : 0<u := by dsimp [u]; positivity
  have eq := dual_sum hn (rectangular a b) hu
  rw [primal hM ha hb hu] at eq
  let A := series (fun m ↦ (leadE_latticeCoeff a b m : ℝ)) (scale N) (1/t)
  let B := series (rawDual N (rectangular a b)) (scale N) t
  have e1 : series (fun m ↦ (leadE_latticeCoeff a b m : ℝ)) Real.pi (4*u) = A := by
    apply tsum_congr; intro m
    dsimp [u,scale]
    congr 2; ring
  have e2 : series (rawDual N (rectangular a b)) Real.pi (1/(3*(N:ℝ)^2*u)) = B := by
    apply tsum_congr; intro m
    dsimp [u,scale]
    congr 2; field_simp; nlinarith
  rw [e1,e2] at eq
  have main : A = t^2*(multiplier N*B) := by
    dsimp only [u] at eq
    unfold multiplier
    field_simp at eq ⊢
    linear_combination -(Real.sqrt 3/3)*eq + (4*B*t^2/3)*sq
  change A = t^2*_
  rw [main]
  congr 1
  dsimp only [dual,B,N,series]
  rw [← tsum_mul_left]
  apply tsum_congr; intro m; ring

end
end BSDEisensteinPoisson

import BSDQuadraticSplineMoment
import BSDQuadraticSplineCost
import BSDFermatMomentCutoff

/-! A uniform finite test for the second moment of the Fermat twists. -/
namespace BSDFermatQuadraticCriterion
open BSDLogSplineMoment BSDFermatTwistTheta BSDFermatTwistCoefficients BSDFermatSecondOrderTest
open BSDFermatMomentCutoff BSDFermatCentralTest BSDFermatTwistParity

def margin (l u : ℚ) (N L : ℕ) :=
  9*(1-u)^21/(8*u) - (3/(1-1/(1+l))+(L:ℚ)/8)*(1/(1+l))^(N+1)/(l^2*(N+1:ℚ))

theorem lower {P d N L : ℕ} (hp : 0<P) (hn : 0<N) (a : ℕ → ℤ)
    (ha : ∀ j<N, a (j+1)=c d (j+1)) (hv : (BSDQuadraticSpline.run P (adjusted a) N).valid)
    (cost : let r := BSDQuadraticSpline.run P (adjusted a) N
            2*max 0 (-r.linear)+max 0 (-r.mass) ≤ (P:ℤ)*L)
    {l u : ℚ} (hl : 0<l) (lo : (l:ℝ)≤ scale d) (hi : scale d≤(u:ℝ)) (hu : u≤1) :
    (margin l u N L:ℝ) ≤ second d := by
  have pos : (0:ℝ)<l := by exact_mod_cast hl
  apply BSDLogSplineTail.moment_lower (a:=c d) (fun n ↦ by exact_mod_cast bound d n) hl lo hi hu
  have h := BSDQuadraticSplineMoment.prefix_bound hp hn a hv cost (pos.trans_le lo)
  convert h using 2
  apply Finset.sum_congr rfl; intro j hj; rw [ha j (Finset.mem_range.mp hj)]

/-- At the conductor cutoff the budget 75N for signed endpoint errors
fits inside the first coefficient's positive contribution. -/
theorem margin_pos {d N : ℕ} (hd : 84≤d) (hN : d*blocks d≤N+1) :
    0 < margin (1/d) (5/(4*d)) N (75*N) := by
  let D : ℚ := d
  let M : ℚ := N+1
  let u : ℚ := 5/(4*D)
  let q : ℚ := 1/(1+1/D)
  have hd' : (84:ℚ)≤D := by dsimp [D]; exact_mod_cast hd
  have dp : 0<D := by linarith
  have mp : 0<M := by dsimp [M]; positivity
  have dm : D≤M := by
    have b : 1≤blocks d := by unfold blocks; omega
    have h := (Nat.le_mul_of_pos_right d b).trans hN
    dsimp [D,M]; exact_mod_cast h
  have dec : q^(N+1)≤1/(32*D) := geometric_decay hd hN
  have u0 : 0<u := by dsimp [u]; positivity
  have us : 21*u≤1/2 := by dsimp [u]; field_simp; linarith
  have H := one_add_mul_le_pow (a:=-u) (by linarith : (-2:ℚ)≤ -u) 21
  norm_num at H
  have ge : (1/2:ℚ) ≤ (1-u)^21 := by rw [sub_eq_add_neg]; linarith
  have sub : 1-q=1/(D+1) := by dsimp [q]; field_simp; ring
  unfold margin
  change 0 < 9*(1-u)^21/(8*u) - (3/(1-q)+((75*N:ℕ):ℚ)/8)*q^(N+1)/((1/D)^2*M)
  apply sub_pos.mpr
  rw [sub]; push_cast
  have pos : 0≤3/(1/(D+1))+75*(N:ℚ)/8 := by positivity
  calc
    _ ≤ (3/(1/(D+1))+75*(N:ℚ)/8)*(1/(32*D))/((1/D)^2*M) := by gcongr
    _ = 3*(D+1)/32*(D/M)+(75*D/256)*((N:ℚ)/M) := by field_simp; ring
    _ ≤ 3*(D+1)/32*1+(75*D/256)*1 := by
      have nM : (N:ℚ)≤M := by dsimp [M]; linarith
      gcongr <;> apply (div_le_one mp).mpr <;> assumption
    _ < 9*(1/2)/(8*u) := by dsimp [u]; field_simp; linarith
    _ ≤ _ := by gcongr

/-- Only the interval inequalities need testing. The endpoint derivatives are unrestricted. -/
theorem second_positive {d N P : ℕ} (hd : 84≤d) (hN : d*blocks d≤N+1) (hp : 0<P)
    (a : ℕ → ℤ) (ha : ∀ j<N, a (j+1)=c d (j+1))
    (hv : (BSDQuadraticSpline.run P (adjusted a) N).valid) : 0 < second d := by
  have D : (0:ℚ)< d := by exact_mod_cast (by omega : 0<d)
  have b : 1≤blocks d := by unfold blocks; omega
  have hn : 0<N := by have := (Nat.le_mul_of_pos_right d b).trans hN; omega
  have cst := BSDQuadraticSplineCost.endpoint P a N fun j hj ↦ by
    rw [ha j hj]
    have h := (abs_le.mp (bound d (j+1))).1
    push_cast at h; linarith only [h]
  obtain ⟨lo,hi⟩ := BSDFermatTwoMoments.scale_interval d (1/d) (5/(4*d)) (by omega)
    (by positivity) (by positivity) (by field_simp; linarith) (by field_simp; linarith)
  have u1 : 5/(4*(d:ℚ))≤1 := (div_le_one (by positivity)).mpr (by
    have h : (84:ℚ)≤d := by exact_mod_cast hd
    linarith)
  exact (Rat.cast_pos.mpr (margin_pos hd hN)).trans_le (lower hp hn a ha hv cst (by positivity) lo hi u1)

theorem weakBSD {D : ℤ} (h4 : D%4=1) (hs : Squarefree D.natAbs) (away : Away D.natAbs)
    (h3 : D.natAbs%3=1) (rank : Module.finrank ℤ (E D).Point=2) (central : score D.natAbs=0)
    {P N : ℕ} (hd : 84≤D.natAbs) (hN : D.natAbs*blocks D.natAbs≤N+1) (hp : 0<P)
    (a : ℕ → ℤ) (ha : ∀ j<N, a (j+1)=c D.natAbs (j+1))
    (hv : (BSDQuadraticSpline.run P (adjusted a) N).valid) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (E D) :=
  (weakBSD_rank_two_iff h4 hs away h3 rank).mpr ⟨central,(second_positive hd hN hp a ha hv).ne'⟩

end BSDFermatQuadraticCriterion

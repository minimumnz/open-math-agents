import BSDLogSplineTail
import BSDFermatSecondOrderTest

/-! A uniform Fourier cutoff for the rank-two Fermat twist test. Once a
prefix of this length passes the signed arithmetic test, the tail is small
enough at every admissible conductor. -/
namespace BSDFermatMomentCutoff
open BSDLogSplineMoment BSDLogSplineCertificate BSDFermatTwistTheta BSDFermatTwistParity
open BSDFermatTwistCoefficients BSDFermatSecondOrderTest BSDFermatCentralTest

def blocks (d : ℕ) := 6+Nat.log 2 d

private theorem blocks_large (d : ℕ) : 32*d ≤ 2^blocks d := by
  have h := Nat.lt_pow_succ_log_self (b:=2) (by decide : 1<2) d
  unfold blocks
  rw [show 6+Nat.log 2 d=5+(Nat.log 2 d+1) by omega,pow_add]
  exact Nat.mul_le_mul_left 32 h.le

theorem geometric_decay {d N : ℕ} (hd : 84≤ d) (hN : d*blocks d≤ N+1) :
    (1/(1+1/(d:ℚ)))^(N+1) ≤ 1/(32*(d:ℚ)) := by
  let D : ℚ := d
  let q : ℚ := 1/(1+1/D)
  have D84 : 84≤ D := by dsimp [D]; exact_mod_cast hd
  have pos : 0< D := by linarith
  have q0 : 0< q := by dsimp [q]; positivity
  have q1 : q≤1 := (div_le_one (by positivity : (0:ℚ)<1+1/D)).mpr (by linarith [one_div_pos.mpr pos])
  have dd : D*(1/D)=1 := by field_simp
  have half : q^d≤1/2 := by
    have H := one_add_mul_le_pow (by linarith [one_div_pos.mpr pos] : (-2:ℚ)≤1/D) d
    change 1+D*(1/D)≤_ at H
    rw [dd] at H
    dsimp [q]; rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  change q^(N+1)≤1/(32*D)
  calc
    q^(N+1) ≤ q^(d*blocks d) := pow_le_pow_of_le_one q0.le q1 hN
    _ = (q^d)^(blocks d) := pow_mul _ _ _
    _ ≤ (1/2)^(blocks d) := pow_le_pow_left₀ (by positivity) half _
    _ ≤ 1/(32*D) := by
        rw [div_pow,one_pow]
        apply one_div_le_one_div_of_le (by positivity)
        dsimp [D]; exact_mod_cast blocks_large d

theorem tail_check {d N : ℕ} (hd : 84≤ d) (hN : d*blocks d≤ N+1) :
    let l : ℚ := 1/d
    let u : ℚ := 2/d
    3*(1/(1+l))^(N+1)/(l^2*(N+1:ℚ)*(1-1/(1+l))) < 9*(1-u)^21/(8*u) := by
  let D : ℚ := d
  let q : ℚ := 1/(1+1/D)
  have D84 : 84≤ D := by dsimp [D]; exact_mod_cast hd
  have pos : 0< D := by linarith
  have decay : q^(N+1)≤1/(32*D) := geometric_decay hd hN
  have hn : D ≤ (N:ℚ)+1 := by
    have hm : 1≤ blocks d := by unfold blocks; omega
    have le := (Nat.le_mul_of_pos_right d hm).trans hN
    dsimp [D]; exact_mod_cast le
  have np : (0:ℚ)<(N:ℚ)+1 := by positivity
  have ge : (1/2:ℚ)≤(1-2/D)^21 := by
    have H := one_add_mul_le_pow (a:=-(2/D)) (by rw [neg_le_neg_iff]; apply (div_le_iff₀ pos).mpr; linarith) 21
    have l : (42:ℚ)/D ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
    norm_num at H
    rw [←sub_eq_add_neg,show 21*(2/D)=42/D by ring] at H
    linarith
  have sub : 1-q=1/(D+1) := by dsimp [q]; field_simp; ring
  change 3*q^(N+1)/((1/D)^2*((N:ℚ)+1)*(1-q)) < 9*(1-2/D)^21/(8*(2/D))
  rw [sub]
  calc
    _ = 3*q^(N+1)*D^2*(D+1)/((N:ℚ)+1) := by field_simp
    _ ≤ 3*(1/(32*D))*D^2*(D+1)/D := by gcongr
    _ = 3*(D+1)/32 := by field_simp
    _ < 9*(1/2)/(8*(2/D)) := by field_simp; linarith
    _ ≤ _ := by gcongr

/-- For d ≥ 84 the tail and scale conditions depend only on the cutoff.
The remaining certificate consists entirely of finite integer inequalities. -/
theorem second_positive {d N P : ℕ} (hd : 84≤ d) (hN : d*blocks d≤ N+1) (hp : 0< P)
    (a : ℕ → ℤ) (ha : ∀ j< N, a (j+1)=c d (j+1))
    (valid : (run P (adjusted a) N).valid) (slope : 0≤(run P (adjusted a) N).slope) :
    0 < second d := by
  have hb : 1≤ blocks d := by unfold blocks; omega
  have hn : 0< N := by have := (Nat.le_mul_of_pos_right d hb).trans hN; omega
  have D : (0:ℚ)< d := by exact_mod_cast (by omega : 0< d)
  obtain ⟨lo,hi⟩ := BSDFermatTwoMoments.scale_interval d (1/d) (2/d) (by omega)
    (by positivity) (by positivity) (by field_simp; linarith) (by field_simp; linarith)
  have lpos : (0:ℝ)<((1/(d:ℚ):ℚ):ℝ) := by exact_mod_cast (by positivity : (0:ℚ)<1/d)
  apply BSDLogSplineTail.positive (a:=c d) (fun n ↦ by exact_mod_cast bound d n) (by positivity)
    lo hi ((div_le_one D).mpr (by exact_mod_cast (by omega : 2≤ d))) N _ (tail_check hd hN)
  have H := prefix_bound hp hn a valid slope (lpos.trans_le lo)
  convert H using 2
  apply Finset.sum_congr rfl; intro j hj; rw [ha _ (Finset.mem_range.mp hj)]

theorem weakBSD {D : ℤ} (h4 : D%4=1) (hs : Squarefree D.natAbs) (away : Away D.natAbs)
    (h3 : D.natAbs%3=1) (rank : Module.finrank ℤ (E D).Point=2) (central : score D.natAbs=0)
    {N P : ℕ} (hd : 84≤ D.natAbs) (hN : D.natAbs*blocks D.natAbs≤ N+1) (hp : 0< P)
    (a : ℕ → ℤ) (ha : ∀ j< N, a (j+1)=c D.natAbs (j+1))
    (valid : (run P (adjusted a) N).valid) (slope : 0≤(run P (adjusted a) N).slope) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (E D) :=
  (weakBSD_rank_two_iff h4 hs away h3 rank).mpr ⟨central,(second_positive hd hN hp a ha valid slope).ne'⟩

end BSDFermatMomentCutoff

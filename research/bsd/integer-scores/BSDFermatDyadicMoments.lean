import BSDFermatMomentObstruction

/-! Regrouping the Fourier coefficients at indices n,4n,16n,... preserves
their initial sign in the second logarithmic moment of every odd Fermat twist. -/
namespace BSDFermatDyadicMoments
open BSDFermatTwistTheta BSDSecondIntegral BSDFermatMomentObstruction
open BSDMordellPrior OMAJ0 OMAF36

private theorem base_four (n : ℕ) : (BSDMordellScaling.curve (16:ℚ)).LFunction (4*n)=
    -2*(BSDMordellScaling.curve (16:ℚ)).LFunction n := by
  let F (w : ℤ × ℤ) := if w.1%3=1 ∧ w.2%3=0 then w.1 else 0
  let up (w : ℤ × ℤ) := (-2*w.1,-2*w.2)
  let down (w : ℤ × ℤ) := (-(w.1/2),-(w.2/2))
  have hu (w : ℤ × ℤ) (hw : w∈leadE_fiber n) : up w∈leadE_fiber (4*n) := by
    rw [leadE_mem_fiber]; dsimp [up]; linear_combination 4*(leadE_mem_fiber.mp hw)
  have hd (w : ℤ × ℤ) (hw : w∈leadE_fiber (4*n)) : up (down w)=w := by
    have e := congrArg (Int.cast : ℤ → ZMod 2) (leadE_mem_fiber.mp hw)
    push_cast at e
    rw [show (4:ZMod 2)=0 by decide,zero_mul] at e
    have localTest : ∀ a b : ZMod 2, a^2-a*b+b^2=0 → a=0 ∧ b=0 := by decide
    obtain ⟨a,b⟩ := localTest _ _ e
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at a b
    apply Prod.ext <;> dsimp [up,down] <;> omega
  have bij := leadF_sum_reindex (s:=leadE_fiber n) (t:=leadE_fiber (4*n)) F up down
    (fun w hw _ ↦ ⟨hu w hw,by apply Prod.ext <;> dsimp [up,down] <;> omega⟩)
    (fun w hw _ ↦ ⟨by
      have eq := leadE_mem_fiber.mp hw
      rw [←hd w hw] at eq
      rw [leadE_mem_fiber]; dsimp only [up] at eq; push_cast at eq; nlinarith,hd w hw⟩)
  have wt (w : ℤ × ℤ) : F (up w)= -2*F w := by
    dsimp [F,up]; split_ifs <;> omega
  simp only [BSDFermatCubicCoefficients.coeff]
  change (∑ w ∈ leadE_fiber (4*n), F w) = -2*(∑ w ∈ leadE_fiber n, F w)
  rw [bij,Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ wt w

theorem coefficient_four {d : ℕ} (hd : Odd d) (n : ℕ) : c d (4*n)= -2*c d n := by
  have cop := Nat.coprime_two_right.mpr hd
  have h : jacobiSym (4:ℤ) d=1 := by
    rw [show (4:ℤ)=2^2 by decide,jacobiSym.pow_left]
    exact jacobiSym.sq_one (by change Nat.Coprime 2 d; exact cop.symm)
  simp only [c,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,h,one_mul,base_four]; ring

theorem coefficient_tower {d : ℕ} (hd : Odd d) (n j : ℕ) : c d (4^j*n)=(-2)^j*c d n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_assoc,coefficient_four hd,ih,pow_succ',mul_assoc]

noncomputable def term (k : ℝ) (j : ℕ) := (-2:ℝ)^j*J (4^j*k)

private theorem shift (k : ℝ) (j : ℕ) : term k (j+1) = -2*term (4*k) j := by
  unfold term; rw [pow_succ,pow_succ,mul_assoc]; ring

private theorem finite_bounds (N : ℕ) {k : ℝ} (hk : 0<k) :
    J k/2 ≤ ∑ j ∈ Finset.range (N+1), term k j ∧ (∑ j ∈ Finset.range (N+1), term k j) ≤ J k := by
  induction N generalizing k with
  | zero => simp [term]; linarith [BSDSecondIntegral.nonneg k]
  | succ N ih =>
    rw [Finset.sum_range_succ']; simp only [shift,← Finset.mul_sum]
    rw [show term k 0=J k by simp [term]]
    obtain ⟨lo,hi⟩ := ih (k:=4*k) (by positivity)
    constructor <;> linarith [kernel_dilation (m:=4) hk (by norm_num),BSDSecondIntegral.nonneg (4*k)]

private theorem summable (k : ℝ) (hk : 0<k) : Summable (term k) := by
  have bound (j : ℕ) : ‖term k j‖ ≤ (1/2:ℝ)^j*J k := by
    have ge : (1:ℝ)≤4^j := one_le_pow₀ (by norm_num)
    have h := kernel_dilation hk ge
    rw [term,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (BSDSecondIntegral.nonneg _)]
    rw [div_pow,one_pow]; rw [show |(-2:ℝ)|=2 by norm_num]
    calc
      2^j*J (4^j*k) ≤ J k/2^j := (le_div_iff₀ (by positivity)).mpr (by
        rw [show (2:ℝ)^j*J (4^j*k)*2^j=4^j*J (4^j*k) by
          rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; ring]; exact h)
      _ = (1/2^j)*J k := by ring
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_right _) bound

/-- The complete sum at powers of four retains between half and all of the
undilated moment for every positive scale. -/
theorem tower_bounds {k : ℝ} (hk : 0<k) :
    J k/2 ≤ ∑' j, term k j ∧ (∑' j, term k j) ≤ J k := by
  have lim := ((summable k hk).hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  exact ⟨ge_of_tendsto' lim (fun n ↦ (finite_bounds n hk).1),le_of_tendsto' lim (fun n ↦ (finite_bounds n hk).2)⟩

/-- The whole tower of actual Fourier terms reduces to the initial coefficient
times a strictly positive weight. -/
theorem contribution {d : ℕ} (hd : Odd d) (n : ℕ) (k : ℝ) :
    (∑' j : ℕ, (c d (4^j*n):ℝ)*J (k*((4^j*n:ℕ):ℝ))) =
      (c d n:ℝ)*(∑' j, term (k*n) j) := by
  rw [←tsum_mul_left]
  apply tsum_congr; intro j
  rw [coefficient_tower hd]; push_cast
  unfold term
  rw [show k*(4^j*(n:ℝ))=4^j*(k*n) by ring]
  ring

/-- At positive indices the sign of the whole contribution is exactly the
sign of the initial Fourier coefficient. -/
theorem contribution_pos_iff {d : ℕ} (hd : Odd d) {n : ℕ} (hn : 0<n) {k : ℝ} (hk : 0<k) :
    0 < (∑' j : ℕ, (c d (4^j*n):ℝ)*J (k*((4^j*n:ℕ):ℝ))) ↔ 0 < c d n := by
  rw [contribution hd]
  have hx : 0<k*(n:ℝ) := by positivity
  have hJ : 0<J (k*n) := lt_of_lt_of_le (by positivity) (BSDSecondIntegral.lower hx)
  have weight := lt_of_lt_of_le (half_pos hJ) (tower_bounds hx).1
  rw [mul_pos_iff_of_pos_right weight]
  exact_mod_cast Iff.rfl

end BSDFermatDyadicMoments

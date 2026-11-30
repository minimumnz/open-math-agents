import BSDBinaryRepresentations
import BSDSerreExpansion

/-! Holomorphic binary theta series from their finite representation counts. -/
namespace BSDBinaryHolomorphic
open UpperHalfPlane BSDBinaryRepresentations BSDBinaryTheta Filter Complex
open scoped PowerSeries Manifold Topology
noncomputable section
local notation "Q" => Function.Periodic.qParam

theorem count_bound (F : Form) (n : ℕ) : rep F n ≤ 16*n+1 := by
  let r := (2*n).sqrt
  have h : rep F n ≤ (2*r+1)^2 := by
    calc
      _ ≤ ((Finset.Icc (-(r:ℤ)) (r:ℤ)) ×ˢ Finset.Icc (-(r:ℤ)) (r:ℤ)).card := Finset.card_filter_le ..
      _ = _ := by
        simp only [Finset.card_product,Int.card_Icc,pow_two]
        congr 1 <;> omega
  have h₁ : r*r≤2*n := Nat.sqrt_le _
  have h₂ : r≤2*n := Nat.sqrt_le_self _
  nlinarith

def scalar (F : Form) : FormalMultilinearSeries ℂ ℂ ℂ :=
  .ofScalars ℂ fun n ↦ (rep F n:ℂ)

def theta (F : Form) (z : ℍ) := (scalar F).sum (Q 1 z)

theorem radius (F : Form) : 1≤(scalar F).radius := by
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  lift r to NNReal using hr.ne_top
  have h : ‖(r:ℝ)‖<1 := by simpa using hr
  have a := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left (16:ℝ)
  have b := summable_geometric_of_norm_lt_one h
  apply FormalMultilinearSeries.le_radius_of_summable
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ (a.add b)
  intro n
  simp only [scalar,FormalMultilinearSeries.ofScalars_norm,Complex.norm_natCast,pow_one]
  have H : (rep F n:ℝ)≤16*n+1 := by exact_mod_cast count_bound F n
  nlinarith only [mul_le_mul_of_nonneg_right H (pow_nonneg r.coe_nonneg n)]

theorem disk {F : Form} {q : ℂ} (hq : ‖q‖<1) : q∈Metric.eball 0 (scalar F).radius := by
  apply lt_of_lt_of_le _ (radius F)
  simpa [edist_dist] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr hq

theorem holomorphic (F : Form) : MDiff (theta F) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun w : ℂ ↦ (scalar F).sum (Q 1 w)) upperHalfPlaneSet := by
    intro w hw
    exact (((scalar F).analyticOnNhd _ (disk (Function.Periodic.norm_qParam_lt_one one_pos hw))).differentiableAt.comp w
      (Function.Periodic.differentiable_qParam (h:=1) w)).differentiableWithinAt
  apply h.congr
  intro w hw
  simp [theta,UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem hasSum (F : Form) (z : ℍ) : HasSum (fun n : ℕ ↦ (rep F n:ℂ) • Q 1 z^n) (theta F z) := by
  simpa [theta,scalar,FormalMultilinearSeries.ofScalars_apply_eq,mul_comm] using
    (scalar F).hasSum (disk (Function.Periodic.norm_qParam_lt_one one_pos z.im_pos))

theorem at_infty (F : Form) : IsBoundedAtImInfty (theta F) :=
  isBoundedAtImInfty_of_hasSum_qExpansion one_pos (hasSum F)

theorem expansion (F : Form) (n : ℕ) : (qExpansion 1 (theta F)).coeff n=rep F n := by
  have hz := disk (F:=F) (q:=0) (by norm_num : ‖(0:ℂ)‖<1)
  have an : AnalyticAt ℂ (scalar F).sum 0 := (scalar F).analyticOnNhd 0 hz
  have germ := BSDSerreExpansion.cusp_germ (h:=1) (f:=theta F) (g:=(scalar F).sum) one_pos an.continuousAt (fun _ ↦ rfl)
  have ac : AnalyticAt ℂ (cuspFunction 1 (theta F)) 0 := an.congr germ.symm
  let f : C(ℍ,ℂ) := ⟨theta F,(holomorphic F).continuous⟩
  exact (qExpansion_coeff_unique f one_pos ac (c:=fun i ↦ (rep F i:ℂ)) (hasSum F) n).symm

end
end BSDBinaryHolomorphic

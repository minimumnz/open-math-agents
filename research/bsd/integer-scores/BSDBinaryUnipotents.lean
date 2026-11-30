import BSDBinaryComplexFricke
import BSDLevel92Theta

/-! Two explicit generators acting on the discriminant −23 theta series and
their dilations. These give upper and lower unipotent transformations. -/
namespace BSDBinaryUnipotents
open BSDBinaryHolomorphic BSDBinaryComplexFricke BSDBinaryTheta BSDLevel92Theta
open Complex Real Function
open scoped Topology
noncomputable section

def valueAt (F : Form) (z : ℂ) := (scalar F).sum (Periodic.qParam 1 z)

theorem translate (F : Form) (z : ℂ) : valueAt F (z+1)=valueAt F z := by
  simp [valueAt,Periodic.qParam,mul_add,Complex.exp_add]

theorem fricke {N : ℕ} (hN : 0<N) (F : Form) (red : Reduced F)
    (discN : disc F=(N:ℤ)) {z : ℂ} (hz : 0<z.im) :
    valueAt F (-(N*z)⁻¹) = -(Complex.I*(Real.sqrt N:ℝ)*z)*valueAt F z := by
  let s := Real.sqrt N
  have hp : 0<s := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hsq : (s:ℂ)^2=N := by exact_mod_cast Real.sq_sqrt (show 0≤(N:ℝ) by positivity)
  have nz : (s:ℂ)≠0 := by exact_mod_cast hp.ne'
  have dn : (N:ℝ)=(1:ℝ)^2*disc F := by simp [discN]
  have hi : 0<((s:ℂ)*z).im := by simpa [Complex.mul_im] using mul_pos hp hz
  have h := transform hN F red one_pos dn hi
  change valueAt F (-((s:ℂ)*z)⁻¹/s)=_ * valueAt F (((1:ℝ):ℂ)^2*((s:ℂ)*z)/s) at h
  have zy : z≠0 := by intro e; simp [e] at hz
  have e : -((s:ℂ)*z)⁻¹/s=-(N*z)⁻¹ := by rw [←hsq]; field_simp
  rw [e,show (((1:ℝ):ℂ)^2*((s:ℂ)*z)/s)=z by push_cast; field_simp] at h
  convert h using 1
  push_cast
  ring

private theorem fricke_pos {N : ℕ} (hN : 0<N) {z : ℂ} (hz : 0<z.im) :
    0<(-(N*z)⁻¹).im := by
  have pos : 0<((N:ℂ)*z).im := by simpa [Complex.mul_im] using mul_pos (by exact_mod_cast hN : 0<(N:ℝ)) hz
  simpa using (⟨_,pos⟩ : UpperHalfPlane).im_inv_neg_coe_pos

theorem lower_multiple (m : ℕ) {N : ℕ} (hN : 0<N) (F : Form) (red : Reduced F)
    (discN : disc F=(N:ℤ)) {z : ℂ} (hz : 0<z.im) :
    valueAt F (z/(1+(m:ℂ)*N*z))=(1+(m:ℂ)*N*z)*valueAt F z := by
  let w : ℂ := -(N*z)⁻¹
  have hw : 0<w.im := fricke_pos hN hz
  have hsub : 0<(w-(m:ℂ)).im := by simpa
  have zw : z≠0 := by intro e; simp [e] at hz
  have nw : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have sub : w-(m:ℂ)≠0 := by intro e; simp [e] at hsub
  have good : 1+(m:ℂ)*N*z≠0 := by
    intro e; apply sub; dsimp [w]; field_simp; linear_combination -e
  have change_arg : -(N*(w-(m:ℂ)))⁻¹=z/(1+(m:ℂ)*N*z) := by
    apply (eq_div_iff good).mpr
    rw [neg_mul,neg_eq_iff_eq_neg,inv_mul_eq_div]
    apply (div_eq_iff (mul_ne_zero nw sub)).mpr
    dsimp [w]; field_simp; ring
  have h := fricke hN F red discN hsub
  rw [change_arg,show valueAt F (w-(m:ℂ))=valueAt F w by
      have per : Periodic (valueAt F) (1:ℂ) := translate F
      simpa using ((per.nat_mul m) (w-(m:ℂ))).symm,
    show valueAt F w=_ from fricke hN F red discN hz] at h
  rw [h]
  have sq : ((Real.sqrt N:ℝ):ℂ)^2=N := by exact_mod_cast Real.sq_sqrt (show 0≤(N:ℝ) by positivity)
  dsimp [w]; field_simp; ring_nf; simp [Complex.I_sq,sq]; ring

/-- All six theta components at arguments z, 2z and 4z transform by the same
factor under the lower unipotent matrix with lower-left entry 92. -/
theorem level92 (F : Form) (hF : F=U ∨ F=V) (d : ℕ) (hd : d∣4) {z : ℂ} (hz : 0<z.im) :
    valueAt F (d*(z/(1+92*z)))=(1+92*z)*valueAt F (d*z) := by
  have pos : 0<d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hi : 0<((d:ℂ)*z).im := by simpa [Complex.mul_im] using mul_pos (by exact_mod_cast pos : 0<(d:ℝ)) hz
  have red : Reduced F := by rcases hF with rfl|rfl <;> norm_num [U,V,Reduced]
  have discN : disc F=(23:ℤ) := by rcases hF with rfl|rfl <;> norm_num [U,V,disc]
  have H := lower_multiple (4/d) (N:=23) (by decide) F red discN hi
  have cc : ((4/d:ℕ):ℂ)*d=4 := by exact_mod_cast Nat.div_mul_cancel hd
  rw [show ((4/d:ℕ):ℂ)*(23:ℕ)*((d:ℂ)*z)=92*z by push_cast; linear_combination (23*z)*cc] at H
  simpa only [mul_div_assoc] using H

end
end BSDBinaryUnipotents

import Critical
namespace FriendlyGaussian
open Real Filter Set
open scoped Topology

noncomputable def fb (b z : ℝ) := exp (-z^2/b)/(2*π*√(b*(1-b)))
noncomputable def fz (b z : ℝ) := -2*exp (-z^2)*Q (aspect b*z)/√π
noncomputable def fbb (b z : ℝ) := fb b z*(z^2/b^2-1/(2*b)+1/(2*(1-b)))
noncomputable def fbz (b z : ℝ) := (-2*z/b)*fb b z
noncomputable def fzz (b z : ℝ) := -2*z*fz b z+2*aspect b/π*exp (-z^2/b)

theorem fb_threshold (b z : ℝ) : HasDerivAt (fb b) (fbz b z) z := by
  have h := ((((((hasDerivAt_id z).pow 2).neg.div_const b).exp).div_const (2*π*√(b*(1-b)))))
  apply h.congr_deriv
  simp [fbz,fb]; ring

theorem fb_overlap {b : ℝ} (lo : 0<b) (hi : b<1) (z : ℝ) :
    HasDerivAt (fun s => fb s z) (fbb b z) b := by
  have t := hasDerivAt_id b
  have w := t.mul (t.const_sub 1)
  have d := (w.sqrt (mul_pos lo (sub_pos.mpr hi)).ne').const_mul (2*π)
  have n := ((hasDerivAt_const b (-z^2)).div t lo.ne').exp
  have h := n.div d (by dsimp; positivity [sub_pos.mpr hi])
  apply h.congr_deriv
  let E := exp (-z^2/b)
  let r := √(b*(1-b))
  have rs : r^2=b*(1-b) := sq_sqrt (mul_pos lo (sub_pos.mpr hi)).le
  have rp : 0<r := sqrt_pos.mpr (mul_pos lo (sub_pos.mpr hi))
  change (E*((0*b-(-z^2)*1)/b^2)*(2*π*r) - E*(2*π*((1*(1-b)+b*(-1))/(2*r)))) /
    (2*π*r)^2 = E/(2*π*r)*(z^2/b^2-1/(2*b)+1/(2*(1-b)))
  have dr : 2*π*((1*(1-b)+b*(-1))/(2*r))=(2*π*r)*(1/(2*b)-1/(2*(1-b))) := by
    field_simp [rp.ne',lo.ne',(sub_pos.mpr hi).ne']
    linear_combination (2*b-1)*rs
  rw [dr]
  field_simp [rp.ne',lo.ne',pi_pos.ne',(sub_pos.mpr hi).ne']
  ring

theorem fz_threshold {b : ℝ} (lo : 0<b) (hi : b<1) (z : ℝ) :
    HasDerivAt (fz b) (fzz b z) z := by
  have de := (((hasDerivAt_id z).pow 2).neg.exp).const_mul (-2)
  have dq := (Q_derivative _).comp z ((hasDerivAt_id z).const_mul (aspect b))
  apply ((de.mul dq).div_const (√π)).congr_deriv
  have asq : (aspect b)^2=(1-b)/b := sq_sqrt (div_nonneg (sub_nonneg.mpr hi.le) lo.le)
  have ex : exp (-z^2)*exp (-(aspect b*z)^2)=exp (-z^2/b) := by
    rw [← exp_add]; congr 1
    rw [mul_pow,asq]; field_simp; ring
  change ((-2*(exp (-z^2)*(-(2*z^1*1))))*Q (aspect b*z)+
    (-2*exp (-z^2))*((-exp (-(aspect b*z)^2)/√π)*(aspect b*1)))/√π = _
  calc
    _ = -2*z*fz b z + 2*aspect b/(√π)^2*(exp (-z^2)*exp (-(aspect b*z)^2)) := by
      unfold fz; ring
    _ = _ := by rw [ex,sq_sqrt pi_pos.le]; rfl

theorem fz_overlap {b : ℝ} (lo : 0<b) (hi : b<1) (z : ℝ) :
    HasDerivAt (fun s => fz s z) (fbz b z) b := by
  have pos := div_pos (sub_pos.mpr hi) lo
  have ap : 0<aspect b := sqrt_pos.mpr pos
  have asq : (aspect b)^2=(1-b)/b := sq_sqrt pos.le
  have root : √(b*(1-b))=b*aspect b := by
    apply (sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    calc _ = b^2*((1-b)/b) := by field_simp
         _ = _ := by rw [← asq]; ring
  have da := ((((hasDerivAt_id b).const_sub (1:ℝ)).div (hasDerivAt_id b) lo.ne').sqrt pos.ne')
  have a' : HasDerivAt aspect (-1/(2*b^2*aspect b)) b := by
    apply da.congr_deriv
    change ((-1*b-(1-b)*1)/b^2)/(2*aspect b) = _
    field_simp [lo.ne',ap.ne']; ring
  have dq := (Q_derivative (aspect b*z)).comp b (a'.mul_const z)
  apply ((dq.const_mul (-2*exp (-z^2))).div_const (√π)).congr_deriv
  have ex : exp (-z^2)*exp (-(aspect b*z)^2)=exp (-z^2/b) := by
    rw [← exp_add]; congr 1
    rw [mul_pow,asq]; field_simp; ring
  change -2*exp (-z^2)*((-exp (-(aspect b*z)^2)/√π)*(-1/(2*b^2*aspect b)*z))/√π = _
  calc _ = (-z/(b^2*aspect b*(√π)^2))*(exp (-z^2)*exp (-(aspect b*z)^2)) := by ring
       _ = _ := by rw [ex,sq_sqrt pi_pos.le]; unfold fbz fb; rw [root]; ring

private theorem along_path {f p q : ℝ → ℝ → ℝ} {B Z : ℝ → ℝ} {t db dz : ℝ}
    (hB : HasDerivAt B db t) (hZ : HasDerivAt Z dz t) (lo : 0<B t) (hi : B t<1)
    (hp : ∀ b z, 0<b → b<1 → HasDerivAt (fun s => f s z) (p b z) b)
    (hq : ∀ b z, 0<b → b<1 → HasDerivAt (f b) (q b z) z)
    (cp : ContinuousAt (Function.uncurry p) (B t,Z t))
    (cq : ContinuousAt (Function.uncurry q) (B t,Z t)) :
    HasDerivAt (fun u => f (B u) (Z u)) (p (B t) (Z t)*db+q (B t) (Z t)*dz) t := by
  let L (v : ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have cL : Continuous L := by unfold L; fun_prop
  have near : ∀ᶠ v : ℝ × ℝ in 𝓝 (B t,Z t), v.1 ∈ Ioo 0 1 :=
    continuous_fst.continuousAt (Ioo_mem_nhds lo hi)
  have joint := hasStrictFDerivAt_uncurry_coprod (f := f)
    (f₁ := fun b z => L (p b z)) (f₂ := fun b z => L (q b z))
    (near.mono fun v hv => (hp v.1 v.2 hv.1 hv.2).hasFDerivAt)
    (near.mono fun v hv => (hq v.1 v.2 hv.1 hv.2).hasFDerivAt)
    (cL.continuousAt.comp cp) (cL.continuousAt.comp cq)
  have path := joint.hasFDerivAt.comp_hasDerivAt t (hB.prodMk hZ)
  change HasDerivAt (fun u => f (B u) (Z u)) (db*p (B t) (Z t)+dz*q (B t) (Z t)) t at path
  simpa only [mul_comm] using path

@[local fun_prop] private theorem qcont : Continuous Q :=
  continuous_iff_continuousAt.mpr (fun x => (Q_derivative x).continuousAt)

private theorem fb_cont {b z : ℝ} (lo : 0<b) (hi : b<1) :
    ContinuousAt (Function.uncurry fb) (b,z) := by
  unfold Function.uncurry fb
  fun_prop (disch := first | positivity [sub_pos.mpr hi] | exact lo.ne')

private theorem fz_cont {b z : ℝ} (lo : 0<b) :
    ContinuousAt (Function.uncurry fz) (b,z) := by
  unfold Function.uncurry fz aspect
  fun_prop (disch := first | positivity | exact lo.ne')

theorem overlap_path {B Z : ℝ → ℝ} {t db dz : ℝ}
    (hB : HasDerivAt B db t) (hZ : HasDerivAt Z dz t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => overlap (B u) (Z u)) (fb (B t) (Z t)*db+fz (B t) (Z t)*dz) t :=
  along_path hB hZ lo hi (fun _ z l h => overlap_derivative l h z)
    (fun b z _ _ => overlap_threshold b z) (fb_cont lo hi) (fz_cont lo)

private theorem fbz_cont {b z : ℝ} (lo : 0<b) (hi : b<1) :
    ContinuousAt (Function.uncurry fbz) (b,z) := by
  unfold Function.uncurry fbz fb
  fun_prop (disch := first | positivity [sub_pos.mpr hi] | exact lo.ne')

theorem fb_path {B Z : ℝ → ℝ} {t db dz : ℝ}
    (hB : HasDerivAt B db t) (hZ : HasDerivAt Z dz t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => fb (B u) (Z u)) (fbb (B t) (Z t)*db+fbz (B t) (Z t)*dz) t := by
  apply along_path hB hZ lo hi (fun _ z l h => fb_overlap l h z)
    (fun b z _ _ => fb_threshold b z) _ (fbz_cont lo hi)
  unfold Function.uncurry fbb fb
  fun_prop (disch := first | positivity [sub_pos.mpr hi] | exact lo.ne')

theorem fz_path {B Z : ℝ → ℝ} {t db dz : ℝ}
    (hB : HasDerivAt B db t) (hZ : HasDerivAt Z dz t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => fz (B u) (Z u)) (fbz (B t) (Z t)*db+fzz (B t) (Z t)*dz) t := by
  apply along_path hB hZ lo hi (fun _ z l h => fz_overlap l h z)
    (fun _ z l h => fz_threshold l h z) (fbz_cont lo hi)
  unfold Function.uncurry fzz fz aspect
  fun_prop (disch := first | positivity [sub_pos.mpr hi] | exact lo.ne')

noncomputable def Gxx (b z : ℝ) :=
  -4+2*b*(fzz b z/overlap b z-(fz b z/overlap b z)^2)
noncomputable def Gbx (b z : ℝ) :=
  2*fz b z/overlap b z+2*b*(fbz b z/overlap b z-(fz b z/overlap b z)*(fb b z/overlap b z))
noncomputable def Gbb (b z : ℝ) :=
  4*fb b z/overlap b z+2*b*(fbb b z/overlap b z-(fb b z/overlap b z)^2)

noncomputable def termSlope (γ db dx b x : ℝ) :=
  -4*x*dx + 2*db*log (overlap b (γ+x)) +
    2*b*((fb b (γ+x)*db+fz b (γ+x)*dx)/overlap b (γ+x))

theorem term_path {B X : ℝ → ℝ} {t db dx : ℝ} (γ : ℝ)
    (hB : HasDerivAt B db t) (hX : HasDerivAt X dx t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => scoreTerm γ (B u) (B u) (X u))
      (termSlope γ db dx (B t) (X t)) t := by
  have df := overlap_path hB (hX.const_add γ) lo hi
  have lg := df.log (overlap_pos lo hi _).ne'
  apply (((hX.pow 2).const_mul (-2)).add ((hB.const_mul 2).mul lg)).congr_deriv
  simp only [termSlope, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

theorem term_slope_path {B X : ℝ → ℝ} {t db dx : ℝ} (γ : ℝ)
    (hB : HasDerivAt B db t) (hX : HasDerivAt X dx t) (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => termSlope γ db dx (B u) (X u))
      (Gxx (B t) (γ+X t)*dx^2 + 2*Gbx (B t) (γ+X t)*db*dx + Gbb (B t) (γ+X t)*db^2) t := by
  have hz := hX.const_add γ
  have df := overlap_path hB hz lo hi
  have lg := df.log (overlap_pos lo hi _).ne'
  have n := ((fb_path hB hz lo hi).mul_const db).add ((fz_path hB hz lo hi).mul_const dx)
  have rat := n.div df (overlap_pos lo hi _).ne'
  apply ((((hX.const_mul (-4)).mul_const dx).add (lg.const_mul (2*db))).add
    ((hB.const_mul 2).mul rat)).congr_deriv
  dsimp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply,Function.comp_apply,Gxx,Gbx,Gbb]
  field_simp [(overlap_pos lo hi (γ+X t)).ne']
  ring

noncomputable def scoreSlope (γ db dx dy b x y : ℝ) :=
  2*(log (1-b)-log b)*db + termSlope γ db dx b x + termSlope γ (-db) dy (1-b) y

noncomputable def scoreCurvature (γ db dx dy b x y : ℝ) :=
  Gxx b (γ+x)*dx^2 + Gxx (1-b) (γ+y)*dy^2 +
  2*Gbx b (γ+x)*dx*db - 2*Gbx (1-b) (γ+y)*dy*db +
  (-2/(b*(1-b))+Gbb b (γ+x)+Gbb (1-b) (γ+y))*db^2

theorem score_path {B X Y : ℝ → ℝ} {t db dx dy : ℝ} (γ : ℝ)
    (hB : HasDerivAt B db t) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => score γ (B u) (X u) (Y u))
      (scoreSlope γ db dx dy (B t) (X t) (Y t)) t := by
  have ent := (((hasDerivAt_binEntropy lo.ne' hi.ne).comp t hB).const_mul 2).const_add (2*log 2)
  apply ((ent.add (term_path γ hB hX lo hi)).add
    (term_path γ (hB.const_sub 1) hY (sub_pos.mpr hi) (by linarith))).congr_deriv
  unfold scoreSlope; ring

theorem score_slope_path {B X Y : ℝ → ℝ} {t db dx dy : ℝ} (γ : ℝ)
    (hB : HasDerivAt B db t) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (lo : 0<B t) (hi : B t<1) :
    HasDerivAt (fun u => scoreSlope γ db dx dy (B u) (X u) (Y u))
      (scoreCurvature γ db dx dy (B t) (X t) (Y t)) t := by
  have ent := (((((hB.const_sub 1).log (sub_pos.mpr hi).ne').sub (hB.log lo.ne')).const_mul 2).mul_const db)
  apply ((ent.add (term_slope_path γ hB hX lo hi)).add
    (term_slope_path γ (hB.const_sub 1) hY (sub_pos.mpr hi) (by linarith))).congr_deriv
  unfold scoreCurvature
  field_simp [lo.ne',(sub_pos.mpr hi).ne']
  ring

/-- The two interval bounds in center.py imply strictly negative curvature along
every nonconstant affine line through the certified central rectangle. -/
theorem scoreCurvature_neg {γ b x y db dx dy : ℝ} (lo : 0<b) (hi : b<1)
    (hx : Gxx b (γ+x)<0) (hy : Gxx (1-b) (γ+y)<0)
    (cx : Gbb b (γ+x)-(Gbx b (γ+x))^2/Gxx b (γ+x)<4)
    (cy : Gbb (1-b) (γ+y)-(Gbx (1-b) (γ+y))^2/Gxx (1-b) (γ+y)<4)
    (ne : dx≠0 ∨ dy≠0 ∨ db≠0) : scoreCurvature γ db dx dy b x y < 0 := by
  have e := FriendlyProfile.profile_negative lo hi cx cy
  have d := FriendlyProfile.hessian_negative _ _ (Gbx b (γ+x)) (-Gbx (1-b) (γ+y))
    (-2/(b*(1-b))+Gbb b (γ+x)+Gbb (1-b) (γ+y)) hx hy (by rw [neg_sq]; linarith) dx dy db ne
  unfold scoreCurvature
  linarith

#print axioms scoreCurvature_neg
#print axioms score_path
#print axioms score_slope_path
end FriendlyGaussian

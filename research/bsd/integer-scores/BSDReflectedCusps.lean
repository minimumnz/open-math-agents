import BSDPeriodResidues

/-! Exact symmetries and congruences of the actual radial limits of the level-32 primitive. -/
namespace BSDReflectedCusps
noncomputable section
open BSDPeriodMatrices BSDCuspAction BSDPeriodResidues OMABL Complex Filter
open scoped Topology ComplexConjugate

private theorem good_exists (r : ℚ) : ∃ u v : ℤ, Good r ((u:ℂ)+(v:ℂ)*I) := by
  let t := 4*r
  have hn : 0 < (t.den:ℤ) := by exact_mod_cast t.den_pos
  have hc : IsCoprime t.num (t.den:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact t.reduced
  obtain ⟨u,v,h,_⟩ := leadB_cusps leadB_c_bound leadB_c_supp leadB_kappa_pos leadB_kappa_sq
    leadB_c_FE t.den hn t.num hc
  refine ⟨u,v,?_⟩
  have ht : ((t.num:ℝ)/t.den)/4=(r:ℝ) := by
    rw [← Rat.cast_def]
    dsimp [t]; push_cast; ring
  simpa only [Good,leadB_omega0,Int.cast_natCast,ht] using h

def reInt (r : ℚ) : ℤ := (good_exists r).choose
def imInt (r : ℚ) : ℤ := (good_exists r).choose_spec.choose
def value (r : ℚ) : ℂ := (reInt r:ℂ)+(imInt r:ℂ)*I

theorem good (r : ℚ) : Good r (value r) := (good_exists r).choose_spec.choose_spec
@[simp] theorem re_value (r : ℚ) : (value r).re=(reInt r:ℝ) := by simp [value]
@[simp] theorem value_zero : value 0=1 := unique (by simpa using good 0 : Good 0 (value 0)) leadB_good_zero0
@[simp] theorem re_zero : reInt 0=1 := by
  have h := congrArg Complex.re value_zero
  rw [re_value,Complex.one_re] at h
  exact_mod_cast h

theorem at_value (a n : ℤ) (hn : n≠0) : At (4*a) n (value ((a:ℚ)/n)) := by
  simp only [At,hn,if_false,Int.cast_mul,Int.cast_ofNat]
  have h := good ((a:ℚ)/n)
  rw [show (4*(a:ℝ))/n/4=(a:ℝ)/n by ring]
  simpa using h

private theorem periodic_one (r : ℚ) : value (r+1)=value r := by
  have h1 := leadB_good_add_quarter leadB_c_supp (good r)
  have h2 := leadB_good_add_quarter leadB_c_supp h1
  have h3 := leadB_good_add_quarter leadB_c_supp h2
  have h4 := leadB_good_add_quarter leadB_c_supp h3
  have hr : (r:ℝ)+1/4+1/4+1/4+1/4 = ((r+1:ℚ):ℝ) := by push_cast; ring
  rw [hr,show I*(I*(I*(I*value r)))=value r by rw [← mul_assoc,I_mul_I]; ring_nf; simp [I_sq]] at h4
  exact unique (good _) h4

theorem periodic (r : ℚ) (k : ℤ) : value (r+(k:ℚ))=value r := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa only [Int.cast_add,Int.cast_one,add_assoc] using (periodic_one (r+((k:ℤ):ℚ))).trans ih
  | pred k ih =>
    rw [← periodic_one (r+((-(k:ℤ)-1:ℤ):ℚ)),show r+((-(k:ℤ)-1:ℤ):ℚ)+1=r+((-(k:ℤ):ℤ):ℚ) by push_cast; ring,ih]

private theorem conjugate_F (r t : ℝ) :
    conj (leadB_F leadB_c ((r:ℂ)+(t:ℂ)*I)) = leadB_F leadB_c ((-r:ℂ)+(t:ℂ)*I) := by
  rw [leadB_F,leadB_F,Complex.conj_tsum]
  apply tsum_congr; intro m
  simp only [leadB_e,map_mul,map_div₀,map_natCast,map_ofNat,conj_ofReal,← Complex.exp_conj,map_add,conj_I]
  congr 2
  norm_num
  ring

theorem reflected (r : ℚ) : value (-r)=conj (value r) := by
  have h1 := Complex.continuous_conj.continuousAt.tendsto.comp (good r).1
  have H : Tendsto (fun t : ℝ ↦ leadB_F leadB_c ((-(r:ℝ):ℂ)+(t:ℂ)*I)) (𝓝[>] 0)
      (𝓝 ((leadB_omega0:ℂ)*conj (value r))) := by
    simpa only [Function.comp_def,conjugate_F,map_mul,conj_ofReal] using h1
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr leadB_omega0_pos.ne')
    (tendsto_nhds_unique (by simpa using (good (-r)).1) H)

theorem same_inverse {a b k n : ℤ} (hn : 0<n) (h : k*n-32*a*b=1) :
    value ((a:ℚ)/n)=value ((b:ℚ)/n) ∧
    (n%8=1 → (reInt ((a:ℚ)/n))%4=1) := by
  let m : Mat := ⟨k,4*a,4*b,n⟩
  obtain ⟨w,hw⟩ := exists_word m (by dsimp [m,det]; linear_combination h)
  have hA := at_origin w
  rw [hw] at hA
  have hv := at_unique (at_value a n hn.ne') hA
  have hB := at_origin (w.reverse.map BSDPeriodMatrices.Op.transpose)
  rw [matrix_adj,hw] at hB
  have hv' := at_unique (at_value b n hn.ne') hB
  have hk := regular_phase w (by rw [hw]; dsimp [m]; omega) (by rw [hw]; dsimp [m]; omega)
  have h1 := adj_action w 1
  rw [affine_action,hk,phase_zero] at h1
  rw [affine_action,hk,phase_zero] at hv
  constructor
  · rw [hv,hv']
    linear_combination h1
  · intro h8
    have hu := ordinary w (by rw [hw]; dsimp [m]; omega) (by rw [hw]; exact h8)
    rw [hk,show realUnit 0=1 by decide] at hu
    have he := congrArg Complex.re hv
    simp at he
    exact_mod_cast (by rw [show reInt ((a:ℚ)/n)=1+(affine w).r by exact_mod_cast he]; exact hu :
      (reInt ((a:ℚ)/n))%4=1)

theorem fixed_inverse {a k n : ℤ} (hn : 0<n) (h8 : n%8=1) (h : k*n-32*a^2=1) :
    (2*reInt ((a:ℚ)/n)-(n+1))%16=0 := by
  have hk : 0<k := by
    by_contra! hk
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hk hn.le,h,sq_nonneg a]
  obtain ⟨w,hw⟩ := factor_symmetric k (4*a) n hk hn (by linear_combination h)
  let v := w.reverse.map BSDPeriodMatrices.Op.transpose
  have hm : matrix (w++v)=⟨k,4*a,4*a,n⟩ := by rw [matrix_append,matrix_adj]; exact hw
  have hA := at_origin (w++v)
  rw [hm] at hA
  have H := at_unique (at_value a n hn.ne') hA
  have hB := adj_action w 1
  generalize hv : act (w.reverse.map BSDPeriodMatrices.Op.transpose) 1 = z at hB
  rw [affine_action] at hB
  rw [act_append,affine_action] at H
  change value ((a:ℚ)/n)= phase (affine w).k*act (w.reverse.map BSDPeriodMatrices.Op.transpose) 1+shift (affine w) at H
  rw [hv] at H
  have he : value ((a:ℚ)/n)=phase (affine w).k+2*shift (affine w) := by linear_combination H-hB
  have hr := congrArg Complex.re he
  simp at hr
  have hInt : reInt ((a:ℚ)/n)= realUnit (affine w).k+2*(affine w).r := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    exact hr
  have hD := congrArg Mat.d hw
  change 2*(matrix w).c*(matrix w).c+(matrix w).d*(matrix w).d=n at hD
  have hN : 2*(matrix w).c^2+(matrix w).d^2=n := by linear_combination hD
  have hx := congrArg Mat.b hw
  change (matrix w).a*(matrix w).c+(matrix w).b*(matrix w).d=4*a at hx
  rw [hInt,← hN]
  exact fixed w (by rw [hx]; omega) (hN ▸ h8)

end
end BSDReflectedCusps

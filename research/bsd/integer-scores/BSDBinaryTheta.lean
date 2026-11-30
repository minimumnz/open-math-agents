import BSDBinaryGaussian
import BSDHalfMomentFrequency

/-! Integral binary theta series and their explicit Fricke transforms. -/
namespace BSDBinaryTheta
open BSDBinaryGaussian BSDHalfMomentFrequency
noncomputable section

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def disc (F : Form) := 4*F.a*F.c-F.b^2

def value (F : Form) (p : ℤ × ℤ) := F.a*p.1^2+F.b*p.1*p.2+F.c*p.2^2

def Reduced (F : Form) := 0<F.a ∧ 0≤F.b ∧ F.b≤F.a ∧ F.a≤F.c

def series (N : ℕ) (F : Form) (t : ℝ) := ∑' y : ℤ, ∑' x : ℤ,
  Real.exp (-frequency N*(value F (x,y):ℝ)*t)

private theorem complete (N : ℕ) (F : Form) (t : ℝ) (ha : F.a≠0) :
    series N F t = theta (2*F.a/Real.sqrt N*t) ((disc F:ℝ)/(2*F.a*Real.sqrt N)*t)
      ((F.b:ℝ)/(2*F.a)) := by
  apply tsum_congr; intro y; apply tsum_congr; intro x
  unfold gauss; rw [←Real.exp_add]
  congr 1; unfold frequency value disc; push_cast
  have h : (F.a:ℝ)≠0 := by exact_mod_cast ha
  ring_nf; field_simp; ring

theorem transform {N : ℕ} (hN : 0<N) (F : Form) (ha : 0<F.a) {r : ℝ} (hr : 0<r)
    (level : r^2*(disc F:ℝ)=N) {t : ℝ} (ht : 0<t) :
    series N F (1/t) = r*t*series N F (r^2*t) := by
  let s := Real.sqrt N
  have hs : 0<s := by dsimp [s]; positivity
  have hss : s^2=N := Real.sq_sqrt (by positivity)
  have an : (0:ℝ)<F.a := by exact_mod_cast ha
  have dn : (0:ℝ)<disc F := pos_of_mul_pos_right (level.symm ▸ (by exact_mod_cast hN)) (sq_nonneg r)
  let a := 2*F.a/s
  let h := (disc F:ℝ)/(2*F.a*s)
  have ap : 0<a := by dsimp [a]; positivity
  have hp : 0<h := by dsimp [h]; positivity
  have id : a*h*r^2=1 := by
    dsimp [a,h]; field_simp; nlinarith [congrArg (fun x : ℝ ↦ (F.a:ℝ)*x) (level.trans hss.symm)]
  rw [complete _ _ _ ha.ne',complete _ _ _ ha.ne']
  change theta (a*(1/t)) (h*(1/t)) _ = r*t*theta (a*(r^2*t)) (h*(r^2*t)) _
  have e := inversion (mul_pos ap (one_div_pos.mpr ht)) (mul_pos hp (one_div_pos.mpr ht)) ((F.b:ℝ)/(2*F.a))
  have ea : 1/(h*(1/t))=a*(r^2*t) := by field_simp; nlinarith [congrArg (fun x : ℝ ↦ t*x) id]
  have eh : 1/(a*(1/t))=h*(r^2*t) := by field_simp; nlinarith [congrArg (fun x : ℝ ↦ t*x) id]
  rw [e,ea,eh]; congr 1
  have hh : Real.sqrt (a*(1/t))*Real.sqrt (h*(1/t)) = 1/(r*t) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp; nlinarith
  rw [hh,one_div_one_div]

theorem coercive (F : Form) (red : Reduced F) (p : ℤ × ℤ) : p.1^2+p.2^2 ≤ 2*value F p := by
  obtain ⟨ha,hb,hba,hac⟩ := red
  have pos : 0≤F.a-1 := by omega
  have rest : 0≤2*F.c-F.a-F.b := by omega
  unfold value
  nlinarith [mul_nonneg hb (sq_nonneg (p.1+p.2)),mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg p.1),
    mul_nonneg rest (sq_nonneg p.2),mul_nonneg pos (sq_nonneg p.1),mul_nonneg pos (sq_nonneg p.2)]

end
end BSDBinaryTheta

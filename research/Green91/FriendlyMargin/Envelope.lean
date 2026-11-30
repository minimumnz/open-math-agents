import Mathlib

/-! Derivatives along the optimizing branch and the central maximum in the
Minzer--Sah--Sawhney overlap certificate. -/
namespace FriendlyEnvelope
open Set Filter
open scoped Topology

noncomputable def linear (u v : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  u • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem along {f : ℝ × ℝ → ℝ} {X : ℝ → ℝ} {b u v z : ℝ}
    (hf : HasFDerivAt f (linear u v) (b,X b)) (hx : HasDerivAt X z b) :
    HasDerivAt (fun t => f (t,X t)) (u+v*z) b := by
  simpa [Function.comp_def,linear] using
    hf.comp_hasDerivAt b ((hasDerivAt_id b).prodMk hx)

/-- Differentiate stationarity and then differentiate the first derivative of
the optimized value. All neighborhood assumptions are local at the overlap b. -/
theorem profile_second {G Gb Gx : ℝ × ℝ → ℝ} {X : ℝ → ℝ} {b bb bx xx : ℝ}
    (hd : ∀ᶠ t in 𝓝 b, DifferentiableAt ℝ X t)
    (hG : ∀ᶠ t in 𝓝 b, HasFDerivAt G (linear (Gb (t,X t)) (Gx (t,X t))) (t,X t))
    (stat : ∀ᶠ t in 𝓝 b, Gx (t,X t) = 0)
    (hGb : HasFDerivAt Gb (linear bb bx) (b,X b))
    (hGx : HasFDerivAt Gx (linear bx xx) (b,X b)) (nx : xx ≠ 0) :
    deriv (deriv (fun t => G (t,X t))) b = bb-bx^2/xx := by
  have dx := hd.self_of_nhds.hasDerivAt
  have zero : HasDerivAt (fun t => Gx (t,X t)) 0 b :=
    (hasDerivAt_const b (0:ℝ)).congr_of_eventuallyEq stat
  have first := (along hGx dx).unique zero
  have near : deriv (fun t => G (t,X t)) =ᶠ[𝓝 b] fun t => Gb (t,X t) := by
    filter_upwards [hd,hG,stat] with t ht hgt hs
    simpa [hs] using (along hgt ht.hasDerivAt).deriv
  rw [near.deriv_eq,(along hGb dx).deriv]
  field_simp [nx]
  linear_combination bx*first

/-- Strict concavity on a symmetric interval makes its center the unique
maximizer when the objective is invariant under reflection about one half. -/
theorem center_strict {f : ℝ → ℝ} {l : ℝ} (hf : StrictConcaveOn ℝ (Icc l (1-l)) f)
    (sym : ∀ t ∈ Icc l (1-l), f (1-t) = f t)
    {b : ℝ} (hb : b ∈ Icc l (1-l)) (ne : b ≠ 1/2) : f b < f (1/2) := by
  have hb' : 1-b ∈ Icc l (1-l) := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have h := hf.2 hb hb' (show b ≠ 1-b by intro e; apply ne; linarith)
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, sym b hb] at h
  rw [show (1/2:ℝ)*b+1/2*(1-b)=1/2 by ring] at h
  linarith

#print axioms profile_second
#print axioms center_strict
end FriendlyEnvelope

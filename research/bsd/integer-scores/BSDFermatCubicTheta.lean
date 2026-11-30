import BSDFermatCubicDual

/-! Poisson inversion for the Fermat cubic's Eisenstein lattice. -/
namespace BSDFermatCubicTheta
open BSDMordellScaling BSDMordellPrior BSDMordellPrior.OMAJ0 BSDMordellPrior.OMAF36
open BSDFermatCubicDual

private abbrev Pair := ℤ × ℤ
private def normE (w : Pair) : ℤ := w.1^2 - w.1*w.2 + w.2^2
private def weight (x y : ℤ) : ℤ :=
  if (x%6 = 2 ∧ y%6 = 0) ∨ (x%6 = 5 ∧ y%6 = 3) then 1 else 0

private theorem periodic : BSDMordellPrior.OMATW.IsPeriodic2 6 weight := by
  intro x y
  have hx : (x+(6:ℕ))%6 = x%6 := by omega
  have hy : (y+(6:ℕ))%6 = y%6 := by omega
  simp only [weight, hx, hy, and_self]

private theorem transform (k l : ℤ) : BSDMordellPrior.OMARN.leadN_T 6 weight k l =
    if (k-l)%2 = 0 then Real.sqrt 3 * (leadF_leg3 k : ℝ) else 0 := by
  rw [leadF_T6]
  simp only [leadF_sum_Ico6]
  norm_num [weight, leadF_c6, leadF_s6, leadF_leg3]
  have hk : k%6 = 0 ∨ k%6 = 1 ∨ k%6 = 2 ∨ k%6 = 3 ∨ k%6 = 4 ∨ k%6 = 5 := by omega
  have hl : l%2 = 0 ∨ l%2 = 1 := by omega
  rcases hk with h | h | h | h | h | h <;> rcases hl with j | j <;>
    simp (disch := omega) only [if_pos, if_neg] <;> norm_num <;> ring

private theorem collect (F : Pair → ℤ) {t S : ℝ}
    (h : HasSum (fun w : Pair ↦ (F w : ℝ) * Real.exp (-Real.pi*(normE w : ℝ)*t)) S) :
    HasSum (fun m : ℕ ↦ ((∑ w ∈ leadE_fiber m, F w : ℤ) : ℝ) * Real.exp (-Real.pi*m*t)) S := by
  refine (h.tsum_fiberwise (fun w ↦ (normE w).toNat)).congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun w : Pair ↦ (normE w).toNat) ⁻¹' {n})
    (fun w ↦ (F w : ℝ) * Real.exp (-Real.pi*(normE w : ℝ)*t)), tsum_eq_sum (s := leadE_fiber n)]
  · rw [Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    have hn : normE w = n := leadE_mem_fiber.mp hw
    rw [Set.indicator_of_mem (by simpa [hn] : w ∈ (fun v : Pair ↦ (normE v).toNat) ⁻¹' {n})]
    simp [hn]
  · intro w hw
    apply Set.indicator_of_notMem
    have hq : 0 ≤ normE w := by
      unfold normE
      nlinarith [sq_nonneg (w.1-w.2), sq_nonneg w.1, sq_nonneg w.2]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    intro hn
    apply hw
    apply leadE_mem_fiber.mpr
    change normE w = n
    omega

noncomputable def theta (t : ℝ) : ℝ :=
  ∑' m : ℕ, ((curve (16 : ℚ)).LFunction m : ℝ) * Real.exp (-Real.pi*m*t)

private def toRect (w : Pair) : Pair := (2*w.1-w.2,w.2)
private theorem rect_inj : Function.Injective toRect := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [toRect, Prod.mk.injEq] at he
  congr 1 <;> omega

private theorem primal {t : ℝ} (ht : 0<t) : leadF_G 6 weight t = 2*theta (4*t) := by
  have hr := leadF_hasSum_W (by decide : 0<6) periodic ht
  have h := rect_inj.hasSum_iff (a := leadF_G 6 weight t) (f := fun w : Pair ↦ (weight w.1 w.2 : ℝ) * w.1 *
    Real.exp (-Real.pi*((w.1:ℝ)^2+3*(w.2:ℝ)^2)*t)) (by
      rintro ⟨x,y⟩ hout
      have hpar : ¬(x%6 = 2 ∧ y%6 = 0 ∨ x%6 = 5 ∧ y%6 = 3) := by
        intro he
        apply hout
        exact ⟨((x+y)/2,y), Prod.ext (by dsimp [toRect]; omega) rfl⟩
      simp only [weight, if_neg hpar, Int.cast_zero, zero_mul])
  let F : Pair → ℤ := fun w ↦ if w.1%3=1 ∧ w.2%3=0 then 2*w.1-w.2 else 0
  have hc := collect F (t := 4*t) ((h.mpr hr).congr_fun (by
    rintro ⟨u,v⟩
    have he : ((2*u-v)%6=2 ∧ v%6=0 ∨ (2*u-v)%6=5 ∧ v%6=3) ↔ u%3=1 ∧ v%3=0 := by omega
    change ((if u%3=1 ∧ v%3=0 then 2*u-v else 0 : ℤ) : ℝ) *
        Real.exp (-Real.pi*((u^2-u*v+v^2:ℤ):ℝ)*(4*t)) =
      ((if ((2*u-v)%6=2 ∧ v%6=0 ∨ (2*u-v)%6=5 ∧ v%6=3) then 1 else 0 : ℤ) : ℝ) *
        (↑(2*u-v:ℤ):ℝ) * Real.exp (-Real.pi*((↑(2*u-v:ℤ):ℝ)^2+3*(v:ℝ)^2)*t)
    simp only [he, apply_ite Int.cast]
    split_ifs <;> push_cast
    · rw [one_mul]; congr 2; ring
    · ring))
  have hs : HasSum (fun m : ℕ ↦ 2*(((curve (16 : ℚ)).LFunction m : ℝ) *
      Real.exp (-Real.pi*m*(4*t)))) (leadF_G 6 weight t) := by
    refine hc.congr_fun fun m ↦ ?_
    dsimp only [F]
    rw [primary_sum]
    push_cast; ring
  rw [← hs.tsum_eq, tsum_mul_left, theta]

private def toDual (w : Pair) : Pair := (w.2,2*w.1-w.2)
private theorem dual_inj : Function.Injective toDual := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [toDual, Prod.mk.injEq] at he
  congr 1 <;> omega

private theorem inversion_raw {t : ℝ} (ht : 0<t) :
    theta (1/(27*t)) = 108*t^2*theta (4*t) := by
  let S := Real.sqrt 3 * (6:ℝ)^3 * t^2 * leadF_G 6 weight t
  have hh := leadF_inversion (by decide : 0<6) weight ht
  let G : Pair → ℝ := fun p ↦ BSDMordellPrior.OMARN.leadN_T 6 weight p.1 p.2 * p.1 *
        Real.exp (-Real.pi * ((p.1:ℝ)^2 + (p.2:ℝ)^2/3) * (1/(6^2*t)))
  have h : HasSum (G ∘ toDual) S := (dual_inj.hasSum_iff (f := G) (by
    rintro ⟨x,y⟩ hout
    have hpar : (x-y)%2 ≠ 0 := by
      intro he
      exact hout ⟨((x+y)/2,x), Prod.ext rfl (by dsimp [toDual]; omega)⟩
    simp only [G, transform, if_neg hpar, zero_mul])).mpr hh
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let F : Pair → ℤ := fun w ↦ leadF_leg3 w.2 * w.2
  have hc := collect F (t := 1/(27*t)) ((h.div_const (Real.sqrt 3)).congr_fun (by
    rintro ⟨u,v⟩
    dsimp [Function.comp_def, toDual, G, F, normE]
    rw [transform, if_pos (by omega)]
    push_cast
    have he : -Real.pi*((v:ℝ)^2+(2*(u:ℝ)-v)^2/3)*(1/(6^2*t)) =
        -Real.pi*((u:ℝ)^2-u*v+v^2)*(1/(27*t)) := by ring
    rw [he]
    field_simp))
  have hs : HasSum (fun m : ℕ ↦ 4*(((curve (16 : ℚ)).LFunction m : ℝ) *
      Real.exp (-Real.pi*m*(1/(27*t))))) (S/Real.sqrt 3) := by
    refine hc.congr_fun fun m ↦ ?_
    dsimp only [F]
    rw [dual_sum]
    push_cast; ring
  have heq := hs.tsum_eq
  rw [tsum_mul_left] at heq
  change 4*theta _ = S/Real.sqrt 3 at heq
  dsimp only [S] at heq
  rw [primal ht] at heq
  field_simp [h3] at heq
  linarith

/-- Weight-two inversion with the scale of conductor 27. -/
theorem inversion (t : ℝ) (ht : 0<t) :
    theta (2/(Real.sqrt 27*t)) = t^2*theta (2*t/Real.sqrt 27) := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27)
  have hp : 0 < Real.sqrt 27 := by positivity
  have h := inversion_raw (t := t/(2*Real.sqrt 27)) (by positivity)
  have he : 1/(27*(t/(2*Real.sqrt 27))) = 2/(Real.sqrt 27*t) := by
    field_simp; nlinarith
  have hc : 108*(t/(2*Real.sqrt 27))^2 = t^2 := by field_simp; nlinarith
  rw [he, hc] at h
  convert h using 2 <;> ring

end BSDFermatCubicTheta

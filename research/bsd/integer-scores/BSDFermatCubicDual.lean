import BSDFermatCubicCoefficients

/-! A second formula for the Fermat cubic's coefficients, with the character modulo three. -/
namespace BSDFermatCubicDual
open BSDMordellScaling BSDMordellPrior BSDMordellPrior.OMAJ0 BSDMordellPrior.OMAF36

private abbrev Pair := ℤ × ℤ
private def rot (w : Pair) : Pair := (-w.2, w.1-w.2)
private def conjE (w : Pair) : Pair := (w.1-w.2, -w.2)
private noncomputable def shellSum (m : ℕ) (F : Pair → ℤ) := ∑ w ∈ leadE_fiber m, F w

private theorem rot_sum (m : ℕ) (F : Pair → ℤ) :
    shellSum m (fun w ↦ F (rot w)) = shellSum m F := by
  symm
  apply leadF_sum_reindex F rot (fun w ↦ rot (rot w))
  all_goals
    rintro ⟨u,v⟩ hw _
    rw [leadE_mem_fiber] at hw
    constructor
    · rw [leadE_mem_fiber]; dsimp [rot] at *; linear_combination hw
    · dsimp [rot]; congr 1 <;> ring

private theorem neg_sum (m : ℕ) (F : Pair → ℤ) :
    shellSum m (fun w ↦ F (-w)) = shellSum m F := by
  symm
  apply leadF_sum_reindex F Neg.neg Neg.neg
  all_goals
    intro w hw _
    exact ⟨leadE_mem_fiber.mpr (by simpa using leadE_mem_fiber.mp hw), neg_neg w⟩

private theorem conj_sum (m : ℕ) (F : Pair → ℤ) :
    shellSum m (fun w ↦ F (conjE w)) = shellSum m F := by
  symm
  apply leadF_sum_reindex F conjE conjE
  all_goals
    rintro ⟨u,v⟩ hw _
    rw [leadE_mem_fiber] at hw
    constructor
    · rw [leadE_mem_fiber]; dsimp [conjE] at *; linear_combination hw
    · dsimp [conjE]; congr 1 <;> ring

private def six (F : Pair → ℤ) (w : Pair) :=
  F w + F (rot w) + F (rot (rot w)) + F (-w) + F (-(rot w)) + F (-(rot (rot w)))

private theorem six_sum (m : ℕ) (F : Pair → ℤ) :
    shellSum m (six F) = 6 * shellSum m F := by
  simp only [shellSum, six, Finset.sum_add_distrib]
  change shellSum m F + shellSum m _ + shellSum m _ + shellSum m _ + shellSum m _ +
    shellSum m _ = 6 * shellSum m F
  rw [rot_sum m (fun w ↦ F (rot w)), rot_sum m (fun w ↦ F (-(rot w))),
    rot_sum m (fun w ↦ F (-w)), rot_sum m F, neg_sum m F]
  ring

private def primary (w : Pair) : ℤ := if w.1 % 3 = 1 ∧ w.2 % 3 = 0 then w.1 else 0
private def dual (w : Pair) : ℤ := leadF_leg3 w.2 * w.2

private theorem orbit (w : Pair) :
    six dual w = 2 * (six primary w + six (fun v ↦ primary (conjE v)) w) := by
  rcases w with ⟨u,v⟩
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hv : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
  have nu : ∀ x : Pair, (-x).1 = -x.1 := fun _ ↦ rfl
  have nv : ∀ x : Pair, (-x).2 = -x.2 := fun _ ↦ rfl
  have uq : u ≡ u%3 [ZMOD 3] := (Int.emod_emod ..).symm
  have vq : v ≡ v%3 [ZMOD 3] := (Int.emod_emod ..).symm
  have un : (-u)%3 = (-(u%3))%3 := uq.neg
  have vn : (-v)%3 = (-(v%3))%3 := vq.neg
  have vu : (v-u)%3 = (v%3-u%3)%3 := vq.sub uq
  have uv : (-v+u)%3 = (-(v%3)+u%3)%3 := vq.neg.add uq
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
    simp only [six, dual, primary, conjE, rot, nu, nv, leadF_leg3] <;>
    ring_nf <;> norm_num [un,vn,vu,uv,hu,hv] <;> ring

/-- A single coordinate with the odd character modulo three gives four times the coefficient. -/
theorem dual_sum (m : ℕ) : ∑ w ∈ leadE_fiber m, leadF_leg3 w.2 * w.2 =
    4 * (curve (16 : ℚ)).LFunction m := by
  have he := Finset.sum_congr (s₁ := leadE_fiber m) rfl (fun w _ ↦ orbit w)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at he
  change shellSum m (six dual) = 2 * (shellSum m (six primary) + shellSum m (six _)) at he
  rw [six_sum, six_sum, six_sum, conj_sum] at he
  rw [BSDFermatCubicCoefficients.coeff]
  change shellSum m dual = 4 * shellSum m primary
  linarith

/-- The polynomial weight in rectangular coordinates is twice the original one after summation. -/
theorem primary_sum (m : ℕ) : (∑ w ∈ leadE_fiber m,
    if w.1 % 3 = 1 ∧ w.2 % 3 = 0 then 2*w.1-w.2 else 0) =
    2 * (curve (16 : ℚ)).LFunction m := by
  have he : ∀ w : Pair, (if w.1 % 3 = 1 ∧ w.2 % 3 = 0 then 2*w.1-w.2 else 0) =
      primary w + primary (conjE w) := by
    rintro ⟨u,v⟩
    have h : (u-v)%3 = 1 ∧ (-v)%3 = 0 ↔ u%3 = 1 ∧ v%3 = 0 := by omega
    simp only [primary, conjE, h]
    split_ifs <;> ring
  rw [BSDFermatCubicCoefficients.coeff]
  simp only [he, Finset.sum_add_distrib]
  change shellSum m primary + shellSum m (fun w ↦ primary (conjE w)) = 2 * shellSum m primary
  rw [conj_sum]; ring

theorem bound (m : ℕ) : |(curve (16 : ℚ)).LFunction m| ≤ 3 * (m : ℤ) := by
  have hf := Finset.abs_sum_le_sum_abs (fun w : Pair ↦ leadF_leg3 w.2 * w.2) (leadE_fiber m)
  rw [dual_sum, abs_mul] at hf
  have hs : (∑ w ∈ leadE_fiber m, |leadF_leg3 w.2 * w.2|) ≤
      ∑ _w ∈ leadE_fiber m, (Nat.sqrt (2*m) : ℤ) := by
    apply Finset.sum_le_sum
    intro w hw
    have h := leadE_natAbs_le' (leadE_mem_fiber.mp hw)
    have ha : |w.2| ≤ (Nat.sqrt (2*m) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
    unfold leadF_leg3
    split_ifs <;> first | simpa using ha | simp
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc := Nat.mul_le_mul_right (Nat.sqrt (2*m)) (leadE_card_fiber_le m)
  have hq := Nat.sqrt_le (2*m)
  have hr := Nat.sqrt_le_self (2*m)
  have hM : (leadE_fiber m).card * Nat.sqrt (2*m) ≤ 12*m := by
    nlinarith only [hc,hq,hr]
  have hZ : ((leadE_fiber m).card : ℤ) * (Nat.sqrt (2*m) : ℤ) ≤ 12*(m:ℤ) := by exact_mod_cast hM
  rw [show |(4 : ℤ)| = 4 by decide] at hf
  linarith

end BSDFermatCubicDual

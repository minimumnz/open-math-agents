import BSDEisensteinMomentCertificate
import BSDMordellRankByCubes

/-! Weak BSD on the full j = 0 branch as an equality between three-descent and tests of explicit Eisenstein lattice sums. -/
namespace BSDMordellCentralByCubes
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellRankByCubes
open BSDMordellPrior BSDMordellPrior.OMAJ0 BSDEisensteinCentralModel BSDEisensteinMomentCertificate
open BSDEisensteinRectangular BSDLogMomentEnclosure
noncomputable section

def period (b : ℤ) := 144*b.toNat

private theorem period_cast {b : ℤ} (hb : 0<b) : (period b : ℤ) = 144*b := by
  simp [period,Int.toNat_of_nonneg hb.le]

private theorem periodic_weights {b : ℤ} (hb : 0<b) :
    BSDMordellPrior.OMATW.IsPeriodic2 (period b) (leadE_phiA (leadE_eps b)) ∧
    BSDMordellPrior.OMATW.IsPeriodic2 (period b) (leadE_phiB (leadE_eps b)) := by
  have shift (u v : ℤ) := leadE_eps_periodic b u v 1
  constructor <;> intro u v <;>
    obtain ⟨hx,hy⟩ := shift u v <;> simp only [mul_one] at hx hy <;>
    simp only [leadE_phiA,leadE_phiB,period_cast hb,hx,hy,
      show (u+144*b)%3=u%3 by omega,show (v+144*b)%3=v%3 by omega,and_self]

def model (b : ℤ) (hb : 0<b) (hf : ∀ p : ℕ, p.Prime → ¬(p:ℤ)^6 ∣ b) :
    Model (curve (b:ℚ)) where
  M := period b
  hM := by unfold period; omega
  a := leadE_phiA (leadE_eps b)
  b := leadE_phiB (leadE_eps b)
  ha := (periodic_weights hb).1
  hb := (periodic_weights hb).2
  coeff n := (leadE_LFunction_mordell_explicit b hf n).trans (leadE_coeff_eq_latticeCoeff ..)

/-- All coefficients used by the moment test are given by finite lattice shells. -/
theorem shell_coeff {E : Affine ℚ} (V : Model E) (r n : ℕ) : coeff V r n =
    (leadE_latticeCoeff V.a V.b n : ℝ) + (-1:ℝ)^r*BSDEisensteinPoisson.dual V.M V.a V.b n := by
  rfl

theorem primitive_iff (b : ℤ) (hb : 0<b) (hf : ∀ p : ℕ, p.Prime → ¬(p:ℤ)^6 ∣ b) :
    NumberField.WeakBSD (curve (b:ℚ)) ↔ ∃ r : ℕ,
    count b (by exact_mod_cast hb.ne') * count (-27*(b:ℚ)) (mul_ne_zero (by norm_num) (by exact_mod_cast hb.ne')) =
      3^r*torsionFactor b ∧ (∀ n<r, ∀ H, ¬Detected (model b hb hf) n H) ∧ ∃ H, Detected (model b hb hf) r H := by
  have h0 : (b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have hB : -27*(b:ℚ)≠0 := mul_ne_zero (by norm_num) h0
  rw [BSDEisensteinMomentCertificate.weakBSD_iff (model b hb hf)]
  constructor
  · intro h
    exact ⟨_,(rank_iff h0 hB _).mp rfl,h⟩
  · rintro ⟨r,hr,h⟩
    rwa [(rank_iff h0 hB r).mpr hr]

/-- The remaining statement for every rational curve of j-invariant zero. -/
theorem j_zero_iff :
    (∀ (E : Affine ℚ) [E.IsElliptic], E.j=0 → NumberField.WeakBSD E) ↔
    ∀ (b : ℤ) (hb : 0<b) (hf : ∀ p : ℕ, p.Prime → ¬(p:ℤ)^6 ∣ b), ∃ r : ℕ,
      count b (by exact_mod_cast hb.ne') * count (-27*(b:ℚ)) (mul_ne_zero (by norm_num) (by exact_mod_cast hb.ne')) =
        3^r*torsionFactor b ∧ (∀ n<r, ∀ H, ¬Detected (model b hb hf) n H) ∧ ∃ H, Detected (model b hb hf) r H := by
  rw [BSDMordellRankAndOrders.j_zero_weakBSD_iff]
  exact ⟨fun h b hb hf ↦ (primitive_iff b hb hf).mp (h b hb hf),
    fun h b hb hf ↦ (primitive_iff b hb hf).mpr (h b hb hf)⟩

end
end BSDMordellCentralByCubes

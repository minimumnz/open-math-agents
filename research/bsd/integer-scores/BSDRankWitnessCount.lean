import BSDPrimeFamilyExtension
import BSDCongruentDescent

/-! A finite rank lower bound from the images of rational points under the two
square-class maps at 0 and N. -/
namespace BSDRankWitnessCount
open WeierstrassCurve.Affine BSDRankSampling OMARK OMACM8

private instance (N : ℕ) : (congruentCurve N).IsCharNeTwoNF := ⟨rfl,rfl⟩

def Witnesses {k : ℕ} (N : ℕ) (X Y : Fin k → ℚ) : Prop :=
  (∀ i, (Y i)^2=(X i)^3-(N:ℚ)^2*X i ∧ Y i ≠ 0) ∧
  ∀ i j, IsSquare (X i*X j) → IsSquare ((X i-N)*(X j-N)) → i=j

instance {k : ℕ} (N : ℕ) (X Y : Fin k → ℚ) : Decidable (Witnesses N X Y) := by unfold Witnesses; infer_instance

theorem card_bound {k : ℕ} (N : ℕ) [NeZero N] (X Y : Fin k → ℚ) (h : Witnesses N X Y) :
    k ≤ 2^Module.finrank ℤ (congruentCurve N).Point*4 := by
  let W := congruentCurve N
  have hW : leadR_IsCong W (N:ℚ) := ⟨rfl,by simp [W,congruentCurve],rfl,by exact_mod_cast NeZero.ne N⟩
  let ns (i : Fin k) := leadR_nonsingular hW (h.1 i).1
  let P (i : Fin k) : Multiplicative W.Point := Multiplicative.ofAdd (Point.some (X i) (Y i) (ns i))
  have hf (i : Fin k) : W.f.eval (X i)≠0 := by
    rw [(equation_iff_eval_f_eq_sq W _ _).mp (ns i).1]
    exact pow_ne_zero _ (h.1 i).2
  let M := μ (W:=W)
  let f (i : Fin k) : M.range := ⟨M (P i),P i,rfl⟩
  have inj : Function.Injective f := by
    intro i j hij
    have hh : M (P i)=M (P j) := congrArg Subtype.val hij
    have H (a : ℚ) (ha : W.f.eval a=0) : IsSquare ((X i-a)*(X j-a)) := by
      have hne (k : Fin k) : IsUnit (X k-a) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        (fun eqn ↦ hf k (eqn ▸ ha)))
      have hc : cm8Rn8_pi1 ha (P i)=cm8Rn8_pi1 ha (P j) :=
        congrArg (Units.modPow.map (cm8Rn8_ev ha : W.A →* ℚ) 2) hh
      rw [cm8Rn8_pi1_some ha (ns i) (hf i) rfl (hne i),
        cm8Rn8_pi1_some ha (ns j) (hf j) rfl (hne j),cm8Rn8_cls_eq_iff] at hc
      exact hc
    exact h.2 i j (by simpa using H 0 (leadR_eval_f_zero hW))
      (H N ((leadR_eval_f_eq_zero_iff hW N).mpr (Or.inr (Or.inl rfl))))
  have card : Nat.card M.range=2^Module.finrank ℤ W.Point*4 := by
    rw [cm8Rn8_card_range_mu W,leadR_card_ker hW]
  have : Finite M.range := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  have hc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin,card] at hc
  exact hc

end BSDRankWitnessCount

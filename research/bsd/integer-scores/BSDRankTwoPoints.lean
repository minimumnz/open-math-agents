import BSDPrimeFamilyExtension
import BSDCongruentDescent

/-! A finite rank lower bound from the images of rational points under the two
square-class maps at 0 and N. -/
namespace BSDRankTwoPoints
open WeierstrassCurve.Affine BSDRankSampling OMARK OMACM8

private instance (N : ℕ) : (congruentCurve N).IsCharNeTwoNF := ⟨rfl,rfl⟩

def Witnesses (N : ℕ) (X Y : Fin 9 → ℚ) : Prop :=
  (∀ i, (Y i)^2=(X i)^3-(N:ℚ)^2*X i ∧ Y i ≠ 0) ∧
  ∀ i j, IsSquare (X i*X j) → IsSquare ((X i-N)*(X j-N)) → i=j

instance (N : ℕ) (X Y : Fin 9 → ℚ) : Decidable (Witnesses N X Y) := by unfold Witnesses; infer_instance

theorem rank_ge_two (N : ℕ) [NeZero N] (X Y : Fin 9 → ℚ) (h : Witnesses N X Y) :
    2 ≤ Module.finrank ℤ (congruentCurve N).Point := by
  let W := congruentCurve N
  have hW : leadR_IsCong W (N:ℚ) := ⟨rfl,by simp [W,congruentCurve],rfl,by exact_mod_cast NeZero.ne N⟩
  let ns (i : Fin 9) := leadR_nonsingular hW (h.1 i).1
  let P (i : Fin 9) : Multiplicative W.Point := Multiplicative.ofAdd (Point.some (X i) (Y i) (ns i))
  have hf (i : Fin 9) : W.f.eval (X i)≠0 := by
    rw [(equation_iff_eval_f_eq_sq W _ _).mp (ns i).1]
    exact pow_ne_zero _ (h.1 i).2
  let M := μ (W:=W)
  let f (i : Fin 9) : M.range := ⟨M (P i),P i,rfl⟩
  have inj : Function.Injective f := by
    intro i j hij
    have hh : M (P i)=M (P j) := congrArg Subtype.val hij
    have H (a : ℚ) (ha : W.f.eval a=0) : IsSquare ((X i-a)*(X j-a)) := by
      have hne (k : Fin 9) : IsUnit (X k-a) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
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
  by_contra ht
  have hh : Module.finrank ℤ W.Point=0 ∨ Module.finrank ℤ W.Point=1 := by
    change ¬2≤Module.finrank ℤ W.Point at ht; omega
  rcases hh with h0|h1 <;> simp_all

private def x41 (i : Fin 9) : ℚ := (#[-9,841,1681/9,1025/16,-656/25,-64/25,42025/64,18081/400,-16400/441] : Array ℚ)[i.val]!
private def y41 (i : Fin 9) : ℚ := (#[120,24360,67240/27,25215/64,20172/125,8184/125,8598315/512,1023729/8000,974980/9261] : Array ℚ)[i.val]!

theorem rank_lower_41 : 2 ≤ Module.finrank ℤ (congruentCurve 41).Point :=
  rank_ge_two 41 x41 y41 (by decide +kernel)

private def x65 (i : Fin 9) : ℚ := (#[-25,-16,169,585/4,-260/9,625/9,4225/16,-1521/25,5265/49] : Array ℚ)[i.val]!
private def y65 (i : Fin 9) : ℚ := (#[300,252,2028,12675/8,8450/27,5500/27,266175/64,22308/125,304200/343] : Array ℚ)[i.val]!

theorem rank_lower_65 : 2 ≤ Module.finrank ℤ (congruentCurve 65).Point :=
  rank_ge_two 65 x65 y65 (by decide +kernel)

end BSDRankTwoPoints

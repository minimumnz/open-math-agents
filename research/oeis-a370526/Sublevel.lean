import Projective

namespace ThreeFree.Curves
open Polynomial

/-- A degree-d integer polynomial that vanishes to order r+d*s in d+1
distinct residue classes modulo 3^s has leading coefficient divisible by 3^r. -/
theorem separated_values (d r s : ℕ) (F : ℤ[X]) (degreeF : F.natDegree = d)
    (z : Fin (d+1) → ℤ)
    (sep : ∀ i j, i ≠ j → ¬ (3:ℤ)^s ∣ z i-z j)
    (small : ∀ i, (3:ℤ)^(r+d*s) ∣ F.eval (z i)) :
    (3:ℤ)^r ∣ F.leadingCoeff := by
  induction d generalizing F with
  | zero =>
    have hz := small 0
    rw [eq_C_of_natDegree_eq_zero degreeF] at hz ⊢
    simpa only [eval_C,zero_mul,add_zero,leadingCoeff_C] using hz
  | succ d ih =>
    let G := F /ₘ (X-C (z 0))
    have hg : G.natDegree = d := by
      unfold G
      rw [natDegree_divByMonic F (monic_X_sub_C _),natDegree_X_sub_C,degreeF]
      omega
    have hf : F.degree ≠ 0 := by
      intro h
      have he := eq_C_of_degree_eq_zero h
      have : F.natDegree = 0 := by rw [he]; simp
      omega
    rw [← leadingCoeff_divByMonic_X_sub_C F hf (z 0)]
    apply ih G hg (fun i => z i.succ) (fun i j hij => sep _ _ (by simpa))
    intro i
    have rem := modByMonic_add_div F (X-C (z 0))
    rw [modByMonic_X_sub_C_eq_C_eval] at rem
    have val := congrArg (fun f : ℤ[X] => f.eval (z i.succ)) rem
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at val
    have dv := dvd_sub (small i.succ) (small 0)
    have diff : F.eval (z i.succ) - F.eval (z 0) =
        (z i.succ-z 0)*G.eval (z i.succ) := by dsimp [G]; linarith
    rw [diff,show r+(d+1)*s = (r+d*s)+s by ring] at dv
    exact cancel_loss _ _ _ _ (sep i.succ 0 (Fin.succ_ne_zero _)) dv

end ThreeFree.Curves

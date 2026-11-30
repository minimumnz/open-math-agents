import BSDCubicUnitTable
import BSDCubicUnitSieve

/-! Exact rational ranks in three opposite-sign pairs. Each pair consists of
quadratic twists by minus one and has matching cubic fields. -/
namespace BSDUnitSieveExamples
open BSDShortCubicIntegers BSDRankZeroIsogenyClass WeierstrassCurve

private theorem certify (A B k : ℤ) (norm : k^3+A*k-B=1)
    (test : (BSDCubicUnitTable.mask (k:ZMod 8)).testBit (A:ZMod 8).val=true)
    (neg : delta A B<0) (small : -49≤delta A B) (sf : Squarefree (delta A B).natAbs)
    (irr : ∀ t : ZMod 2, t^3+A*t+B≠0) : Module.finrank ℤ (short A B).Point=0 := by
  have roots := BSDShortRankWitness.no_root_mod 2 irr
  let : Fact (Irreducible (BSDShortCubicField.f A B)) := ⟨BSDShortCubicField.irreducible roots⟩
  let : (short A B).IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]
    have eq : (short A B).Δ=16*(delta A B:ℚ) := by simp [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,delta]; ring
    rw [eq]; exact mul_ne_zero (by norm_num) (by exact_mod_cast neg.ne)
  have e : (B:ZMod 8)=k^3+A*k-1 := by
    simpa using congrArg (Int.castRingHom (ZMod 8)) (show B=k^3+A*k-1 by linarith)
  exact BSDCubicUnitSieve.rank_zero A B k norm (e ▸ (BSDCubicUnitTable.blocks_iff _ _).mpr test)
    (Int.squarefree_natAbs.mp sf) small neg

theorem ranks_m1 : Module.finrank ℤ (short (-1) (-1)).Point=0 ∧ Module.finrank ℤ (short (-1) 1).Point=1 :=
  ⟨certify (-1) (-1) 0 (by decide) (by decide) (by decide) (by decide)
    (by change Squarefree (23:ℕ); exact (by decide : Nat.Prime 23).squarefree) (by decide),
    BSDShortSmallDiscriminant.rank_neg_one_one⟩

theorem ranks_m17 : Module.finrank ℤ (short (-17) (-27)).Point=0 ∧ Module.finrank ℤ (short (-17) 27).Point=1 :=
  ⟨certify (-17) (-27) 2 (by decide) (by decide) (by decide) (by decide)
    (by change Squarefree (31:ℕ); exact (by decide : Nat.Prime 31).squarefree) (by decide),
    BSDShortSmallDiscriminant.rank_m17_27⟩

theorem ranks_m55 : Module.finrank ℤ (short (-55) (-157)).Point=0 ∧ Module.finrank ℤ (short (-55) 157).Point=1 :=
  ⟨certify (-55) (-157) 4 (by decide) (by decide) (by decide) (by decide)
    (by change Squarefree (23:ℕ); exact (by decide : Nat.Prime 23).squarefree) (by decide),
    BSDShortSmallDiscriminant.rank_m55_157⟩

end BSDUnitSieveExamples

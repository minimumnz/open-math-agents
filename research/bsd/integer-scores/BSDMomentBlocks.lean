import BSDSecondCertificate
import BSDFastGaussianTrace

/-! A finite certificate for the geometric majorant. Each small block is
checked separately with a rounded rational bound for the remainder. -/
namespace BSDMomentBlocks
open BSDSecondCertificate

def block (a : ℕ → ℤ) (q : ℚ) (s k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (max 0 (-a (s+i)):ℚ)*q^i/((s+i:ℕ):ℚ)^2

theorem split (a : ℕ → ℤ) (q : ℚ) (s k l : ℕ) :
    block a q s (k+l) = block a q s k + q^k*block a q (s+k) l := by
  unfold block
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc,pow_add]; ring

theorem bound (a : ℕ → ℤ) (q : ℚ) (b k : ℕ) (U : ℕ → ℚ) (hq : 0≤q)
    (hstep : ∀ i : Fin k, block a q (i.val*b) b + q^b*U (i.val+1) ≤ U i.val)
    (htail : 3/((k*b:ℕ)*(1-q))≤U k) : majorant a q (k*b) ≤ U 0 := by
  have h (j : ℕ) (hj : j≤k) : block a q 0 (j*b) + q^(j*b)*U j ≤ U 0 := by
    induction j with
    | zero => simp [block]
    | succ j ih =>
      have hs := hstep ⟨j,by omega⟩
      change block a q (j*b) b + q^b*U (j+1)≤U j at hs
      rw [Nat.succ_mul,split,pow_add,zero_add]
      calc
        _ = block a q 0 (j*b)+q^(j*b)*(block a q (j*b) b+q^b*U (j+1)) := by ring
        _ ≤ block a q 0 (j*b)+q^(j*b)*U j := by gcongr
        _ ≤ _ := ih (by omega)
  have he : majorant a q (k*b) = block a q 0 (k*b)+q^(k*b)*(3/((k*b:ℕ)*(1-q))) := by
    unfold majorant block; simp only [Nat.zero_add]; ring
  rw [he]
  apply le_trans _ (h k le_rfl)
  gcongr

end BSDMomentBlocks

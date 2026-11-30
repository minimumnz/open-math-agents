import BSDLevel92RepTable
import BSDSturmJets

/-! The three inputs to the level-92 differential identity through degree 96. -/
namespace BSDLevel92Inputs
open PowerSeries BSDSturmJets BSDLevel92RepTable BSDOddThetaCoefficients BSDLevel92Coordinate
open BSDLevel92Theta BSDBinaryDissection
open scoped PowerSeries
noncomputable section

def N := 2*BSDLevel92Coordinate.numerator
def D := 2*X^2*denominator
def F := X*differential
def num : Array ℤ := #[2,0,2,0,2,0,2,0,4,0,0,0,6,0,0,0,6,0,4,0,0,0,0,0,8,0,2,0,0,0,0,0,6,0,0,0,8,0,0,0,0,0,0,0,0,0,2,0,10,0,2,0,6,0,6,0,0,0,2,0,0,0,2,0,8,0,0,0,0,0,0,0,12,0,0,0,0,0,6,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,2,0,14]
def den : Array ℤ := #[0,0,2,0,-2,0,-2,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,-2,0,2,0,2,0,2,0,0,0,-2,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,-2,0,0,0,0,0,0,0,0,0,-2,0,-2,0,2]
def form : Array ℤ := #[0,1,0,-3,0,-2,0,-4,0,6,0,2,0,-5,0,6,0,4,0,-2,0,12,0,1,0,-1,0,-9,0,-7,0,-3,0,-6,0,8,0,2,0,15,0,-9,0,-8,0,-12,0,9,0,9,0,-12,0,2,0,-4,0,6,0,0,0,-2,0,-24,0,10,0,14,0,-3,0,-3,0,-3,0,3,0,-8,0,-6,0,9,0,8,0,-8,0,21,0,12,0,20,0,9,0,4,0]

private def ou (n : ℕ) := if n%2=1 then entry u n/2 else 0
private def ov (n : ℕ) := if n%2=1 then entry v n/2 else 0
private def wu (n : ℕ) := 2*entry u2 n-3*entry v4 n
private def wv (n : ℕ) := -entry u2 n-entry v2 n+3*entry u4 n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem eval_coefficient (n : ℕ) (hn : n≤96) :
    coefficient n=atIndex form n := by
  have reduce (a b c d : ℕ → ℤ) (ea : ∀ i≤n, a i=c i) (eb : ∀ i≤n, b i=d i) :
      conv a b n=conv c d n := by
    unfold conv; apply Finset.sum_congr rfl; intro ij h
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    rw [ea ij.1 (by omega),eb ij.2 (by omega)]
  have U (i : ℕ) (hi : i≤n) : oddHalf U i=ou i := by
    unfold oddHalf ou; rw [u_values ⟨i,by omega⟩]
  have V (i : ℕ) (hi : i≤n) : oddHalf V i=ov i := by
    unfold oddHalf ov; rw [v_values ⟨i,by omega⟩]
  have A (i : ℕ) (hi : i≤n) : weightU i=wu i := by
    unfold weightU wu; rw [u2_values ⟨i,by omega⟩,v4_values ⟨i,by omega⟩]
  have B (i : ℕ) (hi : i≤n) : weightV i=wv i := by
    unfold weightV wv; rw [u2_values ⟨i,by omega⟩,v2_values ⟨i,by omega⟩,u4_values ⟨i,by omega⟩]
  unfold coefficient; rw [reduce _ _ _ _ U A,reduce _ _ _ _ V B]
  have table : ∀ i : Fin 97, (∑ j ∈ Finset.range (i.val+1), ou j*wu (i.val-j))+
      (∑ j ∈ Finset.range (i.val+1), ov j*wv (i.val-j))=atIndex form i.val := by decide +kernel
  simpa only [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using table ⟨n,by omega⟩

theorem numerator_jet : Agrees 96 N num := by
  intro n hn
  change coeff n (C (2:ℤ)*BSDLevel92Coordinate.numerator)=_
  rw [coeff_C_mul,BSDLevel92Coordinate.numerator,coeff_mk,v2_values ⟨n,by omega⟩,u2_values ⟨n,by omega⟩]
  have tab : ∀ i : Fin 97, 2*((entry v2 i.val+entry u2 i.val)/2)=atIndex num i.val := by decide +kernel
  exact tab ⟨n,by omega⟩

theorem denominator_jet : Agrees 96 D den := by
  intro n hn
  rw [D,show 2*X^2*denominator=X^2*(C (2:ℤ)*denominator) by simp; ring,coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_C_mul,denominator,coeff_mk,show n-2+2=n by omega,v2_values ⟨n,by omega⟩,u2_values ⟨n,by omega⟩]
    have tab : ∀ i : Fin 97, 2*((entry v2 i.val-entry u2 i.val)/2)=atIndex den i.val := by decide +kernel
    exact tab ⟨n,by omega⟩
  · interval_cases n <;> decide +kernel

theorem differential_jet : Agrees 96 F form := by
  intro n hn
  cases n with
  | zero => rw [F,coeff_zero_X_mul]; decide +kernel
  | succ n => rw [F,coeff_succ_X_mul,differential,coeff_mk]; exact eval_coefficient _ hn

end
end BSDLevel92Inputs

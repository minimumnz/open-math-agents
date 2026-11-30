import BSDLevel92HeckeCounts

/-! Finite verification of the seven Hecke tests for the level-92 theta
differential. The remaining Hecke input is modularity of its translates. -/
namespace BSDLevel92HeckeCertificate
open BSDOddThetaCoefficients BSDLevel92Theta BSDLevel92HeckeCounts
open BSDBinaryTheta BSDBinaryDissection BSDThetaProducts BSDLevel92HeckeTest

private def scale (t : Array ℤ) (d n : ℕ) : ℤ := if d∣n then get t (n/d) else 0
private def oddRow (t : Array ℤ) (n : ℕ) : ℤ := if n%2=1 then get t n/2 else 0
private def wu (n : ℕ) := 2*scale u 2 n-3*scale v 4 n
private def wv (n : ℕ) := -scale u 2 n-scale v 2 n+3*scale u 4 n

private theorem scaled (t : Array ℤ) (F : Form) (rf : Reduced F)
    (values : ∀ i : Fin 457, r F i.val=get t i.val) (d : ℕ) (hd : 0<d) (n : ℕ) (hn : n≤456) :
    r (dilate d F) n=scale t d n := by
  unfold scale
  split_ifs with dv
  · obtain ⟨m,rfl⟩ := dv
    have low : m≤456 := le_trans (Nat.le_mul_of_pos_left m hd) hn
    rw [Nat.mul_div_cancel_left _ hd,←values ⟨m,by omega⟩]
    unfold r
    exact_mod_cast BSDBinaryThetaDilation.at_multiple d hd F rf m
  · unfold r
    rw [BSDBinaryThetaDilation.off_multiple d hd F rf n dv, Nat.cast_zero]

private def eval (n : ℕ) : ℤ := if 2∣n then 0 else
  (∑ j ∈ Finset.range (n+1),oddRow u j*wu (n-j))+
  (∑ j ∈ Finset.range (n+1),oddRow v j*wv (n-j))

private theorem counts (n : ℕ) (hn : n≤456) : coefficient n=eval n := by
  by_cases even : 2∣n
  · simp [eval,even,even_zero even]
  rw [eval,if_neg even]
  have reduce (a b c d : ℕ → ℤ) (ea : ∀ i≤n, a i=c i) (eb : ∀ i≤n, b i=d i) :
      conv a b n=conv c d n := by
    unfold conv; apply Finset.sum_congr rfl; intro ij h
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    rw [ea ij.1 (by omega),eb ij.2 (by omega)]
  have ou (i : ℕ) (hi : i≤n) : oddHalf U i=oddRow u i := by
    unfold oddHalf oddRow; rw [u_values ⟨i,by omega⟩]
  have ov (i : ℕ) (hi : i≤n) : oddHalf V i=oddRow v i := by
    unfold oddHalf oddRow; rw [v_values ⟨i,by omega⟩]
  have U' := scaled u U (by norm_num [Reduced,U]) u_values
  have V' := scaled v V (by norm_num [Reduced,V]) v_values
  have A (i : ℕ) (hi : i≤n) : weightU i=wu i := by
    unfold weightU wu twice four
    rw [U' 2 (by decide) i (by omega),V' 4 (by decide) i (by omega)]
  have B (i : ℕ) (hi : i≤n) : weightV i=wv i := by
    unfold weightV wv twice four
    rw [U' 2 (by decide) i (by omega),V' 2 (by decide) i (by omega),U' 4 (by decide) i (by omega)]
  unfold coefficient
  rw [reduce _ _ _ _ ou A,reduce _ _ _ _ ov B]
  simp only [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private def test (k i : ℕ) : Prop :=
  eval (k*i)+(if k∣i then (k:ℤ)*eval (i/k) else 0)=eval k*eval i

private instance (k i : ℕ) : Decidable (test k i) := inferInstanceAs (Decidable (_=_))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem row3 : ∀ i : Fin 25, test 3 i.val := by decide +kernel

private theorem row5 : ∀ i : Fin 25, test 5 i.val := by decide +kernel

private theorem row7 : ∀ i : Fin 25, test 7 i.val := by decide +kernel

private theorem row11 : ∀ i : Fin 25, test 11 i.val := by decide +kernel

private theorem row13 : ∀ i : Fin 25, test 13 i.val := by decide +kernel

private theorem row17 : ∀ i : Fin 25, test 17 i.val := by decide +kernel

private theorem row19 : ∀ i : Fin 25, test 19 i.val := by decide +kernel

theorem table (l : ℕ) (hl : l.Prime) (low : l≤24) (l2 : l≠2) (l23 : l≠23) (n : ℕ) (hn : n≤24) :
    transform l n=coefficient l*coefficient n := by
  have small : ∀ k : Fin 25, k.val.Prime → k.val≠23 → k.val≤19 := by decide
  have sl := small ⟨l,by omega⟩ hl l23
  have b : l*n≤456 := Nat.mul_le_mul sl hn
  have d : n/l≤456 := le_trans (Nat.div_le_self ..) (by omega)
  rw [BSDLevel92HeckeTest.transform,counts _ b,counts _ d,counts l (by omega),counts n (by omega)]
  have primes : ∀ k : Fin 25, k.val.Prime → k.val≠2 → k.val≠23 →
      k.val=3 ∨ k.val=5 ∨ k.val=7 ∨ k.val=11 ∨ k.val=13 ∨ k.val=17 ∨ k.val=19 := by decide
  let i : Fin 25 := ⟨n,by omega⟩
  rcases primes ⟨l,by omega⟩ hl l2 l23 with e|e|e|e|e|e|e
  all_goals change l=_ at e; subst l
  exacts [row3 i,row5 i,row7 i,row11 i,row13 i,row17 i,row19 i]

theorem relations (modular : ∀ p : ℕ, p.Prime → p≠2 → p≠23 → ModularTranslate p) :
    BSDLevel92Hecke.Relations := BSDLevel92HeckeTest.relations modular table

end BSDLevel92HeckeCertificate

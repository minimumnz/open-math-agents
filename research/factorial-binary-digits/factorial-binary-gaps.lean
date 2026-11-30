import Mathlib
namespace FactorialDigits
open Nat

def hasPattern (n : ℕ) : Prop := (digits 2 120).IsInfix (digits 2 n.factorial)
def oddUnit (z : ℕ) : ℕ := ordCompl[2] z

theorem unit_of_odd {m : ℕ} (hm : Odd m) : oddUnit m=m :=
  (ordCompl_eq_self_iff_zero_or_not_dvd m prime_two).2 (Or.inr (by
    obtain ⟨u,hu⟩ := hm; omega))

theorem trailing (n : ℕ) (hn : 4≤n) (hu : oddUnit n.factorial % 16 = 15) : hasPattern n := by
  obtain ⟨v,hv⟩ := (show 8 ∣ n.factorial from dvd_trans (by decide : 8 ∣ factorial 4) (factorial_dvd_factorial hn))
  have vn : v≠0 := by intro h; rw [h,mul_zero] at hv; exact factorial_ne_zero n hv
  obtain ⟨k,u,uo,vu⟩ := exists_eq_two_pow_mul_odd vn
  have uf : oddUnit n.factorial=u := by
    rw [hv,vu,show 8*(2^k*u)=2^(k+3)*u by rw [pow_add]; ring]
    exact (ordCompl_self_pow_mul u (k+3) prime_two).trans (unit_of_odd uo)
  rw [uf] at hu
  have uu : 0<u := by omega
  have ur : u=15+2^(digits 2 15).length*(u/16) := by
    rw [show (digits 2 15).length=4 by decide]; omega
  have df : digits 2 n.factorial = List.replicate k 0 ++ digits 2 120 ++ digits 2 (u/16) := by
    rw [hv,vu,show 8*(2^k*u)=2^(k+3)*u by rw [pow_add]; ring,
      digits_base_pow_mul (by decide : 1<2) uu]
    conv_lhs => rhs; rw [ur,←digits_append_digits (by decide : 0<2)]
    rw [List.replicate_add]
    simp only [List.append_assoc]
    rfl
  exact ⟨_,_,df.symm⟩

def divisor (i : ℕ) : ℕ := if i%2=1 then 1 else if i%4=2 then 2 else
  if i%8=4 then 4 else if i%16=8 then 8 else if i%32=16 then 16 else 32

def prodResidue (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => prodResidue t j * ((64*t+(j+1))/divisor (j+1)) % 16

theorem one_slot (k i e w u : ℕ) (hi : i=2^e*u) (hw : 64=2^e*w)
    (he : Even w) (ho : Odd u) (hd : divisor i=2^e) :
    oddUnit (64*k+i)%16 = ((64*(k%8)+i)/divisor i)%16 := by
  have f (q : ℕ) : 64*q+i=2^e*(w*q+u) := by rw [hi,hw]; ring
  have odd : Odd (w*k+u) := by
    obtain ⟨a,ha⟩:=he; obtain ⟨b,hb⟩:=ho; exact ⟨a*k+b,by rw [ha,hb];ring⟩
  simp only [f,oddUnit,ordCompl_self_pow_mul _ _ prime_two,hd]
  rw [show ordCompl[2] (w*k+u)=w*k+u from unit_of_odd odd]
  rw [Nat.mul_div_cancel_left _ (by positivity : 0<2^e)]
  obtain ⟨a,ha⟩ := he
  have kk := Nat.mod_add_div k 8
  have eq : w*k+u = (w*(k%8)+u) + 16*(a*(k/8)) := by
    rw [ha]; nlinarith only [congrArg (fun y:ℕ => 2*a*y) kk]
  rw [eq,Nat.add_mul_mod_self_left]

set_option maxHeartbeats 3000000 in
theorem slot (k i : ℕ) (hp : 1 ≤ i) (hb : i<64) :
    oddUnit (64*k+i)%16 = ((64*(k%8)+i)/divisor i)%16 := by
  interval_cases i
  · exact one_slot k 1 0 64 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 2 1 32 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 3 0 64 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 4 2 16 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 5 0 64 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 6 1 32 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 7 0 64 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 8 3 8 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 9 0 64 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 10 1 32 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 11 0 64 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 12 2 16 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 13 0 64 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 14 1 32 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 15 0 64 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 16 4 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 17 0 64 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 18 1 32 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 19 0 64 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 20 2 16 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 21 0 64 21 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 22 1 32 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 23 0 64 23 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 24 3 8 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 25 0 64 25 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 26 1 32 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 27 0 64 27 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 28 2 16 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 29 0 64 29 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 30 1 32 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 31 0 64 31 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 32 5 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 33 0 64 33 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 34 1 32 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 35 0 64 35 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 36 2 16 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 37 0 64 37 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 38 1 32 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 39 0 64 39 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 40 3 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 41 0 64 41 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 42 1 32 21 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 43 0 64 43 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 44 2 16 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 45 0 64 45 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 46 1 32 23 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 47 0 64 47 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 48 4 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 49 0 64 49 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 50 1 32 25 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 51 0 64 51 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 52 2 16 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 53 0 64 53 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 54 1 32 27 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 55 0 64 55 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 56 3 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 57 0 64 57 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 58 1 32 29 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 59 0 64 59 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 60 2 16 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 61 0 64 61 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 62 1 32 31 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact one_slot k 63 0 64 63 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem translated (k j : ℕ) (hj : j<64) :
    oddUnit (64*k+j).factorial %16 = oddUnit (64*k).factorial * prodResidue (k%8) j %16 := by
  induction j with
  | zero => simp [prodResidue]
  | succ j ih =>
    rw [show 64*k+j.succ=(64*k+j)+1 by omega, factorial_succ]
    change (ordCompl[2] ((64*k+j+1)*(64*k+j).factorial)) %16=_
    rw [ordCompl_mul]
    change (oddUnit (64*k+(j+1))*oddUnit (64*k+j).factorial)%16=_
    rw [Nat.mul_mod,slot k (j+1) (by omega) hj,ih (by omega)]
    simp only [prodResidue,Nat.mul_mod_mod,Nat.mod_mul_mod]
    congr 1
    ring

def witness (t u : Fin 8) : ℕ := ![![5, 11, 3, 19, 24, 6, 7, 0], ![5, 19, 3, 20, 10, 6, 7, 0], ![5, 11, 3, 21, 25, 6, 7, 0], ![5, 21, 3, 32, 10, 6, 7, 0], ![5, 11, 3, 19, 24, 6, 7, 0], ![5, 19, 3, 20, 10, 6, 7, 0], ![5, 11, 3, 21, 25, 6, 7, 0], ![5, 21, 3, 43, 10, 6, 7, 0]] t u

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem finite_cover : ∀ t u : Fin 8,
    witness t u<64 ∧ (2*u.val+1)*prodResidue t.val (witness t u)%16=15 := by decide

theorem every_block (k : ℕ) (hk : 0<k) : ∃ j<64, hasPattern (64*k+j) := by
  let U := oddUnit (64*k).factorial
  have oddU : ¬2∣U := not_dvd_ordCompl prime_two (factorial_ne_zero _)
  let t : Fin 8 := ⟨k%8,Nat.mod_lt _ (by decide)⟩
  let u : Fin 8 := ⟨U%16/2,by omega⟩
  have oddEq : U%16=2*u.val+1 := by dsimp [u]; omega
  obtain ⟨bound,cert⟩ := finite_cover t u
  refine ⟨witness t u,bound,trailing _ (by omega) ?_⟩
  rw [translated k _ bound]
  change U * prodResidue t.val (witness t u)%16=15
  rw [← Nat.mod_mul_mod,oddEq]
  exact cert

end FactorialDigits
#print axioms FactorialDigits.every_block

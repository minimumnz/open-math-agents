import Rows
import Sieve

namespace OMA.SRSFast
open OMA.SRSChecks OMA.S_oeis_a395533

private theorem put_keeps {xs : Array Bool} {i j : Nat} (h : xs[j]? = some true) :
    (xs.setIfInBounds i true)[j]? = some true := by
  rw [Array.getElem?_setIfInBounds]
  split
  · subst_vars
    by_cases b : j < xs.size
    · simp [b]
    · simp [b] at h
  · exact h

private theorem mark_keeps {xs : Array Bool} {j : Nat} (h : xs[j]? = some true)
    (a i count : Nat) : (mark a count i xs)[j]? = some true := by
  induction count generalizing xs i with
  | zero => exact h
  | succ _ ih => exact ih (put_keeps h) _

@[simp] private theorem mark_size (a count i : Nat) (xs : Array Bool) :
    (mark a count i xs).size = xs.size := by
  induction count generalizing xs i with
  | zero => rfl
  | succ _ ih => simp [mark,ih]

private theorem mark_hits {xs : Array Bool} {a count i j : Nat}
    (hj : j<count) (bound : i+a*j<xs.size) :
    (mark a count i xs)[i+a*j]? = some true := by
  induction count generalizing xs i j with
  | zero => omega
  | succ c ih =>
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at *
      change (mark a c (i+a) (xs.setIfInBounds i true))[i]? = some true
      apply mark_keeps
      rw [Array.getElem?_setIfInBounds_self, if_pos bound]
    | succ j =>
      have e : i+a*(j+1) = i+a+a*j := by ring
      rw [e] at bound ⊢
      apply ih (by omega)
      simpa using bound

private theorem row_hits {xs : Array Bool} {lo hi a b : Nat}
    (ha : 0<a) (hab : a≤b) (h2 : b≤2*a) (low : lo≤a*b) (high : a*b≤hi)
    (bound : a*b-lo < xs.size) : (row lo hi a xs)[a*b-lo]? = some true := by
  let left := max a ((lo+a-1)/a)
  let right := min (2*a) (hi/a)
  have leftb : left≤b := by
    apply max_le hab
    apply (Nat.div_le_iff_le_mul_add_pred ha).mpr
    omega
  have rightb : b≤right := le_min h2 ((Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using high))
  have start : lo≤a*left := by
    have h := Nat.mod_add_div (lo+a-1) a
    have r := Nat.mod_lt (lo+a-1) ha
    have l : (lo+a-1)/a≤left := le_max_right _ _
    have t := Nat.mul_le_mul_left a l
    omega
  have le : a*left≤a*b := Nat.mul_le_mul_left _ leftb
  have e : a*left-lo+a*(b-left)=a*b-lo := by rw [Nat.mul_sub];omega
  change (mark a (right+1-left) (a*left-lo) xs)[a*b-lo]?=some true
  rw [←e] at bound ⊢
  exact mark_hits (by omega) bound

private theorem rows_keep {xs : Array Bool} {j : Nat} (h : xs[j]?=some true)
    (lo hi count a : Nat) : (rows lo hi count a xs)[j]?=some true := by
  induction count generalizing xs a with
  | zero => exact h
  | succ _ ih => exact ih (mark_keeps h _ _ _) _

private theorem rows_hit {xs : Array Bool} {lo hi count first a b : Nat}
    (hfirst : first≤a) (hlast : a<first+count) (ha : 0<a)
    (hab : a≤b) (h2 : b≤2*a) (low : lo≤a*b) (high : a*b≤hi)
    (bound : a*b-lo < xs.size) : (rows lo hi count first xs)[a*b-lo]?=some true := by
  induction count generalizing xs first with
  | zero => omega
  | succ c ih =>
    by_cases eq : first=a
    · subst first
      exact rows_keep (row_hits ha hab h2 low high bound) _ _ _ _
    · apply ih (by omega) (by omega)
      simpa [row] using bound

theorem sieve_contains {lo hi n : Nat} (hn : 0<n) (low : lo≤n) (high : n≤hi)
    (odd : Odd (parts n)) : (sieve lo hi)[n-lo]?=some true := by
  obtain ⟨a,b,eq,ha,hab,hb⟩ := (middle_pair n hn).mp odd
  have amax : a≤hi.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hab).trans (eq ▸ high))
  have amin : (lo/2).sqrt≤a := by
    have q : lo/2≤a*a := by
      have h := Nat.mul_le_mul_left a hb
      rw [eq] at low
      nlinarith [Nat.div_mul_le_self lo 2]
    simpa using Nat.sqrt_le_sqrt q
  have hfirst : max 1 (lo/2).sqrt≤a := max_le ha amin
  subst n
  exact rows_hit hfirst (by omega) ha hab hb low high (by simp; omega)

private theorem gap_sound {xs : Array Bool} {i c d : Nat} (h : gap xs i c=some d) :
    d<c ∧ xs[i+d]? ≠ some true := by
  induction c with
  | zero => simp [gap] at h
  | succ c ih =>
    rw [gap] at h
    split at h
    · obtain ⟨di,no⟩ := ih h
      exact ⟨by omega,no⟩
    · rename_i no
      have eq := Option.some.inj h
      subst d
      exact ⟨by omega,fun e => no (by simp [e])⟩

private theorem scan_sound {xs : Array Bool} {i stopIdx k fuel : Nat} (lo : i≤k) (hi : k<stopIdx)
    (pass : scan xs stopIdx fuel i=true) : ¬(∀ d<13, xs[k+d]?=some true) := by
  intro hit
  induction fuel generalizing i with
  | zero => simp [scan] at pass; omega
  | succ fuel ih =>
    rw [scan,if_neg (by omega)] at pass
    cases g : gap xs i 13 with
    | none => simp [g] at pass
    | some d =>
      simp only [g] at pass
      obtain ⟨dc,no⟩ := gap_sound g
      by_cases past : i+d<k
      · exact ih (by omega) pass
      · have v := hit (i+d-k) (by omega)
        rw [show k+(i+d-k)=i+d by omega] at v
        exact no v

theorem block_sound {lo stop k : Nat} (low : lo≤k) (high : k<stop)
    (pass : blockPass lo stop=true) : ¬ IsStart 13 k := by
  rintro ⟨positive,odd,_,_⟩
  apply scan_sound (k:=k-lo) (Nat.zero_le _) (by omega : k-lo<stop-lo) pass
  intro d bd
  have b := sieve_contains (lo:=lo) (hi:=stop+11) (n:=k+d) (by omega) (by omega) (by omega) (odd d bd)
  rwa [show k+d-lo=k-lo+d by omega] at b

theorem passes_sound {lo stop w fuel k : Nat} (low : lo≤k) (high : k<stop)
    (pass : passes lo stop w fuel=true) : ¬ IsStart 13 k := by
  induction fuel generalizing lo with
  | zero => simp [passes] at pass; omega
  | succ _ ih =>
    rw [passes,if_neg (by omega)] at pass
    obtain ⟨front,back⟩ := Bool.and_eq_true_iff.mp pass
    by_cases h : k < min stop (lo+w)
    · exact block_sound low h front
    · exact ih (by omega) back

end OMA.SRSFast

namespace OMA.SRSFast
open OMA.SRSChecks OMA.S_oeis_a395533

/-- A successful evaluation of this particular Boolean suffices for the disproof. -/
theorem refutes_of_pass
    (verified : passes 1 5591723860 262144 21332 = true) :
    ¬ (∀ n : Nat, 2 ≤ n → a n < a (n+1)) := by
  apply OMA.SRSPacked.disproof_of_remaining
  intro k hk hmax
  exact passes_sound (by omega) (by omega) verified

end OMA.SRSFast

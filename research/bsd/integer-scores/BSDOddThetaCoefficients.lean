import BSDBinaryDissection

/-! An integral level-92 candidate supported entirely on odd indices. -/
namespace BSDOddThetaCoefficients
open BSDBinaryTheta BSDBinaryRepresentations BSDBinaryRepParity BSDBinaryDissection BSDThetaProducts BSDLevel92Theta
open Finset.HasAntidiagonal
noncomputable section

def r (F : Form) (n : ℕ) : ℤ := rep F n
def oddHalf (F : Form) (n : ℕ) : ℤ := if n%2=1 then r F n/2 else 0
def weightU (n : ℕ) := 2*r (twice U) n - 3*r (four V) n
def weightV (n : ℕ) := -r (twice U) n - r (twice V) n + 3*r (four U) n
def conv (a b : ℕ → ℤ) (n : ℕ) := ∑ p ∈ antidiagonal n, a p.1 * b p.2
def coefficient (n : ℕ) := conv (oddHalf U) weightU n + conv (oddHalf V) weightV n

private theorem dilate_odd (F : Form) (hF : Reduced F) {n d : ℕ} (hd : 0<d) (ed : 2∣d) (hn : n%2=1) :
    r (dilate d F) n=0 := by
  have h : shell (dilate d F) n=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h := (mem_shell _ (reduced_dilate hd hF) n p).mp hp
    have eq : value (dilate d F) p=(d:ℤ)*value F p := by unfold value dilate; push_cast; ring
    rw [eq] at h
    have dvd : (2:ℤ)∣(n:ℤ) := h ▸ dvd_mul_of_dvd_left (by exact_mod_cast ed) _
    exact (by omega : False)
  simp [r,rep,h]

theorem odd_data {n : ℕ} (hn : n%2=1) :
    r (twice U) n=0 ∧ r (twice V) n=0 ∧ r (four U) n=0 ∧ r (four V) n=0 := by
  have hu : Reduced U := by norm_num [Reduced,U]
  have hv : Reduced V := by norm_num [Reduced,V]
  exact ⟨dilate_odd U hu (by decide) (by decide) hn,dilate_odd V hv (by decide) (by decide) hn,
    dilate_odd U hu (by decide) (by decide) hn,dilate_odd V hv (by decide) (by decide) hn⟩

theorem dissection (n : ℕ) :
    2*oddHalf U n = r U n - r (twice U) n - r (twice V) n + r (four U) n ∧
    2*oddHalf V n = r V n - 2*r (twice U) n + r (four V) n := by
  by_cases hn : n%2=1
  · obtain ⟨a,b,c,d⟩ := odd_data hn
    have even (F : Form) (rf : Reduced F) : 2∣r F n := by
      unfold r; exact_mod_cast rep_even F rf (by omega : 0<n)
    have eu := even U (by norm_num [Reduced,U]); have ev := even V (by norm_num [Reduced,V])
    simp only [oddHalf,if_pos hn,a,b,c,d]; omega
  · have en : 2∣n := by omega
    have h1 := even_U en; have h2 := even_V en
    simp only [oddHalf,if_neg hn,r]; omega

theorem even_zero {n : ℕ} (hn : 2∣n) : coefficient n=0 := by
  have vanish (F : Form) (g : ℕ → ℤ) (hg : ∀ j, j%2=1 → g j=0) : conv (oddHalf F) g n=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have h : p.1+p.2=n := mem_antidiagonal.mp hp
    by_cases e : p.1%2=1
    · simp [hg _ (by omega : p.2%2=1)]
    · simp [oddHalf,e]
  unfold coefficient
  rw [vanish U weightU (by intro j hj; obtain ⟨a,b,c,d⟩ := odd_data hj; simp [weightU,a,d]),
    vanish V weightV (by intro j hj; obtain ⟨a,b,c,d⟩ := odd_data hj; simp [weightV,a,b,c]),add_zero]

theorem elliptic_even {n : ℕ} (hn : 2∣n) :
    coefficient n=(BSDRankZeroIsogenyClass.short (-1) 1).LFunction n := by
  rw [even_zero hn]
  exact (BSDShortFourierCoefficients.even_zero (-1) 1 ⟨-12,by decide⟩ hn).symm

private theorem table (i : Fin 8) : coefficient (i.val+1) = ![1,0,-3,0,-2,0,-4,0] i := by
  fin_cases i <;> decide +kernel

theorem prefix_agrees {n : ℕ} (hn : n≤8) : coefficient n=(BSDRankZeroIsogenyClass.short (-1) 1).LFunction n := by
  cases n with
  | zero => exact elliptic_even (by decide)
  | succ k =>
    let i : Fin 8 := ⟨k,by omega⟩
    exact (table i).trans (BSDShortFourierCoefficients.prefix_m1.1 i).symm

/-- Modulo two, only the constant term of each even weight contributes. -/
theorem residue (n : ℕ) : (coefficient n:ZMod 2)=(oddHalf V n:ZMod 2) - oddHalf U n := by
  have rr (F : Form) (rf : Reduced F) {j : ℕ} (hj : 0<j) : (r F j:ZMod 2)=0 := by
    obtain ⟨k,h⟩ := rep_even F rf hj
    unfold r; push_cast; rw [h]; push_cast; simp [show (2:ZMod 2)=0 by decide]
  have hu : Reduced U := by norm_num [Reduced,U]
  have hv : Reduced V := by norm_num [Reduced,V]
  have wu {j : ℕ} (hj : 0<j) : (weightU j:ZMod 2)=0 := by
    unfold weightU twice four; push_cast
    rw [rr _ (reduced_dilate (by decide : 0<2) hu) hj,rr _ (reduced_dilate (by decide : 0<4) hv) hj]; ring
  have wv {j : ℕ} (hj : 0<j) : (weightV j:ZMod 2)=0 := by
    unfold weightV twice four; push_cast
    rw [rr _ (reduced_dilate (by decide : 0<2) hu) hj,rr _ (reduced_dilate (by decide : 0<2) hv) hj,
      rr _ (reduced_dilate (by decide : 0<4) hu) hj]; ring
  have C (a w : ℕ → ℤ) (hw : ∀ j, 0<j → (w j:ZMod 2)=0) :
      (conv a w n:ZMod 2)=(a n:ZMod 2)*w 0 := by
    unfold conv; push_cast
    calc
      _ = ∑ ij ∈ antidiagonal n, (if ij=(n,0) then (a n:ZMod 2)*w 0 else 0) := by
        apply Finset.sum_congr rfl; rintro ⟨i,j⟩ hm
        have eq : i+j=n := mem_antidiagonal.mp hm
        by_cases h : j=0
        · subst j; simp only [add_zero] at eq; subst i; simp
        · simp [h,hw j (by omega)]
      _ = _ := by simp [mem_antidiagonal]
  unfold coefficient; push_cast; rw [C _ _ (fun _ ↦ wu), C _ _ (fun _ ↦ wv)]
  norm_num [weightU,weightV,r,rep_zero]; simp [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]

end
end BSDOddThetaCoefficients

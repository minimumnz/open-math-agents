import BSDBinaryRepParity

/-! Integrality of every coefficient of the normalized level-92 theta combination. -/
namespace BSDLevel92Integral
open BSDBinaryTheta BSDBinaryRepresentations BSDThetaProducts BSDBinaryRepParity BSDLevel92Theta
open Finset.HasAntidiagonal
noncomputable section

private theorem convolution_residue (F G : Form) (hf : Reduced F) (hg : Reduced G) {n : ℕ} (hn : 0<n) :
    (convolution F G n:ZMod 4) = (rep F n:ZMod 4) + rep G n := by
  classical
  unfold convolution; push_cast
  calc
    _ = ∑ ij ∈ antidiagonal n, ((if ij=(n,0) then (rep F n:ZMod 4) else 0) +
          (if ij=(0,n) then (rep G n:ZMod 4) else 0)) := by
      apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ hm
      have e : i+j=n := mem_antidiagonal.mp hm
      by_cases iz : i=0
      · subst i; simp only [zero_add] at e; subst j; simp [rep_zero,hn.ne']
      by_cases jz : j=0
      · subst j; simp only [add_zero] at e; subst i; simp [rep_zero,hn.ne']
      obtain ⟨x,hx⟩ := rep_even F hf (Nat.pos_of_ne_zero iz)
      obtain ⟨y,hy⟩ := rep_even G hg (Nat.pos_of_ne_zero jz)
      simp [iz,jz,hx,hy]
      ring_nf; rfl
    _ = _ := by simp [Finset.sum_add_distrib,mem_antidiagonal]

private theorem conv_zero (F G : Form) : convolution F G 0=1 := by
  simp [convolution,rep_zero]

private theorem twice_even (F : Form) (hf : Reduced F) {n : ℕ} (hn : 0<n) :
    2*(rep F n:ZMod 4)=0 := by
  obtain ⟨k,e⟩ := rep_even F hf hn
  rw [e]; push_cast; ring_nf; rfl

private theorem block_mod (F G : Form) (hf : Reduced F) (hg : Reduced G) (s : ℕ) (hs : 0<s)
    {n : ℕ} (hn : 0<n) : (coeff ⟨F,G,2,s⟩ n:ZMod 4) = (rep F n:ZMod 4) + rep G n := by
  unfold coeff; push_cast
  have h₁ := reduced_dilate (d:=4) (by decide) hf
  have h₂ := reduced_dilate (pow_pos hs 2) hg
  rw [convolution_residue F G hf hg hn,convolution_residue _ _ h₁ h₂ hn]
  linear_combination -(s:ZMod 4)*(twice_even _ h₁ hn) - (s:ZMod 4)*(twice_even _ h₂ hn)

theorem divisible (n : ℕ) : (4:ℤ) ∣ numerator n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · change (4:ℤ) ∣ (coeff ⟨U,U,2,2⟩ 0+coeff ⟨U,W,2,1⟩ 0-3*coeff ⟨U,Z,2,1⟩ 0-coeff ⟨V,W,2,1⟩ 0)
    norm_num [coeff,conv_zero]
  have hu : Reduced U := by norm_num [Reduced,U]
  have hv : Reduced V := by norm_num [Reduced,V]
  have hw : Reduced W := by norm_num [Reduced,W]
  have hz : Reduced Z := by norm_num [Reduced,Z]
  have eq : (rep V n:ZMod 4)=(rep Z n:ZMod 4) := (ZMod.natCast_eq_natCast_iff ..).mpr (principal_congruence n)
  change ((4:ℕ):ℤ) ∣ numerator n
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((coeff ⟨U,U,2,2⟩ n+coeff ⟨U,W,2,1⟩ n-3*coeff ⟨U,Z,2,1⟩ n-coeff ⟨V,W,2,1⟩ n:ℤ):ZMod 4)=0
  push_cast; rw [block_mod U U hu hu 2 (by decide) hn,block_mod U W hu hw 1 (by decide) hn,
    block_mod U Z hu hz 1 (by decide) hn,block_mod V W hv hw 1 (by decide) hn,eq]
  ring_nf; simp [show (4:ZMod 4)=0 by decide]

def coefficient (n : ℕ) := numerator n/4

theorem normalized (n : ℕ) : numerator n=4*coefficient n := by
  obtain ⟨k,h⟩ := divisible n
  simp [coefficient,h]

end
end BSDLevel92Integral

module
public import BSDOddCharacter
import all CW_T_R1_H2_R1_H2_R1_H1
public import Mathlib

/-! The signed Gaussian residue sum used to construct elliptic units
vanishes at every odd squarefree conductor greater than one. -/
namespace BSDTunnellWeights
open TunnellGaussian TunnellCMLSeries

private def rotate {n : ℕ} (a b : ℕ) (r : Residues n) : Residues n :=
  (a*r.1-b*r.2,b*r.1+a*r.2)

private theorem rotate_injective {n a b : ℕ} (h : (a^2+b^2).Coprime (4*n)) :
    Function.Injective (rotate (n:=n) a b) := by
  have hu := (ZMod.isUnit_iff_coprime (a^2+b^2) (4*n)).mpr h
  push_cast at hu
  intro r s he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp [rotate] at hx hy
  apply Prod.ext <;> apply hu.mul_left_cancel
  · linear_combination (a:ZMod (4*n))*hx + (b:ZMod (4*n))*hy
  · linear_combination (a:ZMod (4*n))*hy - (b:ZMod (4*n))*hx

public theorem weight_sum_zero {n : ℕ} (hs : Squarefree n) (ho : Odd n) (hn : 1<n) :
    letI : NeZero (4*n) := ⟨by omega⟩
    let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
    let w (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
      let m := (b v).norm.natAbs
      open Classical in if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
    ∑ v, w v = 0 := by
  classical
  let : NeZero (4*n) := ⟨by omega⟩
  change ∑ v : Residues n, charWeight n (liftResidue v) = 0
  obtain ⟨a,b,ha,hb,hcop,hjac⟩ := BSDOddCharacter.norm_nonresidue hs ho hn
  let g : GaussianInt := ⟨a,b⟩
  have hga : (a:ℤ)%4=1 := by exact_mod_cast ha
  have hgb : (b:ℤ)%4=0 := by exact_mod_cast hb
  have hpri : Primary g := by
    rw [primary_iff]; change (b:ℤ)%2=0 ∧ ((a:ℤ)+b)%4=1; omega
  have hnrm : g.norm.natAbs = a^2+b^2 := by
    apply Int.natCast_inj.mp
    rw [GaussianInt.natCast_natAbs_norm,norm_sq]; push_cast; rfl
  have hodd : Odd (a^2+b^2) := by
    have hao : Odd a := Nat.odd_iff.mpr (by omega)
    have hbe : Even b := even_iff_two_dvd.mpr (by omega)
    exact (show Odd (a^2) from hao.pow).add_even (hbe.pow_of_ne_zero two_ne_zero)
  have hunit : twistSign n g.norm.natAbs = -1 := by simp [twistSign,hnrm,hodd,hjac]
  have flip (v : GaussianInt) : charWeight n (g*v) = -charWeight n v := by
    simp only [charWeight,primary_mul_iff hpri,Zsqrtd.norm_mul,Int.natAbs_mul,twistSign_mul,hunit]
    split_ifs <;> ring
  let e := Equiv.ofBijective (rotate (n:=n) a b) (Finite.injective_iff_bijective.mp (rotate_injective hcop))
  have he (v : Residues n) : charWeight n (liftResidue (e v)) = -charWeight n (liftResidue v) := by
    rw [← flip]
    apply charWeight_residue
    rw [residue_lift (by omega : 0<n)]
    apply Prod.ext <;> simp [e,rotate,residue,liftResidue,g,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  have H := Equiv.sum_comp e (fun r ↦ charWeight n (liftResidue r))
  simp only [he,Finset.sum_neg_distrib] at H
  omega

end BSDTunnellWeights

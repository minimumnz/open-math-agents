import BSDFermatDescentLabels
import BSDFermatIdealKummer
import BSDTwoCosetCertificates

/-! An explicit two-descent upper bound for the rational rank of every
odd squarefree quadratic twist of the Fermat cubic. -/
namespace BSDFermatLocalRankBound
open BSDFermatDescentLabels BSDFermatIdealKummer BSDPureCubicField BSDPureCubicIntegers
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling

def rootCount : ℕ → ℕ
  | 0 => 0
  | p+1 => Fintype.card (Roots (p+1))

def bound (d : ℕ) := ∏ p ∈ d.primeFactors, (rootCount p+1)

noncomputable section

private theorem encoded {D : ℤ} (hs : Squarefree D.natAbs) (P : (model D).Point) :
    Nonempty (Data D (numerator D P)) := by
  cases P with
  | zero => exact ⟨atZero D⟩
  | some x y h =>
    obtain ⟨n,_,hx,hc,_,eq⟩ := denominator h
    have hn := ne (D:=D) (fun e ↦ hs.ne_zero (by simp [e])) (.some x y h)
    simp only [numerator,hx,Nat.cast_pow] at hn ⊢
    exact of_point hs hc hn eq

private theorem labels_card (D : ℤ) : Nat.card (Label D)=bound D.natAbs := by
  rw [Nat.card_pi]
  unfold bound
  conv_rhs => rw [←Finset.prod_attach]
  apply Finset.prod_congr (by simp)
  intro p _
  obtain ⟨p,hp⟩ := p
  cases p with
  | zero => exact (Nat.prime_of_mem_primeFactors hp).ne_zero rfl |>.elim
  | succ p => rw [Nat.card_eq_fintype_card,Fintype.card_option]; rfl

theorem rank_bound {D : ℤ} (hD : Odd D) (hs : Squarefree D.natAbs) :
    2^Module.finrank ℤ (model D).Point ≤ bound D.natAbs := by
  classical
  have hd : (D:ℚ)≠0 := by exact_mod_cast (show D≠0 from fun e ↦ hs.ne_zero (by simp [e]))
  let : (model D).IsElliptic := elliptic (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd))
  let G := (model D).Point ⧸ (BSDTwoCosetCertificates.two (model D)).range
  let rep (g : G) := Classical.choose (QuotientAddGroup.mk_surjective (s:=(BSDTwoCosetCertificates.two (model D)).range) g)
  have hre (g : G) : (rep g:G)=g := Classical.choose_spec (QuotientAddGroup.mk_surjective (s:=(BSDTwoCosetCertificates.two (model D)).range) g)
  let v (g : G) := (encoded hs (rep g)).some
  let f (g : G) := label (v g)
  have inj : Function.Injective f := by
    intro i j he
    obtain ⟨T,hT⟩ := same_coset hD hs (rep i) (rep j) (same hs.ne_zero (v i) (v j) he)
    rw [←hre i,←hre j]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨T,hT⟩
  let (p : D.natAbs.primeFactors) : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  have hcard := Nat.card_le_card_of_injective f inj
  rw [labels_card] at hcard
  have eq := BSDTwoCosetCertificates.coset_count (model D)
  exact le_trans (by rw [eq]; exact Nat.le_mul_of_pos_right _ (by omega) : 2^Module.finrank ℤ (model D).Point≤Nat.card G) hcard

end
end BSDFermatLocalRankBound

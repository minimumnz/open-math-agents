import BSDLevel92DifferentialIdentity

/-! A weight-two Hecke identity at level 92 is determined by degrees 0 to 24.
Even coefficients vanish and the relation at 23 follows from the ramified factor. -/
namespace BSDLevel92HeckeTest
open BSDGamma92Index BSDOddThetaCoefficients BSDLevel92Inputs BSDLevel92ThetaForms
open UpperHalfPlane PowerSeries CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped ModularForm MatrixGroups PowerSeries
noncomputable section

private instance : level.IsArithmetic :=
  inferInstanceAs ((Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).IsArithmetic)
private instance : level.HasDetOne :=
  inferInstanceAs ((Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).HasDetOne)
private theorem period : (1:ℝ)∈level.strictPeriods := by
  change _∈(Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

theorem weight_two_sturm (f : ModularForm level 2)
    (h : ∀ n≤24, (qExpansion 1 f).coeff n=0) : f=0 := by
  apply BSDSubgroupSturm.of_coefficients ((Gamma0 92).map_le_range (mapGL ℝ)) period
  intro n hn
  apply h
  change n ≤ (2*(level.relIndex 𝒮ℒ:ℤ)).toNat/12 at hn
  have := relative_index_le
  omega

private theorem F_coeff (n : ℕ) : coeff n F=coefficient n := by
  cases n with
  | zero => rw [F,coeff_zero_X_mul,even_zero (by decide : 2∣0)]
  | succ n => rw [F,coeff_succ_X_mul,BSDLevel92Coordinate.differential,coeff_mk]

def transform (p n : ℕ) : ℤ :=
  coefficient (p*n) + if p∣n then (p:ℤ)*coefficient (n/p) else 0

/-- This is the existence of the usual weight-two Hecke translate of the
explicit modular form, specified by its Fourier expansion. -/
def ModularTranslate (p : ℕ) : Prop :=
  ∃ g : ModularForm level 2, ∀ n, coeff n (qExpansion 1 g)=(transform p n:ℂ)

theorem of_initial {p : ℕ} (modular : ModularTranslate p)
    (h : ∀ n≤24, transform p n=coefficient p*coefficient n) :
    ∀ n, transform p n=coefficient p*coefficient n := by
  obtain ⟨g,hg⟩ := modular
  obtain ⟨_,_,_,f,_,_,_,hf⟩ := BSDLevel92DifferentialIdentity.weight_two
  have hq (n : ℕ) : coeff n (qExpansion 1 f)=(coefficient n:ℂ) := by
    rw [hf,coeff_map,F_coeff]; rfl
  let w : ModularForm level 2 := (coefficient p:ℂ) • f
  have hw (n : ℕ) : coeff n (qExpansion 1 w)=(coefficient p:ℂ)*coefficient n := by
    rw [show qExpansion 1 w=(coefficient p:ℂ) • qExpansion 1 f from
      ModularForm.qExpansion_smul one_pos period (coefficient p:ℂ) f,map_smul,hq,smul_eq_mul]
  have z : g-w=0 := weight_two_sturm _ (by
    intro n hn
    have qsub : qExpansion 1 (g-w : ModularForm level 2)=qExpansion 1 g-qExpansion 1 w :=
      ModularForm.qExpansion_sub one_pos period g w
    rw [qsub,map_sub,hg,hw,h n hn,Int.cast_mul,sub_self])
  intro n
  have e := (hg n).symm.trans ((sub_eq_zero.mp z) ▸ hw n : coeff n (qExpansion 1 g)=_)
  exact_mod_cast e

private theorem recurrence {l : ℕ} (e : ∀ n, transform l n=coefficient l*coefficient n) (n : ℕ) :
    coefficient (l*n)=coefficient l*coefficient n-
      (if l∣n then (l:ℤ)*coefficient (n/l) else 0) := by
  have h := e n
  unfold transform at h
  omega

private theorem big_initial {p : ℕ} (hp : p.Prime) (big : 24<p)
    (small : ∀ l : ℕ, l.Prime → l≤24 → l≠2 → l≠23 →
      ∀ n, transform l n=coefficient l*coefficient n) :
    ∀ n≤24, transform p n=coefficient p*coefficient n := by
  have one : coefficient 1=1 := by decide +kernel
  have core (n : ℕ) (hn : n≤24) : coefficient (p*n)=coefficient p*coefficient n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases even : 2∣n
      · rw [even_zero (dvd_mul_of_dvd_right even p),even_zero even,mul_zero]
      by_cases single : n=1
      · simp [single,one]
      obtain ⟨l,hl,dv⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
      obtain ⟨m,eq⟩ := dv
      have mpos : 0 < m := by
        by_contra! z
        have hzero : m=0 := by omega
        simp [hzero] at eq
        omega
      have ml : m<n := by rw [eq]; have := Nat.mul_le_mul_right m hl.two_le; omega
      have lsmall : l≤24 := le_trans (Nat.le_of_dvd (by omega) ⟨m,eq⟩) hn
      have ne2 : l≠2 := by rintro rfl; exact even ⟨m,eq⟩
      by_cases bad : l=23
      · subst l
        have mm : m=1 := by omega
        rw [mm,mul_one] at eq
        subst n
        rw [mul_comm p 23,BSDRamifiedTheta.coefficient_23,
          show coefficient 23=1 from (by simpa using (BSDRamifiedTheta.coefficient_23 1).trans one),mul_one]
      have eigen := small l hl lsmall ne2 bad
      have perm : p*n=l*(p*m) := by rw [eq]; ring
      have nlp : ¬l∣p := by intro dv; have := (Nat.prime_dvd_prime_iff_eq hl hp).mp dv; omega
      have isp : l∣p*m ↔ l∣m := ⟨fun v ↦ (hl.dvd_mul.mp v).resolve_left nlp,fun v ↦ dvd_mul_of_dvd_right v p⟩
      rw [perm,eq,recurrence eigen (p*m),recurrence eigen m,ih m ml (by omega)]
      by_cases dm : l∣m
      · rw [if_pos (isp.mpr dm),if_pos dm,Nat.mul_div_assoc p dm,
          ih (m/l) (lt_of_le_of_lt (Nat.div_le_self ..) ml) (by have := Nat.div_le_self m l; omega)]
        ring
      · rw [if_neg (mt isp.mp dm),if_neg dm]; ring
  intro n hn
  by_cases z : n=0
  · subst n; simp [transform,even_zero (by decide : 2∣0)]
  · have no : ¬p∣n := by intro dv; have := Nat.le_of_dvd (by omega) dv; omega
    simp [transform,no,core n hn]

/-- It suffices to construct the Hecke translates and check the seven good
small primes in degrees 0 through 24. No dimension formula is needed. -/
theorem relations
    (modular : ∀ p : ℕ, p.Prime → p≠2 → p≠23 → ModularTranslate p)
    (table : ∀ l : ℕ, l.Prime → l≤24 → l≠2 → l≠23 →
      ∀ n≤24, transform l n=coefficient l*coefficient n) :
    BSDLevel92Hecke.Relations := by
  have small (l : ℕ) (hl : l.Prime) (low : l≤24) (l2 : l≠2) (l23 : l≠23) :=
    of_initial (modular l hl l2 l23) (table l hl low l2 l23)
  intro p n hp p2 p23 _ _
  by_cases low : p≤24
  · exact recurrence (small p hp low p2 p23) n
  · exact recurrence (of_initial (modular p hp p2 p23) (big_initial hp (by omega) small)) n

end
end BSDLevel92HeckeTest

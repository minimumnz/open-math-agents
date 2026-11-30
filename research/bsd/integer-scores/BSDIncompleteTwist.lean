import BSDDeletedEuler
import BSDShortTwistCoefficients

/-! The analytic order of a quadratic twist from a series involving only
the original curve's coefficients away from the bad primes. -/
namespace BSDIncompleteTwist
open WeierstrassCurve BSDRankZeroIsogenyClass BSDShortCubicIntegers
open BSDFiniteEuler BSDDeletedEuler ArithmeticFunction
open scoped Classical NumberField
noncomputable section

def omitted (M : ℕ) : Finset (Place ℚ) := M.primeFactors.attach.image
  (fun p ↦ (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p.val,Nat.prime_of_mem_primeFactors p.prop⟩ : Place ℚ))

theorem away_iff {M : ℕ} (hn : M≠0) (n : ℕ) : Away (omitted M) n ↔ n.Coprime M := by
  constructor
  · intro h
    by_contra nc
    obtain ⟨p,hp,hd,hM⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    let P : Nat.Primes := ⟨p,hp⟩
    let v : Place ℚ := Rat.HeightOneSpectrum.primesEquiv.symm P
    have hv : v∈omitted M := Finset.mem_image.mpr ⟨⟨p,hp.mem_primeFactors hM hn⟩,Finset.mem_attach ..,rfl⟩
    have e : (prime v).val=p := congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply P)
    exact h v hv (e ▸ hd)
  · intro h v hv hd
    obtain ⟨⟨p,hp⟩,_,rfl⟩ := Finset.mem_image.mp hv
    have e := congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R:=𝓞 ℚ)).apply_symm_apply (⟨p,Nat.prime_of_mem_primeFactors hp⟩ : Nat.Primes))
    change (Rat.HeightOneSpectrum.primesEquiv (Rat.HeightOneSpectrum.primesEquiv.symm (⟨p,_⟩ : Nat.Primes) : Place ℚ)).val∣n at hd
    rw [e] at hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,hd,Nat.dvd_of_mem_primeFactors hp⟩) h

def level (A B d : ℤ) := (2*d*delta A B).natAbs

def series (A B d : ℤ) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ if n.Coprime (level A B d) then (jacobiSym d n:ℂ)*((short A B).LFunction n:ℂ) else 0) s

def Continues (A B d : ℤ) (L : ℂ → ℂ) := Meromorphic L ∧ ∀ s : ℂ, 3/2<s.re → L s=series A B d s

abbrev twist (A B d : ℤ) := short (d^2*A:ℤ) (d^3*B:ℤ)
variable (A B d : ℤ) [(short A B).IsElliptic] [(twist A B d).IsElliptic]

omit [(twist A B d).IsElliptic] in
private theorem level_ne (hd : d≠0) : level A B d≠0 := by
  have h : delta A B≠0 := by
    intro h; apply (short A B).isUnit_Δ.ne_zero
    have eq : (short A B).Δ=16*(delta A B:ℚ) := by simp [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,delta]; ring
    rw [eq,h]; norm_num
  exact Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) hd) h)

theorem series_eq (hd : d≠0) (s : ℂ) (hs : 3/2<s.re) :
    series A B d s=(twist A B d).LSeries s*multiplier (twist A B d) (omitted (level A B d)) s := by
  rw [LSeries_denominator _ _ hs]
  unfold series
  congr 1
  funext n
  rw [ArithmeticFunction.intCoe_apply,BSDDeletedEuler.coefficient,away_iff (level_ne A B d hd)]
  by_cases h : n.Coprime (level A B d)
  · rw [if_pos h,if_pos h,BSDShortTwistCoefficients.coefficient A B d n h,Int.cast_mul]
  · simp [h]

/-- At every point in Re(s)>1/2 the omitted Euler factors are nonzero. -/
theorem order_iff (hd : d≠0) (z : ℂ) (hz : 1/2<z.re) (r : WithTop ℤ) :
    (∃ L, HasseWeil.HasMeromorphicContinuation (twist A B d) L ∧ meromorphicOrderAt L z=r) ↔
      ∃ C, Continues A B d C ∧ meromorphicOrderAt C z=r := by
  let E := twist A B d
  let S := omitted (level A B d)
  let Q := multiplier E S
  have an (t : ℂ) : AnalyticAt ℂ Q t := (multiplier_differentiable E S).analyticAt t
  have nz (t : ℂ) (ht : 1/2<t.re) : Q t≠0 := multiplier_ne_zero E S t ht
  have ord : meromorphicOrderAt Q z=0 := (an z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (nz z hz)
  constructor
  · rintro ⟨L,h,H⟩
    refine ⟨L*Q,⟨fun t ↦ (h.1 t).mul (an t).meromorphicAt,?_⟩,?_⟩
    · intro t ht; rw [series_eq A B d hd t ht]; exact congrArg (·*Q t) (h.2 t ht)
    · rw [meromorphicOrderAt_mul (h.1 z) (an z).meromorphicAt,ord,add_zero,H]
  · rintro ⟨C,h,H⟩
    refine ⟨C/Q,⟨fun t ↦ (h.1 t).div (an t).meromorphicAt,?_⟩,?_⟩
    · intro t ht
      change C t/Q t=_
      rw [h.2 t ht,series_eq A B d hd t ht]
      exact mul_div_cancel_right₀ _ (nz t (by linarith))
    · rw [meromorphicOrderAt_div (h.1 z) (an z).meromorphicAt,ord,H]; simp

theorem weakBSD_iff (hd : d≠0) : Affine.NumberField.WeakBSD (twist A B d) ↔
    ∃ C, Continues A B d C ∧ meromorphicOrderAt C 1=Module.finrank ℤ (twist A B d).Point :=
  order_iff A B d hd 1 (by norm_num) _

end
end BSDIncompleteTwist

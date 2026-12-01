import BSDFermatMovingNonresidue

/-! Explicit obstructions at the sextic prime to two of the pure sextic choices. -/
namespace BSDFermatMovingExclusion
open BSDFermatMovingFactors BSDFermatMovingCharacters

private def w₀ {K : Type*} [CommRing K] (r e : K) := -2-r-2*r^2-4*e-2*r*e-r^2*e
private def w₁ {K : Type*} [CommRing K] (r e : K) := 4-r+r^2+2*e-2*r*e-r^2*e

private theorem identities {K : Type*} [Field K] {r e s : K} (hr : r^3=2)
    (he : e^2+e+1=0) (hs : s=3*e*(1-r+r^2)) :
    cubic s 1 * value₀ s 1 (r*e^2) * (r*e^2-r) = (r-1)*(81*w₀ r e)^2 ∧
    cubic s 1 * value₁ s 1 (r*e^2) * (r*e^2-r*e) = (r-1)*(81*w₁ r e)^2 := by
  rw [hs]
  unfold cubic value₀ value₁ w₀ w₁
  constructor <;> grind

private theorem witnesses {K : Type*} [Field K] {r e : K} (hr : r^3=2) (he : e^2+e+1=0) :
    w₀ r e*(4-4*r+r^2+2*e-2*r*e+2*r^2*e)=18 ∧
    w₁ r e*(2+r^2-2*e+2*r^2*e)=18 := by
  unfold w₀ w₁; constructor <;> grind

/-- With the unit factor absent, both of the first two nontrivial sextic labels
already fail the test at the third residue root. -/
theorem excluded {s q : ℕ} [hp : Fact q.Prime] (sm : s%12=5) (eqn : (q:ℤ)=sextic (s:ℤ) 1) :
    let t := (s:ZMod q)
    let r := root t
    let e := unity t
    ¬IsSquare (cubic t 1*value₀ t 1 (r*e^2)*(r*e^2-r)) ∧
      ¬IsSquare (cubic t 1*value₁ t 1 (r*e^2)*(r*e^2-r*e)) := by
  dsimp only
  let t := (s:ZMod q)
  let r := root t
  let e := unity t
  have n := BSDFermatMovingNonresidue.three_times sm eqn
  have h3 : (3:ZMod q)≠0 := by intro h; apply n; simp [h]
  have h2 : (2:ZMod q)≠0 := by
    have h7 : 7<q := by
      have h : (0:ℤ)≤(q:ℤ)-59049 := by
        rw [eqn]; unfold sextic; ring_nf; positivity
      omega
    change ((2:ℕ):ZMod q)≠0
    exact fun h ↦ (by omega : ¬q≤2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp h))
  have h18 : (18:ZMod q)≠0 := by rw [show (18:ZMod q)=2*3^2 by norm_num]; exact mul_ne_zero h2 (pow_ne_zero _ h3)
  have h81 : (81:ZMod q)≠0 := by rw [show (81:ZMod q)=3^4 by norm_num]; exact pow_ne_zero _ h3
  have hz : sextic t 1=0 := by
    have z := congrArg (fun i : ℤ ↦ (i:ZMod q)) eqn
    simpa [t,sextic] using z.symm
  obtain ⟨hr,he⟩ := split_data h3 hz
  have rel : t=3*e*(1-r+r^2) := coordinate h3 hr
  obtain ⟨a,b⟩ := identities hr he rel
  obtain ⟨w,z⟩ := witnesses hr he
  have nw₀ : w₀ r e ≠ 0 := by intro h; rw [h,zero_mul] at w; exact h18 w.symm
  have nw₁ : w₁ r e ≠ 0 := by intro h; rw [h,zero_mul] at z; exact h18 z.symm
  have no (W : ZMod q) (hW : W≠0) : ¬IsSquare ((r-1)*(81*W)^2) := by
    rintro ⟨b,hb⟩
    apply BSDFermatMovingNonresidue.unit_at_root sm eqn
    refine ⟨b/(81*W),?_⟩
    change r-1=_
    field_simp [h81,hW]
    linear_combination hb
  exact ⟨fun h ↦ no _ nw₀ (a ▸ h),fun h ↦ no _ nw₁ (b ▸ h)⟩

end BSDFermatMovingExclusion

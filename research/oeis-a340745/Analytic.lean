import OMAReductions.R_oeis_a340745_R1
import Mathlib

/-!
# The limit along the inverse orbit and its quadratic error (oeis-a340745.R1.H1)

With `x = inverseOrbit (k + 1)` one has `inverseOrbit k = x + x²`, so `track (k + 1) = track k - D x`
where `D x = log (1 + x) - x / (1 + x)`. Two derivative arguments give
`x²/2 - 2x³/3 ≤ D x ≤ x²/2`; summing from `k` to `m` telescopes to the stated bounds for
`track k - track m`, `track` decreases and is bounded below, and letting `m → ∞` (the orbit tends
to `0`) gives the bounds for `track k - c`.
-/

namespace A5A340745

open Filter Set OMA.S_oeis_a340745 OMA.R_oeis_a340745_R1
open scoped Topology

theorem nonneg_of_deriv (g g' : ℝ → ℝ) (h0 : g 0 = 0)
    (hd : ∀ x, 0 ≤ x → HasDerivAt g (g' x) x) (hpos : ∀ x, 0 < x → 0 ≤ g' x) :
    ∀ x, 0 ≤ x → 0 ≤ g x := by
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact hpos x hx
  intro x hx
  have := hmono (show (0 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.2 le_rfl) (show x ∈ Ici (0 : ℝ) from hx) hx
  rwa [h0] at this

theorem D_lower (x : ℝ) (hx : 0 ≤ x) :
    x ^ 2 / 2 - 2 / 3 * x ^ 3 ≤ Real.log (1 + x) - x / (1 + x) := by
  have key := nonneg_of_deriv
    (fun y => Real.log (1 + y) - y / (1 + y) - (y ^ 2 / 2 - 2 / 3 * y ^ 3))
    (fun y => 1 / (1 + y) - ((1 * (1 + y) - y * 1) / (1 + y) ^ 2) -
      ((2 * y ^ 1) / 2 - 2 / 3 * (3 * y ^ 2)))
    (by simp) ?_ ?_ x hx
  · linarith
  · intro y hy
    have hy1 : (1 + y) ≠ 0 := by positivity
    have h1 := ((hasDerivAt_id y).const_add 1).log (by simpa using hy1)
    have h2 := (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) (by simpa using hy1)
    have h3 := ((hasDerivAt_pow 2 y).div_const 2).sub ((hasDerivAt_pow 3 y).const_mul (2 / 3 : ℝ))
    exact (h1.sub h2).sub h3
  · intro y hy
    have hy1 : 0 < 1 + y := by linarith
    have e : 1 / (1 + y) - ((1 * (1 + y) - y * 1) / (1 + y) ^ 2) -
        ((2 * y ^ 1) / 2 - 2 / 3 * (3 * y ^ 2)) = (3 * y ^ 3 + 2 * y ^ 4) / (1 + y) ^ 2 := by
      field_simp
      ring
    rw [e]
    positivity

theorem D_upper (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1 + x) - x / (1 + x) ≤ x ^ 2 / 2 := by
  have key := nonneg_of_deriv
    (fun y => y ^ 2 / 2 - (Real.log (1 + y) - y / (1 + y)))
    (fun y => (2 * y ^ 1) / 2 - (1 / (1 + y) - ((1 * (1 + y) - y * 1) / (1 + y) ^ 2)))
    (by simp) ?_ ?_ x hx
  · linarith
  · intro y hy
    have hy1 : (1 + y) ≠ 0 := by positivity
    have h1 := ((hasDerivAt_id y).const_add 1).log (by simpa using hy1)
    have h2 := (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) (by simpa using hy1)
    have h3 := (hasDerivAt_pow 2 y).div_const 2
    exact h3.sub (h1.sub h2)
  · intro y hy
    have hy1 : 0 < 1 + y := by linarith
    have e : (2 * y ^ 1) / 2 - (1 / (1 + y) - ((1 * (1 + y) - y * 1) / (1 + y) ^ 2)) =
        (2 * y ^ 2 + y ^ 3) / (1 + y) ^ 2 := by
      field_simp
      ring
    rw [e]
    positivity

/-- The quantity that converges. -/
noncomputable def tr (k : ℕ) : ℝ := (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k)

/-- Its decrement at each step. -/
noncomputable def D (x : ℝ) : ℝ := Real.log (1 + x) - x / (1 + x)

theorem tr_succ (k : ℕ) : tr (k + 1) = tr k - D (inverseOrbit (k + 1)) := by
  have hx : 0 < inverseOrbit (k + 1) := orbit_pos _
  have hk : inverseOrbit k = inverseOrbit (k + 1) * (1 + inverseOrbit (k + 1)) := by
    rw [← orbit_step k]; ring
  simp only [tr, D]
  rw [hk, Real.log_mul hx.ne' (by positivity)]
  push_cast
  field_simp
  ring

theorem D_nonneg (x : ℝ) (hx : 0 < x) : 0 ≤ D x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  simp only [D]
  linarith

theorem bounds (k m : ℕ) (hkm : k ≤ m) :
    (inverseOrbit k - inverseOrbit m) / 2 - (inverseOrbit k ^ 2 - inverseOrbit m ^ 2) / 3 ≤
        tr k - tr m ∧
      tr k - tr m ≤ (inverseOrbit k - inverseOrbit m) / 2 := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [tr_succ m]
    have hx : 0 < inverseOrbit (m + 1) := orbit_pos _
    have hm : inverseOrbit m = inverseOrbit (m + 1) + inverseOrbit (m + 1) ^ 2 :=
      (orbit_step m).symm
    have hm2 : inverseOrbit m ^ 2 = inverseOrbit (m + 1) ^ 2 + 2 * inverseOrbit (m + 1) ^ 3 +
        inverseOrbit (m + 1) ^ 4 := by rw [hm]; ring
    have hl : inverseOrbit (m + 1) ^ 2 / 2 - 2 / 3 * inverseOrbit (m + 1) ^ 3 ≤
        D (inverseOrbit (m + 1)) := D_lower _ hx.le
    have hu : D (inverseOrbit (m + 1)) ≤ inverseOrbit (m + 1) ^ 2 / 2 := D_upper _ hx.le
    have h4 : 0 ≤ inverseOrbit (m + 1) ^ 4 := by positivity
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

theorem solution :
    let track := fun k : ℕ => (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k)
    ∃ c : ℝ, Tendsto track atTop (𝓝 c) ∧
      ∀ k, inverseOrbit k / 2 - (inverseOrbit k)^2 / 3 ≤ track k - c ∧
        track k - c ≤ inverseOrbit k / 2 := by
  intro track
  have hanti : Antitone tr := antitone_nat_of_succ_le fun m => by
    rw [tr_succ m]
    linarith [D_nonneg _ (orbit_pos (m + 1))]
  have hbdd : BddBelow (range tr) := by
    refine ⟨tr 0 - inverseOrbit 0 / 2, ?_⟩
    rintro _ ⟨m, rfl⟩
    have := (bounds 0 m (Nat.zero_le m)).2
    have := orbit_pos m
    linarith
  have htr : Tendsto tr atTop (𝓝 (⨅ k, tr k)) := tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ k, tr k, htr, fun k => ?_⟩
  have hlim : Tendsto (fun m => tr k - tr m) atTop (𝓝 (tr k - ⨅ k, tr k)) :=
    tendsto_const_nhds.sub htr
  have ha : Tendsto (fun m => (inverseOrbit k - inverseOrbit m) / 2) atTop
      (𝓝 (inverseOrbit k / 2)) := by
    simpa using (tendsto_const_nhds.sub orbit_tends_to_zero).div_const 2
  have hb : Tendsto (fun m => (inverseOrbit k - inverseOrbit m) / 2 -
      (inverseOrbit k ^ 2 - inverseOrbit m ^ 2) / 3) atTop
      (𝓝 (inverseOrbit k / 2 - inverseOrbit k ^ 2 / 3)) := by
    have h2 : Tendsto (fun m => (inverseOrbit k ^ 2 - inverseOrbit m ^ 2) / 3) atTop
        (𝓝 (inverseOrbit k ^ 2 / 3)) := by
      simpa using (tendsto_const_nhds.sub (orbit_tends_to_zero.pow 2)).div_const 3
    exact ha.sub h2
  have hev : ∀ᶠ m in atTop, k ≤ m := eventually_ge_atTop k
  constructor
  · exact le_of_tendsto_of_tendsto hb hlim (hev.mono fun m hm => (bounds k m hm).1)
  · exact le_of_tendsto_of_tendsto hlim ha (hev.mono fun m hm => (bounds k m hm).2)

end A5A340745

theorem OMA.solution : OMA.R_oeis_a340745_R1.H1 := A5A340745.solution

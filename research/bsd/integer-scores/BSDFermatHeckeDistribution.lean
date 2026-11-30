import BSDFermatCuspHecke

/-! Hecke distribution at every rational cusp for the integer periods of the Fermat twists. -/
namespace BSDFermatHeckeDistribution
open BSDFermatEisensteinSymbol BSDFermatThirdPeriods BSDFermatTwistTheta BSDIteratedBirch
open BSDMordellPrior.OMABL Complex Filter
open scoped Topology
noncomputable section

private theorem primitive_period (f : ℕ → ℝ) (z : ℂ) (k : ℤ) :
    leadB_F f (z+k)=leadB_F f z := by
  apply tsum_congr; intro n
  rw [leadB_e_add]
  have e : leadB_e n (k:ℂ) = 1 := by
    unfold leadB_e
    convert Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)*k) using 2
    push_cast
    ring
  rw [e,mul_one]

theorem period (ps : List ℕ) (ho : oddPrimes ps) (r : ℚ) (k : ℤ) :
    transform cusp ps (r+k)=transform cusp ps r := by
  have h := radial_list ps ho (r+k)
  have h' := radial_list ps ho r
  have e := tendsto_nhds_unique h (h'.congr (fun t ↦ by
    simp only [Rat.cast_add,Rat.cast_intCast,←add_assoc,primitive_period]))
  exact injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr BSDFermatCentralTest.omega_pos.ne') e)

theorem distribution (ps : List ℕ) (ho : oddPrimes ps) {p : ℕ} (hp : p.Prime) (h5 : 5≤p)
    (hd : p.Coprime ps.prod) (r : ℚ) :
    (∑ a : Fin p, transform cusp ps (r+(a.val:ℚ)/p))=
      (c ps.prod p:Eis)*transform cusp ps (p*r)-transform cusp ps ((p:ℚ)^2*r) := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  let f := fun n ↦ (c ps.prod n:ℝ)
  let g := gaussFactor ps
  have h₁ := tendsto_finsetSum (Finset.range p) (fun (a:ℕ) _ ↦ radial_list ps ho (r+(a:ℚ)/p))
  have h₂ := (((radial_list ps ho (p*r)).comp
    (leadB_tendsto_mul_pos (a:=(p:ℝ)) hp')).const_mul (c ps.prod p:ℂ)).sub
      ((radial_list ps ho ((p:ℚ)^2*r)).comp (leadB_tendsto_mul_pos (a:=(p:ℝ)^2) (by positivity)))
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∑ a ∈ Finset.range p, g*leadB_F f ((t:ℂ)*I+((r+(a:ℚ)/p:ℚ):ℂ))) =
      (c ps.prod p:ℂ)*(g*leadB_F f ((((p:ℝ)*t:ℝ):ℂ)*I+((p*r:ℚ):ℂ)))-
        g*leadB_F f ((((p:ℝ)^2*t:ℝ):ℂ)*I+(((p:ℚ)^2*r:ℚ):ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    let z := (p:ℂ)*((t:ℂ)*I+(r:ℂ))
    have hzi : 0<z.im := by simpa [z] using mul_pos hp' (show 0<t from ht)
    have H := leadB_hecke_gen hp (BSDMordellPrior.OMACM8.real_bound (BSDFermatTwistParity.bound _))
      (BSDFermatCuspHecke.recurrence hp h5 hd) hzi
    have hl (a : ℕ) : (z+(a:ℂ))/p=(t:ℂ)*I+((r+(a:ℚ)/p:ℚ):ℂ) := by dsimp [z]; push_cast; field_simp; ring
    have hy : z=(((p:ℝ)*t:ℝ):ℂ)*I+((p*r:ℚ):ℂ) := by dsimp [z]; push_cast; ring
    have hx : (p:ℂ)*z=(((p:ℝ)^2*t:ℝ):ℂ)*I+(((p:ℚ)^2*r:ℚ):ℂ) := by dsimp [z]; push_cast; ring
    rw [←Finset.mul_sum,←show _=∑ a ∈ Finset.range p, leadB_F f ((t:ℂ)*I+((r+(a:ℚ)/p:ℚ):ℂ)) from
      (Finset.sum_congr rfl (fun a _ ↦ congrArg (leadB_F f) (hl a)))]
    rw [show (∑ a ∈ Finset.range p, leadB_F f ((z+(a:ℂ))/p))=_ from H,hx,hy]
    ring
  have hlim := tendsto_nhds_unique (h₁.congr' he) h₂
  rw [←Finset.mul_sum] at hlim
  apply injective
  rw [map_sum,map_sub,map_mul,map_intCast,Fin.sum_univ_eq_sum_range
    (fun a : ℕ ↦ embed (transform cusp ps (r+(a:ℚ)/p))) p]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr BSDFermatCentralTest.omega_pos.ne')
  linear_combination hlim

end
end BSDFermatHeckeDistribution

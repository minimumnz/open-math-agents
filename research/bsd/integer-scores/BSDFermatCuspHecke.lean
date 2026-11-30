import BSDFermatSymbolDivisibility

/-! Hecke distribution for exact Eisenstein-integer periods of the Fermat twists. -/
namespace BSDFermatCuspHecke
open BSDFermatEisensteinSymbol BSDFermatThirdPeriods BSDFermatTwistTheta BSDMordellScaling
open BSDIteratedBirch BSDMordellPrior BSDMordellPrior.OMAJ0 BSDMordellPrior.OMABL
open Complex Filter
open scoped Topology

theorem good_prime {p : ℕ} (hp : p.Prime) (h5 : 5≤p) : ¬(p:ℤ)∣(leadE_Wb 16).Δ := by
  rw [leadE_Wb_Δ,show -432*(16:ℤ)^2 = -(2^12*3^3) by norm_num,dvd_neg]
  intro hh
  have h : p∣2^12*3^3 := by exact_mod_cast hh
  rcases hp.dvd_mul.mp h with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h); omega
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h); omega

private theorem base_rec {p : ℕ} (hp : p.Prime) (h5 : 5≤p) (n : ℕ) :
    (curve (16:ℚ)).LFunction (p*n)=(curve (16:ℚ)).LFunction p*(curve (16:ℚ)).LFunction n-
      (p:ℤ)*(if p∣n then (curve (16:ℚ)).LFunction (n/p) else 0) := by
  have := elliptic (b:=(16:ℚ)) (by norm_num)
  have hd := good_prime hp h5
  have hr := OMAAE.bridge (curve (16:ℚ)) (leadE_Wb 16) 1 (by rw [one_smul]; rfl) p hp hd
  exact leadB_hecke_coeff hp (curve (16:ℚ)).LFunction.map_zero
    (fun _ _ h ↦ (OMAHecke.isMultiplicative_LFunction _).map_mul_of_coprime h) hr.2 n

theorem recurrence {p d : ℕ} (hp : p.Prime) (h5 : 5≤p) (hd : p.Coprime d) (n : ℕ) :
    c d (p*n)=c d p*c d n-(p:ℤ)*(if p∣n then c d (n/p) else 0) := by
  have hχ : jacobiSym (p:ℤ) d ^2=1 := jacobiSym.sq_one (by exact hd)
  simp only [c,Nat.cast_mul,jacobiSym.mul_left,base_rec hp h5]
  by_cases h : p∣n
  · obtain ⟨m,rfl⟩ := h
    simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,Nat.cast_mul,jacobiSym.mul_left]
    linear_combination -(p:ℤ)*jacobiSym (m:ℤ) d*(curve (16:ℚ)).LFunction m*hχ
  · rw [if_neg h,if_neg h]; ring

theorem distribution (ps : List ℕ) (ho : oddPrimes ps) {p : ℕ} (hp : p.Prime) (h5 : 5≤p)
    (hd : p.Coprime ps.prod) :
    (∑ a : Fin p, transform cusp ps ((a.val:ℚ)/p))=
      (c ps.prod p:Eis)*transform cusp ps 0-transform cusp ps 0 := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  let f := fun n ↦ (c ps.prod n:ℝ)
  let g := gaussFactor ps
  let V := fun r ↦ transform cusp ps r
  have h₁ := tendsto_finsetSum (Finset.range p) (fun (a:ℕ) _ ↦ radial_list ps ho ((a:ℚ)/p))
  have hz := radial_list ps ho 0
  simp only [Rat.cast_zero,add_zero] at hz
  have h₂ := ((hz.comp (leadB_tendsto_mul_pos (a:=(p:ℝ)) hp')).const_mul (c ps.prod p:ℂ)).sub
    (hz.comp (leadB_tendsto_mul_pos (a:=(p:ℝ)^2) (by positivity)))
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∑ a ∈ Finset.range p, g*leadB_F f ((t:ℂ)*I+((a:ℚ)/p:ℚ))) =
      (c ps.prod p:ℂ)*(g*leadB_F f (((p:ℝ)*t:ℝ)*I))-g*leadB_F f (((p:ℝ)^2*t:ℝ)*I) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    let z := (p:ℂ)*((t:ℂ)*I)
    have hzi : 0<z.im := by simpa [z] using mul_pos hp' ht'
    have H := leadB_hecke_gen hp (BSDMordellPrior.OMACM8.real_bound (BSDFermatTwistParity.bound _))
      (recurrence hp h5 hd) hzi
    have hl (a : ℕ) : (z+(a:ℂ))/p=(t:ℂ)*I+((a:ℚ)/p:ℚ) := by dsimp [z]; push_cast; field_simp
    have hy : z=(((p:ℝ)*t:ℝ):ℂ)*I := by dsimp [z]; push_cast; ring
    have hx : (p:ℂ)*z=(((p:ℝ)^2*t:ℝ):ℂ)*I := by dsimp [z]; push_cast; ring
    rw [←Finset.mul_sum,←show _=∑ a ∈ Finset.range p, leadB_F f ((t:ℂ)*I+((a:ℚ)/p:ℚ)) from
      (Finset.sum_congr rfl (fun a _ ↦ congrArg (leadB_F f) (hl a)))]
    change _=_
    rw [show (∑ a ∈ Finset.range p, leadB_F f ((z+(a:ℂ))/p))=_ from H,hx,hy]
    ring
  have hlim := tendsto_nhds_unique (h₁.congr' he) h₂
  rw [←Finset.mul_sum] at hlim
  apply injective
  rw [map_sum,map_sub,map_mul,map_intCast,Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ embed (transform cusp ps ((a:ℚ)/p))) p]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr BSDFermatCentralTest.omega_pos.ne')
  linear_combination hlim

end BSDFermatCuspHecke

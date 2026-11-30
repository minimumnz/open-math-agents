import BSDFermatCuspEvaluator
import BSDFermatTwistParity
import BSDIteratedBirch

/-! A finite Eisenstein-integer period sum for the central values of squarefree Fermat twists. -/
namespace BSDFermatEisensteinSymbol
open BSDFermatThirdPeriods BSDFermatCuspEvaluator BSDFermatTwistTheta BSDIteratedBirch
open Complex Filter BSDMordellPrior.OMABL
open scoped Topology

abbrev Eis := QuadraticAlgebra ℤ (-1) (-1)

private theorem zeta_im : 0<ζ.im := by
  have he : 2*(Real.pi:ℂ)*I/3=((2*Real.pi/3:ℝ):ℂ)*I := by push_cast; ring
  rw [ζ,he,Complex.exp_mul_I]; simp only [←Complex.ofReal_sin,←Complex.ofReal_cos,
    Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private theorem relation : ζ^2+ζ+1=0 := by
  have hn : ζ-1≠0 := by
    intro h; have hh := congrArg Complex.im (sub_eq_zero.mp h); simp at hh; linarith [zeta_im]
  apply (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by linear_combination cube)).resolve_left hn

noncomputable def embed : Eis →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨ζ,by simp; linear_combination relation⟩

theorem embed_eq (z : Eis) : embed z=(z.re:ℂ)+z.im*ζ := by simp [embed,QuadraticAlgebra.lift,zsmul_eq_mul]

theorem injective : Function.Injective embed := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  rw [embed_eq] at hz
  have hi := congrArg Complex.im hz
  simp only [Complex.add_im,Complex.intCast_im,Complex.intCast_re,Complex.zero_im,Complex.mul_im,zero_mul,add_zero,zero_add] at hi
  have him : z.im=0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right zeta_im.ne'
  rw [him,Int.cast_zero,zero_mul,add_zero] at hz
  ext <;> first | exact_mod_cast hz | exact him

/-- Use 1 and ζ as the two integral coordinates of the normalized cusp value. -/
def cusp (r : ℚ) : Eis := let s := evaluate r; ⟨s.a-s.c,s.b-s.c⟩

theorem embed_cusp (r : ℚ) : embed (cusp r)=(evaluate r).value := by
  rw [embed_eq]; simp only [cusp,State.value,Int.cast_sub]; linear_combination -((evaluate r).c:ℂ)*relation

def symbol (d : ℕ) (r : ℚ) : Eis := transform cusp d.primeFactorsList r

private theorem cast_transform (ps : List ℕ) (r : ℚ) :
    embed (transform cusp ps r)=transform (fun t ↦ (evaluate t).value) ps r := by
  induction ps generalizing r with
  | nil => exact embed_cusp r
  | cons p ps ih => simp only [transform,map_sum,map_mul,map_intCast,ih]

private theorem birch (ps : List ℕ) (h : oddPrimes ps) (z : ℂ) (hz : 0<z.im) (r : ℚ) :
    transform (fun t : ℚ ↦ leadB_F base (z+(t:ℂ))) ps r =
      gaussFactor ps * leadB_F (fun n ↦ (c ps.prod n:ℝ)) (z+(r:ℂ)) := by
  induction ps generalizing r with
  | nil =>
    have e : (fun n ↦ (c 1 n:ℝ))=base := by funext n; simp [c,base,jacobiSym.one_right]
    simp [transform,gaussFactor,e]
  | cons p ps ih =>
    obtain ⟨hp,hp2⟩ := h p (by simp)
    have : Fact p.Prime := ⟨hp⟩
    have ht : oddPrimes ps := fun q hq ↦ h q (by simp [hq])
    have htpos : 0<ps.prod := List.prod_pos (fun q hq ↦ (ht q hq).1.pos)
    have hb : ∀ n, |(c ps.prod n:ℝ)|≤3*n := BSDMordellPrior.OMACM8.real_bound (BSDFermatTwistParity.bound _)
    have H := leadB_birch_gen (p:=p) hp2 hb (tw:=fun n ↦ (c (p*ps.prod) n:ℝ)) (fun n ↦ by
      rw [c,c,jacobiSym.mul_right' _ hp.ne_zero htpos.ne',jacobiSym.legendreSym.to_jacobiSym]; push_cast; ring)
      (z:=z+(r:ℂ)) (by simpa using hz)
    rw [←Fin.sum_univ_eq_sum_range] at H
    simp only [transform,ih ht,weight_eq,List.prod_cons,gaussFactor,List.map_cons]
    change _=gauss p*(List.map gauss ps).prod*_
    rw [show gauss p=leadB_G p by simp [gauss,hp]; rfl]
    rw [mul_comm (leadB_G p),mul_assoc,←H,Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    push_cast; rw [←add_assoc]; ring

/-- Birch transforms along any list of odd primes have the asserted radial limits. -/
theorem radial_list (ps : List ℕ) (h : oddPrimes ps) (r : ℚ) :
    Tendsto (fun t : ℝ ↦ gaussFactor ps *
      leadB_F (fun n ↦ (c ps.prod n:ℝ)) ((t:ℂ)*I+(r:ℂ))) (𝓝[>] 0)
      (𝓝 ((ω:ℂ)*embed (transform cusp ps r))) := by
  have H := transform_limit (fun q ↦ (ω:ℂ)*(evaluate q).value)
    (fun (t : ℝ) (q : ℚ) ↦ leadB_F base ((t:ℂ)*I+(q:ℂ)))
    (fun q ↦ by simpa only [Complex.ofReal_ratCast,add_comm] using (good q).1) ps r
  rw [transform_smul,←cast_transform] at H
  apply H.congr'; filter_upwards [self_mem_nhdsWithin] with t ht
  exact birch ps h ((t:ℂ)*I) (by simpa using ht) r

/-- The Fourier primitive of the twist has a radial limit at every rational cusp. -/
theorem radial {d : ℕ} (ho : Odd d) (r : ℚ) :
    Tendsto (fun t : ℝ ↦ gaussFactor d.primeFactorsList *
      leadB_F (fun n ↦ (c d n:ℝ)) ((t:ℂ)*I+(r:ℂ))) (𝓝[>] 0) (𝓝 ((ω:ℂ)*embed (symbol d r))) := by
  simpa only [symbol,Nat.prod_primeFactorsList ho.pos.ne'] using radial_list d.primeFactorsList (of_factors ho) r

end BSDFermatEisensteinSymbol

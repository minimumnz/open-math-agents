import BSDFermatSymbolDivisibility

/-! The central Fermat period lies on a single integral line in the Eisenstein lattice.
Quadratic Gauss sums determine the line for every odd twist conductor. -/
namespace BSDFermatCentralCoordinate
open BSDFermatEisensteinSymbol BSDFermatCentralTest BSDFermatThirdPeriods BSDIteratedBirch
open BSDFermatSymbolDivisibility BSDFermatTwistCoefficients
open BSDMordellPrior.OMABL Complex Filter
open scoped Topology ComplexConjugate
noncomputable section

private theorem prime_square {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (gauss p)^2 = (jacobiSym (-1) p : ℂ) * p := by
  have hn : BSDPrimeGauss.chi p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr
      (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))
  have h := gaussSum_sq hn ((quadraticChar_isQuadratic (ZMod p)).comp _) (ZMod.isPrimitive_stdAddChar p)
  rw [gauss,dif_pos (Fact.out : p.Prime),BSDCuspTwist.gauss_eq]
  have e := BSDPrimeGauss.chi_jacobi p (-1)
  simp only [Int.cast_neg,Int.cast_one] at e
  simpa only [BSDPrimeGauss.gauss,ZMod.card,e] using h

private theorem factor_square (ps : List ℕ) (hp : oddPrimes ps) :
    (gaussFactor ps)^2 = (jacobiSym (-1) ps.prod : ℂ) * ps.prod := by
  induction ps with
  | nil => simp [gaussFactor]
  | cons p ps ih =>
    obtain ⟨prime,odd⟩ := hp p (by simp)
    let : Fact p.Prime := ⟨prime⟩
    have ht : oddPrimes ps := fun q hq ↦ hp q (by simp [hq])
    have hn := List.prod_pos (fun q hq ↦ (ht q hq).1.pos)
    change (gauss p*gaussFactor ps)^2=_
    rw [mul_pow,prime_square odd,ih ht,List.prod_cons,jacobiSym.mul_right' _ prime.ne_zero hn.ne']
    push_cast; ring

theorem reflection {d : ℕ} (hd : Odd d) :
    conj (embed (symbol d 0)) = (jacobiSym (-1) d : ℂ) * embed (symbol d 0) := by
  let g := gaussFactor d.primeFactorsList
  let s : ℂ := jacobiSym (-1) d
  have hp := of_factors hd
  have hg : g ≠ 0 := gauss_ne hp
  have hnorm := BSDCentralMagnitude.factor_norm _ hp
  have hsq := factor_square _ hp
  rw [Nat.prod_primeFactorsList hd.pos.ne'] at hnorm hsq
  have hg' : g*conj g=(d:ℂ) := by
    rw [Complex.mul_conj']; exact_mod_cast hnorm
  have sign_sq : s^2=1 := by
    dsimp [s]
    exact_mod_cast (jacobiSym.sq_one (a:=(-1:ℤ)) (b:=d) (by simp))
  have cg : conj g=s*g := by
    apply mul_left_cancel₀ hg
    rw [hg',show g*(s*g)=s*g^2 by ring,hsq]
    change _ = s*(s*(d:ℂ)); rw [←mul_assoc,←sq,sign_sq,one_mul]
  have h := radial hd 0
  simp only [Rat.cast_zero,add_zero] at h
  let F := fun t : ℝ ↦ leadB_F (fun n ↦ (BSDFermatTwistTheta.c d n:ℝ)) ((t:ℂ)*I)
  change Tendsto (fun t ↦ g*F t) _ (𝓝 ((ω:ℂ)*embed (symbol d 0))) at h
  have realF (t : ℝ) : conj (F t)=F t := by simp [F,leadB_F_mul_I]
  have same (t : ℝ) : conj (g*F t)=s*(g*F t) := by rw [map_mul,cg,realF,mul_assoc]
  have lim := tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp h)
    ((h.const_mul s).congr (fun t ↦ (same t).symm))
  change conj ((ω:ℂ)*embed (symbol d 0))=s*((ω:ℂ)*embed (symbol d 0)) at lim
  rw [map_mul,Complex.conj_ofReal,mul_left_comm] at lim
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr omega_pos.ne') lim

private theorem zeta_real : ζ.re= -1/2 := by
  have e : 2*(Real.pi:ℂ)*I/3=((2*Real.pi/3:ℝ):ℂ)*I := by push_cast; ring
  rw [ζ,e,Complex.exp_mul_I]; simp only [←Complex.ofReal_sin,←Complex.ofReal_cos,
    Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
  rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]; ring

theorem real_line {d : ℕ} (h : d%4=1) : (symbol d 0).im=0 := by
  have hd : Odd d := Nat.odd_iff.mpr (by omega)
  have ref := reflection hd
  rw [jacobiSym.at_neg_one hd,ZMod.χ₄_nat_one_mod_four h,Int.cast_one,one_mul] at ref
  let z := symbol d 0
  have eq : embed z=embed (⟨z.re-z.im,-z.im⟩ : Eis) := by
    calc
      embed z = conj (embed z) := ref.symm
      _ = _ := by
        simp only [embed_eq,map_add,map_mul,map_intCast,Int.cast_sub,Int.cast_neg]
        have root : conj ζ = -1-ζ := by
          apply Complex.ext <;> simp [zeta_real]
          ring
        rw [root]; ring
  have hi := congrArg QuadraticAlgebra.im (injective eq)
  change z.im= -z.im at hi
  change z.im=0; omega

theorem imaginary_line {d : ℕ} (h : d%4=3) : (symbol d 0).im=2*(symbol d 0).re := by
  have hd : Odd d := Nat.odd_iff.mpr (by omega)
  have ref := reflection hd
  rw [jacobiSym.at_neg_one hd,ZMod.χ₄_nat_three_mod_four h,Int.cast_neg,Int.cast_one,neg_one_mul] at ref
  have zero := congrArg Complex.re ref
  simp only [Complex.conj_re,Complex.neg_re] at zero
  rw [embed_eq,Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,zeta_real] at zero
  simp only [Complex.intCast_re] at zero
  exact_mod_cast (show ((symbol d 0).im:ℝ)=2*(symbol d 0).re by linarith)

theorem score_square {d : ℕ} (hd : Odd d) (h3 : d%3=1) :
    score d = (if d%4=1 then 1 else 3) * (symbol d 0).re^2 := by
  rw [score,if_pos h3,normForm]
  by_cases h : d%4=1
  · rw [if_pos h,real_line h]; ring
  · have three : d%4=3 := by have := Nat.odd_iff.mp hd; omega
    rw [if_neg h,imaginary_line three]; ring

end
end BSDFermatCentralCoordinate

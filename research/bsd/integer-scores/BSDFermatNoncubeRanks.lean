import BSDFermatTwoDescent
import BSDPureCubicHalving
import BSDMordellCubicIdeals

/-! Rational rank zero on the prime-noncube family by explicit two-descent. -/
namespace BSDFermatNoncubeRanks
open BSDPureCubicField BSDPureCubicIntegers BSDMordellScaling WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

theorem divisible {D : ℤ} (hD : Odd D) (hs : Squarefree D.natAbs)
    (noncube : ∀ p∈D.natAbs.primeFactorsList, ∀ x : ZMod p, x^3≠2)
    (P : (curve (16*(D:ℚ)^3)).toAffine.Point) :
    ∃ Q : (curve (16*(D:ℚ)^3)).toAffine.Point, 2 • Q=P := by
  have hd : D≠0 := by intro h; simp [h] at hs
  cases P with
  | zero => exact ⟨0,by change (2:ℕ) • (0:_) = 0; exact nsmul_zero _⟩
  | some x y hp =>
    have eq := equation.mp hp.1
    obtain ⟨n,hn,hx,hy,_⟩ := BSDMordellCubicIdeals.denominators (b:=16*D^3) (by exact_mod_cast eq : y^2=x^3+((16*D^3:ℤ):ℚ))
    have hn0 := Nat.ne_of_gt hn
    have cop := x.reduced
    rw [hx] at cop
    have hc := cop.of_dvd_right (dvd_pow_self n (by decide : 2≠0))
    have xnum : x*(n:ℚ)^2=x.num := by simpa [hx] using Rat.mul_den_eq_num x
    have ynum : y*(n:ℚ)^3=y.num := by simpa [hy] using Rat.mul_den_eq_num y
    have e : y.num^2=x.num^3+2*(2*D*(n:ℤ)^2)^3 := by
      apply Int.cast_injective (α:=ℚ)
      push_cast; rw [←xnum,←ynum]; linear_combination (n:ℚ)^6*eq
    obtain ⟨v,hv⟩ := BSDFermatTwoDescent.square hD hs hn0 hc noncube e
    apply BSDPureCubicHalving.half (by exact_mod_cast hd) hp
    refine ⟨(v:K)/(n:K),?_⟩
    have Hv := congrArg (fun w : R ↦ (w:K)) hv
    change (element _ _ _:K)=(algebraMap R K) (v^2) at Hv
    rw [coe_element,map_pow] at Hv
    rw [div_pow,←Hv]
    apply (div_eq_iff (pow_ne_zero _ (by exact_mod_cast hn0 : (n:K)≠0))).mpr
    have xx := congrArg (algebraMap ℚ K) xnum
    simp only [map_mul,map_pow,map_natCast,map_intCast,eq_ratCast] at xx
    unfold elt; push_cast; linear_combination -xx

theorem rank_zero {D : ℤ} (hD : Odd D) (hs : Squarefree D.natAbs)
    (noncube : ∀ p∈D.natAbs.primeFactorsList, ∀ x : ZMod p, x^3≠2) :
    Module.finrank ℤ (curve (16*(D:ℚ)^3)).toAffine.Point=0 := by
  have hd : (D:ℚ)≠0 := by exact_mod_cast (show D≠0 by intro e; simp [e] at hs)
  have := elliptic (b:=(16*(D:ℚ)^3)) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd))
  let G := (curve (16*(D:ℚ)^3)).toAffine.Point
  let : AddGroup.FG G := Affine.fg_point_of_numberField
  let : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have surj : Function.Surjective (nsmulAddMonoidHom (α:=G) 2) := divisible hD hs noncube
  have idx := AddSubgroup.index_range_nsmul_of_fg G (by decide : (2:ℕ)≠0)
  rw [AddMonoidHom.range_eq_top.mpr surj,AddSubgroup.index_top] at idx
  change Module.finrank ℤ G=0
  by_contra hh
  have hdvd : 2^Module.finrank ℤ G∣1 := ⟨_,idx⟩
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) hdvd)) (one_lt_pow₀ (by decide) hh)

end
end BSDFermatNoncubeRanks

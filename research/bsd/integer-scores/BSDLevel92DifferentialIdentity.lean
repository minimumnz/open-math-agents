import BSDLevel92PairForms
import BSDLevel92ThetaPolynomials
import BSDLevel92ThetaForms

/-! Unconditional differential equation for the level-92 theta series and
the resulting Hasse invariant congruence at every odd good prime. -/
namespace BSDLevel92DifferentialIdentity
open BSDTheta23Gluing BSDLevel92ThetaPolynomials BSDLevel92ThetaForms BSDLevel92Inputs
open BSDOddThetaCoefficients BSDLevel92Coordinate UpperHalfPlane PowerSeries
open scoped PowerSeries ModularForm MatrixGroups
noncomputable section

private abbrev level := BSDGamma92Index.level
private instance : level.HasDetOne := inferInstanceAs ((CongruenceSubgroup.Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).HasDetOne)
private theorem period : (1:ℝ)∈level.strictPeriods := by
  change _∈(CongruenceSubgroup.Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

private def weightTwo : Submodule ℂ ℂ⟦X⟧ where
  carrier := {p | ∃ f : ModularForm level 2, qExpansion 1 f=p}
  zero_mem' := ⟨0,qExpansion_zero 1⟩
  add_mem' := by
    rintro p q ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,ModularForm.qExpansion_add one_pos period f g⟩
  smul_mem' := by
    rintro c p ⟨f,rfl⟩
    exact ⟨c • f,ModularForm.qExpansion_smul one_pos period c f⟩

private def generators : Set ℂ⟦X⟧ := {s | ∃ (f : Family) (d : ℕ), d∣4 ∧ s=liftSeries (R f d)}
private def space := Submodule.span ℂ generators

private theorem gen (f : Family) (d : ℕ) (hd : d∣4) : liftSeries (R f d) ∈space :=
  Submodule.subset_span ⟨f,d,hd,rfl⟩

private theorem product_mem {s t : ℂ⟦X⟧} (hs : s∈space) (ht : t∈space) : s*t∈weightTwo := by
  induction hs,ht using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨f,d,hd,rfl⟩ := hx
    obtain ⟨h,e,he,rfl⟩ := hy
    have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (by decide)).ne'⟩
    have : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he (by decide)).ne'⟩
    have eq (a : Family) (n : ℕ) : liftSeries (R a n)=BSDLevel92PairForms.expansion a n := by
      ext j; simp [liftSeries,R,BSDLevel92PairForms.expansion,coeff_map,r]
    exact ⟨BSDLevel92PairForms.pair f h d e hd he,by rw [eq,eq,BSDLevel92PairForms.pair_expansion]⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => simpa only [add_mul] using weightTwo.add_mem a b
  | add_right _ _ _ _ _ _ a b => simpa only [mul_add] using weightTwo.add_mem a b
  | smul_left c _ _ _ _ h => simpa only [smul_mul_assoc] using weightTwo.smul_mem c h
  | smul_right c _ _ _ _ h => simpa only [mul_smul_comm] using weightTwo.smul_mem c h

/-- The four series used in the differential equation are holomorphic forms of
weight two and trivial character at level 92. -/
theorem weight_two : ∃ a b c w : ModularForm BSDGamma92Index.level 2,
    qExpansion 1 a=liftSeries N^2 ∧ qExpansion 1 b=liftSeries D^2 ∧
    qExpansion 1 c=liftSeries N*liftSeries D ∧ qExpansion 1 w=liftSeries F := by
  have u := gen .other 1 (by decide)
  have v := gen .principal 1 (by decide)
  have u₂ := gen .other 2 (by decide)
  have v₂ := gen .principal 2 (by decide)
  have u₄ := gen .other 4 (by decide)
  have v₄ := gen .principal 4 (by decide)
  have two {a : ℂ⟦X⟧} (h : a∈space) : 2*a∈space := by rw [two_mul]; exact space.add_mem h h
  have three {a : ℂ⟦X⟧} (h : a∈space) : 3*a∈space := by
    rw [show 3*a=2*a+a by ring]; exact space.add_mem (two h) h
  have n : liftSeries N∈space := by rw [numerator_eq,map_add]; exact space.add_mem v₂ u₂
  have d : liftSeries D∈space := by rw [denominator_eq,map_sub]; exact space.sub_mem v₂ u₂
  have f₂ : 2*liftSeries F∈weightTwo := by
    have e := congrArg liftSeries twice_differential
    simp only [map_mul,map_sub,map_add,map_neg,map_ofNat] at e
    rw [e]; apply weightTwo.add_mem
    · exact product_mem (space.add_mem (space.sub_mem (space.sub_mem u u₂) v₂) u₄)
        (space.sub_mem (two u₂) (three v₄))
    · exact product_mem (space.add_mem (space.sub_mem v (two u₂)) v₄)
        (space.add_mem (space.sub_mem (space.neg_mem u₂) v₂) (three u₄))
  have ff : liftSeries F∈weightTwo := by
    have s : (2:ℂ) • liftSeries F∈weightTwo := by simpa only [two_smul, two_mul] using f₂
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)] using weightTwo.smul_mem (2:ℂ)⁻¹ s
  obtain ⟨a,ha⟩ := product_mem n n
  obtain ⟨b,hb⟩ := product_mem d d
  obtain ⟨c,hc⟩ := product_mem n d
  obtain ⟨w,hw⟩ := ff
  exact ⟨a,b,c,w,by simpa only [pow_two] using ha,by simpa only [pow_two] using hb,hc,hw⟩

theorem identity : Identity := by
  obtain ⟨a,b,c,w,ha,hb,hc,hw⟩ := weight_two
  exact identity_of_weight_two a b c w ha hb hc hw

/-- Every odd good-prime coefficient of the candidate is congruent to the
elliptic trace with no remaining theta modularity or differential hypothesis. -/
theorem trace_mod (p : ℕ) [Fact p.Prime] (h₂ : p≠2) (h₂₃ : p≠23) :
    (coefficient p:ZMod p)=((BSDRankZeroIsogenyClass.short (-1) 1).LFunction p:ZMod p) :=
  prime_congruence identity p h₂ h₂₃

theorem weakBSD (hecke : BSDLevel92Hecke.Relations)
    (bound : ∀ p : ℕ, p.Prime → 16<p → p≠23 → 2*|coefficient p|<(p:ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankZeroIsogenyClass.short (-1) 1) :=
  BSDLevel92Hecke.weakBSD identity hecke bound

end
end BSDLevel92DifferentialIdentity

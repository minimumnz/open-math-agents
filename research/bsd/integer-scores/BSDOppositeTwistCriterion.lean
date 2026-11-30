import BSDTwistResidueSeries
import BSDUnitSieveExamples

/-! The joint weak BSD question for three pairs of quadratic twists reduces
to a central cancellation and two nonvanishing tests in residue-class series
built from one curve's coefficients. -/
namespace BSDOppositeTwistCriterion
open BSDTwistResidueSeries BSDRankZeroIsogenyClass WeierstrassCurve
noncomputable section

def CentralTest (A B : ℤ) := ∃ U V : ℂ → ℂ,
  Interpolates A B 1 U ∧ Interpolates A B 3 V ∧ AnalyticAt ℂ U 1 ∧ AnalyticAt ℂ V 1 ∧
  U 1+V 1=0 ∧ U 1≠0 ∧ deriv U 1+deriv V 1≠0

private theorem simple {f : ℂ → ℂ} (h : AnalyticAt ℂ f 1) :
    meromorphicOrderAt f 1=1 ↔ f 1=0 ∧ deriv f 1≠0 := by
  constructor
  · intro ord
    have a : analyticOrderAt f 1=1 := by
      rw [h.meromorphicOrderAt_eq] at ord
      cases eq : analyticOrderAt f 1 with
      | top => simp [eq] at ord
      | coe n =>
        rw [eq] at ord
        have en : n=1 := by exact_mod_cast (by simpa using ord : (n:ℤ)=1)
        simp [en]
    have d := analyticOrderAt_deriv_of_pos (n:=0) h (by simpa using a)
    refine ⟨?_,h.deriv.analyticOrderAt_eq_zero.mp d⟩
    by_contra hn
    rw [h.analyticOrderAt_eq_zero.mpr hn] at a; contradiction
  · rintro ⟨z,nz⟩
    rw [h.meromorphicOrderAt_eq,h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero z nz]; rfl

private theorem regular {f : ℂ → ℂ} (h : Meromorphic f) (pos : 0 ≤ meromorphicOrderAt f 1) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ AnalyticAt ℂ g 1 ∧ (∀ z : ℂ, z≠1 → g z=f z) ∧
      meromorphicOrderAt g 1=meromorphicOrderAt f 1 := by
  refine ⟨toMeromorphicNFAt f 1,?_,(h 1).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp pos,
    fun z hz ↦ ((h 1).eqOn_compl_singleton_toMeromorphicNFAt hz).symm,(h 1).meromorphicOrderAt_toMeromorphicNFAt⟩
  intro z
  unfold toMeromorphicNFAt
  rw [dif_pos (h 1)]
  exact (h z).update _ _

theorem paired (A B : ℤ) [(short A B).IsElliptic] [(short A (-B:ℤ)).IsElliptic]
    (plus : Module.finrank ℤ (short A B).Point=1) (minus : Module.finrank ℤ (short A (-B:ℤ)).Point=0) :
    (Affine.NumberField.WeakBSD (short A B) ∧ Affine.NumberField.WeakBSD (short A (-B:ℤ))) ↔ CentralTest A B := by
  unfold Affine.NumberField.WeakBSD
  rw [plus,minus]; norm_num only [Nat.cast_one,Nat.cast_zero]
  rw [orders]
  constructor
  · rintro ⟨U,V,hU,hV,op,om⟩
    obtain ⟨P,mP,aP,eP,oP⟩ := regular (f:=U+V) (fun z ↦ (hU.1 z).add (hV.1 z)) (by rw [op]; decide)
    obtain ⟨M,mM,aM,eM,oM⟩ := regular (f:=U-V) (fun z ↦ (hU.1 z).sub (hV.1 z)) (by rw [om])
    let F := (P+M)/(2:ℂ → ℂ)
    let G := (P-M)/(2:ℂ → ℂ)
    have ma : Meromorphic F := fun z ↦ ((mP z).add (mM z)).div (by exact (analyticAt_const (v:=(2:ℂ))).meromorphicAt)
    have mb : Meromorphic G := fun z ↦ ((mP z).sub (mM z)).div (by exact (analyticAt_const (v:=(2:ℂ))).meromorphicAt)
    have af : AnalyticAt ℂ F 1 := (aP.add aM).div analyticAt_const (by norm_num)
    have ag : AnalyticAt ℂ G 1 := (aP.sub aM).div analyticAt_const (by norm_num)
    have add : F+G=P := by funext s; change (P s+M s)/2+(P s-M s)/2=P s; ring
    have sub : F-G=M := by funext s; change (P s+M s)/2-(P s-M s)/2=M s; ring
    have ps := (simple aP).mp (oP.trans op)
    have ms := aM.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp (oM.trans om)
    refine ⟨F,G,⟨ma,?_⟩,⟨mb,?_⟩,af,ag,?_,?_,?_⟩
    · intro z hz
      have ne : z≠1 := by rintro rfl; norm_num at hz
      change (P z+M z)/2=_
      rw [eP z ne,eM z ne,Pi.add_apply,Pi.sub_apply,←hU.2 z hz]; ring
    · intro z hz
      have ne : z≠1 := by rintro rfl; norm_num at hz
      change (P z-M z)/2=_
      rw [eP z ne,eM z ne,Pi.add_apply,Pi.sub_apply,←hV.2 z hz]; ring
    · exact (congrFun add 1).trans ps.1
    · change (P 1+M 1)/2≠0; simp [ps.1,ms]
    · rw [←deriv_add af.differentiableAt ag.differentiableAt,add]; exact ps.2
  · rintro ⟨U,V,hU,hV,aU,aV,hz,hu,hd⟩
    refine ⟨U,V,hU,hV,(simple (aU.add aV)).mpr ⟨hz,?_⟩,(aU.sub aV).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr ?_⟩
    · rwa [deriv_add aU.differentiableAt aV.differentiableAt]
    · change U 1-V 1≠0
      intro h; apply hu; linear_combination (hz+h)/2

private theorem elliptic (A B : ℤ) (h : BSDShortCubicIntegers.delta A B≠0) : (short A B).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]
  have eq : (short A B).Δ=16*(BSDShortCubicIntegers.delta A B:ℚ) := by
    simp [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,BSDShortCubicIntegers.delta]; ring
  rw [eq]; exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

theorem pair_m1 : (Affine.NumberField.WeakBSD (short (-1) 1) ∧ Affine.NumberField.WeakBSD (short (-1) (-1))) ↔ CentralTest (-1) 1 := by
  let := elliptic (-1) 1 (by decide)
  let := elliptic (-1) (-1) (by decide)
  exact paired (-1) 1 BSDUnitSieveExamples.ranks_m1.2 BSDUnitSieveExamples.ranks_m1.1

theorem pair_m17 : (Affine.NumberField.WeakBSD (short (-17) 27) ∧ Affine.NumberField.WeakBSD (short (-17) (-27))) ↔ CentralTest (-17) 27 := by
  let := elliptic (-17) 27 (by decide)
  let := elliptic (-17) (-27) (by decide)
  exact paired (-17) 27 BSDUnitSieveExamples.ranks_m17.2 BSDUnitSieveExamples.ranks_m17.1

theorem pair_m55 : (Affine.NumberField.WeakBSD (short (-55) 157) ∧ Affine.NumberField.WeakBSD (short (-55) (-157))) ↔ CentralTest (-55) 157 := by
  let := elliptic (-55) 157 (by decide)
  let := elliptic (-55) (-157) (by decide)
  exact paired (-55) 157 BSDUnitSieveExamples.ranks_m55.2 BSDUnitSieveExamples.ranks_m55.1

end
end BSDOppositeTwistCriterion

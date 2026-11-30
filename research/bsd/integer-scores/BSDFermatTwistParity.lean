import BSDFermatTwistTheta
import BSDMordellFiniteMoments

/-! Central order and exact vanishing for quadratic twists of the Fermat cubic of level 27 d². -/
namespace BSDFermatTwistParity
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellPrior OMAJ0 OMAF36
open BSDFermatTwistCoefficients BSDFermatTwistTransform BSDFermatTwistTheta
noncomputable section

def E (D : ℤ) : Affine ℚ := curve ((16*D^3:ℤ):ℚ)

theorem bound (d n : ℕ) : |c d n|≤3*(n:ℤ) := by
  unfold c
  rcases jacobiSym.trichotomy (n:ℤ) d with h|h|h <;> rw [h] <;>
    first | simpa using BSDFermatCubicDual.bound n | simp; positivity

theorem first (d : ℕ) : c d 1=1 := by
  simp only [c,Nat.cast_one,jacobiSym.one_left,one_mul,BSDFermatCubicCoefficients.coeff]
  decide +kernel

theorem summable {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (s : ℂ) (hz : 3/2<s.re) : LSeriesSummable (fun m : ℕ ↦ (c D.natAbs m:ℂ)) s := by
  have he : (E D).LFunction = c D.natAbs := funext (coeff hD hs ha)
  have h0 : (16*D^3:ℤ)≠0 := mul_ne_zero (by decide) (pow_ne_zero _ (by omega))
  have : (E D).IsElliptic := elliptic (b:=((16*D^3:ℤ):ℚ)) (by exact_mod_cast h0)
  have hj : (E D).j=0 := by
    apply (E D).j_eq_zero_iff.mpr
    norm_num [E,curve,WeierstrassCurve.c₄,b₂,b₄]
  simpa only [Function.comp_def,he] using leadE_lseriesSummable_of_j_eq_zero (E D) hj hz

/-- The sign is +1 for |D| ≡ 1 mod 3 and −1 for |D| ≡ 2 mod 3. -/
theorem completion {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs) :
    ∃ (Λ L : ℂ → ℂ) (k : ℕ), Differentiable ℂ Λ ∧ Differentiable ℂ L ∧
      (∀ s : ℂ, Λ (2-s)=(sign D.natAbs:ℂ)*Λ s) ∧
      HasseWeil.HasMeromorphicContinuation (E D) L ∧
      (∀ s : ℂ, 3/2<s.re → Λ s=Complex.Gamma s*(scale D.natAbs:ℂ)^(-s)*L s) ∧
      meromorphicOrderAt L 1=k ∧ (Odd k ↔ D.natAbs%3=2) := by
  have hε : (sign D.natAbs:ℝ)=1 ∨ (sign D.natAbs:ℝ)= -1 := by
    rcases sign_cases D.natAbs with h|h <;> simp [h]
  obtain ⟨Λ,L,k,hΛ,hL,hfe,hc,hg,ho,hp⟩ := leadF_root_number_of_fe (E D) (c D.natAbs) (coeff hD hs ha)
    (bound D.natAbs) (first D.natAbs) _ (scale_pos hs) _ hε
    (fun _ ht ↦ by simpa only [mul_assoc] using inversion hs ha ht) (summable hD hs ha)
  refine ⟨Λ,L,k,hΛ,hL,by simpa using hfe,hc,hg,ho,hp.trans ?_⟩
  obtain h := (leadF2_mod ha).2
  unfold sign
  rcases h with h|h <;> norm_num [h]

theorem order {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E D) L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ (Odd k ↔ D.natAbs%3=2) := by
  obtain ⟨_,F,k,_,_,_,hF,_,h,p⟩ := completion hD hs ha
  exact ⟨k,(meromorphicOrderAt_congr (hL.unique hF 1)).trans h,p⟩

theorem central_zero {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=2) : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation (E D) L ∧ L 1=0 := by
  apply leadF2_L_one_eq_zero_of_fe (E D) (c D.natAbs) (coeff hD hs ha) (bound _) _ (scale_pos hs) _ (summable hD hs ha)
  intro t ht
  simpa [sign,h3] using inversion hs ha ht

open BSDEisensteinCentralModel BSDMordellFiniteMoments in
theorem rank_one_iff {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=2) (V : Model (E D)) (hr : Module.finrank ℤ (E D).Point=1) :
    NumberField.WeakBSD (E D) ↔ ∃ H j, Separates V 1 H j := by
  obtain ⟨L,_,hL,hz⟩ := central_zero hD hs ha h3
  have ho := ((order hD hs ha hL).choose_spec)
  have hk : (order hD hs ha hL).choose≠0 := by
    obtain ⟨k,h⟩ := ho.2.mpr h3
    omega
  have lower := ((order_iff V hL _).mp ho.1).1 0 (Nat.pos_of_ne_zero hk)
  rw [V.weakBSD_iff,hr,moment_ne_zero_iff]
  simp only [Nat.lt_one_iff,forall_eq]
  exact ⟨And.right, fun h ↦ ⟨by
    by_contra nz
    obtain ⟨H,j,test⟩ := (moment_ne_zero_iff V 0).mp nz
    exact lower H j test,h⟩⟩

end
end BSDFermatTwistParity

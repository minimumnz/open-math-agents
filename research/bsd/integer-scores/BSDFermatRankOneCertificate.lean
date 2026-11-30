import BSDFermatLogTangent
import BSDFermatLocalRankOne
import BSDMordellCompanions

/-! A rational finite certificate for both ranks and weak BSD at rank one
on a normalized Fermat twist and its rational three-isogenous partner. -/
namespace BSDFermatRankOneCertificate
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellCompanions
open BSDFermatTwistTheta BSDFermatTwistParity BSDFermatTwistCoefficients BSDFermatTwoMoments
open BSDShortHalvingTest BSDFermatLogTangent BSDSecondCertificate BSDMordellPrior
noncomputable section

structure Certificate where
  D : ℤ
  partner : Bool
  x : ℚ
  y : ℚ
  p : ℕ+
  q : ℕ+
  M : ℕ
  H : ℕ
deriving DecidableEq

def base (v : Certificate) : ℤ := 16*v.D^3
def B (v : Certificate) := if v.partner then -27*base v else base v
def l (d : ℕ) := 6/(5*(d:ℚ))
def u (d : ℕ) := 49/(40*(d:ℚ))

def arithmetic (v : Certificate) : Bool := decide (
  v.D%4=1 ∧ v.D.natAbs%3=2 ∧ v.D.natAbs.primeFactorsList.Nodup ∧
  (∀ p∈v.D.natAbs.primeFactorsList, 5≤p) ∧ BSDFermatLocalRankBound.bound v.D.natAbs≤2 ∧
  v.y^2=v.x^3+B v ∧
  (∀ t : ZMod v.p.val, t^3+(B v:ZMod v.p.val)≠0) ∧
  (∀ t : ZMod v.q.val, evaluate (coeffA 0 v.x v.y:ZMod v.q.val) (coeffX 0 v.x v.y:ZMod v.q.val)
    (coeffY 0 v.x v.y:ZMod v.q.val) t≠0))

def analytic (v : Certificate) : Bool :=
  let d := v.D.natAbs
  decide (0<v.M ∧ v.M≤384 ∧ v.H<384 ∧
    majorant (fast d) (1/(1+l d)) v.M<head (fast d) (l d) (u d) v.H)

theorem sound (v : Certificate) (ar : arithmetic v=true) (an : analytic v=true) :
    AtRank (base v:ℚ) 1 ∧ AtRank (-27*(base v:ℚ)) 1 := by
  obtain ⟨h4,h3,hnd,ha,hi,he,hp,hq⟩ := of_decide_eq_true ar
  obtain ⟨hM,hM',hH,hcert⟩ := of_decide_eq_true an
  let D := v.D
  let d := D.natAbs
  have hd0 : v.D.natAbs≠0 := by omega
  have hs : Squarefree v.D.natAbs := (Nat.squarefree_iff_nodup_primeFactorsList hd0).mpr hnd
  have away : Away v.D.natAbs := fun p h hd ↦ ha p ((Nat.mem_primeFactorsList hd0).mpr ⟨h,hd⟩)
  have nz : v.D≠0 := fun h ↦ hd0 (by simp [h])
  have b0 : base v≠0 := mul_ne_zero (by decide) (pow_ne_zero _ nz)
  have b1 : B v≠0 := by unfold B; split <;> simp [b0]
  have low := BSDFermatLocalRankOne.positive b1 v.x v.y he v.p v.q hp hq
  have hb : (base v:ℚ)≠0 := by exact_mod_cast b0
  have lo : 0<Module.finrank ℤ (curve (base v:ℚ)).toAffine.Point := by
    by_cases side : v.partner=true
    · have e : (B v:ℚ) = -27*(base v:ℚ) := by rw [show B v= -27*base v from if_pos side]; push_cast; rfl
      rw [BSDMordellThreeIsogeny.rank_eq _ hb,←e]
      exact low
    · have e : B v=base v := if_neg side
      rw [←e]; exact low
  have e : BSDFermatIdealKummer.model v.D=(curve (base v:ℚ)).toAffine := by simp [BSDFermatIdealKummer.model,base]
  have rank : Module.finrank ℤ (curve (base v:ℚ)).toAffine.Point=1 := by
    rw [←e] at lo ⊢
    exact BSDFermatLocalRankOne.rank_one ⟨v.D/2,by omega⟩ hs hi lo
  have hd : 0<(d:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hl : 0<l d := by dsimp [l]; positivity
  have hu : u d≤1 := by
    unfold u
    apply (div_le_iff₀ (by positivity)).mpr
    have H : 2≤v.D.natAbs := by omega
    have : (2:ℚ)≤d := by exact_mod_cast H
    linarith
  obtain ⟨hlo,hhi⟩ := scale_interval d (l d) (u d) (Nat.pos_of_ne_zero hd0) hl.le (by dsimp [u]; positivity)
    (by dsimp [l]; field_simp; linarith) (by dsimp [u]; field_simp; linarith)
  have hpos := BSDFermatLogTangent.positive d v.M v.H hM _ _ hl hlo hhi hu (by
    rw [majorant_eq _ _ hM']
    have e : head (c d) (l d) (u d) v.H=head (fast d) (l d) (u d) v.H := by
      unfold head; apply Finset.sum_congr rfl; intro m hm
      rw [small_coeff d ((Finset.mem_Icc.mp hm).2.trans_lt hH)]
    rwa [e])
  obtain ⟨L,_,hL,ho⟩ := OMAF36.leadF2_order_one_of_fe (E v.D) (c d) (coeff h4 hs away) (bound d)
    (scale d) (scale_pos hs) (fun t ht ↦ by simpa [d,D,BSDFermatTwistTransform.sign,h3] using inversion hs away ht)
    (summable h4 hs away) hpos
  change HasseWeil.HasMeromorphicContinuation (curve (base v:ℚ)) L at hL
  have H : AtRank (base v:ℚ) 1 := ⟨rank,⟨L,hL,by rw [rank]; exact ho⟩,
    fun F hF ↦ by simpa using (meromorphicOrderAt_congr (hF.unique hL 1)).trans ho⟩
  exact ⟨H,partner_atRank hb H.2.1 rank⟩

end
end BSDFermatRankOneCertificate

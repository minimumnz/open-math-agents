import BSDRankTwoPoints
import BSDCongruentDescent

/-! Matching upper rank bounds by two-isogeny descent for C₄₁ and C₆₅. -/
namespace BSDRankTwoDescent
open BSDRankSampling BSDCongruentDescent BSDQuarticDescent

private theorem signed_obstruction (a b : ℤ)
    (h : ∀ u v w : ZMod 16, w^2=a*u^4+b*v^4 → u.val%2=0 ∧ v.val%2=0)
    (t z : ℚ) : z^2 ≠ a*t^4+b := by
  intro he
  have ht := (Rat.mul_den_eq_num t).symm
  have key : (z*(t.den:ℚ)^2)^2=((a*t.num^4+b*(t.den:ℤ)^4:ℤ):ℚ) := by
    push_cast; rw [ht]; linear_combination (t.den:ℚ)^4*he
  obtain ⟨w,hw⟩ := OMACM8.cm8R8_rat_eq_int_of_sq_eq_int key
  rw [hw] at key
  have hi : w^2=a*t.num^4+b*(t.den:ℤ)^4 := by exact_mod_cast key
  have hc : (w:ZMod 16)^2=(a:ZMod 16)*(t.num:ZMod 16)^4+(b:ZMod 16)*(t.den:ZMod 16)^4 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) hi
  obtain ⟨hu,hv⟩ := h _ _ _ hc
  have hval := ZMod.val_intCast (n:=16) t.num
  rw [ZMod.val_natCast] at hv
  have hu' : (2:ℤ) ∣ t.num := by omega
  have hv' : 2 ∣ t.den := by omega
  exact Nat.prime_two.not_dvd_one (t.reduced.gcd_eq_one ▸
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hu') hv')

private theorem no_class {d b : ℤ} (he : d*b= -(65:ℤ)^2)
    (hn : ∀ u v w : ZMod 16, w^2=d*u^4+b*v^4 → u.val%2=0 ∧ v.val%2=0)
    {x y t : ℚ} (hx : x≠0) (hw : y^2=x^3-(65:ℚ)^2*x) (hd : x=d*t^2) : False := by
  have hd0 : (d:ℚ)≠0 := fun e ↦ hx (by simp [hd,e])
  have ht0 : t≠0 := fun e ↦ hx (by simp [hd,e])
  have hab : (d:ℚ)*b= -(65:ℚ)^2 := by exact_mod_cast he
  apply signed_obstruction d b hn t (y/(d*t))
  rw [hd] at hw
  field_simp [hd0,ht0]
  linear_combination hw - (d:ℚ)*t^2*hab

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem classes65 (x y : ℚ) (hx : x≠0) (he : y^2=x^3-(65:ℚ)^2*x) :
    ∃ d ∈ ({-65,-1,1,65}:Finset ℤ), ∃ t : ℚ, x=d*t^2 := by
  obtain ⟨d,hs,hd,t,_,ht⟩ := x_class_supported (y:=y) (C:= -(65:ℤ)^2) hx (by push_cast; linear_combination he)
  have hd65 := (hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp (dvd_neg.mp hd)
  have hdle : d.natAbs≤65 := Nat.le_of_dvd (by decide : 0<65) (Int.natAbs_dvd_natAbs.mpr hd65)
  have hsmall : -65≤d ∧ d≤65 := by omega
  have H : ∀ i : Fin 131, let z : ℤ := (i.val:ℤ)-65
      z ∣ 65 → z ∈ ({-65,-1,1,65}:Finset ℤ) ∨ z=5 ∨ z= -5 ∨ z=13 ∨ z= -13 := by decide +kernel
  let i : Fin 131 := ⟨(d+65).toNat,by omega⟩
  have hi : (i.val:ℤ)-65=d := by dsimp [i]; omega
  have hh := H i; dsimp only at hh; rw [hi] at hh
  rcases hh hd65 with good|rfl|rfl|rfl|rfl
  · exact ⟨d,good,t,ht⟩
  · exact (no_class (b:= -845) (by decide) (by decide +kernel) hx he ht).elim
  · exact (no_class (b:=845) (by decide) (by decide +kernel) hx he ht).elim
  · exact (no_class (b:= -325) (by decide) (by decide +kernel) hx he ht).elim
  · exact (no_class (b:=325) (by decide) (by decide +kernel) hx he ht).elim

private theorem dual65 : CoversDual 65 {1,2,10,13,26,65} := by
  refine ⟨by decide,?_⟩
  intro x y hx he
  obtain ⟨d,_,hd,hq,t,_,ht⟩ := dual_x_cover 65 (by decide) hx he
  have hle : d≤130 := Nat.le_of_dvd (by decide : 0<2*65) hd
  have H : ∀ i : Fin 131, i.val ∣ 130 → i.val ∈ ({1,2,10,13,26,65}:Finset ℕ) ∨
      i.val=5 ∨ i.val=130 := by decide +kernel
  rcases H ⟨d,by omega⟩ hd with good|e|e
  · exact ⟨d,good,t,ht⟩
  all_goals change d=_ at e; subst d
  all_goals
    exfalso
    obtain ⟨u,v,H⟩ := charts_at_prime_power (p:=5) (k:=2) (by decide) (by decide) hq
    revert u v; decide +kernel

theorem rank_41 : Module.finrank ℤ (congruentCurve 41).Point=2 := by
  have hS : CoversDual 41 (2*41).divisors := by
    refine ⟨by decide +kernel,?_⟩
    intro x y hx he
    obtain ⟨d,_,hd,_,t,_,ht⟩ := dual_x_cover 41 (by decide) hx he
    exact ⟨d,Nat.mem_divisors.mpr ⟨hd,by decide⟩,t,ht⟩
  have h := rank_bound_of_dual_classes 41 (by norm_num) hS
  rw [show ((2*41:ℕ).divisors.card)=4 by decide +kernel,show (41:ℕ).divisors.card=2 by decide +kernel] at h
  exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by omega : 2^Module.finrank ℤ (congruentCurve 41).Point ≤ 2^2)) BSDRankTwoPoints.rank_lower_41

theorem rank_65 : Module.finrank ℤ (congruentCurve 65).Point=2 := by
  have h := rank_bound_of_classes 65 (by norm_num) dual65 {-65,-1,1,65} (by decide) (by decide) classes65
  rw [show ({1,2,10,13,26,65}:Finset ℕ).card=6 by decide,
    show ({-65,-1,1,65}:Finset ℤ).card=4 by decide] at h
  apply le_antisymm _ BSDRankTwoPoints.rank_lower_65
  by_contra! ht
  have hl := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤Module.finrank ℤ (congruentCurve 65).Point by omega)
  omega

alias rational_quartic_obstruction := signed_obstruction

end BSDRankTwoDescent

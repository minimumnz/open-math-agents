import BSDPureCubicIdealSquare

/-! A linear element in the pure cubic root selects its prime ideal
by fixing the residue of the root. -/
namespace BSDPureCubicResidues
open BSDPureCubicField BSDPureCubicIntegers
open scoped NumberField
noncomputable section

def residue (p : ℕ) (m s : ℤ) : ZMod p := if p=2 then 0 else -(m:ZMod p)*(s:ZMod p)⁻¹

theorem classify {p : ℕ} (hp : p.Prime) {m s : ℤ} {P : Ideal R}
    (hP : P.IsMaximal) (hchar : (p:R)∈P) (hz : element m s 0∈P)
    (primitive : p≠2 → (m:ZMod p)≠0 ∨ (s:ZMod p)≠0) :
    P.absNorm=p ∧ ∀ a b c : ℤ, element a b c∈P ↔
      (a:ZMod p)+b*residue p m s+c*(residue p m s)^2=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let := Ideal.Quotient.field P
  let : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero (R:=R ⧸ P) hp).mpr
    (by simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hchar)
  let j := ZMod.castHom (dvd_refl p) (R ⧸ P)
  let ρ := Ideal.Quotient.mk P root
  have eqz : (m:R ⧸ P)+(s:R ⧸ P)*ρ=0 := by
    simpa [element,ρ] using Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hr : ρ=j (residue p m s) := by
    by_cases he : p=2
    · simp only [residue,if_pos he,map_zero]
      have hh := congrArg (Ideal.Quotient.mk P) root_cube
      have hc : (2:R ⧸ P)=0 := by simpa [he] using CharP.cast_eq_zero (R ⧸ P) p
      exact eq_zero_of_pow_eq_zero (by simpa only [map_pow,map_ofNat,hc,ρ] using hh : ρ^3=0)
    · have hs : (s:ZMod p)≠0 := by
        intro h
        have h0 := congrArg j h
        simp only [map_zero,map_intCast] at h0
        rw [h0,zero_mul,add_zero] at eqz
        exact ((primitive he).resolve_right (not_not_intro h)) (j.injective (by simpa only [map_zero,map_intCast] using eqz))
      have h0 : (s:R ⧸ P)≠0 := fun h ↦ hs (j.injective (by simpa only [map_zero,map_intCast] using h))
      rw [residue,if_neg he,←div_eq_mul_inv,map_div₀,map_neg,map_intCast,map_intCast]
      apply (eq_div_iff h0).mpr
      linear_combination eqz
  have eval (a b c : ℤ) : Ideal.Quotient.mk P (element a b c)=
      j ((a:ZMod p)+b*residue p m s+c*(residue p m s)^2) := by
    simp only [element,map_add,map_mul,map_intCast,map_pow]; change _+_*ρ+_*ρ^2=_; rw [hr]
  have onto : Function.Surjective j := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a,b,c,rfl⟩ := coordinates z
    exact ⟨_,(eval a b c).symm⟩
  constructor
  · change Nat.card (R ⧸ P)=p
    rw [←Nat.card_congr (Equiv.ofBijective j ⟨j.injective,onto⟩),Nat.card_eq_fintype_card,ZMod.card]
  · intro a b c
    rw [←Ideal.Quotient.eq_zero_iff_mem,eval,map_eq_zero]

theorem describe {m s : ℤ} (primitive : ∀ p : ℕ, p.Prime → p≠2 →
    (m:ZMod p)≠0 ∨ (s:ZMod p)≠0) {P : Ideal R}
    (h : Prime P) (hd : P∣Ideal.span {element m s 0}) :
    P.absNorm.Prime ∧ ∀ a b c : ℤ, element a b c∈P ↔
      (a:ZMod P.absNorm)+b*residue P.absNorm m s+c*(residue P.absNorm m s)^2=0 := by
  have hm := (Ideal.isPrime_of_prime h).isMaximal h.ne_zero
  obtain ⟨p,e,_,hc,hp,_⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  obtain ⟨he,H⟩ := classify hp hm hc ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)) (primitive p hp)
  rw [he]; exact ⟨hp,H⟩

theorem ideal_square {m s : ℤ} {n : ℕ} (hn : (Ideal.span {element m s 0}).absNorm=n^2)
    (hz : element m s 0≠0)
    (primitive : ∀ p : ℕ, p.Prime → p≠2 → (m:ZMod p)≠0 ∨ (s:ZMod p)≠0) :
    ∃ J : Ideal R, J^2=Ideal.span {element m s 0} := by
  apply BSDPureCubicIdealSquare.square (by intro hh; apply hz; have h := Ideal.subset_span (show element m s 0∈({element m s 0}:Set R) from Set.mem_singleton _); rw [hh] at h; exact h) hn
  · exact fun P h hd ↦ (describe primitive h hd).1
  · intro P Q h hd h' hd' eqn
    ext z
    obtain ⟨a,b,c,rfl⟩ := coordinates z
    rw [(describe primitive h hd).2,(describe primitive h' hd').2,eqn]

end
end BSDPureCubicResidues

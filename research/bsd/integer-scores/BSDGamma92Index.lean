import BSDSubgroupSturm

/-! The two local projective lines at 4 and 23 bound the index of Γ₀(92). -/
namespace BSDGamma92Index
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm
noncomputable section
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private def mod4 (a c : ZMod 4) : Fin 6 := if c=1 ∨ c=3 then ⟨(a*c).val,by have := (a*c).val_lt; omega⟩
  else if c=0 then 4 else 5

private def mod23 (a c : ZMod 23) : Option (ZMod 23) := if c=0 then none else some (a/c)

private def label (g : SL(2,ℤ)) :=
  (mod4 (g 0 0) (g 1 0),mod23 (g 0 0) (g 1 0))

private def primitive (a c : ZMod 4) := a=1 ∨ a=3 ∨ c=1 ∨ c=3
private instance (a c : ZMod 4) : Decidable (primitive a c) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem prim (g : SL(2,ℤ)) : primitive (g 0 0) (g 1 0) := by
  have tab : ∀ a b c d : ZMod 4, a*d-b*c=1 → primitive a c := by decide +kernel
  apply tab _ (g 0 1) _ (g 1 1)
  have h := congrArg (Int.castRingHom (ZMod 4)) (show g 0 0*g 1 1-g 0 1*g 1 0=1 by simpa only [det_fin_two] using g.2)
  simpa using h

private theorem wedge4 : ∀ a c b d : ZMod 4, primitive a c → primitive b d →
    mod4 a c=mod4 b d → a*d-c*b=0 := by decide +kernel

private theorem wedge23 (a c b d : ZMod 23) (e : mod23 a c=mod23 b d) : a*d-c*b=0 := by
  by_cases hc : c=0 <;> by_cases hd : d=0 <;> simp [mod23,hc,hd] at e ⊢
  field_simp at e; linear_combination e

private theorem same (g h : SL(2,ℤ)) (e : label g=label h) : g⁻¹*h∈Gamma0 92 := by
  let z := g 0 0*h 1 0-g 1 0*h 0 0
  have d4 : (4:ℤ)∣z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; dsimp [z]; push_cast
    exact wedge4 _ _ _ _ (prim g) (prim h) (congrArg Prod.fst e)
  have d23 : (23:ℤ)∣z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; dsimp [z]; push_cast
    exact wedge23 _ _ _ _ (congrArg Prod.snd e)
  have eq : (g⁻¹*h) 1 0=z := by
    rw [show (g⁻¹*h) 1 0=g⁻¹ 1 0*h 0 0+g⁻¹ 1 1*h 1 0 from (Matrix.two_mul_expl g⁻¹.val h.val).2.2.1]
    simp [SL2_inv_expl,z]; ring
  rw [Gamma0_mem,eq,ZMod.intCast_zmod_eq_zero_iff_dvd]; omega

theorem index_le : (Gamma0 92).index≤144 := by
  let Q := SL(2,ℤ) ⧸ Gamma0 92
  let choose : Q → Fin 6 × Option (ZMod 23) := fun q ↦ label q.out
  have inj : Function.Injective choose := by
    intro x y h
    have rel := same x.out y.out h
    have eq : (⟦x.out⟧:Q)=⟦y.out⟧ := Quotient.sound ((QuotientGroup.leftRel_apply).mpr rel)
    simpa only [Quotient.out_eq] using eq
  have H := Nat.card_le_card_of_injective _ inj
  change Nat.card Q ≤ _
  simpa [Nat.card_prod,Finite.card_option,Nat.card_zmod] using H

def level : Subgroup (GL (Fin 2) ℝ) := Gamma0 92

theorem relative_index_le : level.relIndex 𝒮ℒ≤144 := by
  change ((Gamma0 92).map (mapGL ℝ)).relIndex (mapGL ℝ).range ≤ _
  rw [MonoidHom.range_eq_map,Subgroup.relIndex_map_map_of_injective _ _ mapGL_injective,Subgroup.relIndex_top_right]
  exact index_le

theorem weight_eight (f : ModularForm level 8)
    (h : ∀ n≤96, (qExpansion 1 f).coeff n=0) : f=0 := by
  let : level.IsArithmetic := inferInstanceAs ((Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).IsArithmetic)
  have incl : level≤𝒮ℒ := (Gamma0 92).map_le_range (mapGL ℝ)
  have period : (1:ℝ)∈level.strictPeriods := by change _∈(Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).strictPeriods; simp
  apply BSDSubgroupSturm.of_coefficients incl period
  intro n hn; apply h
  change n ≤ (8*(level.relIndex 𝒮ℒ:ℤ)).toNat/12 at hn
  have := relative_index_le; omega

end
end BSDGamma92Index

import BSDFermatClassMap
import BSDFermatTwistRankBound

/-! The group of virtual units, its exact sequence, and the rational point subgroup. -/
namespace BSDFermatVirtualUnits
open BSDMordellHalfOrder BSDFermatKummerImage BSDMordellKummer BSDCubicIdealClasses
open BSDFermatClassMap BSDFermatTwistRankBound
noncomputable section

variable (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]

def virtualUnits : Subgroup (C (b k)) := (classMap k).range.comap (projection k)

theorem raw_mem (a : Representative (S k)) : raw k a∈virtualUnits k :=
  ⟨a.cl,(reduced_eq_iff k _ a).mpr (class_rep _)⟩

theorem units_le : (unitMap k).range ≤ virtualUnits k := by
  intro x h
  change projection k x∈(classMap k).range
  rw [show projection k x=1 from (QuotientGroup.eq_one_iff _).mpr h]
  exact (classMap k).range.one_mem

private def project : virtualUnits k →* (classMap k).range :=
  ((projection k).comp (virtualUnits k).subtype).codRestrict _ fun x ↦ x.prop

def idealClass : virtualUnits k →* Torsion (S k) :=
  (MonoidHom.ofInjective (injective k)).symm.toMonoidHom.comp (project k)

theorem class_eq (z : virtualUnits k) : classMap k (idealClass k z)=projection k z.val :=
  MonoidHom.apply_ofInjective_symm (injective k) (project k z)

theorem raw_class (a : Representative (S k)) : idealClass k ⟨raw k a,raw_mem k a⟩=a.cl := by
  apply injective k
  rw [class_eq]
  exact (reduced_eq_iff k a (rep a.cl)).mpr (class_rep _).symm

theorem onto : Function.Surjective (idealClass k) := by
  intro c
  exact ⟨⟨raw k (rep c),raw_mem k _⟩,(raw_class k _).trans (class_rep c)⟩

theorem kernel : (idealClass k).ker=(unitMap k).range.subgroupOf (virtualUnits k) := by
  ext z
  change idealClass k z=1 ↔ z.val∈(unitMap k).range
  rw [←(injective k).eq_iff,class_eq,map_one]
  exact QuotientGroup.eq_one_iff _

theorem cardinality : Nat.card (virtualUnits k)=Nat.card (unitMap k).range*Nat.card (Torsion (S k)) := by
  have h := (idealClass k).ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (onto k),Nat.card_congr Subgroup.topEquiv.toEquiv,kernel] at h
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (units_le k)).toEquiv] at h
  exact h.symm

theorem points_le (hb : ¬IsSquare (b k)) : (hom hb).range ≤ (virtualUnits k).toAddSubgroup := by
  rintro _ ⟨P,rfl⟩
  cases P with
  | zero => exact (virtualUnits k).one_mem
  | some x y hp =>
    obtain ⟨a,h⟩ := factor_point k hb (BSDMordellScaling.equation.mp hp.1)
    change value hb y ∈ virtualUnits k
    rw [h]; exact raw_mem k _

theorem point_count_dvd (hb : ¬IsSquare (b k)) :
    Nat.card (hom hb).range ∣ Nat.card (unitMap k).range*Nat.card (Torsion (S k)) := by
  rw [←cardinality]
  exact AddSubgroup.card_dvd_of_le (points_le k hb)

theorem real_unit_dvd (hp : 0<D k) : Nat.card (unitMap k).range ∣ 3 := by
  obtain ⟨g,hg⟩ := real_unit_cover k hp
  have le : (unitMap k).range≤Subgroup.zpowers g := by
    rintro _ ⟨u,rfl⟩
    rcases hg u with h|h|h <;> rw [h]
    · exact (Subgroup.zpowers g).one_mem
    · exact Subgroup.mem_zpowers g
    · exact (Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers g) _
  have h := Subgroup.card_dvd_of_le le
  rw [Nat.card_zpowers] at h
  exact h.trans (orderOf_dvd_iff_pow_eq_one.mpr (exponent g))

theorem imaginary_unit_count (hk : k≤ -2) : Nat.card (unitMap k).range=1 := by
  have H : (unitMap k).range=⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨u,rfl⟩; exact imaginary_units k hk u
  simp [H]

end
end BSDFermatVirtualUnits

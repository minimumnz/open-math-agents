import BSDCubicIdealClasses
import BSDFermatKummerImage

/-! The unramified three-descent classes modulo units are precisely the three-torsion ideal classes. -/
namespace BSDFermatClassMap
open BSDMordellHalfOrder BSDFermatKummerImage BSDMordellKummer BSDCubicIdealClasses
noncomputable section

theorem quotient_relation {G : Type*} [CommGroup G] (H : Subgroup G) {x y : G} :
    (QuotientGroup.mk' H) x=(QuotientGroup.mk' H) y ↔ ∃ z∈H, x=z*y := by
  constructor
  · intro h
    have he : (QuotientGroup.mk' H) (x/y)=1 := by rw [map_div,h,div_self']
    exact ⟨x/y,(QuotientGroup.eq_one_iff _).mp he,(div_mul_cancel x y).symm⟩
  · rintro ⟨z,hz,rfl⟩
    rw [map_mul,show (QuotientGroup.mk' H) z=1 from (QuotientGroup.eq_one_iff _).mpr hz,one_mul]

variable (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]
local notation "F" => BSDMordellHalfOrder.K k
local notation "B" => BSDMordellKummer.K (b k)
local notation "A" => Representative (S k)

def equivField : F ≃+* B := RingEquiv.ofBijective (transport k) ⟨(transport k).injective,by
  intro y
  refine ⟨⟨y.re,4*(D k:ℚ)*y.im⟩,?_⟩
  have hd : (D k:ℚ)≠0 := by exact_mod_cast (Fact.out : Squarefree (D k)).ne_zero
  ext <;> simp [transport] <;> field_simp⟩

def genUnit (a : A) : Bˣ := Units.map (transport k)
  (Units.mk0 (a.gen:F) (by intro h; exact a.ne_zero (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h)))
def raw (a : A) : C (b k) := (QuotientGroup.mk' (cubes (b k))) (genUnit k a)
def projection := QuotientGroup.mk' (unitMap k).range
def reduced (a : A) := projection k (raw k a)

private theorem lifts (a b' : A) (u : (S k)ˣ) :
    raw k a=unitMap k u*raw k b' ↔ ∃ v : F, (a.gen:F)=((u:S k):F)*(b'.gen:F)*v^3 := by
  let f := QuotientGroup.mk' (cubes (b k))
  let U := Units.map ((transport k).comp (algebraMap (S k) F)).toMonoidHom u
  have he (a : A) : ((genUnit k a:Bˣ):B)=(transport k) (a.gen:F) := rfl
  change f (genUnit k a) = f U*f (genUnit k b') ↔ _
  rw [←map_mul]
  constructor
  · intro h
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := (quotient_relation _).mp h
    refine ⟨(equivField k).symm (v:B), (transport k).injective ?_⟩
    have eq := congrArg Units.val hv
    change (transport k) (a.gen:F)=(v:B)^3*((transport k) ((u:S k):F)*(transport k) (b'.gen:F)) at eq
    rw [map_mul,map_mul,map_pow]
    rw [show (transport k) ((equivField k).symm (v:B))=v from (equivField k).apply_symm_apply _]
    rw [eq,mul_comm]
  · rintro ⟨v,hv⟩
    apply map_of_cube f exponent (v:=(transport k) v)
    change (transport k) (a.gen:F)=(transport k) ((u:S k):F)*(transport k) (b'.gen:F)*((transport k) v)^3
    rw [hv,map_mul,map_mul,map_pow]

theorem reduced_eq_iff (a b' : A) : reduced k a=reduced k b' ↔ a.cl=b'.cl := by
  rw [class_iff F]
  change (QuotientGroup.mk' (unitMap k).range) (raw k a) = (QuotientGroup.mk' (unitMap k).range) (raw k b') ↔ _
  rw [quotient_relation]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,h⟩
    exact ⟨u,(lifts k a b' u).mp h⟩
  · rintro ⟨u,v,h⟩
    exact ⟨_,⟨u,rfl⟩,(lifts k a b' u).mpr ⟨v,h⟩⟩

theorem raw_one : raw k (identity (R:=S k))=1 := by
  change (QuotientGroup.mk' _) _=1
  rw [show genUnit k identity=1 from Units.ext (by change (transport k) ((1:S k):F)=1; simp),map_one]

theorem raw_mul (a b' : A) : raw k (product a b')=raw k a*raw k b' := by
  unfold raw
  rw [←map_mul]
  apply congrArg
  apply Units.ext
  change (transport k) (((a.gen*b'.gen:S k):F))=(transport k) (a.gen:F)*(transport k) (b'.gen:F)
  change (transport k) ((a.gen:F)*(b'.gen:F))=_
  rw [map_mul]

/-- The ideal-class contribution in the field's cube classes modulo integral units. -/
def classMap : Torsion (S k) →* C (b k) ⧸ (unitMap k).range where
  toFun c := reduced k (rep c)
  map_one' := by
    have h := (reduced_eq_iff k (rep 1) identity).mpr ((class_rep 1).trans class_identity.symm)
    rw [h,reduced,raw_one,map_one]
  map_mul' c d := by
    have h := (reduced_eq_iff k (rep (c*d)) (product (rep c) (rep d))).mpr (by rw [class_rep,class_product,class_rep,class_rep])
    rw [h,reduced,raw_mul,map_mul]
    rfl

theorem injective : Function.Injective (classMap k) := by
  intro c d h
  simpa only [class_rep] using (reduced_eq_iff k (rep c) (rep d)).mp h

theorem factor_point (hb : ¬IsSquare (b k)) {x y : ℚ} (p : y^2=x^3+b k) :
    ∃ a : A, value hb y=raw k a := by
  obtain ⟨z,I,r,hz,hI,he⟩ := BSDFermatIntegralDescent.ideal_representative k p
  have hn : I≠0 := by
    intro h; rw [h, zero_pow (by decide : 3≠0)] at hI
    exact hz (Ideal.span_singleton_eq_bot.mp hI.symm)
  let a : A := ⟨⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,z,hI⟩
  have hd : (D k:ℚ)≠0 := by exact_mod_cast (Fact.out : Squarefree (D k)).ne_zero
  refine ⟨a,map_of_cube (QuotientGroup.mk' (cubes (b k))) exponent (v:=transport k r) ?_⟩
  change (⟨y,1⟩ : B)=(transport k) (z:F)*((transport k) r)^3
  rw [←map_pow,←map_mul,←he]
  ext <;> simp [transport,hd]

end
end BSDFermatClassMap

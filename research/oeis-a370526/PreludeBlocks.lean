import Orbit
namespace ThreeFree
open Finset OMA.S_oeis_a370526

/-- A single ordinary addition, whose exponent can be zero for the two
initial steps. The underlying coordinate lift is the same direct shear. -/
def ordinaryLift (e : ℕ) {m : ℕ} (S : Finset (Point m)) : Finset (Point (e+m)) :=
  (S ×ˢ (univ : Finset (Fin (3^e)))).image (liftAt false e m)

theorem prefix_card (e m : ℕ) (S : Finset (Point m)) :
    (ordinaryLift e S).card = S.card * 3^e := by
  rw [ordinaryLift,card_image_of_injective _ (liftAt_injective _ _ _),card_product,card_univ,Fintype.card_fin]

theorem prefix_iff (e m : ℕ) (S : Finset (Point m))
    (unit : ∀ a b : ℕ, point m a b ∈ S → ¬3 ∣ b) (x y : ℕ) :
    point (e+m) x y ∈ ordinaryLift e S ↔
      padicValNat 3 (x+y)=e ∧ point m y (remove3 (x+y)) ∈ S := by
  rw [ordinaryLift,mem_lifts_at]
  change (3^e ∣ x+y ∧ point m y ((x+y)/3^e) ∈ S) ↔ _
  constructor
  · rintro ⟨dv,mem⟩
    have nd := unit _ _ mem
    have nz : (x+y)/3^e ≠ 0 := fun h => nd (h ▸ dvd_zero _)
    have fac : x+y=3^e*((x+y)/3^e) := (Nat.mul_div_cancel' dv).symm
    have eq : padicValNat 3 (x+y)=e := by
      conv_lhs => rw [fac]
      rw [padicValNat.mul (by positivity) nz, padicValNat.eq_zero_of_not_dvd nd,add_zero]
      exact padicValNat.prime_pow _
    exact ⟨eq,by rwa [strip_exact nd fac]⟩
  · rintro ⟨val,mem⟩
    refine ⟨val ▸ pow_padicValNat_dvd,?_⟩
    simpa only [remove3,val] using mem

def initialCylinder (e f : ℕ) (w : List Letter) :
    Finset (Point (e+(f+depth w))) := ordinaryLift e (ordinaryLift f (cylinder w))

theorem initial_card (e f : ℕ) (w : List Letter) :
    (initialCylinder e f w).card = 4*3^(e+(f+depth w)) := by
  simp only [initialCylinder,prefix_card,cylinder_card,pow_add]; ring

/-- No restriction is needed on the two starting residues. -/
theorem initial_iff (e f : ℕ) (w : List Letter) (x y : ℕ) :
    point _ x y ∈ initialCylinder e f w ↔
      padicValNat 3 (x+y)=e ∧ padicValNat 3 (y+b x y 2)=f ∧
      follows w (b x y 2) (b x y 3) := by
  have units (u v : ℕ) (h : point _ u v ∈ cylinder w) :=
    follows_units ((cylinder_iff w u v).mp h)
  have second (u v : ℕ) (h : point _ u v ∈ ordinaryLift f (cylinder w)) : ¬3 ∣ v := by
    rw [prefix_iff _ _ _ (fun a b hab => (units a b hab).2)] at h
    exact (units _ _ h.2).1
  rw [initialCylinder,prefix_iff _ _ _ second,prefix_iff _ _ _ (fun a b h => (units a b h).2),cylinder_iff]
  rfl

end ThreeFree

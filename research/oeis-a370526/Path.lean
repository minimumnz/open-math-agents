import Cylinders
namespace ThreeFree
open Finset OMA.S_oeis_a370526

def point (m x y : ℕ) : Point m := (x,y)
def first (long : Bool) (x y : ℕ) := if long then x+y else y
def numerator (long : Bool) (x y : ℕ) := if long then x+2*y else x+y

private theorem shear (m : ℕ) (long : Bool) (x y : ℕ) :
    unshear long ((first long x y : ℕ) : R m) ((numerator long x y : ℕ) : R m) = point m x y := by
  cases long <;> apply Prod.ext <;> simp [point,unshear,first,numerator] <;> ring

/-- Exact membership test for one inverse lift for an arbitrary set of terminal residues. -/
theorem mem_lifts_at (m k : ℕ) (long : Bool) (S : Finset (Point m)) (x y : ℕ) :
    point (k+m) x y ∈ (S ×ˢ (univ : Finset (Fin (3^k)))).image (liftAt long k m) ↔
    3^k ∣ numerator long x y ∧
      point m (first long x y) (numerator long x y / 3^k) ∈ S := by
  let h := 3^k
  let M := modulus m
  let A := first long x y
  let Z := numerator long x y
  have hp : 0<h := by dsimp [h]; positivity
  have mp : 0<M := by dsimp [M,modulus]; positivity
  have mod_eq : modulus (k+m)=h*M := expand_mod _ _
  have sh := shear (k+m) long x y
  constructor
  · intro mem
    obtain ⟨⟨⟨a,b⟩,i⟩,hi,he⟩ := mem_image.mp mem
    have H := unshear_inj long (he.trans sh.symm)
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp H.1
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp H.2
    change a.val+M*i.val ≡ A [MOD modulus (k+m)] at h1
    change h*b.val ≡ Z [MOD modulus (k+m)] at h2
    rw [mod_eq] at h1 h2
    have dv : h ∣ Z := (h2.dvd_iff (dvd_mul_right h M)).mp (dvd_mul_right h _)
    obtain ⟨v,hv⟩ := dv
    have hm := Nat.ModEq.of_dvd (dvd_mul_left M h) h1
    change (a.val + M*i.val)%M = A%M at hm
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.val_lt] at hm
    rw [hv] at h2
    have hn := Nat.ModEq.mul_left_cancel' hp.ne' h2
    change b.val%M=v%M at hn
    rw [Nat.mod_eq_of_lt b.val_lt] at hn
    change h ∣ Z ∧ point m A (Z/h) ∈ S
    refine ⟨⟨v,hv⟩,?_⟩
    rw [hv,Nat.mul_div_cancel_left _ hp]
    have ac : (A : R m)=a := ZMod.val_injective _ (by rw [ZMod.val_natCast]; exact hm.symm)
    have bc : (v : R m)=b := ZMod.val_injective _ (by rw [ZMod.val_natCast]; exact hn.symm)
    simpa [point,ac,bc] using (mem_product.mp hi).1
  · rintro ⟨dv,hs⟩
    let i := (A%(h*M))/M
    have il : i<h := (Nat.div_lt_iff_lt_mul mp).mpr (Nat.mod_lt _ (by positivity))
    let v := Z/h
    have zv : h*v=Z := Nat.mul_div_cancel' dv
    refine mem_image.mpr ⟨(point m A v,⟨i,il⟩),mem_product.mpr ⟨hs,mem_univ _⟩,?_⟩
    apply Eq.trans _ sh
    apply congrArg₂ (unshear long)
    · apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      simp only [point,ZMod.val_natCast]
      change A % M + M*i ≡ A [MOD modulus (k+m)]
      rw [mod_eq]
      have hi := Nat.mod_add_div (A%(h*M)) M
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M h)] at hi
      change A%M+M*i = A%(h*M) at hi
      rw [hi]; exact Nat.mod_modEq _ _
    · apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      simp only [point,ZMod.val_natCast]
      change h*(v%M) ≡ Z [MOD modulus (k+m)]
      rw [mod_eq,← zv]; exact (Nat.mod_modEq _ _).mul_left' h

theorem mem_lifts (m : ℕ) (l : Letter) (S : Finset (Point m)) (x y : ℕ) :
    point (cost l+m) x y ∈ (S ×ˢ (univ : Finset (Fin (3^cost l)))).image (lift l m) ↔
    3^cost l ∣ numerator l.1 x y ∧
      point m (first l.1 x y) (numerator l.1 x y / 3^cost l) ∈ S :=
  mem_lifts_at _ _ _ _ _ _

end ThreeFree

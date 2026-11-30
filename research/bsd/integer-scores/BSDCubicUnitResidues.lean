import BSDShortCubicIndex

/-! A finite test modulo eight for the class of k+θ on an integral cubic.
It applies whenever the index of the power order is odd. -/
namespace BSDCubicUnitResidues
open BSDShortCubicField BSDShortCubicIntegers BSDShortCubicIndex
noncomputable section

section Formulas
variable {T : Type*} [CommRing T]
def X (B a b c : T) := a^2-2*B*b*c
def Y (A B a b c : T) := 2*a*b-2*A*b*c-B*c^2
def Z (A a b c : T) := b^2+2*a*c-A*c^2

def c₀ (A B k a b c : T) := k*X B a b c-B*Z A a b c
def c₁ (A B k a b c : T) := k*Y A B a b c+X B a b c-A*Z A a b c
def c₂ (A B k a b c : T) := k*Z A a b c+Y A B a b c

private theorem product {A B θ : T} (h : θ^3+A*θ+B=0) (k a b c : T) :
    (k+θ)*(a+b*θ+c*θ^2)^2=c₀ A B k a b c+c₁ A B k a b c*θ+c₂ A B k a b c*θ^2 := by
  have sq : (a+b*θ+c*θ^2)^2=X B a b c+Y A B a b c*θ+Z A a b c*θ^2 := by
    unfold X Y Z; linear_combination (2*b*c+c^2*θ)*h
  rw [sq]; unfold c₀ c₁ c₂; linear_combination (Z A a b c)*h

end Formulas

def Blocks (A B k : ZMod 8) : Prop :=
  ∀ a b c n : ZMod 8, c₂ A B k a b c=0 → c₁ A B k a b c= -n^2 →
    4*c₀ A B k a b c=0 ∧ 4*n=0

variable (A B : ℤ) [Fact (Irreducible (f A B))]

private theorem eqns {a b c m N k : ℤ}
    (eq : (m:R A B)-N^2*root A B=(k+root A B)*(a+b*root A B+c*root A B^2)^2) :
    c₀ A B k a b c=m ∧ c₁ A B k a b c= -N^2 ∧ c₂ A B k a b c=0 := by
  have h := congrArg (algebraMap (R A B) (F A B)) eq
  simp only [map_sub,map_add,map_mul,map_pow,map_intCast] at h
  change (m:F A B)-N^2*θ A B=(k+θ A B)*(a+b*θ A B+c*θ A B^2)^2 at h
  have hr := root_eq (A:ℚ) (B:ℚ)
  push_cast at hr
  rw [product hr] at h
  have H := independent A B (r:=(c₀ A B k a b c-m:ℤ)) (s:=(c₁ A B k a b c+N^2:ℤ))
    (t:=(c₂ A B k a b c:ℤ)) (by
      unfold c₀ c₁ c₂ X Y Z at *; push_cast; linear_combination -h)
  have e₀ : c₀ A B k a b c-m=0 := by exact_mod_cast H.1
  have e₁ : c₁ A B k a b c+N^2=0 := by exact_mod_cast H.2.1
  exact ⟨sub_eq_zero.mp e₀,eq_neg_of_add_eq_zero_left e₁,by exact_mod_cast H.2.2⟩

theorem exclude (k : ℤ) (odd : Odd (indexDet A B)) (block : Blocks A B k)
    (m : ℤ) (n : ℕ) (cop : m.natAbs.Coprime n) (w : R A B) :
    (m:R A B)-(n:R A B)^2*root A B≠(k+root A B)*w^2 := by
  intro eq
  let I := indexDet A B
  obtain ⟨a,b,c,h⟩ := coordinates A B w
  have e : (((I^2*m:ℤ):R A B))-((I*(n:ℤ):ℤ):R A B)^2*root A B=
      (k+root A B)*(a+b*root A B+c*root A B^2)^2 := by
    rw [←h]; push_cast; linear_combination (I:R A B)^2*eq
  obtain ⟨h0,h1,h2⟩ := eqns A B e
  have r0 := congrArg (Int.castRingHom (ZMod 8)) h0
  have r1 := congrArg (Int.castRingHom (ZMod 8)) h1
  have r2 := congrArg (Int.castRingHom (ZMod 8)) h2
  simp only [c₀,c₁,c₂,X,Y,Z,Int.coe_castRingHom,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast,Int.cast_zero] at r0 r1 r2
  obtain ⟨hm,hn⟩ := block a b c ((I:ZMod 8)*n) r2 r1
  rw [show c₀ (A:ZMod 8) B k a b c=(I:ZMod 8)^2*m from r0] at hm
  have even (t : ℤ) (ht : 4*(t:ZMod 8)=0) : 2∣t := by
    have hh : (8:ℤ)∣4*t := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; exact ht)
    omega
  have dm := even (I^2*m) (by push_cast; exact hm)
  have dn := even (I*n) (by push_cast; exact hn)
  have non : ¬(2:ℤ)∣I := by obtain ⟨j,hj⟩ := odd; change ¬(2:ℤ)∣indexDet A B; omega
  have prime : Prime (2:ℤ) := Int.prime_two
  have m2 := (prime.dvd_mul.mp dm).resolve_left (fun d ↦ non (prime.dvd_of_dvd_pow d))
  have n2 := (prime.dvd_mul.mp dn).resolve_left non
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,Int.natCast_dvd.mp m2,Int.natCast_dvd_natCast.mp n2⟩) cop

end
end BSDCubicUnitResidues

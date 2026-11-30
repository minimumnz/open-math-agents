import BSDDiscriminant23Norm
import BSDDiscriminant23Forms

/-! Exact representation counts for split primes at discriminant −23. -/
namespace BSDDiscriminant23Counts
open BSDDiscriminant23Norm BSDDiscriminant23Forms BSDLevel92Theta BSDBinaryTheta BSDBinaryRepresentations
noncomputable section

private theorem vnorm (v : Pair) : value V v=BSDDiscriminant23Norm.norm v := by dsimp [value,V,BSDDiscriminant23Norm.norm]; ring
private def liftU (v : Pair) : Pair := (2*v.1,v.2)
private theorem unorm (v : Pair) : BSDDiscriminant23Norm.norm (liftU v)=2*value U v := by dsimp [BSDDiscriminant23Norm.norm,liftU,value,U]; ring

private theorem none (F : Form) (hr : Reduced F) (p : ℕ) (h : ¬Represents F p) : rep F p=0 := by
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    h ⟨v,(mem_shell F hr p v).mp hv⟩)

theorem incompatible (p : ℕ) [Fact p.Prime] (v : Represents V p) (u : Represents U p) : False := by
  obtain ⟨x,hx⟩ := v
  obtain ⟨y,hy⟩ := u
  exact exclusive p x (liftU y) ((vnorm x).symm.trans hx) (by rw [unorm,hy])

theorem principal (p : ℕ) [Fact p.Prime] (h23 : p≠23) (v : Represents V p) : rep V p=4 := by
  classical
  obtain ⟨u,hu⟩ := v
  have eq : BSDDiscriminant23Norm.norm u=p := (vnorm u).symm.trans hu
  have prime : Prime (p:ℤ) := Int.prime_ofNat_iff.mpr Fact.out
  have y : u.2≠0 := by
    intro h
    apply prime.not_isSquare
    exact ⟨u.1,by simpa [BSDDiscriminant23Norm.norm,h,pow_two] using eq.symm⟩
  have x : 2*u.1+u.2≠0 := by
    intro h
    have sub : u.2= -2*u.1 := by omega
    have dv : (23:ℤ)∣p := ⟨u.1^2,by rw [←eq]; dsimp [BSDDiscriminant23Norm.norm]; rw [sub]; ring⟩
    have dn : 23∣p := by exact_mod_cast dv
    exact h23 ((Nat.prime_dvd_prime_iff_eq (by decide) Fact.out).mp dn).symm
  apply Finset.card_eq_four.mpr
  refine ⟨u,-u,conj u,-(conj u),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (intro h; have a := congrArg Prod.fst h; have b := congrArg Prod.snd h;
                 dsimp [conj] at a b; omega)
  ext w
  simp only [mem_shell V (by norm_num [Reduced,V]),vnorm,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hw
    exact orbit p 1 (by decide) (by decide) u w (by simpa using eq) (by simpa using hw)
  · rintro (rfl | rfl | rfl | rfl) <;> dsimp [BSDDiscriminant23Norm.norm,conj] at * <;> linear_combination eq

theorem nonprincipal (p : ℕ) [Fact p.Prime] (h2 : p≠2) (u : Represents U p) : rep U p=2 := by
  classical
  obtain ⟨a,ha⟩ := u
  have o := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two h2)
  have mod : a.2%2=1 := by
    by_contra! h
    obtain ⟨k,hk⟩ : 2∣a.2 := by omega
    have e : (2:ℤ)∣p := ⟨a.1^2+a.1*k+6*k^2,by rw [←ha]; dsimp [value,U]; rw [hk]; ring⟩
    have dn : 2∣p := by exact_mod_cast e
    omega
  apply Finset.card_eq_two.mpr
  refine ⟨a,-a,?_,?_⟩
  · intro h; have e := congrArg Prod.snd h; dsimp at e; omega
  ext b
  simp only [mem_shell U (by norm_num [Reduced,U]),Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hb
    have es := orbit p 2 (by decide) (by decide) (liftU a) (liftU b) (by rw [unorm,ha]) (by rw [unorm,hb])
    rcases es with h | h | h | h
    all_goals have x := congrArg Prod.fst h
    all_goals have y := congrArg Prod.snd h
    all_goals dsimp [liftU,conj] at x y
    · left; exact Prod.ext (by omega) y
    · right; exact Prod.ext (by dsimp; omega) y
    · omega
    · omega
  · rintro (rfl | rfl) <;> dsimp [value,U] at * <;> linear_combination ha

theorem counts (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) (sq : IsSquare (-23:ZMod p)) :
    (Represents V p ∧ rep V p=4 ∧ rep U p=0) ∨
    (¬Represents V p ∧ rep V p=0 ∧ rep U p=2) := by
  obtain v | u := split_prime p h2 sq
  · exact Or.inl ⟨v,principal p h23 v,none U (by norm_num [Reduced,U]) p (incompatible p v)⟩
  · have nv := fun v ↦ incompatible p v u
    exact Or.inr ⟨nv,none V (by norm_num [Reduced,V]) p nv,nonprincipal p h2 u⟩

end
end BSDDiscriminant23Counts

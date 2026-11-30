import BSDIdealSquareSupport

/-! Counting square classes of integral elements in an odd-degree number
field by the exceptional prime ideals, ideal class two-torsion and units. -/
namespace BSDCubicDescentCount
open BSDIdealSquareSupport NumberField
open scoped NumberField
noncomputable section

private theorem fiber_bound {X Y : Type*} [Finite X] [Finite Y] (f : X → Y) (b : ℕ)
    (h : ∀ y, Nat.card {x // f x=y}≤b) : Nat.card X≤Nat.card Y*b := by
  classical
  let := Fintype.ofFinite Y
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.card_eq_fintype_card]
  exact (Finset.sum_le_sum (fun i _ ↦ h i)).trans_eq (by simp)

variable (K : Type*) [Field K] [NumberField K]
private abbrev Bits := Fin (NumberField.Units.rank K) → Bool
private def representative (b : Bits K) := ∏ i, if b i then NumberField.Units.fundSystem K i else 1

private theorem split_unit (odd : Odd (Module.finrank ℚ K)) (u : (𝓞 K)ˣ) :
    ∃ (b : Bits K) (w : (𝓞 K)ˣ) (s : (𝓞 K)ˣ), (s=1 ∨ s= -1) ∧ u=s*representative K b*w^2 := by
  classical
  obtain ⟨⟨ζ,e⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  let b (i : Fin (NumberField.Units.rank K)) := decide (e i%2=1)
  let g := NumberField.Units.fundSystem K
  refine ⟨b,∏ i, g i^(e i/2),ζ.val,NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank odd ζ,?_⟩
  change u=ζ.val*∏ i,g i^e i at he
  rw [he,mul_assoc,←Finset.prod_pow,representative,←Finset.prod_mul_distrib]
  apply congrArg (ζ.val*·); apply Finset.prod_congr rfl; intro i _
  change g i^(e i)=(if b i then g i else 1)*(g i^(e i/2))^2
  by_cases h : e i%2=1
  · simp only [b,h,decide_true,if_true]
    conv_lhs => rw [show e i=1+(e i/2)*2 by omega,zpow_add,zpow_one,zpow_mul]
    rfl
  · simp only [b,h,decide_false,Bool.false_eq_true,if_false,one_mul]
    conv_lhs => rw [show e i=(e i/2)*2 by omega,zpow_mul]
    rfl

variable {K}

private theorem units_bound {T : Type*} [Finite T] (odd : Odd (Module.finrank ℚ K))
    (z : T → 𝓞 K) (hn : ∀ i, z i≠0)
    (related : ∀ i j, ∃ (u : (𝓞 K)ˣ) (w : K), (z i:K)=(u:𝓞 K)*(z j:K)*w^2)
    (sep : ∀ i j, (∃ w : K, (z i:K)=(z j:K)*w^2 ∨ (z i:K)= -(z j:K)*w^2) → i=j) :
    Nat.card T≤2^NumberField.Units.rank K := by
  classical
  rcases isEmpty_or_nonempty T with h|h
  · simp
  let o := Classical.choice h
  have data (i : T) : ∃ (b : Bits K) (w : K), (z i:K)=(representative K b:𝓞 K)*(z o:K)*w^2 ∨
      (z i:K)= -((representative K b:𝓞 K):K)*(z o:K)*w^2 := by
    obtain ⟨u,v,hu⟩ := related i o
    obtain ⟨b,t,s,hs,H⟩ := split_unit K odd u
    refine ⟨b,(t:𝓞 K)*v,?_⟩
    rcases hs with rfl|rfl
    · left; rw [hu,H]; push_cast; ring
    · right; rw [hu,H]; push_cast; ring
  choose bits w h using data
  have inj : Function.Injective bits := by
    intro i j eq
    apply sep
    have hi := h i
    have hj := h j
    rw [eq] at hi
    have nz : w j≠0 := by
      intro e; rw [e,zero_pow (by decide : 2≠0),mul_zero,mul_zero] at hj
      have zero : (z j:K)=0 := hj.elim id id
      exact hn j (by exact_mod_cast zero)
    refine ⟨w i/w j,?_⟩
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rw [hi,hj] <;>
      first | solve | left; field_simp [nz] <;> ring | right; field_simp [nz]
  have bound := Nat.card_le_card_of_injective bits inj
  simpa [Bits,Nat.card_eq_fintype_card,Fintype.card_pi] using bound

theorem bound {T : Type*} [Finite T] (odd : Odd (Module.finrank ℚ K))
    (S : Finset (Ideal (𝓞 K))) (z : T → 𝓞 K) (hn : ∀ i, z i≠0)
    (fac : ∀ i, Factor S (z i))
    (sep : ∀ i j, (∃ w : K, (z i:K)=(z j:K)*w^2 ∨ (z i:K)= -(z j:K)*w^2) → i=j) :
    Nat.card T≤2^S.card*(Nat.card (TwoClasses (𝓞 K))*2^NumberField.Units.rank K) := by
  classical
  have cnt := fiber_bound (fun i ↦ (fac i).mask) (Nat.card (TwoClasses (𝓞 K))*2^NumberField.Units.rank K)
  apply le_trans (cnt ?_)
  · rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset]
  intro s
  let X := {i : T // (fac i).mask=s}
  rcases isEmpty_or_nonempty X with h|h
  · change Nat.card X≤_; simp
  let o := Classical.choice h
  let C (i : X) := ClassGroup.mk0 (fac i.val).root
  let tag (i : X) : TwoClasses (𝓞 K) := ⟨C i/C o,by
    change (C i/C o)^2=1
    have eq : C i^2=C o^2 := class_square (fac i.val) (fac o.val) (hn _) (i.prop.trans o.prop.symm)
    rw [div_pow,eq,div_self']⟩
  apply fiber_bound tag _; intro c
  let Y := {i : X // tag i=c}
  apply units_bound (T:=Y) odd (fun i ↦ z i.val.val) (fun i ↦ hn _) _ _
  · intro i j
    have eq := congrArg Subtype.val (i.prop.trans j.prop.symm)
    change C i.val/C o=C j.val/C o at eq
    exact same_class K (fac _) (fac _) (i.val.prop.trans j.val.prop.symm) (div_left_inj.mp eq)
  · intro i j H; exact Subtype.ext (Subtype.ext (sep _ _ H))

end
end BSDCubicDescentCount

import Fibers
import Sublevel

namespace ThreeFree.Curves
open Polynomial Finset

/-- Number of occupied residue classes among unusually divisible polynomial values. -/
theorem critical_classes (F : ℤ[X]) (d r s : ℕ) (hd : F.natDegree = d)
    (hr : ¬ (3:ℤ)^r ∣ F.leadingCoeff) (A : Finset (Fin (3^s)))
    (lift : ∀ a ∈ A, ∃ z : ℤ, z ≡ (a.val:ℤ) [ZMOD (3:ℤ)^s] ∧
      (3:ℤ)^(r+d*s) ∣ F.eval z) : A.card ≤ d := by
  classical
  by_contra! hg
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (d+1)) (β := ↥A) (by simpa using hg)
  choose z hz hv using fun i : Fin (d+1) => lift (e i).val (e i).property
  apply hr
  apply separated_values d r s F hd z _ hv
  intro i j hij dv
  have h := (hz j).symm.trans ((Int.modEq_iff_dvd.mpr dv).trans (hz i))
  have h' : Nat.ModEq (3^s) (e j).val.val (e i).val.val :=
    Int.natCast_modEq_iff.mp (by simpa using h)
  have eqval : (e j).val.val = (e i).val.val := by
    change _ % _ = _ % _ at h'
    simpa [Nat.mod_eq_of_lt (e j).val.isLt,Nat.mod_eq_of_lt (e i).val.isLt] using h'
  exact hij (e.injective (Subtype.ext (Fin.ext eqval))).symm

def scaledOutput (P Q : ℤ[X]) (k : ℕ) (w : Fin (3^k) × Fin (3^k)) : ℤ × ℤ :=
  (((w.2.val:ℤ)*P.eval (w.1.val:ℤ)) % (3:ℤ)^k,
   ((w.2.val:ℤ)*Q.eval (w.1.val:ℤ)) % (3:ℤ)^k)

/-- Scale every exceptional parameter by every available unit. The regular-fiber
estimate bounds the product of their counts by the size of the exceptional target. -/
theorem finite_transfer (P Q : ℤ[X]) (s h : ℕ)
    (A U : Finset (Fin (3^(s+h)))) (D : Finset (ℤ × ℤ))
    (reg : ∀ n ∈ A, ¬ (3:ℤ)^h ∣ (wronskian P Q).eval (n.val:ℤ))
    (unit : ∀ u ∈ U, ¬ (3:ℤ) ∣ (u.val:ℤ))
    (hit : ∀ n ∈ A, ∀ u ∈ U, scaledOutput P Q (s+h) (n,u) ∈ D) :
    A.card * U.card ≤ 3^(3*h)*D.card := by
  classical
  let f := scaledOutput P Q (s+h)
  let S := A ×ˢ U
  have maps : ∀ a ∈ S, f a ∈ D := by
    rintro ⟨n,u⟩ ha
    obtain ⟨hn,hu⟩ := mem_product.mp ha
    exact hit n hn u hu
  rw [← card_product]
  change S.card ≤ _
  apply card_le_mul_card_image_of_maps_to maps
  rintro ⟨x,y⟩ _
  let T := S.filter (fun w => f w = (x,y))
  let wrap (w : ↥T) : RegularFiber P Q s h x y := ⟨w.val, by
    have ⟨ha,hb⟩ := mem_filter.mp w.property
    obtain ⟨hn,hu⟩ := mem_product.mp ha
    refine ⟨reg _ hn,unit _ hu,?_,?_⟩
    · have hx := congrArg Prod.fst hb
      change _ % (3:ℤ)^(s+h) = x at hx
      rw [← hx]
      exact Int.dvd_self_sub_emod
    · have hy := congrArg Prod.snd hb
      change _ % (3:ℤ)^(s+h) = y at hy
      rw [← hy]
      exact Int.dvd_self_sub_emod⟩
  have inj : Function.Injective wrap := by
    intro a b he
    exact Subtype.ext (congrArg (fun w : RegularFiber P Q s h x y => w.val) he)
  let _ : Finite (RegularFiber P Q s h x y) := by unfold RegularFiber; infer_instance
  have hc := (Nat.card_le_card_of_injective _ inj).trans (regular_fiber_bound P Q s h x y)
  simpa [Nat.card_eq_fintype_card] using hc

end ThreeFree.Curves

import SeidelMoment
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! # Positive association of degree thresholds after cut switching -/

namespace FriendlyGraph
open Finset Set
open scoped Classical

theorem graph_association {n : ℕ} {A B : Set (SimpleGraph (Fin n))}
    (ha : IsUpperSet A) (hb : IsUpperSet B) :
    graphMass A * graphMass B ≤ graphMass (A∩B) := by
  classical
  let ind (S : Set (SimpleGraph (Fin n))) (G : SimpleGraph (Fin n)) : ℝ := if G∈S then 1 else 0
  have nonneg (S) : 0 ≤ ind S := fun G => by dsimp [ind]; split <;> norm_num
  have mono (S) (upper : IsUpperSet S) : Monotone (ind S) := by
    intro G H gh
    by_cases a : G∈S
    · simp [ind,a,upper gh a]
    · simpa [ind,a] using nonneg S H
  have count (S) : ∑ G, ind S G = (S.ncard:ℝ) := by
    rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [ind]
  have term (G) : ind A G * ind B G=ind (A∩B) G := by
    by_cases a : G∈A <;> by_cases b : G∈B <;> simp [ind,a,b]
  have corr := fkg (ind A) (ind B) (1 : SimpleGraph (Fin n) → ℝ)
    zero_le_one (nonneg A) (nonneg B) (mono A ha) (mono B hb) (fun _ _ => le_rfl)
  simp only [Pi.one_apply,one_mul,term,count,sum_const,card_univ,nsmul_eq_mul,mul_one] at corr
  let w := (2:ℝ)⁻¹^n.choose 2
  have unit : (Fintype.card (SimpleGraph (Fin n)):ℝ)*w=1 := by
    simpa [graphMass_count,w] using graphMass_univ n
  rw [graphMass_count,graphMass_count,graphMass_count]
  change (_*w)*(_*w)≤_*w
  calc _ = ((A.ncard:ℝ)*B.ncard)*(w*w) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right corr (mul_self_nonneg w)
       _ = ((Fintype.card (SimpleGraph (Fin n)):ℝ)*w)*((A∩B).ncard*w) := by ring
       _ = _ := by rw [unit,one_mul]

def degreeEvent {n : ℕ} (v : Fin n) (h : ℝ) : Set (SimpleGraph (Fin n)) :=
  {G | h ≤ (degreeInto G univ v:ℝ)}

theorem degreeEvent_upper {n : ℕ} (v : Fin n) (h : ℝ) : IsUpperSet (degreeEvent v h) := by
  intro G H sub good
  change h ≤ (degreeInto H univ v:ℝ)
  change h ≤ (degreeInto G univ v:ℝ) at good
  apply le_trans good
  have mono : degreeInto G Finset.univ v ≤ degreeInto H Finset.univ v := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨inSet,adj,mem⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨inSet,sub adj,mem⟩
  exact_mod_cast mono


theorem minimum_degree_product {n : ℕ} (h : ℝ) :
    ∏ v : Fin n, graphMass (degreeEvent v h) ≤ graphMass (minimumDegreeEvent (n := n) h) := by
  classical
  let ev (T : Finset (Fin n)) : Set (SimpleGraph (Fin n)) := {G | ∀ v∈T, G∈degreeEvent v h}
  have upper (T) : IsUpperSet (ev T) := fun G H sub good v hv => degreeEvent_upper v h sub (good v hv)
  have bound (T) : ∏ v∈T, graphMass (degreeEvent v h) ≤ graphMass (ev T) := by
    induction T using Finset.induction_on with
    | empty => simp [ev,graphMass_univ]
    | insert v T hv ih =>
      have split : ev (insert v T)=degreeEvent v h ∩ ev T := by ext; simp [ev]
      rw [prod_insert hv,split]
      exact (mul_le_mul_of_nonneg_left ih ENNReal.toReal_nonneg).trans
        (graph_association (degreeEvent_upper v h) (upper T))
  have eq : ev univ=minimumDegreeEvent h := by ext; simp [ev,minimumDegreeEvent,degreeEvent]
  simpa [eq] using bound univ

#print axioms minimum_degree_product
end FriendlyGraph

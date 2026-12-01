import Deficits

/-! Nested dense deletions in a hypothetical ten-vertex counterexample. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
theorem heavy_vertex {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) {b : ℕ}
    (threshold : S.card*b < F.card*(S.card-3)) : ∃ x ∈ S, b < (deleteAt F x).card := by
  by_contra! small
  have bound := sum_le_sum (s:=S) small
  rw [omit_sum h] at bound
  simp at bound
  omega

/-- Every ten-vertex family with at least 76 edges admits a deletion chain
attaining the sharp nine-, eight-, seven- and six-vertex bounds in order. -/
theorem saturated_chain {S : Finset V} {F : Finset (Finset V)} (h : Valid S F)
    (sz : S.card=10) (many : 76 ≤ F.card) :
    ∃ x ∈ S, ∃ y ∈ S.erase x, ∃ z ∈ (S.erase x).erase y, ∃ w ∈ ((S.erase x).erase y).erase z,
      let A := deleteAt F x
      let B := deleteAt A y
      let C := deleteAt B z
      A.card=54 ∧ B.card=36 ∧ C.card=23 ∧ (deleteAt C w).card=14 := by
  obtain ⟨x,hx,ax⟩ := heavy_vertex (b:=53) h (by rw [sz]; omega)
  have sx : (S.erase x).card=9 := by rw [card_erase_of_mem hx,sz]
  have ha := omit_valid h x
  have a := nine_bound _ _ sx ha
  obtain ⟨y,hy,by'⟩ := heavy_vertex (b:=35) ha (by rw [sx]; omega)
  have sy : ((S.erase x).erase y).card=8 := by rw [card_erase_of_mem hy,sx]
  have hb := omit_valid ha y
  have b := eight_bound _ _ sy hb
  obtain ⟨z,hz,cz⟩ := heavy_vertex (b:=22) hb (by rw [sy]; omega)
  have sz' : (((S.erase x).erase y).erase z).card=7 := by rw [card_erase_of_mem hz,sy]
  have hc := omit_valid hb z
  have c := seven_bound _ _ sz' hc
  obtain ⟨w,hw,dw⟩ := heavy_vertex (b:=13) hc (by rw [sz']; omega)
  have sw : ((((S.erase x).erase y).erase z).erase w).card=6 := by rw [card_erase_of_mem hw,sz']
  have d := six _ _ sw (omit_valid hc w)
  exact ⟨x,hx,y,hy,z,hz,w,hw,by omega,by omega,by omega,by omega⟩
#print axioms saturated_chain
end Tetrahedron

import BSDFermatMovingFactors
import BSDFermatDescentTables

/-! Three integral norm generators for a varying prime sextic value. -/
namespace BSDFermatMovingTable
open BSDFermatMovingFactors BSDPureCubicField BSDPureCubicEvaluation BSDFermatSplitTable

def g₀ (s v : ℤ) : Coeff := ⟨s^2+3*s*v-27*v^2, -3*s*v, 3*s*v+27*v^2⟩
def g₁ (s v : ℤ) : Coeff := ⟨s^2+3*s*v+27*v^2, 6*s*v+27*v^2, 3*s*v⟩
def g₂ (s v : ℤ) : Coeff := ⟨s^2+3*s*v+27*v^2, -3*s*v+27*v^2, -6*s*v⟩

theorem norms (s v : ℤ) : ∀ g ∈ [g₀ s v,g₁ s v,g₂ s v],
    normForm g.a g.b g.c = sextic s v := by
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl <;> simp only [g₀,g₁,g₂,normForm,sextic] <;> ring

private theorem zeros {p : ℕ} [Fact p.Prime] {s v : ℤ} {r e : ZMod p}
    (hr : r^3=2) (he : e^2+e+1=0) (hs : (s:ZMod p)=3*v*e*(1-r+r^2)) :
    (g₀ s v).atRoot r=0 ∧ (g₁ s v).atRoot (r*e)=0 ∧ (g₂ s v).atRoot (r*e^2)=0 := by
  simp only [g₀,g₁,g₂,Coeff.atRoot]
  push_cast
  rw [hs]
  constructor
  · grind
  constructor <;> grind

def table (s v : ℤ) {p : ℕ} (r e : ZMod p) : Table :=
  ⟨3,![0,r.val,(r*e).val,(r*e^2).val],![⟨1,0,0⟩,g₀ s v,g₁ s v,g₂ s v]⟩

/-- The formulas certify the prime ideals in the three linear factors without any
search for principal generators. -/
theorem accurate {p : ℕ} [hp : Fact p.Prime] {s v : ℤ} (hs : sextic s v = p)
    (hv : (v:ZMod p) ≠ 0) (h3 : (3:ZMod p) ≠ 0) :
    Accurate p (table s v (BSDFermatMovingFactors.root ((s:ZMod p)/(v:ZMod p))) (unity ((s:ZMod p)/(v:ZMod p)))) := by
  
  let t := (s:ZMod p)/(v:ZMod p)
  let r := BSDFermatMovingFactors.root t
  let e := unity t
  change Accurate p (table s v r e)
  have hz : sextic (s:ZMod p) v=0 := by
    have h := congrArg (fun z : ℤ ↦ (z:ZMod p)) hs
    simpa [sextic] using h
  obtain ⟨hr,he⟩ := split_data h3 (normalize hv hz)
  have root3 : r^3=2 := hr
  have rel : (s:ZMod p)=3*v*e*(1-r+r^2) := by
    calc
      _=t*v := (div_mul_cancel₀ _ hv).symm
      _=_ := by conv_lhs => rw [coordinate h3 root3]
                dsimp only [r,e]; ring
  obtain ⟨z0,z1,z2⟩ := zeros root3 he rel
  obtain ⟨c1,c2,all⟩ := all_roots root3 he
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change (1:ℤ) = 1; rfl
    · exact (norms s v (g₀ s v) (by simp)).trans hs
    · exact (norms s v (g₁ s v) (by simp)).trans hs
    · exact (norms s v (g₂ s v) (by simp)).trans hs
  · intro i hi
    fin_cases i <;> first | contradiction | simpa [table] using root3 | simpa [table] using c1 | simpa [table] using c2
  · intro i hi
    fin_cases i <;> first | contradiction | simpa [table] using z0 | simpa [table] using z1 | simpa [table] using z2
  · intro x hx
    rcases all x hx with h|h|h
    · exact ⟨1,by change (1:Fin 4)≠0; decide,by simpa [table] using h.symm⟩
    · exact ⟨2,by change (2:Fin 4)≠0; decide,by simpa [table] using h.symm⟩
    · exact ⟨3,by change (3:Fin 4)≠0; decide,by simpa [table] using h.symm⟩

end BSDFermatMovingTable

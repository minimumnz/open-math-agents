import BSDFermatSplitTable

/-! Prime generators for the local tests on the two polynomial twists. -/
namespace BSDFermatDescentTables
open BSDFermatSplitTable BSDPureCubicEvaluation BSDPureCubicField

private def entryChecks (p : ℕ) (T : Table) : Prop :=
  T.gen 0=⟨1,0,0⟩ ∧
  (∀ i, normForm (T.gen i).a (T.gen i).b (T.gen i).c=(weight p i:ℕ)) ∧
  ∀ i, i≠0 → (T.root i:ZMod p)^3=2 ∧ (T.gen i).atRoot (T.root i:ZMod p)=0

private instance (p : ℕ) (T : Table) : Decidable (entryChecks p T) := by unfold entryChecks; infer_instance

private theorem finish {p : ℕ} {T : Table} (e : entryChecks p T)
    (all : ∀ x : ZMod p, x^3=2 → ∃ i, i≠0 ∧ (T.root i:ZMod p)=x) : Accurate p T :=
  ⟨e.1,e.2.1,fun i h ↦ (e.2.2 i h).1,fun i h ↦ (e.2.2 i h).2,all⟩

private def triple (r₁ r₂ r₃ : ℕ) (g₁ g₂ g₃ : Coeff) : Table :=
  ⟨3,![0,r₁,r₂,r₃],![⟨1,0,0⟩,g₁,g₂,g₃]⟩

private theorem split {p : ℕ} [Fact p.Prime] (r₁ r₂ r₃ : ℕ) (g₁ g₂ g₃ : Coeff)
    (entries : entryChecks p (triple r₁ r₂ r₃ g₁ g₂ g₃))
    (sum : ((r₁:ZMod p)+r₂+r₃)=0) (mid : ((r₁:ZMod p)*r₂+r₁*r₃+r₂*r₃)=0)
    (prod : ((r₁:ZMod p)*r₂*r₃)=2) : Accurate p (triple r₁ r₂ r₃ g₁ g₂ g₃) := by
  apply finish entries; intro x hx
  rcases three_roots _ _ _ sum mid prod hx with h|h|h
  · exact ⟨1,by change (1:Fin 4)≠0; decide,h.symm⟩
  · exact ⟨2,by change (2:Fin 4)≠0; decide,h.symm⟩
  · exact ⟨3,by change (3:Fin 4)≠0; decide,h.symm⟩

def at5 : Table := ⟨1,![0,3],![⟨1,0,0⟩,⟨1,0,1⟩]⟩

theorem accurate5 : Accurate 5 at5 := finish (by decide +kernel) (by decide +kernel)

def at31 : Table := triple 7 4 20 ⟨-1,2,1⟩ ⟨-1,0,2⟩ ⟨3,0,1⟩

theorem accurate31 : Accurate 31 at31 := by
  let : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact split _ _ _ _ _ _ (by decide +kernel) (by decide) (by decide) (by decide)

def at89 : Table := ⟨1,![0,16],![⟨1,0,0⟩,⟨1,2,3⟩]⟩

theorem accurate89 : Accurate 89 at89 := finish (by decide +kernel) (by decide +kernel)

def at307 : Table := triple 52 292 270 ⟨7,1,1⟩ ⟨-1,4,3⟩ ⟨-5,3,3⟩

theorem accurate307 : Accurate 307 at307 := by
  let : Fact (Nat.Prime 307) := ⟨by norm_num⟩
  exact split _ _ _ _ _ _ (by decide +kernel) (by decide) (by decide) (by decide)

def at457 : Table := triple 34 14 409 ⟨7,-1,2⟩ ⟨-5,5,2⟩ ⟨1,2,5⟩

theorem accurate457 : Accurate 457 at457 := by
  let : Fact (Nat.Prime 457) := ⟨by norm_num⟩
  exact split _ _ _ _ _ _ (by decide +kernel) (by decide) (by decide) (by decide)

def at340939 : Table := triple 152933 284874 244071 ⟨13,-15,42⟩ ⟨-37,10,42⟩ ⟨31,19,49⟩

theorem accurate340939 : Accurate 340939 at340939 := by
  let : Fact (Nat.Prime 340939) := ⟨by norm_num⟩
  exact split _ _ _ _ _ _ (by decide +kernel) (by decide) (by decide) (by decide)

end BSDFermatDescentTables

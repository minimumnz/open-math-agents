import LatticeMoments
import GraphParity
import MeshAssembly

/-! # Connecting the Gaussian variational certificate to the random graph theorem -/

namespace FriendlyGraph
open FriendlyGaussian Green91 MeasureTheory Real Set Filter
open scoped Topology

/-- With the numerical mesh certified, the remaining graph-theoretic inputs are
the lattice first/second-moment estimates and invariant-family doubling. -/
theorem all_friendly_from_paper_estimates (mesh : CheckedRange (1/1000) (49/100))
    (estimates : ∀ c : ℝ, firstPeak c=0 → latticeEstimates c (10^(-25:ℤ)))
    (grow : expansionInput) : type_of% @Green91.green_91.variants.all_friendly := by
  obtain ⟨c,root,unique,var⟩ := conclusion_of_checked_range mesh
  obtain ⟨c',bracket,other,_⟩ := certified_critical_parameter
  have ident := unique c' other
  subst c'
  have width : (10:ℝ)^(-25:ℤ)<c := by
    apply lt_trans _ bracket.1; norm_num
  have mom := moments_from_lattice root (by positivity) width var (estimates c root)
  apply all_friendly_of_even_two
  have h := even_mass_two mom grow
  rw [← ENNReal.tendsto_toReal_iff (fun k => (show prob (2*k) _ ≠ ⊤ from measure_ne_top _ _)) ENNReal.one_ne_top]
  simpa only [graphMass,Set.mem_ofPred_eq,ENNReal.toReal_one] using h

#print axioms all_friendly_from_paper_estimates
end FriendlyGraph

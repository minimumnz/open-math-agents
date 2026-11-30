import CheckedAssumption
import ProposedRate

/-! # The certified Gaussian rate and the three remaining graph estimates -/

namespace FriendlyGraph
open OMA.R_Green91_green_91_variants_all_friendly_R2

theorem checked_first_step : H1 :=
  proposed_rate FriendlyGaussian.checked_numerical_rate

theorem all_friendly_from_graph_inputs (first : H2) (second : H3) (growth : H4) :
    type_of% @Green91.green_91.variants.all_friendly :=
  main checked_first_step first second growth

#print axioms checked_first_step
#print axioms all_friendly_from_graph_inputs
end FriendlyGraph

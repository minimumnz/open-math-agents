import NumericalRate
import OMAReductions.R_Green91_green_91_variants_all_friendly_R2

/-! # Identifying the first proposed reduction step with the certified rate -/

theorem FriendlyGraph.proposed_rate (h : FriendlyGraph.numericalRate) :
    OMA.R_Green91_green_91_variants_all_friendly_R2.H1 := h

#print axioms FriendlyGraph.proposed_rate

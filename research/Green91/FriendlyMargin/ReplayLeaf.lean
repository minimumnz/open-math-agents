import MeshLeafCheck

namespace FriendlyGaussian.Box
open Real

def eligible (b z : ℚ) : Prop :=
  0 < b ∧ b ≤ 1 ∧ (1-b)/b ≤ 225 ∧ z^2/b ≤ 9 ∧ angleValid (aspectBox b) ∧
  z^2 ≤ 1 ∧ ((1-b)/b)*z^2 ≤ 9
instance (b z : ℚ) : Decidable (eligible b z) := by unfold eligible; infer_instance

def encloses (outer inner : Box) : Prop := outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi
instance (outer inner : Box) : Decidable (encloses outer inner) := by unfold encloses; infer_instance

theorem validated_witness {b z : ℚ} {p d : Box} (he : eligible b z)
    (hp : encloses p (witnessJoint b z)) (hd : encloses d (witnessDerivative b z)) :
    p.Holds (overlap b z) ∧ d.Holds (fz b z) := by
  obtain ⟨hb,h1,ha,hz,angle,hzz,haz⟩ := he
  exact ⟨(witnessJoint_sound hb h1 ha hz angle).widen hp.1 hp.2,
    (witnessDerivative_sound (div_nonneg (sub_nonneg.mpr h1) hb.le) hzz haz).widen hd.1 hd.2⟩

def leafClaim (l u v w : ℚ) : Prop :=
  2*log 2+2*binEntropy (u:ℝ)+tangentBound gammaLo u l v+
      tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w < cutoff

theorem replay {l u v w : ℚ} (pl dl pr dr : Box)
    (hl : eligible u (meshGamma+v))
    (hp : encloses pl (witnessJoint u (meshGamma+v)))
    (hd : encloses dl (witnessDerivative u (meshGamma+v)))
    (hr : eligible (1-l) (meshGamma+w))
    (hq : encloses pr (witnessJoint (1-l) (meshGamma+w)))
    (he : encloses dr (witnessDerivative (1-l) (meshGamma+w)))
    (gl : goodLog pl) (gr : goodLog pr)
    (h1 : 1 ≤ mantissa u) (h2 : mantissa u ≤ 2)
    (h3 : 1 ≤ mantissa (1-u)) (h4 : mantissa (1-u) ≤ 2)
    (check : (leafBox u (tangentBox l v pl dl) (tangentBox (1-u) w pr dr)).hi < -3/10^7) :
    leafClaim l u v w := by
  obtain ⟨P,D⟩ := validated_witness hl hp hd
  obtain ⟨Q,E⟩ := validated_witness hr hq he
  exact check_leaf P D Q E gl gr h1 h2 h3 h4 check

#print axioms replay
end FriendlyGaussian.Box

import LogTwo

namespace FriendlyGaussian.Box

def logTwoBox : Box :=
  ⟨6931471805599453094172321214581765680 / 10^37,
   6931471805599453094172321214581765681 / 10^37⟩

/-- The difference of bit lengths gives one of two possible exponents. -/
def logExponent (q : ℚ) : ℤ :=
  let k : ℤ := (q.num.natAbs.log2 : ℤ) - q.den.log2
  if q < (2:ℚ)^k then k-1 else k

def mantissa (q : ℚ) := q/(2:ℚ)^logExponent q

def logEndpoint (q : ℚ) : Box :=
  ((point (mantissa q)).normalizedLog.add ((point (logExponent q)).mul logTwoBox)).rounded

theorem logEndpoint_sound {q : ℚ} (h1 : 1≤ mantissa q) (h2 : mantissa q≤2) :
    (logEndpoint q).Holds (Real.log (q:ℝ)) := by
  have h := normalizedLog_sound (holds_point (mantissa q)) (zero_le_one.trans h1)
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  have t := (h.add ((holds_point (logExponent q)).mul log_two_enclosure)).rounded
  have id : (q:ℝ) = (mantissa q : ℝ)*(2:ℝ)^logExponent q := by
    unfold mantissa; push_cast; field_simp
  have pos : 0 < (mantissa q : ℝ) := by exact_mod_cast zero_lt_one.trans_le h1
  change (logEndpoint q).Holds _ at t
  rw [id, Real.log_mul pos.ne' (by positivity), Real.log_zpow]
  simpa only [Rat.cast_intCast] using t

def logRange (a : Box) : Box := ⟨(logEndpoint a.lo).lo,(logEndpoint a.hi).hi⟩

theorem logRange_sound {a : Box} {x : ℝ} (h : a.Holds x) (pos : 0<a.lo)
    (l1 : 1≤ mantissa a.lo) (l2 : mantissa a.lo≤2)
    (h1 : 1≤ mantissa a.hi) (h2 : mantissa a.hi≤2) : a.logRange.Holds (Real.log x) := by
  have hp : 0<(a.lo:ℝ) := by exact_mod_cast pos
  exact ⟨(logEndpoint_sound l1 l2).1.trans (Real.log_le_log hp h.1),
    (Real.log_le_log (hp.trans_le h.1) h.2).trans (logEndpoint_sound h1 h2).2⟩

#print axioms logRange_sound
end FriendlyGaussian.Box

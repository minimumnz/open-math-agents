import OuterLeaf

namespace FriendlyGaussian.Box
open Real

def meshGamma : ℚ := 2484195/10^7

theorem check_leaf {l u v w : ℚ} {pl dl pr dr : Box}
    (plH : pl.Holds (overlap u ((meshGamma+v:ℚ):ℝ)))
    (dlH : dl.Holds (fz u ((meshGamma+v:ℚ):ℝ)))
    (prH : pr.Holds (overlap ((1-l:ℚ):ℝ) ((meshGamma+w:ℚ):ℝ)))
    (drH : dr.Holds (fz ((1-l:ℚ):ℝ) ((meshGamma+w:ℚ):ℝ)))
    (gl : goodLog pl) (gr : goodLog pr)
    (h1 : 1 ≤ mantissa u) (h2 : mantissa u ≤ 2)
    (h3 : 1 ≤ mantissa (1-u)) (h4 : mantissa (1-u) ≤ 2)
    (check : (leafBox u (tangentBox l v pl dl) (tangentBox (1-u) w pr dr)).hi < -3/10^7) :
    2*log 2+2*binEntropy (u:ℝ)+tangentBound gammaLo u l v+
      tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w < cutoff := by
  have g : (meshGamma:ℝ)=gammaLo := by norm_num [meshGamma,gammaLo]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_one,g] at plH dlH prH drH
  have left := tangentBox_sound (w := l) plH dlH gl
  have right := tangentBox_sound (w := 1-u) prH drH gr
  rw [Rat.cast_sub,Rat.cast_one] at right
  apply (leafBox_sound left right h1 h2 h3 h4).2.trans_lt
  have c := (Rat.cast_lt (K := ℝ)).mpr check
  norm_num only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] at c
  convert c using 1 <;> norm_num [cutoff]

#print axioms check_leaf
end FriendlyGaussian.Box

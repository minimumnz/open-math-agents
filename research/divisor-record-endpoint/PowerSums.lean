import Mathlib

namespace DivisorEndpoint
private theorem shifted_pos (z : ℝ) (hz : 1 < z) :
    z^16 + z^13 + z^5 < z^18 + 2*z^8 := by
  obtain ⟨t, ht, rfl⟩ := exists_pos_add_of_lt' hz
  have he : (1+t)^18 + 2*(1+t)^8 - ((1+t)^16+(1+t)^13+(1+t)^5) =
    t^2 + 72*t^3 + 660*t^4 + 3024*t^5 + 8896*t^6 + 18684*t^7 +
    29603*t^8 + 36465*t^9 + 35464*t^10 + 27378*t^11 + 16731*t^12 +
    8007*t^13 + 2940*t^14 + 800*t^15 + 152*t^16 + 18*t^17 + t^18 := by ring
  have hp : 0 < (1+t)^18 + 2*(1+t)^8 - ((1+t)^16+(1+t)^13+(1+t)^5) := by
    rw [he]
    positivity
  linarith

private theorem power_mix (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (x : ℝ) :
    (a^j)^x = (a^x)^j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

theorem signature_lt (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (9:ℝ)^x + 6^x + 2^x < 12^x + 2*3^x := by
  let u := (2:ℝ)^x
  let v := (3:ℝ)^x
  let z := (2:ℝ)^(x/5)
  have hz : 1 < z := Real.one_lt_rpow (by norm_num) (by positivity : 0 < x/5)
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) hx
  have hu2 : u < 2 := by simpa [u] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hx1
  have huv : u ≤ v := Real.rpow_le_rpow (by norm_num) (by norm_num) hx.le
  have hzu : z^5 = u := by
    dsimp [z,u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    norm_num
  have hvz : v < z^8 := by
    have hh := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 3^5) (by norm_num : (3:ℝ)^5 < 2^8)
      (by positivity : 0 < x/5)
    rw [← Real.rpow_natCast (3:ℝ), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3),
      power_mix 2 (by norm_num)] at hh
    convert hh using 2 <;> norm_num [v,z] <;> ring
  have hs : 0 ≤ (z^8+v+u-u^2-2) := by
    nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hu2)]
  have hd := mul_nonneg (sub_nonneg.mpr hvz.le) hs
  have hpoly : (z^8)^2 + (u-u^2-2)*z^8 + u < 0 := by
    rw [← hzu]
    nlinarith only [shifted_pos z hz]
  have h9 : (9:ℝ)^x = v^2 := by
    rw [show (9:ℝ)=3^2 by norm_num, power_mix 3 (by norm_num)]
  have h6 : (6:ℝ)^x = u*v := by
    rw [show (6:ℝ)=2*3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h12 : (12:ℝ)^x = u^2*v := by
    have h4 := power_mix 2 (by norm_num) 2 x
    rw [show (12:ℝ)=2^2*3 by norm_num, Real.mul_rpow (by positivity) (by norm_num), h4]
  change (9:ℝ)^x + 6^x + u < 12^x + 2*v
  rw [h9,h6,h12]
  nlinarith only [hd,hpoly]

end DivisorEndpoint

import BSDCertificateDivisibility

/-! At an odd denominator the imaginary coordinate is even. Halving it on
the odd-denominator rationals preserves the odd Hecke relations. -/
namespace BSDImaginaryDivisibility
open BSDTwistDivisibility BSDCertificateDivisibility BSDJacobiPeriods BSDCuspEvaluator
open BSDCuspAction BSDPeriodMatrices BSDPeriodResidues BSDFivePairQuadrant

/-- Both coordinates modulo four are independent of the primitive numerator. -/
theorem ordinary_period {a n : ℤ} (hn : 0<n) (ho : Odd n) (hc : IsCoprime a n) :
    let t : ℤ := if n%8=3 ∨ n%8=5 then 2 else 0
    (evaluate ((a:ℚ)/n)).re%4=(1+t)%4 ∧ (evaluate ((a:ℚ)/n)).im%4=t := by
  have H : IsCoprime (32*a) n :=
    (show IsCoprime 32 n by simpa using (Int.isCoprime_two_left.mpr ho).pow_left (m:=5)).mul_left hc
  obtain ⟨b,k,hk⟩ := H
  let m : Mat := ⟨k,4*a,-4*b,n⟩
  obtain ⟨w,hw⟩ := exists_word m (by dsimp [m,det]; linear_combination hk)
  have hA := at_origin w
  rw [hw] at hA
  have hv := at_unique (BSDReflectedCusps.at_value a n hn.ne') hA
  have hb : (matrix w).b%4=0 := by rw [hw]; dsimp [m]; omega
  have hC : (matrix w).c%4=0 := by rw [hw]; dsimp [m]; omega
  rw [affine_action,regular_phase w hb hC,phase_zero] at hv
  have h := (correct _).trans hv
  have hR := congrArg Complex.re h
  have hI := congrArg Complex.im h
  simp [shift] at hR hI
  rw [← GaussianInt.intCast_re] at hR
  rw [← GaussianInt.intCast_im] at hI
  have h1 : (evaluate ((a:ℚ)/n)).re=1+(affine w).r := by exact_mod_cast hR
  have h2 : (evaluate ((a:ℚ)/n)).im=(affine w).i := by exact_mod_cast hI
  have hD : (matrix w).d=n := by rw [hw]
  obtain ⟨hr,hi⟩ := ordinary_coords w hb hC (by rw [hD]; exact Int.odd_iff.mp ho)
  rw [hD] at hr hi
  dsimp only; rw [h1,h2,← hr]; omega

theorem even_im {r : ℚ} (ho : Odd r.den) : (2:ℤ)∣component true r := by
  have hc : IsCoprime r.num (r.den:ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; exact r.reduced
  have H := (ordinary_period (a:=r.num) (n:=(r.den:ℤ)) (by exact_mod_cast r.den_pos) (by exact_mod_cast ho) hc).2
  simp only [Int.cast_natCast,Rat.num_div_den] at H
  change 2∣(evaluate r).im
  split at H <;> omega

def clean (r : ℚ) := Nat.Coprime 2 r.den
instance (r : ℚ) : Decidable (clean r) := inferInstanceAs (Decidable (Nat.Coprime 2 r.den))

theorem clean_mul {r s : ℚ} (hr : clean r) (hs : clean s) : clean (r*s) :=
  (hr.mul_right hs).of_dvd_right (Rat.mul_den_dvd r s)

private theorem clean_add {r s : ℚ} (hr : clean r) (hs : clean s) : clean (r+s) :=
  (hr.mul_right hs).of_dvd_right (Rat.add_den_dvd r s)

theorem clean_add_iff (r : ℚ) {s : ℚ} (hs : clean s) : clean (r+s) ↔ clean r := by
  refine ⟨fun h ↦ ?_,fun h ↦ clean_add h hs⟩
  simpa using clean_add h (s:=-s) (by simpa [clean] using hs)

theorem clean_nat (p : ℕ) (hp : Odd p) (r : ℚ) : clean ((p:ℚ)*r) ↔ clean r := by
  have nz : p≠0 := by have := Nat.odd_iff.mp hp; omega
  have hc : clean (p:ℚ) := by simp [clean]
  have hi : clean ((p:ℚ)⁻¹) := by
    have H := Rat.den_dvd 1 (p:ℤ)
    rw [Rat.divInt_eq_div] at H; simp only [Int.cast_one,Int.cast_natCast,one_div] at H
    exact (Nat.coprime_two_left.mpr hp).of_dvd_right (by exact_mod_cast H)
  refine ⟨fun h ↦ ?_,clean_mul hc⟩
  simpa [← mul_assoc,show (p:ℚ)≠0 by exact_mod_cast nz] using clean_mul hi h

theorem clean_pt (p : Prime) (hp : p.val≠2) (x : ZMod p.val) : clean (pt x) := by
  have H := Rat.den_dvd (x.val:ℤ) (p.val:ℤ)
  rw [Rat.divInt_eq_div] at H; simp only [Int.cast_natCast] at H
  exact (Nat.coprime_two_left.mpr (p.property.odd_of_ne_two hp)).of_dvd_right (by exact_mod_cast H)

def halfIm (r : ℚ) : ℤ := if clean r then component true r/2 else 0

theorem twice_half {r : ℚ} (h : clean r) : 2*halfIm r=component true r := by
  have H := even_im (Nat.coprime_two_left.mp h)
  rw [halfIm,if_pos h]; omega

theorem half_periodic : Periodic halfIm := by
  intro r k
  have H : clean (r+(k:ℚ)) ↔ clean r := by simp [clean]
  by_cases h : clean r
  · simp only [halfIm,if_pos h,if_pos (H.mpr h),component_periodic true r k]
  · simp only [halfIm,if_neg h,if_neg (mt H.mp h)]

theorem half_hecke (p : Prime) (hodd : p.val≠2) : EvenHecke p halfIm := by
  obtain ⟨a,ha⟩ := component_hecke true p hodd
  refine ⟨a,?_⟩; ext r
  change (∑ x : ZMod p.val, 1*halfIm (r+pt x))=(2*a)*halfIm ((p.val:ℚ)*r)-halfIm (((p.val^2:ℕ):ℚ)*r)
  have ho := p.property.odd_of_ne_two hodd
  by_cases h : clean r
  · have hx (x : ZMod p.val) := twice_half ((clean_add_iff r (clean_pt p hodd x)).mpr h)
    have h₁ := twice_half ((clean_nat p.val ho r).mpr h)
    have h₂ := twice_half ((clean_nat (p.val^2) (ho.pow) r).mpr h)
    have he := congrFun ha r
    change (∑ x : ZMod p.val, 1*component true (r+pt x))=(2*a)*component true ((p.val:ℚ)*r)-component true (((p.val^2:ℕ):ℚ)*r) at he
    simp only [one_mul,← hx,← Finset.mul_sum,← h₁,← h₂] at he
    simp only [one_mul]; linarith
  · have hx (x : ZMod p.val) := mt (clean_add_iff r (clean_pt p hodd x)).mp h
    simp only [halfIm,if_neg (mt (clean_nat p.val ho r).mp h),if_neg (mt (clean_nat (p.val^2) ho.pow r).mp h),
      if_neg (hx _),mul_zero,Finset.sum_const_zero,sub_zero]

private theorem iter_half (ps : List Prime) (ho : ∀ p ∈ ps, p.val≠2) (r : ℚ) (h : clean r) :
    iter ps (component true) r=2*iter ps halfIm r := by
  induction ps generalizing r with
  | nil => exact (twice_half h).symm
  | cons p ps ih =>
    change (∑ x : ZMod p.val, χ p.val x*iter ps (component true) (r+pt x))=2*∑ x : ZMod p.val, χ p.val x*iter ps halfIm (r+pt x)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    rw [ih (fun q hq ↦ ho q (List.mem_cons_of_mem _ hq)) _ (clean_add h (clean_pt p (ho p (by simp)) x))]
    ring

theorem imaginary_dvd {n : ℕ} (hs : Squarefree n) (ho : Odd n) :
    (2:ℤ)^(n.primeFactorsList.length+1) ∣ integerSum true n 0 := by
  let ps := primes n
  have hd := primes_nodup hs
  have hodd := primes_odd ho
  have h := iter_dvd ps hd halfIm half_periodic (fun p hp ↦ half_hecke p (hodd p hp))
    (atEighth 0) (fun p hp ↦ eighth_stable 0 p (hodd p hp))
  change (2:ℤ)^ps.length∣iter ps halfIm ((0:ℤ)/8:ℚ) at h
  norm_num only [Int.cast_zero,zero_div] at h
  obtain ⟨u,hu⟩ := h
  have H := iter_half ps hodd 0 (by simp [clean])
  rw [hu,primes_length,iter_eq,primes_map] at H
  have prod := Nat.prod_primeFactorsList hs.ne_zero
  have F := flatten n.primeFactorsList (fun _ ↦ Nat.prime_of_mem_primeFactorsList) (by rwa [prod]) 0
  rw [prod] at F
  refine ⟨twistSign n.primeFactorsList*u,?_⟩
  rw [← coord_sum,F,show ∀ (t : ℤ) (z : GaussianInt), coord true ((t:GaussianInt)*z)=t*coord true z by
    intro t z; simp [coord],H,pow_succ]; ring

theorem certificate_three {N : ℕ} (hs : Squarefree N) (h : N%8=3) :
    (2:ℤ)^(N.primeFactorsList.length+1) ∣ integerCertificate N := by
  simpa [integerCertificate,h,show N%2≠0 by omega,show N%4=3 by omega] using imaginary_dvd hs (Nat.odd_iff.mpr (by omega))

end BSDImaginaryDivisibility

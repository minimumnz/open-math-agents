import BSDCentralCertificate
import BSDLogSplineCertificate

/-! An integer Horner enclosure for a damped central sum. Its initial state
bounds the entire infinite tail. All subsequent divisions round down. -/
namespace BSDFixedHorner

def run (P l u : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => -(3*(P:ℤ)^2)/(l:ℤ)
  | j+1 =>
    let z := run P l u a (n+1) j
    let delta : ℤ := if 0≤z then u else l
    z+(-delta*z)/(P:ℤ)+((P:ℤ)*a n)/(n:ℤ)

theorem congr {P l u n j : ℕ} {a b : ℕ → ℤ} (h : ∀ i, n ≤ i → i<n+j → a i=b i) :
    run P l u a n j=run P l u b n j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [run,run,ih (n:=n+1) (fun i lo hi ↦ h i (by omega) (by omega)),h n le_rfl (by omega)]

private theorem div_le (a b : ℤ) (hb : 0<b) : ((a/b:ℤ):ℚ) ≤ (a:ℚ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem compare {P l u : ℕ} (hl : 0<l) (hlu : l≤u) (hu : u≤P)
    (a : ℕ → ℤ) (n j : ℕ) (hn : 0<n) :
    run P l u a n j ≤ BSDCentralCertificate.lowerHorner a P (1-(u:ℚ)/P) (1-(l:ℚ)/P) n j := by
  have pp : (0:ℚ)<P := by exact_mod_cast (show 0<P by omega)
  have lp : (0:ℚ)<l := by exact_mod_cast hl
  have lo : 0≤1-(u:ℚ)/P := sub_nonneg.mpr ((div_le_one pp).mpr (by exact_mod_cast hu))
  have norm : 1-(u:ℚ)/P≤1-(l:ℚ)/P := by gcongr
  induction j generalizing n with
  | zero =>
    simp only [run,BSDCentralCertificate.lowerHorner]
    apply Int.le_floor.mpr
    apply (div_le _ _ (by exact_mod_cast hl)).trans
    push_cast; apply le_of_eq; field_simp [lp.ne',pp.ne']; ring
  | succ j ih =>
    let z := run P l u a (n+1) j
    let old := BSDCentralCertificate.lowerHorner a P (1-(u:ℚ)/P) (1-(l:ℚ)/P) (n+1) j
    have zh : (z:ℚ)≤old := by exact_mod_cast ih (n+1) (by omega)
    let delta : ℤ := if 0≤z then u else l
    have left := div_le (-delta*z) (P:ℤ) (by exact_mod_cast (show 0<P by omega))
    have right := div_le ((P:ℤ)*a n) (n:ℤ) (by exact_mod_cast hn)
    have cut : (z:ℚ)+(-delta*z:ℤ)/P ≤ min ((1-(u:ℚ)/P)*old) ((1-(l:ℚ)/P)*old) := by
      apply le_trans _ (min_le_min (mul_le_mul_of_nonneg_left zh lo) (mul_le_mul_of_nonneg_left zh (lo.trans norm)))
      by_cases pos : 0≤z
      · rw [show delta=(u:ℤ) from if_pos pos,min_eq_left (mul_le_mul_of_nonneg_right norm (by exact_mod_cast pos))]
        push_cast; ring_nf; exact le_rfl
      · rw [show delta=(l:ℤ) from if_neg pos,min_eq_right (mul_le_mul_of_nonpos_right norm (by exact_mod_cast le_of_not_ge pos))]
        push_cast; ring_nf; exact le_rfl
    apply Int.le_floor.mpr
    change ((z+(-delta*z)/(P:ℤ)+((P:ℤ)*a n)/(n:ℤ):ℤ):ℚ) ≤ _
    push_cast only [Int.cast_add]
    change _ ≤ (P:ℚ)*a n/n + min ((1-(u:ℚ)/P)*old) ((1-(l:ℚ)/P)*old)
    push_cast at left right cut
    linarith

theorem lower {P l u : ℕ} (hl : 0<l) (hlu : l≤u) (hu : u≤P) (a : ℕ → ℤ)
    (ha : ∀ n, |a n|≤3*(n:ℤ)) (n j : ℕ) (hn : 0<n) {x : ℝ}
    (xl : 1-(u:ℝ)/P≤x) (xu : x≤1-(l:ℝ)/P) :
    (run P l u a n j:ℝ) ≤ P*∑' i : ℕ, ((a (n+i):ℝ)/(n+i:ℕ))*x^i := by
  have p : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have l' : (0:ℝ)<l := by exact_mod_cast hl
  have x0 := (sub_nonneg.mpr ((div_le_one p).mpr (show (u:ℝ)≤P by exact_mod_cast hu))).trans xl
  exact (show (run P l u a n j:ℝ) ≤ _ by exact_mod_cast compare hl hlu hu a n j hn).trans
    (BSDCentralCertificate.lowerHorner_sound ha P (1-(u:ℚ)/P) (1-(l:ℚ)/P) x0
      (by simpa using xl) (by simpa using xu) (by push_cast; linarith [div_pos l' p]) n j)

end BSDFixedHorner

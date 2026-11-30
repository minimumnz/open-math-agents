import BSDFermatSymbolParity

/-! A finite-field criterion for nonvanishing on squarefree Fermat twists. -/
namespace BSDFermatNoncubePrimes
open BSDFermatSymbolParity BSDFermatCuspHecke BSDMordellScaling
open BSDMordellPrior BSDMordellPrior.OMAJ0 WeierstrassCurve WeierstrassCurve.Affine

/-- At a good odd prime the base trace is odd precisely when 2 has no cube root. -/
theorem trace_odd_iff {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    Odd (traceAt p) ↔ ∀ x : ZMod p, x^3≠2 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have hd := good_prime hp h5
  have hred : ((leadE_Wb 16).map (Int.castRingHom (ZMod p))).IsElliptic := by
    rw [isElliptic_iff,map_Δ,isUnit_iff_ne_zero]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hd
  have hE : (curve (16:ZMod p)).IsElliptic := by
    change ((curve (16:ℤ)).map (Int.castRingHom (ZMod p))).IsElliptic at hred
    simpa [map_curve] using hred
  have := elliptic (b:=(16:ℚ)) (by norm_num)
  have H := (OMAAE.bridge (curve (16:ℚ)) (leadE_Wb 16) 1 (by rw [one_smul]; rfl) p hp hd).1
  change traceAt p = (p:ℤ)+1-(Nat.card ((curve (16:ℤ)).map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ) at H
  simp only [map_curve,Int.coe_castRingHom,Int.cast_ofNat] at H
  let G := (curve (16:ZMod p)).toAffine.Point
  have ht : Odd (traceAt p) ↔ ¬ 2∣Nat.card G := by
    have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨a,ha⟩ := hodd
    change traceAt p=(p:ℤ)+1-(Nat.card G:ℤ) at H
    rw [Int.odd_iff]; omega
  rw [ht]
  constructor
  · intro h x hx
    have eq : (curve (16:ZMod p)).toAffine.Equation (-2*x) 0 := equation.mpr (by linear_combination 8*hx)
    let P : G := Point.mk eq
    have hn : P≠0 := by
      change Point.some (-2*x) 0 _ ≠ Point.zero
      intro e; cases e
    have inv : -P=P := by
      change Point.neg (Point.mk eq)=Point.mk eq
      simp [Point.mk,Point.neg,curve]
    have horder : addOrderOf P=2 := addOrderOf_eq_prime (p:=2) (by rw [two_nsmul,←neg_eq_iff_add_eq_zero]; exact inv) hn
    exact h (horder ▸ addOrderOf_dvd_natCard P)
  · intro h hdvd
    obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card' (G:=G) 2 hdvd
    have hn : -P=P := by
      have hO := addOrderOf_nsmul_eq_zero P
      rw [hP,two_nsmul] at hO
      exact neg_eq_iff_add_eq_zero.mpr hO
    cases P with
    | zero =>
      change addOrderOf (0:(curve (16:ZMod p)).toAffine.Point)=2 at hP
      simp at hP
    | some x y hy =>
      have eq := equation.mp hy.1
      have hyy : -y=y := by
        change Point.neg (.some x y hy)=Point.some x y hy at hn
        simp only [Point.neg, Point.some.injEq] at hn
        simpa [curve] using hn.2
      have hy0 : y=0 := (mul_eq_zero.mp (show (2:ZMod p)*y=0 by linear_combination -hyy)).resolve_left h2
      apply h (x/(-2))
      rw [hy0,zero_pow (by decide : 2≠0)] at eq
      field_simp [h2]; linear_combination eq

theorem order_zero {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : BSDFermatTwistCoefficients.Away D.natAbs)
    (h : ∀ p∈D.natAbs.primeFactorsList, ∀ x : ZMod p, x^3≠2) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (BSDFermatTwistParity.E D) L) : meromorphicOrderAt L 1=0 := by
  apply order_zero_of_odd_traces hD hs ha _ hL
  intro p he
  have hp := Nat.prime_of_mem_primeFactorsList he
  exact (trace_odd_iff hp (ha p hp (Nat.dvd_of_mem_primeFactorsList he))).mpr (h p he)

/-- The seven local tests avoid enumerating more than nineteen billion cusps. -/
theorem order_seven_primes {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (BSDFermatTwistParity.E (-19086408523)) L) :
    meromorphicOrderAt L 1=0 := by
  let d := (-19086408523:ℤ).natAbs
  have hd : d≠0 := by decide
  have factors : d.primeFactorsList=[7,13,19,37,61,67,73] := by decide +kernel
  have hs : Squarefree d := (Nat.squarefree_iff_nodup_primeFactorsList hd).mpr (by rw [factors]; decide)
  have mem (p : ℕ) (hp : p∈d.primeFactorsList) : p=7 ∨ p=13 ∨ p=19 ∨ p=37 ∨ p=61 ∨ p=67 ∨ p=73 := by
    simpa [factors] using hp
  apply order_zero (D:=-19086408523) (by decide) hs _ _ hL
  · intro p hp hf; have h := mem p ((Nat.mem_primeFactorsList_iff_dvd hd hp).mpr hf); omega
  · intro p hp
    rcases mem p hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end BSDFermatNoncubePrimes

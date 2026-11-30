import BSDCentralReductionCertificate
import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1

/-! The Euler factors in the Coates–Wiles reduction use counts of affine
points. They give the Hasse–Weil L-series of every squarefree congruent
number curve on the half-plane of absolute convergence. -/
namespace BSDTunnellEuler
open WeierstrassCurve BSDRankSampling
open OMA.R_CongruentNumber_Tunnell_even_R1

def trace (n : ℕ) (p : Nat.Primes) : ℤ :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
    xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card

noncomputable def factor (n : ℕ) (s : ℝ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ 2*n then 1 else
    let T := (p.val : ℂ)^(-(s:ℂ))
    (1 - (trace n p : ℂ)*T+(p.val:ℂ)*T^2)⁻¹

private theorem bad {n : ℕ} (hs : Squarefree n) (p : Nat.Primes) (hp : p.val ∣ 2*n) (j : ℕ) :
    (congruentCurve n).LFunction (p.val^(j+1))=0 := by
  have hsq := Int.squarefree_natCast.mpr hs
  by_cases he : p.val=2
  · rw [he]
    apply OMACM8.cm8P2b_LFunction_two_pow
    intro h
    rw [dvd_neg] at h
    have hd : (4:ℤ)^2 ∣ (n:ℤ)^2 := by norm_num; exact h
    have hh := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
    exact (by decide : ¬ IsUnit (2:ℤ)) (hsq 2 (by norm_num; exact hh))
  · have hnot : ¬p.val ∣ 2 := fun h ↦ he ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left p.property.ne_one)
    have hpn := (p.property.dvd_mul.mp hp).resolve_left hnot
    have hd : (p.val:ℤ) ∣ (n:ℤ) := by exact_mod_cast hpn
    apply OMATW.LFunction_prime_pow_of_additive _ _ p.property he (dvd_neg.mpr (dvd_pow hd two_ne_zero))
    simpa only [one_mul] using OMATW.tw4A2_not_pow_four_dvd (D:=1) (by decide) hsq p.property he

private theorem good {n : ℕ} (hs : Squarefree n) (p : Nat.Primes) (hp : ¬p.val ∣ 2*n) :
    (congruentCurve n).LFunction p.val=trace n p ∧
    ∀ j : ℕ, (congruentCurve n).LFunction (p.val^(j+2))=
      (congruentCurve n).LFunction p.val*(congruentCurve n).LFunction (p.val^(j+1))-
      (p.val:ℤ)*(congruentCurve n).LFunction (p.val^j) := by
  have : NeZero n := ⟨hs.ne_zero⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  have he : p.val ≠ 2 := fun e ↦ hp (e ▸ dvd_mul_right 2 n)
  have hn : ¬p.val ∣ n := fun h ↦ hp (dvd_mul_of_dvd_right h 2)
  have hz : ¬(p.val:ℤ) ∣ (n:ℤ) := by exact_mod_cast hn
  let W : WeierstrassCurve ℤ := ⟨0,0,0,-(n:ℤ)^2,0⟩
  have hmap : (1 : VariableChange ℚ) • congruentCurve n=W.map (Int.castRingHom ℚ) := by
    rw [one_smul]; rfl
  have hdisc : ¬(p.val:ℤ) ∣ W.Δ := by
    simpa only [W,one_mul] using OMATW.tw4A2_not_dvd_Δ (D:=1) (by decide) p.property he hz
  have hb := OMAAE.bridge _ W 1 hmap p.val p.property hdisc
  refine ⟨hb.1.trans ?_,hb.2⟩
  have h2 : (2:ZMod p.val)≠0 := by
    change ((2:ℕ):ZMod p.val) ≠ 0
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun hd ↦ he (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left p.property.ne_one))
  have hn0 : (n:ZMod p.val)≠0 := (ZMod.natCast_eq_zero_iff n _).not.mpr hn
  have := TunnellCoates.E_elliptic h2 hn0
  have hc := TunnellCoates.card_points (n:ZMod p.val)
  have hW : W.map (Int.castRingHom (ZMod p.val)) =
      (⟨0,0,0,-(n:ZMod p.val)^2,0⟩ : WeierstrassCurve _) := by ext <;> simp [W]
  rw [hW,hc]
  unfold trace
  push_cast; ring

theorem hasProd {n : ℕ} (hsq : Squarefree n) (s : ℝ) (hs : 2<s) :
    HasProd (factor n s) ((congruentCurve n).LSeries (s:ℂ)) := by
  let E := congruentCurve n
  let c (m : ℕ) : ℂ := (E.LFunction m:ℤ)
  let f (m : ℕ) := c m / (m:ℂ)^(s:ℂ)
  have hm := OMAHecke.isMultiplicative_LFunction E
  have hone : f 1=1 := by simp [f,c,hm.map_one]
  have hzero : f 0=0 := by simp [f,c]
  have hmul {i j : ℕ} (h : i.Coprime j) : f (i*j)=f i*f j := by
    simp [f,c,hm.map_mul_of_coprime h,Complex.natCast_mul_natCast_cpow,div_mul_div_comm]
  have H := BSDResearch.LSeriesSummable_of_three_halves_lt_re E (s:=(s:ℂ)) (by change 3/2<s; linarith)
  have hc0 : c 0=0 := by simp [c]
  have heq : LSeries.term c (s:ℂ) = f := by
    funext m; rw [LSeries.term_def₀ hc0,Complex.cpow_neg]; rfl
  have hsum : HasSum f (E.LSeries (s:ℂ)) := by
    rw [← heq]; exact H.hasSum
  have hprod := EulerProduct.eulerProduct_hasProd hone (fun h ↦ hmul h) hsum.summable.norm hzero
  have hloc (p : Nat.Primes) : (∑' k : ℕ, f (p.val^k)) = factor n s p := by
    let T := (p.val:ℂ)^(-(s:ℂ))
    let v (k : ℕ) := c (p.val^k)*T^k
    have hw (k : ℕ) : f (p.val^k)=v k := weight_prime_power p s k _
    simp_rw [hw]
    have h0 : v 0=1 := by simp [v,c,hm.map_one]
    unfold factor
    split_ifs with hp
    · have hvan (k : ℕ) (hk : k≠0) : v k=0 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp [v,c,E,bad hsq p hp j]
      simpa only [h0] using (hasSum_single (0:ℕ) hvan).tsum_eq
    · have hg := good hsq p hp
      have h := hsum.summable.comp_injective (Nat.pow_right_injective p.property.one_lt)
      change Summable (fun k : ℕ ↦ f (p.val^k)) at h
      have hsumv : Summable v := by simpa only [hw] using h
      apply (tsum_of_euler_recurrence v ((trace n p:ℂ)*T) ((p.val:ℂ)*T^2) hsumv h0 ?_ ?_).tsum_eq
      · simp [v,c,E,hg.1]
      · intro k
        dsimp only [v,c,E]
        rw [hg.2 k,hg.1,pow_add T k 2,pow_add T k 1,pow_one]
        push_cast; ring
  simpa only [hloc,hsum.tsum_eq] using hprod

theorem even_triangle_of_coates (cw : OMA.R_CongruentNumber_Tunnell_even_R1.H2)
    {n : ℕ} (hs : Squarefree n) (he : Even n) (hc : CongruentNumber.congruentNumber n) :
    BSDCentralValueAlgorithm.orderZero n=false := by
  have hn4 : ¬4∣n := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  have hn2 : 2∣n := even_iff_two_dvd.mp he
  by_cases h6 : n%8=6
  · simp [BSDCentralValueAlgorithm.orderZero,h6]
  have h2 : n%8=2 := by omega
  obtain ⟨L,k,hD,hL,_⟩ := OMATW.hasseWeil_congruentNumberCurve n hs
  have H := cw n hs h2 (infinite_of_point h2 (exists_point_of_congruent n hs.ne_zero hc)) L
    ⟨fun z _ ↦ hD.analyticAt z, fun s h ↦ by rw [hL.2 s (by change 3/2<s; linarith)]; exact hasProd hs s h⟩
  cases h : BSDCentralValueAlgorithm.orderZero n with
  | false => rfl
  | true => exact ((hD.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
      ((BSDCentralValueAlgorithm.correct_order hs L hL).mp h) H).elim

end BSDTunnellEuler

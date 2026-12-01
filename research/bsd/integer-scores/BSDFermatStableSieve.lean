import BSDFermatCongruentProducts
import BSDFermatSieveExamples

/-! Stability of the Fermat two-descent bound under twisting by products of
cubic nonresidue primes subject to congruence conditions. -/
namespace BSDFermatStableSieve
open BSDFermatCongruentProducts BSDFermatResidueSieve BSDFermatSplitTable
open BSDFermatSievedRank BSDFermatSieveExamples BSDFermatDescentTables
open BSDFermatIdealKummer BSDFermatTwistParity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem mass_dvd (p : ι → ℕ) {A : ι → Table} (h : Row A) :
    mass p h ∣ ∏ t, p t := by
  apply Finset.prod_dvd_prod_of_dvd
  intro t _
  unfold weight
  split <;> simp

/-- Each local test is unchanged after multiplying D by a unit congruent to one
at every table prime, provided the product of the table primes divides D. -/
theorem rows_eq {d c : ℕ} (p : ι → ℕ) (A : ι → Table)
    (prod_dvd : (∏ t, p t) ∣ d) (hc : c ≡ 1 [MOD d]) :
    rows ((c*d : ℕ) : ℤ) p A = rows (d : ℤ) p A := by
  have hcast (t : ι) : (c : ZMod (p t)) = 1 := by
    have hd : p t ∣ d := (Finset.dvd_prod_of_mem p (Finset.mem_univ t)).trans prod_dvd
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (hc.of_dvd hd)
  ext h
  simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and, passes]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro j
  have div : (mass p h : ℤ) ∣ (d : ℤ) := by exact_mod_cast (mass_dvd p h).trans prod_dvd
  simp only [localTest, Nat.cast_mul, Int.mul_ediv_assoc _ div, Int.cast_mul, Int.cast_natCast,
    hcast, one_mul]

/-- The same finite descent table bounds ranks on arbitrarily large squarefree twists
congruent to d modulo a prescribed modulus M. The new multiplier may have arbitrarily
many prime factors, each larger than H. -/
theorem stable {d M : ℕ} (dm : d%2=1) (sf : Squarefree d) (hm : 0<M)
    (p : ι → ℕ) (A : ι → Table) [∀ t, Fact (p t).Prime]
    (inj : Function.Injective p) (p2 : ∀ t, p t ≠ 2) (prod_dvd : (∏ t, p t) ∣ d)
    (supp : Supported (d:ℤ) p) (acc : ∀ t, Accurate (p t) (A t)) (H k : ℕ) :
    ∃ c : ℕ, H<c ∧ c ≡ 1 [MOD M] ∧ k ≤ c.primeFactors.card ∧ Squarefree (c*d) ∧
      rows ((c*d : ℕ):ℤ) p A = rows (d:ℤ) p A ∧
      2^Module.finrank ℤ (E ((c*d:ℕ):ℤ)).Point ≤ (rows (d:ℤ) p A).card := by
  have dp : 0<d := sf.ne_zero.bot_lt
  obtain ⟨c, gt, cm, csf, card, cfac⟩ := product (m := 2*(M*d)) (by positivity) (max H d) k
  have cd : c ≡ 1 [MOD d] := cm.of_dvd ((dvd_mul_left d M).trans (dvd_mul_left (M*d) 2))
  have c2 := cm.of_dvd (dvd_mul_right 2 (M*d))
  change c%2=1 at c2
  have cop := Nat.coprime_of_mul_modEq_one 1 (a:=c) (by simpa using cd)
  have sq := (Nat.squarefree_mul cop).mpr ⟨csf, sf⟩
  have odd : Odd (((c*d:ℕ):ℤ)) := by
    exact_mod_cast (Nat.odd_iff.mpr c2).mul (Nat.odd_iff.mpr dm)
  have supp' : Supported ((c*d:ℕ):ℤ) p := by
    intro q hq hd root
    change q ∣ c*d at hd
    rcases hq.dvd_mul.mp hd with he | he
    · obtain ⟨x, hx⟩ := root
      exact ((cfac q (Nat.mem_primeFactors.mpr ⟨hq,he,csf.ne_zero⟩)).2.2 x hx).elim
    · exact supp q hq he root
  have div (t : ι) : (p t : ℤ) ∣ ((c*d:ℕ):ℤ) := by
    exact_mod_cast ((Finset.dvd_prod_of_mem p (Finset.mem_univ t)).trans prod_dvd).trans (dvd_mul_left d c)
  have ub := bound (D:=((c*d:ℕ):ℤ)) (p:=p) odd sq inj p2 div supp' acc
  have eq := rows_eq p A prod_dvd cd
  rw [eq] at ub
  refine ⟨c, lt_of_le_of_lt (le_max_left ..) gt,
    cm.of_dvd ((dvd_mul_right M d).trans (dvd_mul_left (M*d) 2)), card, sq, eq, ?_⟩
  have eqModel (z : ℤ) : E z = model z := by simp [E, model]
  rwa [eqModel]

/-- The four-row rank bound at d=10569109 persists for unboundedly many new
squarefree d' with d' ≡ 10569109 modulo any prescribed positive modulus. -/
theorem rank_le_two {M : ℕ} (hm : 0<M) (H k : ℕ) :
    ∃ c : ℕ, H<c ∧ c ≡ 1 [MOD M] ∧ k ≤ c.primeFactors.card ∧
      Squarefree (c*10569109) ∧ Module.finrank ℤ (E ((c*10569109:ℕ):ℤ)).Point ≤ 2 := by
  let : ∀ t, Fact (twoPrimes t).Prime := fun t ↦ ⟨by fin_cases t <;> norm_num [twoPrimes]⟩
  have support : Supported 10569109 twoPrimes := by
    intro q hq hd _
    have mem : q ∈ (10569109:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by decide⟩
    rw [show (10569109:ℕ).primeFactors={31,340939} by decide +kernel] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨c,gt,cm,hcard,sq,_,ub⟩ := stable (d:=10569109) (by decide) (by decide +kernel) hm
    twoPrimes twoTables (by decide) (by decide) (by decide +kernel) support (by
      intro t; fin_cases t
      · exact accurate31
      · exact accurate340939) H k
  change 2^Module.finrank ℤ (E ((c*10569109:ℕ):ℤ)).Point ≤ (rows 10569109 twoPrimes twoTables).card at ub
  rw [four_rows] at ub
  exact ⟨c,gt,cm,hcard,sq,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^Module.finrank ℤ (E ((c*10569109:ℕ):ℤ)).Point ≤ 2^2 from ub)⟩

end BSDFermatStableSieve

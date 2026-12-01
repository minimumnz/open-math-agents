import BSDFermatSievedRank
import BSDFermatDescentTables
import BSDFermatUnboundedTwists

/-! Rational rank bounds for the polynomial examples at parameters 5 and 11. -/
namespace BSDFermatSieveExamples
open BSDFermatSplitTable BSDFermatResidueSieve BSDFermatSievedRank BSDFermatDescentTables
open BSDFermatIdealKummer BSDFermatTwistParity BSDMordellScaling

def twoPrimes : Fin 2 → ℕ := ![31,340939]
def twoTables : Fin 2 → Table := ![at31,at340939]
def seedPrimes : Fin 5 → ℕ := ![5,31,89,307,457]
def seedTables : Fin 5 → Table := ![at5,at31,at89,at307,at457]

private theorem full_support {ι : Type} [Fintype ι] {D : ℤ} (p : ι → ℕ)
    (hne : D≠0) (h : D.natAbs.primeFactors=Finset.univ.image p) : Supported D p := by
  intro l hp hd _
  have hn : D.natAbs≠0 := by simpa using hne
  have hl := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  rw [h] at hl
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hl
  exact ⟨i,eq⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem four_rows : (rows 10569109 twoPrimes twoTables).card=4 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sixteen_rows : (rows 1935424705 seedPrimes seedTables).card=16 := by decide +kernel

theorem upper_five : Module.finrank ℤ (E 10569109).Point≤2 := by
  let : ∀ t, Fact (twoPrimes t).Prime := fun t ↦ ⟨by fin_cases t <;> norm_num [twoPrimes]⟩
  have ub := bound (D:=10569109) (p:=twoPrimes) (A:=twoTables) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (full_support _ (by decide) (by decide +kernel)) (by
      intro t; fin_cases t
      · exact accurate31
      · exact accurate340939)
  have eq : ∀ D, E D=model D := fun D ↦ by simp [E,model]
  rw [four_rows,←eq] at ub
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (show 2^Module.finrank ℤ (E 10569109).Point≤2^2 from ub)

theorem rank_five : Module.finrank ℤ (E 10569109).Point=2 := by
  apply upper_five.antisymm
  let b : ℤ := 156859272267111569156963447250000
  let := elliptic (b:=(b:ℚ)) (by norm_num [b])
  have eq := scale (b:=((16*(10569109:ℤ)^3:ℤ):ℚ)) (c:=(b:ℚ)) (u:=45) (by norm_num) (by norm_num [b])
  change 2 ≤ Module.finrank ℤ (curve ((16*(10569109:ℤ)^3:ℤ):ℚ)).toAffine.Point
  rw [eq.toIntLinearEquiv.finrank_eq]
  exact BSDMordellRankWitness.integral_rank_two (b:=b) (x:=-22448787516) (y:=12064255025819148)
    (X:=194471605600) (Y:=55853032526940500) (p:=43) (q:=43)
    (by decide +kernel) (by decide +kernel) (by norm_num [b]) (by norm_num [b]) (by decide +kernel) (by decide +kernel)

theorem seed_upper : Module.finrank ℤ (E 1935424705).Point≤4 := by
  let : ∀ t, Fact (seedPrimes t).Prime := fun t ↦ ⟨by fin_cases t <;> norm_num [seedPrimes]⟩
  have ub := bound (D:=1935424705) (p:=seedPrimes) (A:=seedTables) (by decide) BSDFermatUnboundedTwists.seed.1
    (by decide) (by decide) (by decide) (full_support _ (by decide) (by decide +kernel)) (by
      intro t; fin_cases t
      · exact accurate5
      · exact accurate31
      · exact accurate89
      · exact accurate307
      · exact accurate457)
  have eq : ∀ D, E D=model D := fun D ↦ by simp [E,model]
  rw [sixteen_rows,←eq] at ub
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (show 2^Module.finrank ℤ (E 1935424705).Point≤2^4 from ub)

end BSDFermatSieveExamples

import BSDFermatMovingPrimes
import BSDFermatMovingRank

/-! Exact rational rank on two noninitial members of the shifted Fermat pencil. -/
namespace BSDFermatMovingExamples
open BSDFermatMovingFactors BSDFermatLucas BSDFermatSplitTable BSDFermatMovingRank
open BSDFermatSievedRank BSDFermatTwistParity BSDFermatMovingPrimes

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace At767551
abbrev v := 767551
abbrev p := 262496149009598378731
abbrev q := 1343503337271408593300319176212573927258189
abbrev d := v*p*q
private instance : Fact p.Prime := ⟨cubicPrime1⟩
private instance : Fact q.Prime := ⟨sexticPrime1⟩
private instance : Fact v.Prime := ⟨parameter1⟩

def P : Table := ⟨3,![0,78570282097967063390,35221324815057890249,148704542096573425092],
  ![⟨1,0,0⟩,⟨2302653,-2302653,3453976⟩,⟨6539573,554415,1685216⟩,⟨882503,4925888,-1050419⟩]⟩
def Q : Table := BSDFermatMovingTable.table 9210605 v (1018381267951411789582760519979800391914849:ZMod q) 849832348364134157027080886592428130643258

private theorem pAcc : Accurate p P := by
  refine ⟨rfl,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro x hx
  rcases three_roots (p:=p) 78570282097967063390 35221324815057890249 148704542096573425092
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx with h|h|h
  · exact ⟨1,by decide,h.symm⟩
  · exact ⟨2,by decide,h.symm⟩
  · exact ⟨3,by decide,h.symm⟩

private theorem qAcc : Accurate q Q := by
  have h := BSDFermatMovingTable.accurate (p:=q) (s:=9210605) (v:=(v:ℤ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have zr : BSDFermatMovingFactors.root ((9210605:ZMod q)/(v:ZMod q))=1018381267951411789582760519979800391914849 := by decide +kernel
  have ze : unity ((9210605:ZMod q)/(v:ZMod q))=849832348364134157027080886592428130643258 := by decide +kernel
  change Accurate q (BSDFermatMovingTable.table 9210605 v
    (BSDFermatMovingFactors.root ((9210605:ZMod q)/(v:ZMod q))) (unity ((9210605:ZMod q)/(v:ZMod q)))) at h
  rw [zr,ze] at h
  exact h

theorem squarefree : Squarefree d := squarefree_three parameter1 cubicPrime1 sexticPrime1
  (by decide) (by decide) (by decide)

theorem four_labels : (survivingLabels (d:ℤ) (primes p q) (tables P Q)).card=4 := by decide +kernel

theorem rank : Module.finrank ℤ (E (d:ℤ)).Point=2 := by
  apply rank_two (v:=v) (u:=v) (k:=1) (p:=p) (q:=q) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    cubicPrime1 sexticPrime1 (by decide) (by decide +kernel) squarefree _ P Q pAcc qAcc four_labels.le
  intro l hl hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl parameter1).mp hd
  exact noncube (k:=255850) (by decide) (by decide +kernel)

theorem weakBSD_iff : WeierstrassCurve.Affine.NumberField.WeakBSD (E (d:ℤ)) ↔
    BSDFermatCentralTest.score d=0 ∧ BSDFermatSecondOrderTest.second d≠0 :=
  analytic_target (by decide) squarefree rank

end At767551

namespace At1137781
abbrev v := 1137781
abbrev p := 855022556272310813551
abbrev q := 14254365229248638527533069841464544447608439
abbrev d := v*p*q
private instance : Fact p.Prime := ⟨cubicPrime2⟩
private instance : Fact q.Prime := ⟨sexticPrime2⟩
private instance : Fact v.Prime := ⟨parameter2⟩

def P : Table := ⟨3,![0,133779053049099436267,92985802211251770888,628257701011959606396],
  ![⟨1,0,0⟩,⟨3413343,-3413343,5120011⟩,⟨2209265,8068271,2543296⟩,⟨7010951,-3786870,3121910⟩]⟩
def Q : Table := BSDFermatMovingTable.table 13653365 v (10211185208212603728025460728976537680152169:ZMod q) 2094229976675722170873928853671687242175504

private theorem pAcc : Accurate p P := by
  refine ⟨rfl,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro x hx
  rcases three_roots (p:=p) 133779053049099436267 92985802211251770888 628257701011959606396
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx with h|h|h
  · exact ⟨1,by decide,h.symm⟩
  · exact ⟨2,by decide,h.symm⟩
  · exact ⟨3,by decide,h.symm⟩

private theorem qAcc : Accurate q Q := by
  have h := BSDFermatMovingTable.accurate (p:=q) (s:=13653365) (v:=(v:ℤ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have zr : BSDFermatMovingFactors.root ((13653365:ZMod q)/(v:ZMod q))=10211185208212603728025460728976537680152169 := by decide +kernel
  have ze : unity ((13653365:ZMod q)/(v:ZMod q))=2094229976675722170873928853671687242175504 := by decide +kernel
  change Accurate q (BSDFermatMovingTable.table 13653365 v
    (BSDFermatMovingFactors.root ((13653365:ZMod q)/(v:ZMod q))) (unity ((13653365:ZMod q)/(v:ZMod q)))) at h
  rw [zr,ze] at h
  exact h

theorem squarefree : Squarefree d := squarefree_three parameter2 cubicPrime2 sexticPrime2
  (by decide) (by decide) (by decide)

theorem four_labels : (survivingLabels (d:ℤ) (primes p q) (tables P Q)).card=4 := by decide +kernel

theorem rank : Module.finrank ℤ (E (d:ℤ)).Point=2 := by
  apply rank_two (v:=v) (u:=v) (k:=1) (p:=p) (q:=q) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    cubicPrime2 sexticPrime2 (by decide) (by decide +kernel) squarefree _ P Q pAcc qAcc four_labels.le
  intro l hl hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl parameter2).mp hd
  exact noncube (k:=379260) (by decide) (by decide +kernel)

theorem weakBSD_iff : WeierstrassCurve.Affine.NumberField.WeakBSD (E (d:ℤ)) ↔
    BSDFermatCentralTest.score d=0 ∧ BSDFermatSecondOrderTest.second d≠0 :=
  analytic_target (by decide) squarefree rank

end At1137781

end BSDFermatMovingExamples

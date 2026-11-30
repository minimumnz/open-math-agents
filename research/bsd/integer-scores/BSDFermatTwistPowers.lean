import BSDFermatHeckeDistribution
import BSDFermatNoncubePrimes
import BSDCertificateDivisibility

/-! Each prime divisor admitting a cube root of two supplies a factor of two
in the central integral period of a squarefree Fermat twist. -/
namespace BSDFermatTwistPowers
open BSDTwistDivisibility BSDIteratedBirch BSDFermatEisensteinSymbol
open BSDFermatTwistTheta BSDFermatSymbolParity BSDFermatTwistCoefficients
open BSDFivePairQuadrant OMACM8

def hasCube (p : BSDTwistDivisibility.Prime) : Bool := decide (∃ x : ZMod p.val, x^3=2)

def count (d : ℕ) := ((BSDCertificateDivisibility.primes d).filter hasCube).length

private def realCoord : Eis →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem real_mul (a : ℤ) (z : Eis) : realCoord ((a:Eis)*z)=a*realCoord z := by
  simpa only [zsmul_eq_mul,Int.cast_id] using map_zsmul realCoord a z

private def coordinate (ps : List ℕ) (r : ℚ) := realCoord (transform cusp ps r)

private theorem iter_eq (qs : List BSDTwistDivisibility.Prime) (ps : List ℕ) (r : ℚ) :
    iter qs (coordinate ps) r = coordinate (qs.map Subtype.val ++ ps) r := by
  induction qs generalizing r with
  | nil => rfl
  | cons p qs ih =>
    change (∑ x : ZMod p.val, χ p.val x*iter qs (coordinate ps) (r+pt x))=_
    rw [List.map_cons,List.cons_append,coordinate,transform,map_sum]
    simp only [real_mul,show ∀ r, realCoord (transform cusp (List.map Subtype.val qs ++ ps) r)=
      iter qs (coordinate ps) r from fun r ↦ (ih r).symm]
    symm
    convert BSDFivePairFamily.fin_sum (fun x : ZMod p.val ↦ χ p.val x*iter qs (coordinate ps) (r+pt x)) using 1
    apply Finset.sum_congr rfl; intro x _
    simp only [weight_eq,legendreSym,Int.cast_natCast,χ,pt,ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt]

private theorem hecke (ps : List ℕ) (ho : oddPrimes ps) (p : BSDTwistDivisibility.Prime)
    (h5 : 5≤p.val) (hd : p.val.Coprime ps.prod) (h : hasCube p) : EvenHecke p (coordinate ps) := by
  obtain ⟨x,hx⟩ : ∃ x : ZMod p.val, x^3=2 := of_decide_eq_true h
  have hn : ¬Odd (traceAt p.val) := fun odd ↦ ((BSDFermatNoncubePrimes.trace_odd_iff p.property h5).mp odd x) hx
  rw [Int.odd_iff] at hn
  obtain ⟨b,hb⟩ : (2:ℤ)∣traceAt p.val := by omega
  have he : c ps.prod p.val=2*(jacobiSym p.val ps.prod*b) := by
    change jacobiSym _ _ * traceAt _=_; rw [hb]; ring
  refine ⟨jacobiSym p.val ps.prod*b,funext fun r ↦ ?_⟩
  have H := congrArg realCoord (BSDFermatHeckeDistribution.distribution ps ho p.property h5 hd r)
  rw [map_sum,map_sub,real_mul] at H
  change (∑ x : ZMod p.val, 1*coordinate ps (r+pt x))=
    2*(jacobiSym p.val ps.prod*b)*coordinate ps ((p.val:ℚ)*r)-coordinate ps (((p.val^2:ℕ):ℚ)*r)
  rw [←he,Nat.cast_pow,←BSDFivePairFamily.fin_sum]
  simpa only [one_mul,coordinate,pt,ZMod.val_natCast,Nat.mod_eq_of_lt (Fin.isLt _)] using H

private theorem iter_perm {ps qs : List BSDTwistDivisibility.Prime} (h : ps.Perm qs) (f : Functions) :
    iter ps f=iter qs f := by
  induction h with
  | nil => rfl
  | cons p _ ih => exact congrArg (quad p) ih
  | swap p q ps => exact commute _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem iter_append (ps qs : List BSDTwistDivisibility.Prime) (f : Functions) :
    iter (ps++qs) f=iter ps (iter qs f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (quad p) ih

private def atZero : Functions →ₗ[ℤ] ℤ where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_dvd {d : ℕ} (hs : Squarefree d) (ha : Away d) :
    (2:ℤ)^count d ∣ (symbol d 0).re := by
  let qs := BSDCertificateDivisibility.primes d
  let A := qs.filter hasCube
  let B := qs.filter (fun p ↦ !hasCube p)
  let ps := B.map Subtype.val
  have five (p : BSDTwistDivisibility.Prime) (hp : p∈qs) : 5≤p.val := by
    have mem := List.mem_map_of_mem (f:=Subtype.val) hp
    change p.val∈(BSDCertificateDivisibility.primes d).map Subtype.val at mem
    rw [BSDCertificateDivisibility.primes_map] at mem
    exact ha _ p.property (Nat.dvd_of_mem_primeFactorsList mem)
  have ho : oddPrimes ps := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
    have := five p (List.mem_filter.mp hp).1
    exact ⟨p.property,by omega⟩
  have period : Periodic (coordinate ps) := fun r k ↦ congrArg realCoord (BSDFermatHeckeDistribution.period ps ho r k)
  have factors (p : BSDTwistDivisibility.Prime) (hp : p∈A) : EvenHecke p (coordinate ps) := by
    obtain ⟨hm,hc⟩ := List.mem_filter.mp hp
    apply hecke ps ho p (five p hm) _ hc
    apply Nat.coprime_list_prod_right_iff.mpr
    intro n hn
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
    apply (Nat.coprime_primes p.property q.property).mpr
    intro e; have eq : p=q := Subtype.ext e
    have := (List.mem_filter.mp hq).2
    simp [←eq,hc] at this
  have hn := (BSDCertificateDivisibility.primes_nodup hs).filter hasCube
  have H := iter_dvd A hn (coordinate ps) period factors atZero (fun p _ f _ ↦ by
    change f (_*0)=f 0; rw [mul_zero])
  change (2:ℤ)^count d ∣ iter A (coordinate ps) 0 at H
  have base : coordinate ps = iter B (coordinate []) := funext fun r ↦ by
    simpa only [List.append_nil] using (iter_eq B [] r).symm
  have perm : (A++B).Perm qs := List.filter_append_perm hasCube qs
  rw [base,←iter_append,iter_perm perm,iter_eq] at H
  simp only [qs,BSDCertificateDivisibility.primes_map,List.append_nil] at H
  change (2:ℤ)^count d ∣ (transform cusp d.primeFactorsList (0:ℚ)).re at H
  exact H

end BSDFermatTwistPowers

import BSDFermatCuspHecke

/-! Parity of the central symbol is determined by untwisted Frobenius traces at the twist primes. -/
namespace BSDFermatSymbolParity
open BSDFermatCuspHecke BSDFermatSymbolDivisibility BSDFermatEisensteinSymbol BSDIteratedBirch
open BSDFermatTwistTheta BSDMordellScaling BSDFermatTwistCoefficients BSDFermatCentralTest

noncomputable abbrev traceAt (p : ℕ) := (curve (16:ℚ)).LFunction p
private abbrev R := Residues 2

private theorem neg_one : (-1:R)=1 := by
  apply QuadraticAlgebra.ext <;> decide +kernel

private theorem step (ps : List ℕ) (ho : oddPrimes ps) {p : ℕ} (hp : p.Prime) (h5 : 5≤p)
    (hd : p.Coprime ps.prod) :
    reduce 2 (transform cusp (p::ps) 0)=(traceAt p:R)*reduce 2 (transform cusp ps 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let V := fun a : Fin p ↦ reduce 2 (transform cusp ps ((a.val:ℚ)/p))
  have v0 : V 0=reduce 2 (transform cusp ps 0) := by simp [V]
  have hw (a : Fin p) : (weight p a.val:R)=if a=0 then 0 else 1 := by
    by_cases ha : a=0
    · simp [ha,weight]
    · have ha' : a.val≠0 := fun h ↦ ha (Fin.ext (by simpa using h))
      rw [if_neg ha,weight_eq]
      rcases BSDMordellPrior.OMABL.leadB_legendre_odd p ha' a.isLt with h|h <;> simp [h,neg_one]
  have e : reduce 2 (transform cusp (p::ps) 0) + V 0=∑ a, V a := by
    simp only [transform,map_sum,map_mul,map_intCast,zero_add,hw,ite_mul,zero_mul,one_mul]
    change (∑ a, if a=0 then 0 else V a)+V 0=_
    conv_lhs => rhs; rw [←show (∑ a : Fin p, if a=0 then V a else 0)=V 0 by simp]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp
  have H := congrArg (reduce 2) (distribution ps ho hp h5 hd)
  simp only [map_sum,map_sub,map_mul,map_intCast] at H
  change (∑ a, V a)=_ at H
  have hχ : (jacobiSym (p:ℤ) ps.prod:R)=1 := by
    have hh := jacobiSym.sq_one (a:=(p:ℤ)) (b:=ps.prod) (by exact hd)
    rcases jacobiSym.trichotomy (p:ℤ) ps.prod with h|h|h <;> simp [h,neg_one] at hh ⊢
  rw [←e,v0,c,Int.cast_mul,hχ,one_mul] at H
  have ht (x : R) : -x=x := by
    calc -x=(-1:R)*x := by ring
         _=x := by rw [neg_one,one_mul]
  rw [eq_sub_iff_add_eq] at H
  have he (x : R) : x+x=0 := by calc x+x=(-x)+x := congrArg (·+x) (ht x).symm
                               _=0 := neg_add_cancel x
  simpa only [add_assoc,he,add_zero] using H

/-- The symbol modulo two equals the product of the base curve's local traces. -/
theorem factor_list (ps : List ℕ) (h : ∀ p∈ps, p.Prime ∧ 5≤p) (hs : Squarefree ps.prod) :
    reduce 2 (transform cusp ps 0)=((ps.map traceAt).prod:R) := by
  induction ps with
  | nil => decide +kernel
  | cons p ps ih =>
    obtain ⟨hp,h5⟩ := h p (by simp)
    have hh := Nat.squarefree_mul_iff.mp hs
    have ht : ∀ q∈ps, q.Prime ∧ 5≤q := fun q hq ↦ h q (by simp [hq])
    have ho : oddPrimes ps := fun q hq ↦ ⟨(ht q hq).1,by have := (ht q hq).2; omega⟩
    rw [step ps ho hp h5 (Nat.coprime_of_squarefree_mul hs),ih ht hh.2.2]
    simp

theorem factor_symbol {d : ℕ} (hs : Squarefree d) (ha : Away d) :
    reduce 2 (symbol d 0)=((d.primeFactorsList.map traceAt).prod:R) := by
  apply factor_list
  · exact fun p he ↦ ⟨Nat.prime_of_mem_primeFactorsList he,ha p (Nat.prime_of_mem_primeFactorsList he) (Nat.dvd_of_mem_primeFactorsList he)⟩
  · rwa [Nat.prod_primeFactorsList hs.ne_zero]

private theorem cast_odd {a : ℤ} (h : Odd a) : (a:R)=1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk]; push_cast
  have h2 : (2:R)=0 := by apply QuadraticAlgebra.ext <;> decide +kernel
  rw [h2,zero_mul,zero_add]

/-- If every prime dividing the squarefree twist has odd base trace, the central value survives. -/
theorem order_zero_of_odd_traces {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (ht : ∀ p∈D.natAbs.primeFactorsList, Odd (traceAt p)) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (BSDFermatTwistParity.E D) L) : meromorphicOrderAt L 1=0 := by
  have local_mod (p : ℕ) (hp : p∈D.natAbs.primeFactorsList) : p%3=1 := by
    by_contra hn
    have h := ht p hp; rw [show traceAt p=0 from BSDFermatCubicCoefficients.coeff_zero hn] at h; simp at h
  have prod_mod (ps : List ℕ) (h : ∀ p∈ps,p%3=1) : ps.prod%3=1 := by
    induction ps with
    | nil => decide
    | cons p ps ih => rw [List.prod_cons,Nat.mul_mod,h p (by simp),ih (fun q hq ↦ h q (by simp [hq]))]
  have h3 := prod_mod _ local_mod
  rw [Nat.prod_primeFactorsList hs.ne_zero] at h3
  have prod_odd (ps : List ℕ) (h : ∀ p∈ps, Odd (traceAt p)) : Odd (ps.map traceAt).prod := by
    induction ps with
    | nil => exact ⟨0,by decide⟩
    | cons p ps ih => exact (h p (by simp)).mul (ih (fun q hq ↦ h q (by simp [hq])))
  have ho := prod_odd _ ht
  have hw := (factor_symbol hs ha).trans (cast_odd ho)
  apply (order_zero_iff hD hs ha hL).mpr
  rw [score,if_pos h3]
  intro hn
  have he := norm_eq (symbol D.natAbs 0)
  rw [hn,Int.cast_zero,pow_eq_zero_iff (by decide : 2≠0),norm_eq_zero] at he
  have hz := injective (he.trans (map_zero BSDFermatEisensteinSymbol.embed).symm)
  rw [hz,map_zero] at hw
  exact (by decide : (0:R)≠1) hw

end BSDFermatSymbolParity

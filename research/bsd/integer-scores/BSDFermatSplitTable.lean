import BSDPureCubicEvaluation
import BSDFermatDescentLabels
import BSDPureCubicUnits

/-! Match the prime divisors of a primitive two-descent element to
explicit generators at a split rational prime. Index zero denotes the unit. -/
namespace BSDFermatSplitTable
open BSDPureCubicEvaluation BSDPureCubicField BSDPureCubicIntegers
open BSDPureCubicIdealParity BSDPureCubicResidues BSDFermatDescentLabels

structure Table where
  width : ℕ
  root : Fin (width+1) → ℕ
  gen : Fin (width+1) → Coeff

def weight {n : ℕ} (p : ℕ) (i : Fin (n+1)) : ℕ := if i=0 then 1 else p

structure Accurate (p : ℕ) (T : Table) : Prop where
  first : T.gen 0=⟨1,0,0⟩
  norm : ∀ i, normForm (T.gen i).a (T.gen i).b (T.gen i).c=(weight p i:ℕ)
  cube : ∀ i, i≠0 → (T.root i:ZMod p)^3=2
  zero : ∀ i, i≠0 → (T.gen i).atRoot (T.root i:ZMod p)=0
  complete : ∀ x : ZMod p, x^3=2 → ∃ i, i≠0 ∧ (T.root i:ZMod p)=x

/-- Three explicit linear factors certify the list of roots without scanning the field. -/
theorem three_roots {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (s : a+b+c=0) (t : a*b+a*c+b*c=0) (n : a*b*c=2) {x : ZMod p} (hx : x^3=2) :
    x=a ∨ x=b ∨ x=c := by
  have h : (x-a)*(x-b)*(x-c)=0 := by linear_combination hx-x^2*s+x*t-n
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using h

theorem root_data {D : ℤ} {z : R} (v : Data D z) {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p≠2) (div : p∣v.g) : ∃ r : ZMod p, r^3=2 ∧ (v.k:ZMod p)+v.s*r=0 := by
  have h := v.parity p
  rw [Nat.factorization_eq_one_of_squarefree v.sf hp.out div] at h
  obtain ⟨P,hP,hd,hn⟩ := above v.primitive v.ne hp.out (by omega : (linear v.k v.s).absNorm.factorization p≠0)
  have mem := (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)
  have de := (describe v.primitive hP hd).2
  rw [hn] at de
  have vanish : (v.k:ZMod p)+v.s*residue p v.k v.s=0 := by simpa using (de _ _ _).mp mem
  have ch := v.primitive p hp.out hp2
  have ns : (v.s:ZMod p)≠0 := by rintro e; rw [e,zero_mul,add_zero] at vanish; exact ch.elim (· vanish) (· e)
  have nd : p∣(linear v.k v.s).absNorm := by by_contra H; rw [Nat.factorization_eq_zero_of_not_dvd H] at h; contradiction
  rw [Ideal.absNorm_span_singleton,norm_int] at nd
  have nz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr nd)
  simp [normForm] at nz
  refine ⟨_,?_,vanish⟩
  apply (mul_right_cancel₀ (pow_ne_zero 3 ns))
  linear_combination -nz + ((v.k:ZMod p)^2-v.k*(v.s*residue p v.k v.s)+(v.s*residue p v.k v.s)^2)*vanish

theorem select {p : ℕ} [hp : Fact p.Prime] {T : Table} (acc : Accurate p T) (hp2 : p≠2)
    {D : ℤ} {z : R} (v : Data D z) : ∃ i : Fin (T.width+1),
    (i≠0 ↔ p∣v.g) ∧ (T.gen i).elem∣element v.k v.s 0 ∧
    (i≠0 → (v.k:ZMod p)+v.s*(T.root i:ZMod p)=0) := by
  by_cases h : p∣v.g
  · obtain ⟨r,hr,vanish⟩ := root_data v hp2 h
    obtain ⟨i,hi,rfl⟩ := acc.complete r hr
    refine ⟨i,iff_of_true hi h,generator_dvd hr _ (by rw [acc.norm]; simp [weight,hi])
      (acc.zero i hi) (by rwa [reduce_linear]),fun _ ↦ vanish⟩
  · refine ⟨0,by simp [h],?_,by simp⟩
    simp [acc.first,Coeff.elem,element]

theorem norm_gen_signed {p : ℕ} {T : Table} (acc : Accurate p T) (i : Fin (T.width+1)) :
    Algebra.norm ℤ (T.gen i).elem=(weight p i:ℕ) := by rw [Coeff.elem,norm_int,acc.norm]

theorem norm_gen {p : ℕ} {T : Table} (acc : Accurate p T) (i : Fin (T.width+1)) :
    (Algebra.norm ℤ (T.gen i).elem).natAbs=weight p i := by rw [norm_gen_signed acc]; simp

theorem coprime_gen {p q : ℕ} [hp : Fact p.Prime] (pq : p≠q)
    {A B : Table} (a : Accurate p A) (b : Accurate q B) [hq : Fact q.Prime]
    (i : Fin (A.width+1)) (j : Fin (B.width+1)) : IsCoprime (A.gen i).elem (B.gen j).elem := by
  let : IsPrincipalIdealRing R := BSDPureCubicClassGroup.principal
  by_cases zero : i=0
  · simp [zero,a.first,Coeff.elem,element]; exact isCoprime_one_left
  by_cases zero' : j=0
  · simp [zero',b.first,Coeff.elem,element]; exact isCoprime_one_right
  let c := (A.gen i).elem
  let d := (B.gen j).elem
  have n : (Ideal.span {c}).absNorm=p := by rw [Ideal.absNorm_span_singleton,norm_gen a,weight,if_neg zero]
  have n' : (Ideal.span {d}).absNorm=q := by rw [Ideal.absNorm_span_singleton,norm_gen b,weight,if_neg zero']
  have c0 : c≠0 := by intro he; exact hp.out.ne_zero (by simpa [he] using n.symm)
  have pr := Ideal.prime_of_irreducible_absNorm_span c0 (n ▸ hp.out)
  have nd : ¬c∣d := by
    intro cd
    have le := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr cd))
    rw [n,n'] at le
    exact pq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp le)
  exact pr.coprime_iff_not_dvd.mpr nd

end BSDFermatSplitTable

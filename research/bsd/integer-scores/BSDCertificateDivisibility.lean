import BSDTwistDivisibility

/-! The integer central certificate at odd and even conductors gains a
factor of two for each distinct odd prime in the squarefree parameter. -/
namespace BSDCertificateDivisibility
open BSDTwistDivisibility BSDJacobiPeriods BSDCuspEvaluator BSDIteratedBirch
open BSDFivePairQuadrant OMACM8

def component (b : Bool) (r : ℚ) := coord b (evaluate r)

theorem component_periodic (b : Bool) : Periodic (component b) := by
  intro r k; unfold component; rw [evaluate_period]

theorem component_distribution (b : Bool) (p : Prime) (ho : p.val≠2) (r : ℚ) :
    (∑ x : ZMod p.val, component b (r+pt x))=cmTw p.val*component b ((p.val:ℚ)*r)-component b ((p.val:ℚ)^2*r) := by
  have H := BSDSplitHecke.distribution ho r
  have hI (r : ℚ) : ((component true r:ℤ):ℝ)=(BSDReflectedCusps.value r).im := BSDOddPairQuadrant.im_correct r
  have hR (r : ℚ) : ((component false r:ℤ):ℝ)=(BSDReflectedCusps.value r).re := by
    rw [← correct,← GaussianInt.intCast_re]; rfl
  apply Int.cast_injective (α:=ℝ); push_cast
  cases b
  · simp only [hR]; simpa only [Complex.re_sum,Complex.sub_re,Complex.mul_re,Complex.intCast_re,
      Complex.intCast_im,zero_mul,sub_zero,pt] using congrArg Complex.re H
  · simp only [hI]; simpa only [Complex.im_sum,Complex.sub_im,Complex.mul_im,Complex.intCast_re,
      Complex.intCast_im,zero_mul,add_zero,pt] using congrArg Complex.im H

theorem component_hecke (b : Bool) (p : Prime) (ho : p.val≠2) : EvenHecke p (component b) := by
  have ht : (2:ℤ)∣cmTw p.val := by
    by_cases h₁ : p.val%8=1
    · have := BSDEvenPrimeFamily.trace_mod_one p.property h₁; omega
    by_cases h₅ : p.val%8=5
    · have := BSDEvenPrimeFamily.trace_mod p.property h₅; omega
    rw [cm8NumB_cmTw_eq_zero (by omega)]; exact dvd_zero _
  obtain ⟨a,ha⟩ := ht
  refine ⟨a,?_⟩
  ext r
  change (∑ x : ZMod p.val, 1*component b (r+pt x))=(2*a)*component b ((p.val:ℚ)*r)-component b (((p.val^2:ℕ):ℚ)*r)
  simpa only [one_mul,← ha,Nat.cast_pow] using component_distribution b p ho r

def atEighth (k : ℤ) : Functions →ₗ[ℤ] ℤ where
  toFun f := f ((k:ℚ)/8)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eighth_stable (k : ℤ) (p : Prime) (ho : p.val≠2) : Stable (atEighth k) p := by
  intro f hf
  have hodd := p.property.odd_of_ne_two ho
  have hm : p.val^2%8=1 := by
    rw [Nat.pow_mod]; have := Nat.odd_iff.mp hodd
    rcases (show p.val%8=1 ∨ p.val%8=3 ∨ p.val%8=5 ∨ p.val%8=7 by omega) with h|h|h|h <;> rw [h]
  have he : (p.val:ℤ)^2=1+8*((p.val^2/8:ℕ):ℤ) := by exact_mod_cast (show p.val^2=1+8*(p.val^2/8) by omega)
  change f (((p.val^2:ℕ):ℚ)*((k:ℚ)/8))=f ((k:ℚ)/8)
  rw [show ((p.val^2:ℕ):ℚ)*((k:ℚ)/8)=(k:ℚ)/8+(((p.val^2/8:ℕ):ℤ)*k:ℤ) by
    have H := congrArg (Int.cast : ℤ → ℚ) he; push_cast at H ⊢; linear_combination k*H/8,hf]

private theorem mul_coord (b : Bool) (a : ℤ) (z : GaussianInt) :
    coord b ((a:GaussianInt)*z)=a*coord b z := by cases b <;> simp [coord]

theorem iter_eq (ps : List Prime) (b : Bool) (r : ℚ) :
    iter ps (component b) r = coord b (transform evaluate (ps.map Subtype.val) r) := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    change (∑ x : ZMod p.val, χ p.val x*iter ps (component b) (r+pt x))=_
    rw [List.map_cons,transform,map_sum]
    simp only [mul_coord,← ih]
    symm
    convert BSDFivePairFamily.fin_sum (fun x : ZMod p.val ↦ χ p.val x*iter ps (component b) (r+pt x)) using 1
    apply Finset.sum_congr rfl; intro x _
    simp only [weight_eq,legendreSym,Int.cast_natCast,χ,pt,ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt]

def primes (n : ℕ) : List Prime := n.primeFactorsList.attach.map
  (fun x ↦ ⟨x.val,Nat.prime_of_mem_primeFactorsList x.property⟩)

@[simp] theorem primes_map (n : ℕ) : (primes n).map Subtype.val=n.primeFactorsList := by
  simp [primes,List.map_map,Function.comp_def]

@[simp] theorem primes_length (n : ℕ) : (primes n).length=n.primeFactorsList.length := by simp [primes]

theorem primes_nodup {n : ℕ} (hs : Squarefree n) : (primes n).Nodup :=
  List.Nodup.of_map Subtype.val (by rw [primes_map]; exact hs.nodup_primeFactorsList)

theorem primes_odd {n : ℕ} (ho : Odd n) (p : Prime) (hp : p∈primes n) : p.val≠2 := by
  have hm : p.val∈(primes n).map Subtype.val := List.mem_map_of_mem hp
  rw [primes_map] at hm
  have hn := Nat.dvd_of_mem_primeFactorsList hm
  intro he; rw [he] at hn; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hn)

theorem sum_dvd {n : ℕ} (hs : Squarefree n) (ho : Odd n) (k : ℤ) (b : Bool) :
    (2:ℤ)^n.primeFactorsList.length ∣ integerSum b n ((k:ℚ)/8) := by
  let ps := primes n
  have hd := primes_nodup hs
  have hodd := primes_odd ho
  have H := iter_dvd ps hd (component b) (component_periodic b)
    (fun p hp ↦ component_hecke b p (hodd p hp)) (atEighth k) (fun p hp ↦ eighth_stable k p (hodd p hp))
  change (2:ℤ)^ps.length∣iter ps (component b) ((k:ℚ)/8) at H
  rw [primes_length,iter_eq,primes_map] at H
  have prod := Nat.prod_primeFactorsList hs.ne_zero
  have F := flatten n.primeFactorsList (fun _ ↦ Nat.prime_of_mem_primeFactorsList) (by rwa [prod]) ((k:ℚ)/8)
  rw [prod] at F
  rw [← coord_sum,F,mul_coord]; exact dvd_mul_of_dvd_right H _

/-- The odd part of a squarefree natural number. -/
def oddPart (N : ℕ) := if N%2=0 then N/2 else N

theorem certificate_dvd {N : ℕ} (hs : Squarefree N) :
    (2:ℤ)^(oddPart N).primeFactorsList.length ∣ integerCertificate N := by
  unfold integerCertificate
  split_ifs with hz he
  · exact dvd_zero _
  · have hN : 2*(N/2)=N := by omega
    have h4 : ¬4∣N := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    have ho : Odd (N/2) := Nat.odd_iff.mpr (by omega)
    have hs' := hs.squarefree_of_dvd (show N/2∣N from ⟨2,by omega⟩)
    simpa [oddPart,he] using sum_dvd hs' ho 1 false
  · have ho : Odd N := Nat.odd_iff.mpr (by omega)
    simpa [oddPart,he] using sum_dvd hs ho 0 (decide (N%4=3))

theorem triangle_divisibility {r s : ℤ} (hs : 0<s) (hr : s<r) :
    let N := BSDTriangleSymbol.areaClass r s
    (2:ℤ)^(oddPart N).primeFactorsList.length ∣ integerCertificate N :=
  certificate_dvd (squarefree_areaClass hs hr)

end BSDCertificateDivisibility

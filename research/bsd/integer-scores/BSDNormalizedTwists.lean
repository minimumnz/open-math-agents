import BSDImaginaryDivisibility

/-! The integral cusps have a fixed parity at an ordinary or an odd eighth
translate. Subtracting this parity and dividing by two introduces only an
even constant into each odd-prime Hecke relation. -/
namespace BSDNormalizedTwists
open BSDTwistDivisibility BSDCertificateDivisibility BSDImaginaryDivisibility
open BSDJacobiPeriods BSDCuspEvaluator BSDFivePairQuadrant OMACM8

abbrev Centre := {k : ℤ // k=0 ∨ Odd k}
def shift (k : Centre) (b : Bool) (r : ℚ) := component b ((k.val:ℚ)/8+r)
def parity (k : Centre) (b : Bool) : ℤ := if k.val=0 ∧ b=true then 0 else 1

private def both (r : ℚ) := Odd (evaluate r).re ∧ Odd (evaluate r).im
private theorem both_quarter (r : ℚ) : both (r+1/4) ↔ both r := by
  unfold both; rw [evaluate_quarter]; simp [J,and_comm]
private theorem both_turn (r : ℚ) (k : ℤ) : both (r+(k:ℚ)/4) ↔ both r := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show r+((k+1:ℤ):ℚ)/4=(r+(k:ℚ)/4)+1/4 by push_cast; ring,both_quarter]
    simpa only [Int.cast_natCast] using ih
  | pred k ih =>
    rw [← both_quarter (r+((-k-1:ℤ):ℚ)/4),show r+((-k-1:ℤ):ℚ)/4+1/4=r+((-k:ℤ):ℚ)/4 by push_cast; ring,ih]

private theorem parity_at (k : Centre) (b : Bool) (r : ℚ) (h : clean r) : (shift k b r)%2=parity k b := by
  have ho := Nat.coprime_two_left.mp h
  have hc : IsCoprime r.num (r.den:ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; exact r.reduced
  rcases k.property with hk|hk
  · obtain ⟨h1,h2⟩ := ordinary_period (a:=r.num) (n:=(r.den:ℤ)) (by exact_mod_cast r.den_pos) (by exact_mod_cast ho) hc
    simp only [Int.cast_natCast,Rat.num_div_den] at h1 h2
    cases b <;> simp only [shift,parity,hk,Int.cast_zero,zero_div,zero_add,component,coord,
      Bool.false_eq_true,ite_false,ite_true,AddMonoidHom.coe_mk,ZeroHom.coe_mk,true_and]
    all_goals split at h2 <;> rename_i z <;> simp only [z,if_true,if_false] at h1 <;> omega
  · obtain ⟨u,hu⟩ := hk
    have H := BSDEighthReciprocity.translated_coords (a:=r.num) (n:=(r.den:ℤ)) (by exact_mod_cast ho) hc
    simp only [BSDEighthReciprocity.cusp,Int.cast_natCast,Rat.num_div_den] at H
    obtain ⟨hr,hi⟩ := H
    have he : both (1/8+r) := by
      unfold both; rw [Int.odd_iff,Int.odd_iff]
      split at hi <;> rename_i z <;> simp only [z,if_true,if_false] at hr <;> omega
    have hw : (k.val:ℚ)/8+r=(1/8+r)+(u:ℚ)/4 := by rw [hu]; push_cast; ring
    have hh := (both_turn (1/8+r) u).mpr he
    rw [← hw] at hh
    have hn : k.val≠0 := by omega
    cases b
    · simpa [shift,component,coord,parity,hn] using Int.odd_iff.mp hh.1
    · simpa [shift,component,coord,parity,hn] using Int.odd_iff.mp hh.2

def half (k : Centre) (b : Bool) (r : ℚ) : ℤ := (shift k b r-parity k b)/2
private theorem recover (k : Centre) (b : Bool) (r : ℚ) (h : clean r) :
    shift k b r=2*half k b r+parity k b := by
  have := parity_at k b r h; unfold half; omega

private def mulCentre (p : Prime) (hp : p.val≠2) (k : Centre) : Centre :=
  ⟨(p.val:ℤ)*k.val,k.property.elim (fun h ↦ Or.inl (by rw [h,mul_zero]))
    (fun h ↦ Or.inr ((show Odd (p.val:ℤ) by exact_mod_cast p.property.odd_of_ne_two hp).mul h))⟩

private theorem same_parity (p : Prime) (hp : p.val≠2) (k : Centre) (b : Bool) :
    parity (mulCentre p hp k) b=parity k b := by simp [mulCentre,parity,p.property.ne_zero]

private theorem law (p : Prime) (hp : p.val≠2) (k : Centre) (b : Bool) (r : ℚ) :
    (∑ x : ZMod p.val, shift k b (r+pt x))=
    cmTw p.val*shift (mulCentre p hp k) b ((p.val:ℚ)*r)-shift k b (((p.val^2:ℕ):ℚ)*r) := by
  have H := component_distribution b p hp ((k.val:ℚ)/8+r)
  let s : ℚ := ((p.val^2:ℕ):ℚ)*r
  have hs := eighth_stable k.val p hp (fun t ↦ component b (t+s)) (fun t z ↦ by
    change component b (t+z+s)=component b (t+s)
    rw [add_right_comm,component_periodic])
  change component b (((p.val^2:ℕ):ℚ)*((k.val:ℚ)/8)+s)=component b ((k.val:ℚ)/8+s) at hs
  simpa only [shift,mulCentre,Int.cast_mul,Int.cast_natCast,mul_add,mul_div_assoc,← add_assoc,
    ← Nat.cast_pow,hs,s] using H

private theorem trace_four (p : Prime) (hp : p.val≠2) : (cmTw p.val-(p.val+1:ℤ))%4=0 := by
  have ho := Nat.odd_iff.mp (p.property.odd_of_ne_two hp)
  by_cases h₁ : p.val%8=1
  · have := BSDEvenPrimeFamily.trace_mod_one p.property h₁; omega
  by_cases h₅ : p.val%8=5
  · have := BSDEvenPrimeFamily.trace_mod p.property h₅; omega
  rw [cm8NumB_cmTw_eq_zero (by omega)]; omega

abbrev Index := Centre × ℤ × ℤ
private def family (b : Bool) (i : Index) (r : ℚ) : ℤ :=
  if clean r then i.2.1*half i.1 b r+i.2.2 else 0

private theorem family_periodic (b : Bool) (i : Index) : Periodic (family b i) := by
  intro r z
  have hh : clean (r+(z:ℚ)) ↔ clean r := by simp [clean]
  by_cases h : clean r
  · simp only [family,if_pos h,if_pos (hh.mpr h),half,shift,← add_assoc,component_periodic]
  · simp only [family,if_neg h,if_neg (mt hh.mp h)]

private theorem family_law (b : Bool) (p : Prime) (hp : p.val≠2) (i : Index) :
    ∃ (a : ℤ) (j : Index), total p (family b i)=(2*a) • dil p.val (family b j)-dil (p.val^2) (family b i) := by
  rcases i with ⟨k,A,B⟩
  let v : ℤ := p.val
  let c := cmTw p.val
  have ho := p.property.odd_of_ne_two hp
  have hv : v=2*((v+1)/2)-1 := by dsimp [v]; have := Nat.odd_iff.mp ho; omega
  have hc : c=v+1+4*((c-(v+1))/4) := by have := trace_four p hp; dsimp [v,c]; omega
  have he : c=2*(c/2) := by omega
  let e := parity k b
  let k' := mulCentre p hp k
  refine ⟨1,(k',c/2*A,((c-(v+1))/4)*A*e+((v+1)/2)*B),?_⟩
  ext r
  change (∑ x : ZMod p.val, 1*family b (k,A,B) (r+pt x))=
      (2*1:ℤ)*family b _ ((p.val:ℚ)*r)-family b _ (((p.val^2:ℕ):ℚ)*r)
  by_cases h : clean r
  · have hx (x : ZMod p.val) := (clean_add_iff r (clean_pt p hp x)).mpr h
    have h₁ := (clean_nat p.val ho r).mpr h
    have h₂ := (clean_nat (p.val^2) ho.pow r).mpr h
    have H := law p hp k b r
    simp only [recover k b _ (hx _),Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,ZMod.card,nsmul_eq_mul,recover _ b _ h₁,recover k b _ h₂,same_parity] at H
    simp only [family,hx,if_true,if_pos h₁,if_pos h₂,one_mul,mul_one,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    change 2*(∑ x : ZMod p.val, half k b (r+pt x))+v*e =
      c*(2*half k' b ((p.val:ℚ)*r)+e)-(2*half k b (((p.val^2:ℕ):ℚ)*r)+e) at H
    change A*(∑ x : ZMod p.val, half k b (r+pt x))+v*B=
      2*((c/2*A)*half k' b ((p.val:ℚ)*r)+(((c-(v+1))/4)*A*e+(v+1)/2*B))-
      (A*half k b (((p.val^2:ℕ):ℚ)*r)+B)
    apply (mul_right_inj' (by decide : (2:ℤ)≠0)).mp
    linear_combination A*H+2*A*(half k' b ((p.val:ℚ)*r))*he+A*e*hc+2*B*hv
  · have hx (x : ZMod p.val) := mt (clean_add_iff r (clean_pt p hp x)).mp h
    simp only [family,if_neg (hx _),if_neg (mt (clean_nat p.val ho r).mp h),
      if_neg (mt (clean_nat (p.val^2) ho.pow r).mp h),mul_zero,Finset.sum_const_zero,sub_zero]

private theorem recover_iter (ps : List Prime) (ho : ∀ p ∈ ps, p.val≠2) (k : Centre) (b : Bool) (r : ℚ) (h : clean r) :
    iter ps (shift k b) r=2*iter ps (family b (k,1,0)) r+(if ps=[] then parity k b else 0) := by
  induction ps generalizing r with
  | nil => simpa [iter,family,h] using recover k b r h
  | cons p ps ih =>
    change (∑ x : ZMod p.val, χ p.val x*iter ps (shift k b) (r+pt x))=2*(∑ x : ZMod p.val, χ p.val x*iter ps (family b (k,1,0)) (r+pt x))+_
    have hzero : (∑ x : ZMod p.val, χ p.val x)=0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact ho p (by simp))
    have hh (x : ZMod p.val) := ih (fun q hq ↦ ho q (List.mem_cons_of_mem _ hq)) _ (clean_add_iff r (clean_pt p (ho p (by simp)) x) |>.mpr h)
    simp only [hh,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hzero,zero_mul,add_zero,List.cons_ne_nil,if_false]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring

private theorem iter_shift (ps : List Prime) (k : Centre) (b : Bool) (r : ℚ) :
    iter ps (shift k b) r=iter ps (component b) ((k.val:ℚ)/8+r) := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    change (∑ x : ZMod p.val, χ p.val x*iter ps (shift k b) (r+pt x))=_
    simp only [ih,← add_assoc]; rfl

theorem sum_dvd {n : ℕ} (hs : Squarefree n) (ho : Odd n) (hn : 1<n) (k : Centre) (b : Bool) :
    (2:ℤ)^(n.primeFactorsList.length+1)∣integerSum b n ((k.val:ℚ)/8) := by
  let ps := primes n
  have hp := primes_odd ho
  have hd := primes_nodup hs
  have H := iter_dvd_family (family b) (family_periodic b) ps hd (fun p h ↦ family_law b p (hp p h))
    (k,1,0) (atEighth 0) (fun p h ↦ eighth_stable 0 p (hp p h))
  change (2:ℤ)^ps.length∣iter ps (family b (k,1,0)) ((0:ℤ)/8:ℚ) at H
  norm_num only [Int.cast_zero,zero_div] at H
  obtain ⟨z,hz⟩ := H
  have hn' : ps≠[] := by
    intro he
    have hh := primes_map n; change ps.map Subtype.val=_ at hh
    rw [he,List.map_nil] at hh
    have hprod := Nat.prod_primeFactorsList hs.ne_zero; rw [← hh,List.prod_nil] at hprod; omega
  have he := recover_iter ps hp k b 0 (by simp [clean])
  rw [hz,if_neg hn',add_zero,iter_shift,add_zero,iter_eq,primes_map,primes_length] at he
  have prod := Nat.prod_primeFactorsList hs.ne_zero
  have F := flatten n.primeFactorsList (fun _ ↦ Nat.prime_of_mem_primeFactorsList) (by rwa [prod]) ((k.val:ℚ)/8)
  rw [prod] at F
  refine ⟨twistSign n.primeFactorsList*z,?_⟩
  rw [← coord_sum,F,show ∀ (t : ℤ) (z : GaussianInt), coord b ((t:GaussianInt)*z)=t*coord b z by
    intro t z; cases b <;> simp [coord],he,pow_succ]; ring

/-- Every squarefree parameter greater than two gains an extra factor of two
beyond the one contributed by each odd prime. -/
theorem certificate_dvd {N : ℕ} (hs : Squarefree N) (hn : 2<N) :
    (2:ℤ)^((oddPart N).primeFactorsList.length+1)∣integerCertificate N := by
  unfold integerCertificate
  split_ifs with hz he
  · exact dvd_zero _
  · have h4 : ¬4∣N := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    have ho : Odd (N/2) := Nat.odd_iff.mpr (by omega)
    have hs' := hs.squarefree_of_dvd (show N/2∣N from ⟨2,by omega⟩)
    simpa [oddPart,he] using sum_dvd hs' ho (by omega) (⟨1,Or.inr (by decide)⟩ : Centre) false
  · have ho : Odd N := Nat.odd_iff.mpr (by omega)
    simpa [oddPart,he] using sum_dvd hs ho (by omega) (⟨0,Or.inl rfl⟩ : Centre) (decide (N%4=3))

def divisor (N : ℕ) : ℤ := if 2<N then 2^((oddPart N).primeFactorsList.length+1) else 1
def normalizedCertificate (N : ℕ) : ℤ := integerCertificate N / divisor N

theorem recover_certificate {N : ℕ} (hs : Squarefree N) :
    divisor N * normalizedCertificate N=integerCertificate N := by
  have hd : divisor N∣integerCertificate N := by
    unfold divisor; split
    · exact certificate_dvd hs ‹_›
    · exact one_dvd _
  exact Int.mul_ediv_cancel' hd

theorem arithmetic_iff_normalized :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 ↔
    ∀ r s : ℤ, 0<s → s<r → normalizedCertificate (BSDTriangleSymbol.areaClass r s)=0 := by
  rw [arithmetic_iff_integer]
  apply forall_congr'; intro r; apply forall_congr'; intro s
  apply forall_congr'; intro hs; apply forall_congr'; intro hr
  rw [← recover_certificate (squarefree_areaClass hs hr),mul_eq_zero,or_iff_right]
  unfold divisor; split <;> positivity

end BSDNormalizedTwists

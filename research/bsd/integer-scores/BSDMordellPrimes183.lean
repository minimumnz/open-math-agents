import BSDMordellHalfOrder
import BSDMordellSplitDescent

/-! The two primes above two in ℚ(√−183), and the correcting element 4(14+ω). -/
namespace BSDMordellPrimes183
open BSDMordellHalfOrder BSDMordellSplitDescent UniqueFactorizationMonoid
instance sf : Fact (Squarefree (D (-46))) := BSDMordellDescentClasses.neg183_sf
instance neone : Fact (D (-46)≠1) := ⟨by decide⟩
abbrev R := S (-46)
noncomputable abbrev W := w (-46)
noncomputable abbrev F := conj (-46)

private noncomputable def ev0 : A (-46) →+* ZMod 2 where
  toFun r := r.re
  map_zero' := by norm_num
  map_one' := by norm_num [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' a b := by simp
  map_mul' a b := by simp [show (46:ZMod 2)=0 by decide] <;> ring
private noncomputable def ev1 : A (-46) →+* ZMod 2 where
  toFun r := (r.re:ZMod 2)+r.im
  map_zero' := by norm_num
  map_one' := by norm_num [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' a b := by simp; ring
  map_mul' a b := by simp [show (46:ZMod 2)=0 by decide] <;> ring
noncomputable def e0 : R →+* ZMod 2 := ev0.comp (basisEquiv (-46)).toRingHom
noncomputable def e1 : R →+* ZMod 2 := ev1.comp (basisEquiv (-46)).toRingHom
noncomputable def P : Ideal R := RingHom.ker e0
noncomputable def Q : Ideal R := RingHom.ker e1
theorem e0_w : e0 W=0 := by unfold e0; simp [ev0,basis_w]
theorem e1_w : e1 W=1 := by unfold e1; simp [ev1,basis_w]
theorem p2 : (2:R)∈P := by change e0 2=0; rw [map_ofNat]; decide
theorem q2 : (2:R)∈Q := by change e1 2=0; rw [map_ofNat]; decide
private theorem prime_ker {I : Ideal R} (h : I.IsPrime) (hm : (2:R)∈I) : Prime I := by
  apply Ideal.prime_of_isPrime _ h
  intro H; rw [H] at hm; exact (by norm_num : (2:R)≠0) hm
theorem primeP : Prime P := prime_ker (RingHom.ker_isPrime e0) p2
theorem primeQ : Prime Q := prime_ker (RingHom.ker_isPrime e1) q2
theorem different : P≠Q := by
  intro h
  have hm : W∈Q := h ▸ (show W∈P from e0_w)
  exact zero_ne_one (hm.symm.trans e1_w)
theorem swap : P.map F=Q := by
  have h (r : R) : e1 (F r)=e0 r := by
    obtain ⟨a,b,rfl⟩ := basis (-46) r
    simp only [map_add,map_mul,map_intCast,conj_w,map_sub,map_one,e1_w,e0_w]
    ring
  ext r; rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨s,hs,rfl⟩; exact (h s).trans hs
  · intro hr; refine ⟨F r,?_,invol (-46) r⟩
    exact (h (F r)).symm.trans (by rw [invol]; exact hr)

theorem split_two : Ideal.span {(2:R)}=P*Q := by
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hw : W∈P := e0_w
    have hw' : 1-W∈Q := by change e1 (1-W)=0; rw [map_sub,map_one,e1_w,sub_self]
    have h := (P*Q).sub_mem (Ideal.mul_mem_mul hw hw') ((P*Q).mul_mem_left 11 (Ideal.mul_mem_mul p2 q2))
    convert h using 1
    linear_combination w_sq (-46)
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨a,b,he⟩ := basis (-46) (x*y)
    have h0 : (a:ZMod 2)=0 := by
      have e := congrArg e0 he
      change e0 x=0 at hx
      simpa [hx,e0_w] using e.symm
    have h1 : (b:ZMod 2)=0 := by
      have e := congrArg e1 he
      change e1 y=0 at hy
      simpa [hy,e1_w,h0] using e.symm
    obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h0
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h1
    rw [Ideal.mem_span_singleton,he,hi,hj]
    exact ⟨(i:R)+j*W,by push_cast; ring⟩

noncomputable def l : R := 14+W
noncomputable def g : R := 4*l
theorem fl : F l=15-W := by rw [l,map_add,map_ofNat,conj_w]; ring
theorem nl : l*F l=2^8 := by rw [fl,l]; linear_combination -(w_sq (-46))
theorem ng : g*F g=16^3 := by unfold g; rw [map_mul,map_ofNat]; linear_combination 16*nl

theorem lnz : l≠0 := by intro h; have H:=nl; rw [h,zero_mul] at H; norm_num at H
theorem gnz : g≠0 := mul_ne_zero (by norm_num) lnz
private theorem not_p : F l∉P := by
  change e0 (F l)≠0; rw [fl,map_sub,map_ofNat,e0_w]; decide
private theorem not_q : l∉Q := by
  change e1 (14+W)≠0; rw [map_add,map_ofNat,e1_w]; decide

private theorem at_two (L : Ideal R) :
    exp L 2=(if P=L then 1 else 0)+(if Q=L then 1 else 0) := by
  classical
  rw [exp,split_two,factorization_mul primeP.ne_zero primeQ.ne_zero,Finsupp.add_apply,
    factorization_eq_count,factorization_eq_count,normalizedFactors_irreducible primeP.irreducible,
    normalizedFactors_irreducible primeQ.irreducible]
  simp [Multiset.count_singleton,eq_comm]

private theorem norm_exp (L : Ideal R) : exp L l+exp L (F l)=8*exp L 2 := by
  rw [←exp_mul _ lnz (by simpa using lnz),nl,exp_pow]

private theorem correction_exp (L : Ideal R) : exp L g=2*exp L 2+exp L l := by
  unfold g; rw [show (4:R)=2^2 by norm_num,exp_mul _ (by norm_num) lnz,exp_pow]

theorem exps : exp P g=10 ∧ exp Q g=2 ∧ ∀ L : Ideal R, L≠P → L≠Q → exp L g=0 := by
  have a : exp P (F l)=0 := by by_contra h; exact not_p (mem_of_pos (by simpa using lnz) (Nat.pos_of_ne_zero h))
  have b : exp Q l=0 := by by_contra h; exact not_q (mem_of_pos lnz (Nat.pos_of_ne_zero h))
  have p := norm_exp P
  simp [at_two,different,different.symm,a] at p
  refine ⟨by simp [correction_exp,at_two,different,different.symm,p],by simp [correction_exp,at_two,different,b],?_⟩
  intro L hp hq
  have hh := norm_exp L
  simp [at_two,hp.symm,hq.symm] at hh
  simp [correction_exp,at_two,hp.symm,hq.symm,hh]

theorem common_away {L : Ideal R} (hp : L.IsPrime) (hP : L≠P) (hQ : L≠Q) : (2:R)∉L := by
  intro hm
  have hl : L≠⊥ := by intro h; rw [h] at hm; exact (by norm_num : (2:R)≠0) hm
  have prime := Ideal.prime_of_isPrime hl hp
  have dvd : L∣P*Q := by rw [←split_two,Ideal.dvd_iff_le]; exact (Ideal.span_singleton_le_iff_mem _).mpr hm
  rcases prime.dvd_or_dvd dvd with h|h
  · exact hP (((Ideal.isPrime_of_prime primeP).isMaximal primeP.ne_zero |>.eq_of_le hp.ne_top (Ideal.dvd_iff_le.mp h)).symm)
  · exact hQ (((Ideal.isPrime_of_prime primeQ).isMaximal primeQ.ne_zero |>.eq_of_le hp.ne_top (Ideal.dvd_iff_le.mp h)).symm)

end BSDMordellPrimes183

import BSDPrimeDescent
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Prime support of the dual two-isogeny descent for squarefree congruent twists. -/
namespace BSDInertPrimeDescent
open BSDQuarticDescent BSDCongruentDescent BSDRankSampling

private theorem excludes_inert {D d p : ℕ} (hp : p.Prime) (hr : p%4=3) (hD : ¬p^2∣D)
    (hd0 : 0<d) (hd : d∣D) (hq : PrimitiveQuartic d (D^2/d)) : ¬p∣d := by
  obtain ⟨b,rfl⟩ := hd
  rintro ⟨a,rfl⟩
  have ha : ¬p∣a := by
    rintro ⟨j,rfl⟩
    exact hD ⟨j*b,by ring⟩
  have hb : ¬p∣b := by
    rintro ⟨j,rfl⟩
    exact hD ⟨a*j,by ring⟩
  have he : (p*a*b)^2/(p*a)=p*a*b^2 := by
    rw [show (p*a*b)^2=(p*a*b^2)*(p*a) by ring,Nat.mul_div_cancel _ hd0]
  exact BSDPrimeDescent.prime_class_obstruction hp hr ha hb (by simpa only [he,Nat.mul_comm a p] using hq)

private theorem excludes_two {m d : ℕ} (hm : Odd m) (hs : Squarefree d)
    (hd : d∣2*(2*m)) (hq : PrimitiveQuartic d ((2*(2*m))^2/d)) : ¬2∣d := by
  have hd' : d∣2*m := (hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp
    (hd.trans ⟨m,by ring⟩)
  rintro ⟨a,rfl⟩
  obtain ⟨b,hb⟩ := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd')
  subst m
  have hao := (Nat.odd_mul.mp hm).1
  have hbo := (Nat.odd_mul.mp hm).2
  have hp : 0<2*a := Nat.mul_pos (by decide) hao.pos
  have he : (2*(2*(a*b)))^2/(2*a)=8*a*b^2 := by
    rw [show (2*(2*(a*b)))^2=(8*a*b^2)*(2*a) by ring,Nat.mul_div_cancel _ hp]
  rw [he] at hq
  obtain ⟨x,y,h⟩ := charts_at_prime_power (p:=2) (k:=4) (by decide) (by decide) hq
  change y^2=((2*a:ℕ):ZMod 16)+((8*a*b^2:ℕ):ZMod 16)*x^4 ∨
    y^2=((8*a*b^2:ℕ):ZMod 16)+((2*a:ℕ):ZMod 16)*x^4 at h
  push_cast at h
  have ha : (a:ZMod 16).val%2=1 := by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hao; omega
  have hb : (b:ZMod 16).val%2=1 := by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hbo; omega
  have H : ∀ a b x y : ZMod 16, a.val%2=1 → b.val%2=1 →
      ¬(y^2=2*a+8*a*b^2*x^4 ∨ y^2=8*a*b^2+2*a*x^4) := by decide +kernel
  exact H _ _ _ _ ha hb h

/-- All odd prime divisors of a dual square class must split in the Gaussian integers.
For even squarefree twists the class is odd as well. -/
theorem dual_support {N d : ℕ} (hs : Squarefree N) (hd : d∣2*N) (hsd : Squarefree d)
    (hq : PrimitiveQuartic d ((2*N)^2/d)) {p : ℕ} (hp : p.Prime) (hpd : p∣d) :
    (p=2 ∧ Odd N) ∨ (p∣N ∧ p%4=1) := by
  by_cases hp2 : p=2
  · subst p
    refine Or.inl ⟨rfl,?_⟩
    rcases Nat.even_or_odd N with ⟨m,hm⟩|ho
    · have he : N=2*m := by omega
      clear hm
      rw [he] at hs hd hq
      have h4 := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
      have ho : Odd m := Nat.odd_iff.mpr (by change ¬4∣2*m at h4; omega)
      exact (excludes_two ho hsd hd hq hpd).elim
    · exact ho
  · have hn2 : ¬p∣2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hpn := (hp.dvd_mul.mp (hpd.trans hd)).resolve_left hn2
    have hh := Nat.squarefree_iff_prime_squarefree.mp hs p hp
    rw [← pow_two] at hh
    have hDn : ¬p^2∣2*N := fun h ↦ hh (((hp.coprime_iff_not_dvd.mpr hn2).pow_left 2).dvd_mul_left.mp h)
    have h3 : p%4≠3 := fun h ↦ excludes_inert hp h hDn (Nat.pos_of_ne_zero hsd.ne_zero) hd hq hpd
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    exact Or.inr ⟨hpn,by omega⟩

def splitPrimes (N : ℕ) := N.primeFactors.filter (fun p ↦ p%4=1)

def allowed (N : ℕ) := if Odd N then insert 2 (splitPrimes N) else splitPrimes N

def dualClasses (N : ℕ) := (allowed N).powerset.image (fun s ↦ ∏ p ∈ s, p)

theorem class_mem {N d : ℕ} (hs : Squarefree N) (hsd : Squarefree d) (hd : d∣2*N)
    (hq : PrimitiveQuartic d ((2*N)^2/d)) : d∈dualClasses N := by
  refine Finset.mem_image.mpr ⟨d.primeFactors,Finset.mem_powerset.mpr ?_,
    Nat.prod_primeFactors_of_squarefree hsd⟩
  intro p hp
  obtain ⟨hprime,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  rcases dual_support hs hd hsd hq hprime hpd with ⟨rfl,ho⟩|⟨hpn,h1⟩
  · simp [allowed,ho]
  · have hh : p∈splitPrimes N := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hpn,hs.ne_zero⟩,h1⟩
    unfold allowed; split_ifs <;> simp [hh]

theorem dual_cover {N : ℕ} (hs : Squarefree N) : CoversDual N (dualClasses N) := by
  refine ⟨Finset.mem_image.mpr ⟨∅,by simp,by simp⟩,?_⟩
  intro x y hx hy
  obtain ⟨d,hsd,hd,hq,t,_,ht⟩ := dual_x_cover N hs.ne_zero hx hy
  exact ⟨d,class_mem hs hsd hd hq,t,ht⟩

theorem divisor_count {N : ℕ} (hs : Squarefree N) : N.divisors.card=2^N.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero]
  calc
    _ = ∏ _p ∈ N.primeFactors, 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hs h hd]
    _ = _ := by simp

/-- The exponent is the number of prime divisors of the twist plus the number of
admissible prime divisors of a dual class, minus one. -/
theorem rank_bound {N : ℕ} (hs : Squarefree N) (hns : ¬IsSquare (N:ℚ)) :
    Module.finrank ℤ (congruentCurve N).Point+1 ≤ N.primeFactors.card+(allowed N).card := by
  let : NeZero N := ⟨hs.ne_zero⟩
  have H := rank_bound_of_dual_classes N hns (dual_cover hs)
  have hcard : (dualClasses N).card≤2^(allowed N).card := by
    exact Finset.card_image_le.trans_eq (Finset.card_powerset _)
  rw [divisor_count hs] at H
  have hh := H.trans (Nat.mul_le_mul_right (2*2^N.primeFactors.card) hcard)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_succ,pow_add]
  nlinarith only [hh]

theorem rank_bound_squarefree {N : ℕ} (hs : Squarefree N) (hN : 1<N) :
    Module.finrank ℤ (congruentCurve N).Point+1 ≤ N.primeFactors.card+(allowed N).card := by
  apply rank_bound hs
  rw [Rat.isSquare_natCast_iff]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n:=N) (by omega)
  rintro ⟨z,hz⟩
  rw [hz] at hd
  have hpz : p∣z := (hp.dvd_mul.mp hd).elim id id
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (hz ▸ Nat.mul_dvd_mul hpz hpz)

end BSDInertPrimeDescent

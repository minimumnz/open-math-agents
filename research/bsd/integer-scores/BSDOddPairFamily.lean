import BSDOddPairHecke

/-! The unshifted imaginary central certificate for odd semiprime parameters
with prime factors one and three modulo eight. -/
namespace BSDOddPairFamily
open BSDFivePairQuadrant BSDOddPairQuadrant BSDOddPairHecke BSDJacobiPeriods
open BSDCuspEvaluator BSDCentralValueAlgorithm OMACM8

private theorem inter {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p%4=1) (hq : Odd q) :
    χ p q=χ q p := by
  have H := jacobiSym.quadratic_reciprocity_one_mod_four (a:=p) (b:=q) hp hq
  simpa only [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,χ] using H.symm

theorem certificate_eq {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hp : p%8=1) (hq : q%8=3) :
    integerCertificate (p*q)=mass (χ p) (χ q) := by
  have hN : (p*q)%8=3 := by rw [Nat.mul_mod,hp,hq]
  have hCRT := merge ip.out.pos iq.out.pos ((Nat.coprime_primes ip.out iq.out).mpr (by omega)) 0
  have hχ : jacobiSym q p*jacobiSym p q=1 := by
    rw [BSDFivePairFamily.character,BSDFivePairFamily.character,inter (by omega) (Nat.odd_iff.mpr (by omega)),← sq]
    exact quadraticChar_sq_one (ZMod.prime_ne_zero q p (by omega))
  rw [hχ,Int.cast_one,one_mul] at hCRT
  have mul_coord (t : ℤ) (z : GaussianInt) : coord true ((t:GaussianInt)*z)=t*coord true z := by simp [coord]
  let f (x : ZMod p) (y : ZMod q) := χ p x*χ q y*imPair x y
  have ht (x : Fin p) (y : Fin q) : jacobiSym x.val p*(jacobiSym y.val q*
      coord true (evaluate (0+(x.val:ℚ)/p+(y.val:ℚ)/q)))= f x.val y.val := by
    simp only [f,BSDFivePairFamily.character,imPair,pt,ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt,imAt,coord,ite_true,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_assoc,zero_add]
  have H' : integerSum true (p*q) 0=mass (χ p) (χ q) := by
    rw [← coord_sum,hCRT,map_sum]
    simp only [mul_coord,coord_sum,integerSum,Finset.mul_sum,ht]
    change (∑ x : Fin p, ∑ y : Fin q, f x.val y.val)=_
    simp_rw [BSDFivePairFamily.fin_sum]
    exact BSDFivePairFamily.fin_sum (fun x : ZMod p ↦ ∑ y : ZMod q, f x y)
  simpa [integerCertificate,hN,show (p*q)%2≠0 by omega,show (p*q)%4=3 by omega] using H'

private theorem algebra {A Y Q W S e s : ℤ} (ha : A%8=2) (hy : Y%8=4) (hq : Q%8=0)
    (he : e=1 ∨ e= -1) (hs : s=1 ∨ s= -1) (hw : W=(A*e-2)*Y) (h : -W+s*S=4*Q) :
    S%32=if e= -1 then 16 else 0 := by
  have a : A=8*(A/8)+2 := by omega
  have y : Y=8*(Y/8)+4 := by omega
  have q : Q=8*(Q/8) := by omega
  rw [hw,a,y,q] at h
  rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num at h ⊢ <;> ring_nf at h <;> omega

theorem residue {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=1) (hq : q%8=3) :
    integerCertificate (p*q)%32=if jacobiSym p q= -1 then 16 else 0 := by
  have : Fact p.Prime := ⟨ip⟩
  have : Fact q.Prime := ⟨iq⟩
  obtain ⟨r,hr,hQ⟩ := free_quadrant hp hq
  have zP := single_even (p:=p) (@principal p _) (by intro x; simp [principal])
  have zχ := single_even (p:=p) (χ p) (fun x ↦ by rw [neg_eq_neg_one_mul,map_mul,chi_minus (by omega),one_mul])
  have hd := ZMod.prime_ne_zero p q (by omega)
  have hd' := ZMod.prime_ne_zero q p (by omega)
  have U := marginal (p:=p) (q:=q) (by omega) (by omega) (@principal p _) (e:=1) (by decide)
    (fun x ↦ by simp [principal,hd])
  have V := marginal (p:=p) (q:=q) (by omega) (by omega) (χ p) (quadraticChar_sq_one hd) (fun x ↦ map_mul _ _ _)
  have W := marginal (p:=q) (q:=p) (by omega) (by omega) (χ q) (quadraticChar_sq_one hd') (fun x ↦ map_mul _ _ _)
  rw [zP,mul_zero] at U
  rw [zχ,mul_zero] at V
  rw [mass_symm] at W
  have H := mass_cell (q:=q) hr
  rw [mass_linear,U,V,map_one] at H
  simp only [mul_zero,sub_zero,zero_sub,one_mul,mul_one] at H
  rw [certificate_eq hp hq,BSDFivePairFamily.character]
  exact algebra (BSDEvenPrimeFamily.trace_mod_one ip hp) (single_three hq) hQ
    (quadraticChar_dichotomy hd') (quadraticChar_dichotomy hr) W H

private theorem squarefree_param {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=1) (hq : q%8=3) :
    Squarefree (p*q) :=
  (Nat.squarefree_mul ((Nat.coprime_primes ip iq).mpr (by omega))).mpr ⟨ip.squarefree,iq.squarefree⟩

theorem rank_order {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=1) (hq : q%8=3)
    (hN : ¬IsSquare (p:ZMod q)) :
    Module.finrank ℤ (BSDRankSampling.congruentCurve (p*q)).Point=0 ∧
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve (p*q)) L →
      meromorphicOrderAt L 1=0 := by
  have : Fact q.Prime := ⟨iq⟩
  have hs := squarefree_param ip iq hp hq
  have hc : BSDRankSampling.congruentCurve (p*q)=
      (⟨0,0,0,-((p:ℚ)*q)^2,0⟩ : WeierstrassCurve ℚ) := by
    unfold BSDRankSampling.congruentCurve; push_cast; rfl
  refine ⟨hc ▸ OMARS.leadS_finrank_pq_one_three ip iq hp hq hN,?_⟩
  intro L hL; apply (correct_order hs L hL).mp; apply (integer_criterion hs).mp
  have hχ : jacobiSym p q= -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr hN
  have H := residue ip iq hp hq; rw [if_pos hχ] at H; omega

/-- On every rational right-triangle area in this family, the shared vanishing
hypothesis holds modulo 32. -/
theorem triangle_mod_thirty_two {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=1) (hq : q%8=3)
    {a b c : ℚ} (ha : 0<a) (hb : 0<b) (ht : a^2+b^2=c^2) (hab : a*b=2*((p*q:ℕ):ℚ)) :
    integerCertificate (p*q)%32=0 := by
  have : Fact q.Prime := ⟨iq⟩
  obtain ⟨r,s,w,hs,hr,_,ho,he⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.exists_rs_of_isCongruent
      (squarefree_param ip iq hp hq) ⟨a,b,c,ha,hb,ht,hab⟩
  rw [residue ip iq hp hq,if_neg]
  intro hχ
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast] at hχ
  have hz := (rank_order ip iq hp hq (quadraticChar_neg_one_iff_not_isSquare.mp hχ)).1
  exact BSDTriangleRankZero.no_triangle (mul_ne_zero ip.ne_zero iq.ne_zero) hz hs hr ho he

theorem weakBSD {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=1) (hq : q%8=3)
    (hN : ¬IsSquare (p:ZMod q)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve (p*q)) := by
  have H := rank_order ip iq hp hq hN
  obtain ⟨L,_,_,hL,_⟩ := OMATW.hasseWeil_congruentNumberCurve _ (squarefree_param ip iq hp hq)
  exact ⟨L,hL,by rw [H.1,H.2 L hL]; rfl⟩

open BSDRankSampling BSDTwoIsogenyMap WeierstrassCurve.Affine

theorem four_models {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=1) (hq : q%8=3)
    (hN : ¬IsSquare (p:ZMod q)) :
    let n : ℚ := (p*q:ℕ)
    NumberField.WeakBSD (congruentCurve (p*q)) ∧ NumberField.WeakBSD (M 0 (4*n^2)) ∧
    NumberField.WeakBSD (M (-6*n) (n^2)) ∧ NumberField.WeakBSD (M (6*n) (n^2)) := by
  have : NeZero (p*q) := ⟨(squarefree_param ip iq hp hq).ne_zero⟩
  have H := weakBSD ip iq hp hq hN
  exact ⟨H,(BSDMarkedPartners.congruent_partners _).mp H⟩

/-- For fixed q the class 6q−1 modulo 8q gives p = 1 modulo 8 and (p/q) = −1. -/
theorem infinite_partners {q : ℕ} (iq : q.Prime) (hq : q%8=3) :
    {p : ℕ | p.Prime ∧ p%8=1 ∧ ¬IsSquare (p:ZMod q) ∧
      NumberField.WeakBSD (congruentCurve (p*q))}.Infinite := by
  have : Fact q.Prime := ⟨iq⟩
  let a := 6*q-1
  have ha : a+1=6*q := by dsimp [a]; omega
  have haq : a.Coprime q := by
    apply Nat.Coprime.symm
    apply iq.coprime_iff_not_dvd.mpr; intro h
    have hd : q∣a+1 := ha ▸ dvd_mul_left q 6
    have : q∣1 := (Nat.dvd_add_right h).mp hd
    exact iq.not_dvd_one this
  have hc2 : a.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hc : a.Coprime (8*q) := (show a.Coprime 8 from hc2.pow_right 3).mul_right haq
  rw [Set.infinite_iff_exists_gt]; intro n
  obtain ⟨p,hn,ip,hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime _ _).mpr hc) n
  have hmod := (ZMod.natCast_eq_natCast_iff p a (8*q)).mp hpa
  have ha8 := hmod.of_dvd (dvd_mul_right 8 q)
  have hap := (ZMod.natCast_eq_natCast_iff p a q).mpr (hmod.of_dvd (dvd_mul_left q 8))
  change p%8=a%8 at ha8
  have hp : p%8=1 := by omega
  have hz : (a:ZMod q)= -1 := by
    have H := congrArg (fun z : ℕ ↦ (z:ZMod q)) ha; push_cast at H
    exact eq_neg_of_add_eq_zero_left (by simpa using H)
  have hnq : ¬IsSquare (p:ZMod q) := by
    rw [hap,hz]; apply quadraticChar_neg_one_iff_not_isSquare.mp
    simpa [legendreSym] using (legendreSym.at_neg_one (p:=q) (by omega)).trans (ZMod.χ₄_nat_three_mod_four (by omega))
  exact ⟨p,⟨ip,hp,hnq,weakBSD ip iq hp hq hnq⟩,hn⟩

end BSDOddPairFamily

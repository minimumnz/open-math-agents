import BSDFivePairFamily

/-! When p is 5 and q is 1 modulo 8, the central certificate at 2pq detects
the mutual quadratic character modulo 32. The nonsquare case gives weak BSD. -/
namespace BSDMixedPairFamily
open BSDFivePairQuadrant BSDFivePairHecke BSDFivePairFamily BSDEvenPrimeFamily
open BSDJacobiPeriods BSDCuspEvaluator BSDCentralValueAlgorithm OMACM8

private theorem raw_one {q : ℕ} [iq : Fact q.Prime] (hq : q%8=1) (x : ZMod q) : raw q x%4=1 := by
  by_cases hz : x=0
  · subst x
    simp only [raw,ZMod.val_zero,Nat.cast_zero,zero_div,add_zero]; decide +kernel
  have hv : x.val≠0 := by simpa using hz
  have hc : Nat.Coprime x.val q := (iq.out.coprime_iff_not_dvd.mpr (by
    intro hd; exact hv (Nat.eq_zero_of_dvd_of_lt hd x.val_lt))).symm
  exact BSDEighthReciprocity.real_mod_four (n:=(q:ℤ)) (a:=(x.val:ℤ)) (by omega) hc.isCoprime

theorem single_sum {q : ℕ} [iq : Fact q.Prime] (hq : q%8=1) :
    (∑ x : ZMod q, χ q x*raw q x)%8=0 := by
  have h0 : raw q 0=1 := by simp only [raw,ZMod.val_zero,Nat.cast_zero,zero_div,add_zero]; decide +kernel
  have hU := row (p:=q) (q:=q) (show q%4=1 by omega) 0
  have he (y : ZMod q) : pair (0:ZMod q) y=raw q y := by
    simp only [pair,pt,ZMod.val_zero,Nat.cast_zero,zero_div,add_zero,rawAt,raw]
  simp only [he,sum_principal,mul_zero,h0,mul_one,translatedTrace,if_neg (show q%8≠5 by omega)] at hU
  have ht := trace_mod_one iq.out hq
  have hχ : (∑ x : ZMod q, χ q x)=0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have H : (∑ x : ZMod q, (χ q x+1)*raw q x) ≡ (∑ x : ZMod q, (χ q x+1)) [ZMOD 8] := by
    apply Int.ModEq.sum; intro x _
    by_cases hx : x=0
    · subst x; rw [h0,mul_one]
    · rcases quadraticChar_dichotomy hx with ha|ha <;> change χ q x=_ at ha <;> rw [ha] <;>
        have := raw_one hq x <;> change _%8=_%8 <;> omega
  simp only [add_mul,one_mul,Finset.sum_add_distrib,hχ,zero_add,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at H
  change _%8=_%8 at H; omega

private theorem algebra {A B X Y Q U V W S e : ℤ} (ha : A%8=6) (hb : B%8=2)
    (hx : X%8=4) (hy : Y%8=0) (hq : Q%8=0) (he : e=1 ∨ e= -1)
    (hu : U=(-A-2)*(B-2)) (hv : V=(B*e-2)*X) (hw : W=(-A*e-2)*Y)
    (hs : U-e*V-e*W+e*e*S=4*Q) : S%32 = if e= -1 then 16 else 0 := by
  have a : A=8*(A/8)+6 := by omega
  have b : B=8*(B/8)+2 := by omega
  have x : X=8*(X/8)+4 := by omega
  have y : Y=8*(Y/8) := by omega
  have q : Q=8*(Q/8) := by omega
  rw [hu,hv,hw,a,b,x,y,q] at hs
  rcases he with rfl|rfl <;> norm_num <;> ring_nf at hs <;> omega

theorem residue {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=5) (hq : q%8=1) :
    integerCertificate (2*p*q)%32 = if jacobiSym q p= -1 then 16 else 0 := by
  have : Fact p.Prime := ⟨ip⟩
  have : Fact q.Prime := ⟨iq⟩
  have hne : p≠q := by omega
  let e : ℤ := χ p q
  have eqe : χ q p=e := (inter (by omega : p%4=1) (by omega : q%4=1)).symm
  have he := quadraticChar_dichotomy (ZMod.prime_ne_zero p q hne)
  have hsq : e^2=1 := quadraticChar_sq_one (ZMod.prime_ne_zero p q hne)
  let X := ∑ x : ZMod p, χ p x*raw p x
  let Y := ∑ y : ZMod q, χ q y*raw q y
  have hx : X%8=4 := by dsimp only [X,χ]; rw [← character_sum]; exact signed hp
  have hy : Y%8=0 := single_sum hq
  have hV := marginal_general hne (show q%4=1 by omega) (χ p) hsq (fun x ↦ map_mul _ _ x)
  have hW := marginal hne.symm hp (χ q) hsq (fun y ↦ by rw [map_mul,eqe])
  rw [mass_symm] at hW
  have hU := marginal_general hne (show q%4=1 by omega) (@principal p _) (e:=1) (by decide)
    (fun x ↦ by simp [principal,ZMod.prime_ne_zero p q hne])
  simp only [translatedTrace,if_neg (show q%8≠5 by omega)] at hV hU
  rw [sum_principal,unsigned hp,show raw p 0=1 by
    simp only [raw,ZMod.val_zero,Nat.cast_zero,zero_div,add_zero]; decide +kernel] at hU
  have H := mass_cell (p:=p) (q:=q) hne
  rw [mass_linear,eqe] at H
  have hJ : jacobiSym q p=e := by rw [← jacobiSym.legendreSym.to_jacobiSym]; simp [e,legendreSym]
  rw [certificate_eq hne (by omega) (by omega),hJ]
  apply algebra (Q:=∑ x : Cell (q:ZMod p), ∑ y : Cell (p:ZMod q), pair x.val y.val)
    (trace_mod ip hp) (trace_mod_one iq hq) hx hy (mixed_quadrant hne hp hq) he ?_ hV hW H
  rw [hU]; ring

theorem rank_order {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=5) (hq : q%8=1)
    (hN : ¬IsSquare (q:ZMod p)) :
    Module.finrank ℤ (BSDRankSampling.congruentCurve (2*p*q)).Point=0 ∧
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve (2*p*q)) L →
      meromorphicOrderAt L 1=0 := by
  have : Fact p.Prime := ⟨ip⟩
  have hs := squarefree_param ip iq (by omega) (by omega) (by omega)
  have hc : BSDRankSampling.congruentCurve (2*p*q)=
      (⟨0,0,0,-(2*(q:ℚ)*p)^2,0⟩ : WeierstrassCurve ℚ) := by
    unfold BSDRankSampling.congruentCurve; push_cast; congr 2; ring
  refine ⟨hc ▸ OMARS.leadS_finrank_two_pq_one_five iq ip hq hp hN,?_⟩
  intro L hL; apply (correct_order hs L hL).mp; apply (integer_criterion hs).mp
  have hχ : jacobiSym q p= -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr hN
  have H := residue ip iq hp hq
  rw [if_pos hχ] at H; omega

theorem weakBSD {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=5) (hq : q%8=1)
    (hN : ¬IsSquare (q:ZMod p)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve (2*p*q)) := by
  have hs := squarefree_param ip iq (by omega) (by omega) (by omega)
  obtain ⟨L,_,_,hL,_⟩ := OMATW.hasseWeil_congruentNumberCurve _ hs
  obtain ⟨hr,ho⟩ := rank_order ip iq hp hq hN
  exact ⟨L,hL,by rw [hr,ho L hL]; rfl⟩

open WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap in
theorem four_models {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=5) (hq : q%8=1)
    (hN : ¬IsSquare (q:ZMod p)) :
    let n : ℚ := (2*p*q:ℕ)
    NumberField.WeakBSD (congruentCurve (2*p*q)) ∧ NumberField.WeakBSD (M 0 (4*n^2)) ∧
    NumberField.WeakBSD (M (-6*n) (n^2)) ∧ NumberField.WeakBSD (M (6*n) (n^2)) := by
  have : NeZero (2*p*q) := ⟨(squarefree_param ip iq (by omega) (by omega) (by omega)).ne_zero⟩
  have H := weakBSD ip iq hp hq hN
  exact ⟨H,(BSDMarkedPartners.congruent_partners _).mp H⟩

/-- Each fixed prime p = 5 modulo 8 has infinitely many suitable prime partners.
The class q = 3p+2 modulo 8p is 1 modulo 8 and a nonsquare modulo p. -/
theorem infinite_partners {p : ℕ} (ip : p.Prime) (hp : p%8=5) :
    {q : ℕ | q.Prime ∧ q%8=1 ∧ ¬IsSquare (q:ZMod p) ∧
      WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve (2*p*q))}.Infinite := by
  have : Fact p.Prime := ⟨ip⟩
  let a := 2+3*p
  have h2p := (Nat.coprime_primes Nat.prime_two ip).mpr (show 2≠p by omega)
  have hcp : a.Coprime p := (Nat.coprime_add_mul_right_left 2 p 3).mpr h2p
  have hc2 : a.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by dsimp [a]; omega))
  have hc : a.Coprime (8*p) := (show a.Coprime 8 from hc2.pow_right 3).mul_right hcp
  rw [Set.infinite_iff_exists_gt]; intro n
  obtain ⟨q,hn,iq,hqa⟩ := Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime _ _).mpr hc) n
  have hmod := (ZMod.natCast_eq_natCast_iff q a (8*p)).mp hqa
  have ha8 := hmod.of_dvd (dvd_mul_right 8 p)
  have hap := (ZMod.natCast_eq_natCast_iff q a p).mpr (hmod.of_dvd (dvd_mul_left p 8))
  change q%8=(2+3*p)%8 at ha8
  have hq : q%8=1 := by omega
  have hχ : χ p 2= -1 := by
    have ht := legendreSym.at_two (p:=p) (by omega)
    rw [ZMod.χ₈_nat_mod_eight,hp] at ht
    simpa [legendreSym,χ] using ht
  have hN : ¬IsSquare (q:ZMod p) := by
    rw [hap]; simpa [a] using quadraticChar_neg_one_iff_not_isSquare.mp hχ
  exact ⟨q,⟨iq,hq,hN,weakBSD ip iq hp hq hN⟩,hn⟩

end BSDMixedPairFamily

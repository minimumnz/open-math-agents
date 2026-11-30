import BSDFivePairHecke
import BSDEvenSemiprimeChecks

/-! Central nonvanishing for every even congruent-number parameter whose two
odd prime factors are distinct and both five modulo eight. -/
namespace BSDFivePairFamily
open BSDFivePairHecke BSDFivePairQuadrant BSDEvenPrimeFamily BSDJacobiPeriods
open BSDCuspEvaluator BSDCentralValueAlgorithm OMACM8

theorem inter {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p%4=1) (hq : q%4=1) :
    χ p q=χ q p := by
  have h := jacobiSym.quadratic_reciprocity_one_mod_four (a:=q) (b:=p) (by omega) (Nat.odd_iff.mpr (by omega))
  simpa only [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,χ] using h

private theorem product_mod {A B X Y Q U V W S e : ℤ} (ha : A%8=6) (hb : B%8=6)
    (hx : X%8=4) (hy : Y%8=4) (hq : Q%8=4) (he : e=1 ∨ e= -1)
    (hu : U=(-A-2)*(-B-2)) (hv : V=(-B*e-2)*X) (hw : W=(-A*e-2)*Y)
    (hs : U-e*V-e*W+e*e*S=4*Q) : S%32=16 := by
  have a : A=8*(A/8)+6 := by omega
  have b : B=8*(B/8)+6 := by omega
  have x : X=8*(X/8)+4 := by omega
  have y : Y=8*(Y/8)+4 := by omega
  have q : Q=8*(Q/8)+4 := by omega
  rw [hu,hv,hw,a,b,x,y,q] at hs
  rcases he with rfl|rfl <;> ring_nf at hs <;> omega

theorem signed_pair {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hp : p%8=5) (hq : q%8=5) : (mass (χ p) (χ q))%32=16 := by
  let e : ℤ := χ p q
  have eqe : χ q p=e := (inter (by omega : p%4=1) (by omega : q%4=1)).symm
  have he := quadraticChar_dichotomy (ZMod.prime_ne_zero p q hne)
  have hsq : e^2=1 := quadraticChar_sq_one (ZMod.prime_ne_zero p q hne)
  let X := ∑ x : ZMod p, χ p x*raw p x
  let Y := ∑ y : ZMod q, χ q y*raw q y
  have hx : X%8=4 := by dsimp only [X,χ]; rw [← character_sum]; exact signed hp
  have hy : Y%8=4 := by dsimp only [Y,χ]; rw [← character_sum]; exact signed hq
  have hV := marginal hne hq (χ p) hsq (fun x ↦ map_mul _ _ x)
  have hW := marginal hne.symm hp (χ q) hsq (fun y ↦ by rw [map_mul,eqe])
  rw [mass_symm] at hW
  have hU := marginal hne hq (@principal p _) (e:=1) (by decide) (fun x ↦ by
    simp [principal,ZMod.prime_ne_zero p q hne])
  rw [sum_principal,unsigned hp,show raw p 0=1 by
    simp only [raw,ZMod.val_zero,Nat.cast_zero,zero_div,add_zero]; decide +kernel] at hU
  have H := mass_cell (p:=p) (q:=q) hne
  rw [mass_linear,eqe] at H
  apply product_mod (Q:=∑ x : Cell (q:ZMod p), ∑ y : Cell (p:ZMod q), pair x.val y.val)
    (trace_mod ip.out hp) (trace_mod iq.out hq) hx hy (quadrant hne hp hq) he ?_ hV hW H
  rw [hU]; ring

private theorem fin_sum {n : ℕ} [NeZero n] (f : ZMod n → ℤ) :
    (∑ x : Fin n, f (x.val:ZMod n))=∑ x, f x :=
  (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f (i:ZMod n)) n).trans (OMABL.leadB_sum_range_zmod n f)

private theorem character {p : ℕ} [Fact p.Prime] (x : ℕ) : jacobiSym x p=χ p (x:ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]; simp [legendreSym,χ]

theorem certificate_eq {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hp : p%4=1) (hq : q%4=1) : integerCertificate (2*p*q)=mass (χ p) (χ q) := by
  have hN : (p*q)%4=1 := by rw [Nat.mul_mod,hp,hq]
  have h2 : (2*p*q)%8=2 := by rw [mul_assoc]; omega
  have hCRT := merge ip.out.pos iq.out.pos ((Nat.coprime_primes ip.out iq.out).mpr hne) (1/8)
  have hχ : jacobiSym q p*jacobiSym p q=1 := by
    rw [character,character,inter hp hq,← sq]
    exact quadraticChar_sq_one (ZMod.prime_ne_zero q p hne.symm)
  rw [hχ,Int.cast_one,one_mul] at hCRT
  have mul_coord (t : ℤ) (z : GaussianInt) : coord false ((t:GaussianInt)*z)=t*coord false z := by simp [coord]
  let f (x : ZMod p) (y : ZMod q) := χ p x*χ q y*pair x y
  have ht (x : Fin p) (y : Fin q) : jacobiSym x.val p*(jacobiSym y.val q*
      coord false (evaluate (1/8+(x.val:ℚ)/p+(y.val:ℚ)/q)))= f x.val y.val := by
    simp only [f,character,pair,pt,ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt,
      rawAt,coord,Bool.false_eq_true,ite_false,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_assoc]
  have H' : integerSum false (p*q) (1/8)=mass (χ p) (χ q) := by
    rw [← coord_sum,hCRT,map_sum]
    simp only [mul_coord,coord_sum,integerSum,Finset.mul_sum,ht]
    change (∑ x : Fin p, ∑ y : Fin q, f x.val y.val)=_
    simp_rw [fin_sum]
    exact fin_sum (fun x : ZMod p ↦ ∑ y : ZMod q, f x y)
  have hc : integerCertificate (2*p*q)=integerSum false (p*q) (1/8) := by
    unfold integerCertificate; rw [if_neg (by omega),if_pos (by omega)]
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  rw [hc,H']

theorem nonvanishing {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q)
    (hp : p%8=5) (hq : q%8=5) : integerCertificate (2*p*q)%32=16 := by
  have : Fact p.Prime := ⟨ip⟩
  have : Fact q.Prime := ⟨iq⟩
  rw [certificate_eq hne (by omega) (by omega)]
  exact signed_pair hne hp hq

theorem squarefree_param {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q)
    (hp : p%4=1) (hq : q%4=1) : Squarefree (2*p*q) := by
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two ip).mpr (by omega)
  have cq : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two iq).mpr (by omega)
  exact (Nat.squarefree_mul (cq.mul_left ((Nat.coprime_primes ip iq).mpr hne))).mpr
    ⟨(Nat.squarefree_mul cp).mpr ⟨Nat.prime_two.squarefree,ip.squarefree⟩,iq.squarefree⟩

theorem rank_order {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q)
    (hp : p%8=5) (hq : q%8=5) :
    Module.finrank ℤ (BSDRankSampling.congruentCurve (2*p*q)).Point=0 ∧
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve (2*p*q)) L →
      meromorphicOrderAt L 1=0 := by
  have hs := squarefree_param ip iq hne (by omega) (by omega)
  have hc : BSDRankSampling.congruentCurve (2*p*q)=
      (⟨0,0,0,-(2*(p:ℚ)*q)^2,0⟩ : WeierstrassCurve ℚ) := by
    unfold BSDRankSampling.congruentCurve; push_cast; rfl
  refine ⟨hc ▸ OMARS.leadS_finrank_two_pq ip iq hp hq hne,?_⟩
  intro L hL; apply (correct_order hs L hL).mp
  apply (integer_criterion hs).mp
  have := nonvanishing ip iq hne hp hq; omega

theorem weakBSD {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q)
    (hp : p%8=5) (hq : q%8=5) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve (2*p*q)) := by
  have H := rank_order ip iq hne hp hq
  have hs := squarefree_param ip iq hne (by omega) (by omega)
  obtain ⟨L,_,_,hL,_⟩ := OMATW.hasseWeil_congruentNumberCurve _ hs
  exact ⟨L,hL,by rw [H.1,H.2 L hL]; rfl⟩

open BSDFivePairQuadrant BSDRankSampling BSDTwoIsogenyMap WeierstrassCurve.Affine

theorem four_models {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q)
    (hp : p%8=5) (hq : q%8=5) :
    let n : ℚ := (2*p*q:ℕ)
    NumberField.WeakBSD (congruentCurve (2*p*q)) ∧ NumberField.WeakBSD (M 0 (4*n^2)) ∧
    NumberField.WeakBSD (M (-6*n) (n^2)) ∧ NumberField.WeakBSD (M (6*n) (n^2)) := by
  have : NeZero (2*p*q) := ⟨(squarefree_param ip iq hne (by omega) (by omega)).ne_zero⟩
  have H := weakBSD ip iq hne hp hq
  exact ⟨H,(BSDMarkedPartners.congruent_partners _).mp H⟩

theorem infinite_multiples {p : ℕ} (ip : p.Prime) (hp : p%8=5) :
    {n : ℕ | ∃ q : ℕ, q.Prime ∧ q%8=5 ∧ p≠q ∧ n=2*p*q ∧ NumberField.WeakBSD (congruentCurve n)}.Infinite := by
  have hi := BSDEvenPrimeFamily.infinite_parameters.sdiff (Set.finite_singleton p)
  have inj : Function.Injective (fun q : ℕ ↦ 2*p*q) := fun x y h ↦ Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) ip.pos) h
  apply (hi.image inj.injOn).mono
  rintro n ⟨q,hq,rfl⟩
  exact ⟨q,hq.1.1,hq.1.2.1,fun h ↦ hq.2 h.symm,rfl,weakBSD ip hq.1.1 (fun h ↦ hq.2 h.symm) hp hq.1.2.1⟩

end BSDFivePairFamily

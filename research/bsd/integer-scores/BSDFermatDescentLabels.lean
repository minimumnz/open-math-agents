import BSDPureCubicIdealParity

/-! A finite set of labels for integral descent elements on odd squarefree
Fermat twists. Each prime divisor of the twist contributes a choice of no
root or one cube root of two in its residue field. -/
namespace BSDFermatDescentLabels
open BSDPureCubicField BSDPureCubicIntegers BSDPureCubicResidues BSDPureCubicIdealParity
open scoped NumberField nonZeroDivisors
noncomputable section

abbrev Roots (p : ℕ) := {x : ZMod p // x^3=2}
abbrev Label (D : ℤ) := (q : D.natAbs.primeFactors) → Option (Roots q.val)

structure Data (D : ℤ) (z : R) where
  g : ℕ
  k : ℤ
  s : ℤ
  divides : g∣D.natAbs
  sf : Squarefree g
  primitive : Primitive k s
  ne : linear k s≠0
  value : z=(g:R)*element k s 0
  parity : ∀ p : ℕ, (linear k s).absNorm.factorization p%2=g.factorization p

theorem of_point {D m y : ℤ} {n : ℕ} (hs : Squarefree D.natAbs) (hc : m.natAbs.Coprime n)
    (hz : element m (2*D*n^2) 0≠0) (eqn : y^2=m^3+2*(2*D*(n:ℤ)^2)^3) :
    Nonempty (Data D (element m (2*D*n^2) 0)) := by
  have hpos : 0<Int.gcd m D := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hs.ne_zero)
  obtain ⟨g,k,d,hg,cop,hm,hD⟩ := Int.exists_gcd_one' hpos
  let s : ℤ := 2*d*n^2
  have hdvd : g∣D.natAbs := ⟨d.natAbs,by rw [hD,Int.natAbs_mul]; simp [mul_comm]⟩
  have sf := hs.squarefree_of_dvd hdvd
  have hval : element m (2*D*n^2) 0=(g:R)*element k s 0 := by
    rw [hm,hD]; unfold s element; push_cast; ring
  have hne : element k s 0≠0 := by intro h; rw [hval,h,mul_zero] at hz; exact hz rfl
  have hi : linear k s≠0 := by simpa only [linear,Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot] using hne
  have kc : k.natAbs.Coprime n := hc.of_dvd_left ⟨g,by rw [hm,Int.natAbs_mul]; simp⟩
  have prim : Primitive k s := by
    intro p hp h2
    let : Fact p.Prime := ⟨hp⟩
    by_cases he : (k:ZMod p)=0
    · right
      have pk : p∣k.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he)
      have h₂ : (2:ZMod p)≠0 := fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff ..).mp (show ((2:ℕ):ZMod p)=0 from h)))
      have hn : (n:ZMod p)≠0 := fun h ↦ (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pk,(ZMod.natCast_eq_zero_iff ..).mp h⟩) kc
      have hd : (d:ZMod p)≠0 := fun h ↦ (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp,pk,Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)⟩) (show k.natAbs.Coprime d.natAbs from cop)
      dsimp [s]; push_cast; exact mul_ne_zero (mul_ne_zero h₂ hd) (pow_ne_zero _ hn)
    · exact Or.inl he
  refine ⟨⟨g,k,s,hdvd,sf,prim,hi,hval,?_⟩⟩
  have eq : y^2=(g:ℤ)^3*Algebra.norm ℤ (element k s 0) := by
    rw [norm_int]; rw [eqn,hm,hD]; dsimp [s,normForm]; ring
  have absEq := congrArg Int.natAbs eq
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,←Ideal.absNorm_span_singleton] at absEq
  have nz := Ideal.absNorm_ne_zero_of_nonZeroDivisors (show (Ideal R)⁰ from ⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩)
  intro p
  have h := congrArg (fun a : ℕ ↦ a.factorization p) absEq
  simp only [Nat.factorization_mul (pow_ne_zero 3 hg.ne') nz,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at h
  have small := sf.natFactorization_le_one p
  change (linear k s).absNorm.factorization p%2=_
  change 2*y.natAbs.factorization p=3*g.factorization p+(linear k s).absNorm.factorization p at h
  omega

def atZero (D : ℤ) : Data D 1 where
  g := 1
  k := 1
  s := 0
  divides := one_dvd _
  sf := squarefree_one
  primitive := fun p hp _ ↦ by let : Fact p.Prime := ⟨hp⟩; left; simp
  ne := by simp [linear,element]
  value := by simp [element]
  parity := by simp [linear,element]

private theorem cube {D : ℤ} {z : R} (v : Data D z) {p : ℕ} (hp : p.Prime) (hd : p∣v.g) :
    (residue p v.k v.s)^3=2 := by
  let : Fact p.Prime := ⟨hp⟩
  have H := v.parity p
  rw [Nat.factorization_eq_one_of_squarefree v.sf hp hd] at H
  obtain ⟨P,hP,hdP,hn⟩ := above v.primitive v.ne hp (by omega : (linear v.k v.s).absNorm.factorization p≠0)
  let r := residue p v.k v.s
  have m := (describe v.primitive hP hdP).2
  rw [hn] at m
  have hmem : element (-(r.val:ℤ)) 1 0∈P := (m _ _ _).mpr (by simp [r])
  let := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  let := Ideal.Quotient.field P
  have hch : (p:R)∈P := hn ▸ P.absNorm_mem
  let : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero (R:=R ⧸ P) hp).mpr
    (by simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hch)
  let j := ZMod.castHom (dvd_refl p) (R ⧸ P)
  have heq := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have heval : Ideal.Quotient.mk P root=j r := by
    have h : -(r.val:R ⧸ P)+Ideal.Quotient.mk P root=0 := by
      simpa only [element,Int.cast_neg,Int.cast_natCast,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,
        map_add,map_neg,map_natCast] using heq
    have cast : j r=(r.val:R ⧸ P) := by rw [←map_natCast j r.val,ZMod.natCast_zmod_val]
    rw [cast]; linear_combination h
  apply j.injective
  change j (r^3)=j 2
  rw [j.map_pow,←heval,←map_pow,root_cube,map_ofNat,map_ofNat]

def label {D : ℤ} {z : R} (v : Data D z) : Label D := fun p ↦
  if h : p.val∣v.g then some ⟨_,cube v (Nat.prime_of_mem_primeFactors p.property) h⟩ else none

theorem same {D : ℤ} {z w : R} (hd : D.natAbs≠0) (v : Data D z) (u : Data D w) (h : label v=label u)
    (P : Ideal R) : exponent (Ideal.span {z}) P%2=exponent (Ideal.span {w}) P%2 := by
  have divs (p : ℕ) (hp : p.Prime) : p∣v.g ↔ p∣u.g := by
    by_cases H : p∣D.natAbs
    · let i : D.natAbs.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,H,hd⟩⟩
      have e := congrFun h i
      by_cases a : p∣v.g <;> by_cases b : p∣u.g <;> simp_all [label,i]
    · exact iff_of_false (fun e ↦ H (e.trans v.divides)) (fun e ↦ H (e.trans u.divides))
  have hg : v.g=u.g := by
    apply Nat.factorization_inj v.sf.ne_zero u.sf.ne_zero
    ext p
    by_cases hp : p.Prime
    · by_cases hv : p∣v.g
      · rw [Nat.factorization_eq_one_of_squarefree v.sf hp hv,Nat.factorization_eq_one_of_squarefree u.sf hp ((divs p hp).mp hv)]
      · rw [Nat.factorization_eq_zero_of_not_dvd hv,Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hv ((divs p hp).mpr h))]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hr := same_parity v.primitive u.primitive v.ne u.ne
    (fun p ↦ (v.parity p).trans (hg ▸ (u.parity p).symm)) (P:=P)
  have eq : exponent (linear v.k v.s) P%2=exponent (linear u.k u.s) P%2 := by
    apply hr
    intro p hp ho
    have hv : p∣v.g := by
      by_contra hn
      rw [v.parity,Nat.factorization_eq_zero_of_not_dvd hn] at ho
      contradiction
    have hu := (divs p hp).mp hv
    let i : D.natAbs.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hv.trans v.divides,hd⟩⟩
    have e := congrFun h i
    simp only [label,show i.val=p from rfl,dif_pos hv,dif_pos hu,Option.some.injEq,Subtype.mk.injEq] at e
    exact e
  have nz : Ideal.span {(v.g:R)}≠0 := by simpa using v.sf.ne_zero
  rw [v.value,u.value,←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
    exponent_mul nz v.ne,exponent_mul (hg ▸ nz) u.ne,←hg]
  omega


end
end BSDFermatDescentLabels

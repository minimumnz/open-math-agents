import BSDTriangleSymbol

/-! Collapse the iterated quadratic twists to a single sum of rational-cusp periods. -/
namespace BSDJacobiPeriods
open BSDIteratedBirch BSDCuspEvaluator BSDCentralValueAlgorithm
open scoped BigOperators

def sumAt (n : ℕ) (r : ℚ) : GaussianInt :=
  ∑ x : Fin n, (jacobiSym x.val n : GaussianInt) * evaluate (r+(x.val:ℚ)/n)

private def residue {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (z : Fin p × Fin q) :
    Fin (p*q) :=
  ⟨(z.1.val*q+z.2.val*p) % (p*q), Nat.mod_lt _ (Nat.mul_pos hp hq)⟩

private theorem residue_left {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (z : Fin p × Fin q) :
    (residue hp hq z).val ≡ z.1.val*q [MOD p] :=
  ((Nat.mod_modEq _ (p*q)).of_dvd (dvd_mul_right p q)).trans
    (Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _))

private theorem residue_right {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (z : Fin p × Fin q) :
    (residue hp hq z).val ≡ z.2.val*p [MOD q] :=
  ((Nat.mod_modEq _ (p*q)).of_dvd (dvd_mul_left q p)).trans
    (Nat.add_modEq_right_iff.mpr (dvd_mul_left _ _))

private theorem bijective_residue {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    Function.Bijective (residue hp hq) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_,by simp⟩
  intro x y h
  apply Prod.ext <;> apply Fin.ext
  · have H := (residue_left hp hq x).symm.trans (h ▸ residue_left hp hq y)
    exact (Nat.ModEq.cancel_right_of_coprime hc H).eq_of_lt_of_lt x.1.isLt y.1.isLt
  · have H := (residue_right hp hq x).symm.trans (h ▸ residue_right hp hq y)
    exact (Nat.ModEq.cancel_right_of_coprime hc.symm H).eq_of_lt_of_lt x.2.isLt y.2.isLt

private theorem jacobi_congr {a b m : ℕ} (h : a ≡ b [MOD m]) :
    jacobiSym a m = jacobiSym b m := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

private theorem weight_residue {p q : ℕ} (hp : 0<p) (hq : 0<q) (z : Fin p × Fin q) :
    jacobiSym (residue hp hq z).val (p*q) =
      (jacobiSym q p * jacobiSym p q) * jacobiSym z.1.val p * jacobiSym z.2.val q := by
  rw [jacobiSym.mul_right' _ hp.ne' hq.ne',jacobi_congr (residue_left hp hq z),
    jacobi_congr (residue_right hp hq z)]
  push_cast
  rw [jacobiSym.mul_left,jacobiSym.mul_left]
  ring

theorem evaluate_period (r : ℚ) (k : ℤ) : evaluate (r+(k:ℚ)) = evaluate r := by
  apply GaussianInt.toComplex_injective
  rw [correct,correct,BSDReflectedCusps.periodic]

private theorem cusp_residue {p q : ℕ} (hp : 0<p) (hq : 0<q)
    (r : ℚ) (z : Fin p × Fin q) :
    evaluate (r+((residue hp hq z).val:ℚ)/(p*q)) =
      evaluate (r+(z.1.val:ℚ)/p+(z.2.val:ℚ)/q) := by
  let raw := z.1.val*q+z.2.val*p
  let k := raw/(p*q)
  have hn : (residue hp hq z).val+(p*q)*k = raw := Nat.mod_add_div _ _
  have hQ := congrArg (Nat.cast : ℕ → ℚ) hn
  dsimp only [raw] at hQ
  push_cast at hQ
  have he : r+(z.1.val:ℚ)/p+(z.2.val:ℚ)/q =
      (r+((residue hp hq z).val:ℚ)/(p*q))+((k:ℤ):ℚ) := by
    push_cast
    field_simp
    linear_combination -hQ
  rw [he,evaluate_period]

theorem merge {p q : ℕ} (hp : 0<p) (hq : 0<q) (hc : p.Coprime q) (r : ℚ) :
    sumAt (p*q) r = ((jacobiSym q p * jacobiSym p q : ℤ) : GaussianInt) *
      ∑ x : Fin p, (jacobiSym x.val p : GaussianInt) * sumAt q (r+(x.val:ℚ)/p) := by
  classical
  let e := Equiv.ofBijective (residue hp hq) (bijective_residue hp hq hc)
  let g (i : Fin (p*q)) := (jacobiSym i.val (p*q) : GaussianInt) * evaluate (r+(i.val:ℚ)/(p*q))
  have eqsum : sumAt (p*q) r = ∑ z : Fin p × Fin q, g (e z) := by
    simpa only [sumAt,g,Nat.cast_mul] using (Equiv.sum_comp e g).symm
  rw [eqsum,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [sumAt,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  change (jacobiSym (residue hp hq (x,y)).val (p*q):GaussianInt) *
      evaluate (r+((residue hp hq (x,y)).val:ℚ)/(p*q)) = _
  rw [weight_residue,cusp_residue]
  push_cast; ring

/-- The CRT change of variables contributes a sign for each pair of prime factors. -/
def twistSign : List ℕ → ℤ
  | [] => 1
  | p :: ps => (jacobiSym ps.prod p * jacobiSym p ps.prod) * twistSign ps

theorem twistSign_sq (ps : List ℕ) (hs : Squarefree ps.prod) : twistSign ps ^ 2 = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hc,_,ht⟩ := Nat.squarefree_mul_iff (m:=p) (n:=ps.prod) |>.mp hs
    have h₁ := @jacobiSym.sq_one (ps.prod:ℤ) p hc.symm
    have h₂ := @jacobiSym.sq_one (p:ℤ) ps.prod hc
    simp only [twistSign,mul_pow,h₁,h₂,ih ht,one_mul]

theorem flatten (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hs : Squarefree ps.prod) (r : ℚ) :
    sumAt ps.prod r = (twistSign ps : GaussianInt) * transform evaluate ps r := by
  induction ps generalizing r with
  | nil =>
    change sumAt 1 r = (1:GaussianInt)*evaluate r
    rw [sumAt,Fin.sum_univ_one]; simp [jacobiSym.one_right]
  | cons p ps ih =>
    have h := hp p (by simp)
    have : Fact p.Prime := ⟨h⟩
    obtain ⟨hc,_,ht⟩ := Nat.squarefree_mul_iff (m:=p) (n:=ps.prod) |>.mp hs
    have H := ih (fun q hq ↦ hp q (by simp [hq])) ht
    rw [List.prod_cons,merge h.pos (Nat.pos_of_ne_zero ht.ne_zero) hc]
    simp only [H,twistSign,transform,weight_eq,jacobiSym.legendreSym.to_jacobiSym,Int.cast_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring

theorem sumAt_eq_zero_iff {n : ℕ} (hs : Squarefree n) (r : ℚ) :
    sumAt n r = 0 ↔ symbol n r = 0 := by
  have hprod := Nat.prod_primeFactorsList hs.ne_zero
  have hsq : Squarefree n.primeFactorsList.prod := by rwa [hprod]
  have H := flatten n.primeFactorsList (fun _ ↦ Nat.prime_of_mem_primeFactorsList) hsq r
  rw [hprod] at H
  have hsign := twistSign_sq _ hsq
  have hne : twistSign n.primeFactorsList ≠ 0 := by
    intro h; simp [h] at hsign
  rw [H,mul_eq_zero,or_iff_right (Int.cast_ne_zero.mpr hne)]
  rfl

/-- The flat test uses one residue variable, including at the shifted cusp for even twists. -/
def flatOrderZero (N : ℕ) : Bool :=
  if N%8=5 ∨ N%8=6 ∨ N%8=7 then false
  else if N%2=0 then decide (sumAt (N/2) (1/8)≠0) else decide (sumAt N 0≠0)

theorem agrees {N : ℕ} (hs : Squarefree N) : flatOrderZero N = orderZero N := by
  unfold flatOrderZero orderZero
  split_ifs with h h2
  · rfl
  · have hn : 2*(N/2)=N := by omega
    have hsq : Squarefree (N/2) := hs.squarefree_of_dvd ⟨2,by omega⟩
    simp only [ne_eq,sumAt_eq_zero_iff hsq]
  · simp only [ne_eq,sumAt_eq_zero_iff hs]

theorem squarefree_areaClass {r s : ℤ} (hs : 0<s) (hr : s<r) :
    Squarefree (BSDTriangleSymbol.areaClass r s) := by
  have h₁ : 0<r := by omega
  have h₂ : 0<r-s := by omega
  have h₃ : 0<r*s*(r-s)*(r+s) := by positivity
  obtain ⟨n,w,_,hw,he,hn⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr h₃.ne')
  unfold BSDTriangleSymbol.areaClass
  rw [← he,mul_comm (w^2),BSDTriangleSymbol.squarefreePart_mul_square hn hw.ne']
  exact hn

theorem arithmetic_iff_flat :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 ↔
    ∀ r s : ℤ, 0<s → s<r → flatOrderZero (BSDTriangleSymbol.areaClass r s) = false := by
  rw [BSDTriangleSymbol.arithmetic_iff_pairs]
  exact forall_congr' fun r ↦ forall_congr' fun s ↦ forall_congr' fun hs ↦
    forall_congr' fun hr ↦ by rw [agrees (squarefree_areaClass hs hr)]

theorem evaluate_neg (r : ℚ) : star (evaluate r) = evaluate (-r) := by
  apply GaussianInt.toComplex_injective
  rw [GaussianInt.toComplex_star,correct,correct,BSDReflectedCusps.reflected]

theorem evaluate_quarter (r : ℚ) : evaluate (r+1/4) = J*evaluate r := by
  apply GaussianInt.toComplex_injective
  rw [GaussianInt.toComplex_mul,coe_J,correct,correct]
  exact BSDCuspAction.unique (BSDReflectedCusps.good _) (by
    simpa [BSDCuspAction.Good] using OMABL.leadB_good_add_quarter OMABL.leadB_c_supp
      (BSDReflectedCusps.good r))

private theorem neg_lift {n : ℕ} (x : Fin n) :
    ∃ k : ℤ, ((-x).val:ℤ) = -(x.val:ℤ)+k*n := by
  rw [Fin.val_neg']
  by_cases h : x.val=0
  · exact ⟨0,by simp [h]⟩
  · have hx := x.isLt
    exact ⟨1,by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩

theorem reflect {n : ℕ} (ho : Odd n) (r : ℚ) :
    star (sumAt n r) = (ZMod.χ₄ n:GaussianInt)*sumAt n (-r) := by
  have : NeZero n := ⟨ho.pos.ne'⟩
  let f (x : Fin n) := (jacobiSym x.val n:GaussianInt)*evaluate (r+(x.val:ℚ)/n)
  have he := (Equiv.sum_comp (Equiv.neg (Fin n)) f).symm
  change star (∑ x : Fin n, f x) = _
  rw [he,star_sum,sumAt,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  obtain ⟨k,hk⟩ := neg_lift x
  have hj : jacobiSym (-x).val n = ZMod.χ₄ n*jacobiSym x.val n := by
    rw [hk,jacobiSym.mod_left' (a₂:=-(x.val:ℤ)) (by simp),jacobiSym.neg _ ho]
  have hQ : ((-x).val:ℚ) = -(x.val:ℚ)+(k:ℚ)*n := by exact_mod_cast hk
  have ha : -(r+((-x).val:ℚ)/n) = (-r+(x.val:ℚ)/n)+((-k:ℤ):ℚ) := by
    rw [hQ]; push_cast; field_simp [show (n:ℚ)≠0 by exact_mod_cast ho.pos.ne']; ring
  change star ((jacobiSym (-x).val n:GaussianInt)*evaluate (r+((-x).val:ℚ)/n)) = _
  rw [star_mul',star_intCast,evaluate_neg,ha,evaluate_period,hj]
  push_cast; ring

theorem quarter_sum (n : ℕ) (r : ℚ) : sumAt n (r+1/4) = J*sumAt n r := by
  simp only [sumAt,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [show r+1/4+(x.val:ℚ)/n = (r+(x.val:ℚ)/n)+1/4 by ring,evaluate_quarter]
  ring

theorem odd_components {n : ℕ} (ho : Odd n) :
    (n%4=1 → (sumAt n 0).im=0) ∧ (n%4=3 → (sumAt n 0).re=0) := by
  have H := reflect ho 0
  rw [neg_zero] at H
  constructor
  · intro h
    rw [ZMod.χ₄_nat_one_mod_four h,Int.cast_one,one_mul] at H
    have hi := congrArg Zsqrtd.im H
    rw [Zsqrtd.im_star] at hi; omega
  · intro h
    rw [ZMod.χ₄_nat_three_mod_four h,Int.cast_neg,Int.cast_one,neg_one_mul] at H
    have hr := congrArg Zsqrtd.re H
    rw [Zsqrtd.re_star,Zsqrtd.re_neg] at hr; omega

theorem even_components {n : ℕ} (h : n%4=1) :
    (sumAt n (1/8)).re = (sumAt n (1/8)).im := by
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have H := reflect ho (1/8)
  rw [ZMod.χ₄_nat_one_mod_four h,Int.cast_one,one_mul] at H
  have Q := quarter_sum n (-(1/8))
  norm_num at Q
  rw [← H] at Q
  simpa [J] using congrArg Zsqrtd.re Q

/-- An integer-valued cusp coordinate. Its sum can be taken directly over the
weighted residues, without computing a second coordinate. -/
def coord (imaginary : Bool) : GaussianInt →+ ℤ where
  toFun z := if imaginary then z.im else z.re
  map_zero' := by cases imaginary <;> rfl
  map_add' := by intro z w; cases imaginary <;> rfl

def integerSum (imaginary : Bool) (n : ℕ) (r : ℚ) : ℤ :=
  ∑ x : Fin n, jacobiSym x.val n * coord imaginary (evaluate (r+(x.val:ℚ)/n))

theorem coord_sum (b : Bool) (n : ℕ) (r : ℚ) :
    coord b (sumAt n r) = integerSum b n r := by
  rw [sumAt,map_sum,integerSum]
  apply Finset.sum_congr rfl; intro x _
  cases b <;> simp [coord]

def integerCertificate (N : ℕ) : ℤ :=
  if N%8=5 ∨ N%8=6 ∨ N%8=7 then 0
  else if N%2=0 then integerSum false (N/2) (1/8)
  else integerSum (decide (N%4=3)) N 0

theorem integer_criterion {N : ℕ} (hs : Squarefree N) :
    (integerCertificate N ≠ 0) ↔ orderZero N = true := by
  rw [← agrees hs]
  unfold integerCertificate flatOrderZero
  split_ifs with h h2
  · simp
  · rw [← coord_sum,decide_eq_true_eq]
    have h4d : ¬4∣N := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    have H := even_components (n:=N/2) (by omega)
    change (sumAt (N/2) (1/8)).re ≠ 0 ↔ sumAt (N/2) (1/8) ≠ 0
    contrapose!; constructor
    · intro hr; exact Zsqrtd.ext hr (H.symm.trans hr)
    · intro hz; rw [hz]; rfl
  · rw [← coord_sum,decide_eq_true_eq]
    have H := odd_components (n:=N) (Nat.odd_iff.mpr (by omega))
    by_cases h4 : N%4=3
    · simp only [h4,decide_true]
      change (sumAt N 0).im ≠ 0 ↔ sumAt N 0 ≠ 0
      contrapose!; constructor
      · intro hi; ext <;> simp [H.2 h4,hi]
      · intro hz; rw [hz]; rfl
    · simp only [decide_eq_false h4]
      change (sumAt N 0).re ≠ 0 ↔ sumAt N 0 ≠ 0
      contrapose!; constructor
      · intro hr; ext <;> simp [H.1 (by omega),hr]
      · intro hz; rw [hz]; rfl

theorem arithmetic_iff_integer :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 ↔
    ∀ r s : ℤ, 0<s → s<r → integerCertificate (BSDTriangleSymbol.areaClass r s) = 0 := by
  rw [BSDTriangleSymbol.arithmetic_iff_pairs]
  apply forall_congr'; intro r; apply forall_congr'; intro s
  apply forall_congr'; intro hs; apply forall_congr'; intro hr
  simpa using not_congr (integer_criterion (squarefree_areaClass hs hr)).symm

private theorem sum_pairs {n : ℕ} (ho : Odd n) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, f i) = f 0 +
      ∑ i ∈ Finset.range (n/2), (f (i+1)+f (n-(i+1))) := by
  let k := n/2
  have he : n=k+k+1 := by have := Nat.odd_iff.mp ho; dsimp [k]; omega
  calc
    _ = (∑ i ∈ Finset.range (k+k), f (i+1))+f 0 := by rw [he,Finset.sum_range_succ']
    _ = (∑ i ∈ Finset.range k, f (i+1))+(∑ i ∈ Finset.range k, f (k+i+1))+f 0 := by
      rw [Finset.sum_range_add]
    _ = _ := by
      rw [← Finset.sum_range_reflect (fun i ↦ f (k+i+1)) k,Finset.sum_add_distrib]
      have hh : (∑ j ∈ Finset.range k, f (k+(k-1-j)+1)) =
          ∑ j ∈ Finset.range k, f (n-(j+1)) := by
        apply Finset.sum_congr rfl; intro j hj; have := Finset.mem_range.mp hj; congr 1; omega
      rw [hh]; dsimp only [k]; ring

private theorem paired_integer {n : ℕ} (ho : Odd n) (hn : 1<n) (r : ℚ) (u : GaussianInt)
    (symm : ∀ t : ℚ, evaluate (r-t) = u*star (evaluate (r+t))) (b : Bool) :
    integerSum b n r = ∑ j ∈ Finset.range (n/2), jacobiSym (j+1:ℕ) n *
      (coord b (evaluate (r+((j+1:ℕ):ℚ)/n)) +
       ZMod.χ₄ n * coord b (u*star (evaluate (r+((j+1:ℕ):ℚ)/n)))) := by
  let f (i : ℕ) := jacobiSym i n * coord b (evaluate (r+(i:ℚ)/n))
  change (∑ x : Fin n, f x.val) = _
  rw [Fin.sum_univ_eq_sum_range, sum_pairs ho f]
  have hf : f 0 = 0 := by simp [f,jacobiSym.zero_left hn]
  rw [hf,zero_add]
  apply Finset.sum_congr rfl; intro j hj
  have hlt := Finset.mem_range.mp hj
  have h₁ : ((n-(j+1):ℕ):ℤ) = -(j+1:ℕ)+(n:ℤ) := by omega
  have h₂ : ((n-(j+1):ℕ):ℚ) = (n:ℚ)-((j+1:ℕ):ℚ) := by
    exact_mod_cast (show ((n-(j+1):ℕ):ℤ)=(n:ℤ)-((j+1:ℕ):ℤ) by omega)
  have hrat : r+((n-(j+1):ℕ):ℚ)/n = (r-((j+1:ℕ):ℚ)/n)+((1:ℤ):ℚ) := by
    rw [h₂]; push_cast; field_simp [show (n:ℚ)≠0 by exact_mod_cast ho.pos.ne']; ring
  dsimp only [f]
  rw [h₁,jacobiSym.mod_left' (a₁:=-((j+1:ℕ):ℤ)+(n:ℤ)) (a₂:=-((j+1:ℕ):ℤ)) (by simp),jacobiSym.neg _ ho,
    hrat,evaluate_period,symm]; ring

/-- Only one evaluation per pair of opposite residues is needed. -/
def halfInteger (n : ℕ) (r : ℚ) (coordinate : GaussianInt → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (n/2), jacobiSym (j+1:ℕ) n * coordinate (evaluate (r+((j+1:ℕ):ℚ)/n))

theorem half_real {n : ℕ} (h : n%4=1) (hn : 1<n) :
    integerSum false n 0 = 2*halfInteger n 0 Zsqrtd.re := by
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  rw [paired_integer ho hn 0 1 (fun t ↦ by simp [evaluate_neg]) false,halfInteger,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp [coord,ZMod.χ₄_nat_one_mod_four h]; ring

theorem half_imaginary {n : ℕ} (h : n%4=3) :
    integerSum true n 0 = 2*halfInteger n 0 Zsqrtd.im := by
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  rw [paired_integer ho (by omega) 0 1 (fun t ↦ by simp [evaluate_neg]) true,
    halfInteger,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp [coord,ZMod.χ₄_nat_three_mod_four h]; ring

theorem half_diagonal {n : ℕ} (h : n%4=1) (hn : 1<n) :
    integerSum false n (1/8) = halfInteger n (1/8) (fun z ↦ z.re+z.im) := by
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have flip (t : ℚ) : evaluate (1/8-t) = J*star (evaluate (1/8+t)) := by
    rw [evaluate_neg,← evaluate_quarter]; congr 1; ring
  rw [paired_integer ho hn (1/8) J flip false,halfInteger]
  apply Finset.sum_congr rfl; intro j _
  simp [coord,J,ZMod.χ₄_nat_one_mod_four h]

/-- For a positive root number, the sum uses one cusp for each pair of opposite
nonzero residues. The twists 1 and 2 have no such residues. -/
def halfCertificate (N : ℕ) : ℤ :=
  if N%8=5 ∨ N%8=6 ∨ N%8=7 then 0
  else if N≤2 then 1
  else if N%2=0 then halfInteger (N/2) (1/8) (fun z ↦ z.re+z.im)
  else if N%4=3 then 2*halfInteger N 0 Zsqrtd.im else 2*halfInteger N 0 Zsqrtd.re

theorem half_eq {N : ℕ} (hs : Squarefree N) : halfCertificate N = integerCertificate N := by
  have hn := hs.ne_zero
  by_cases hlo : N≤2
  · interval_cases N <;> first | contradiction | decide +kernel
  unfold halfCertificate integerCertificate
  rw [if_neg hlo]; split_ifs with h h2 h3 <;> try rfl
  · have h4d : ¬4∣N := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    rw [half_diagonal (by omega) (by omega)]
  · simp only [h3,decide_true]; rw [half_imaginary h3]
  · simp only [decide_eq_false h3]; rw [half_real (by omega) (by omega)]

theorem arithmetic_iff_half :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 ↔
    ∀ r s : ℤ, 0<s → s<r → halfCertificate (BSDTriangleSymbol.areaClass r s) = 0 := by
  rw [arithmetic_iff_integer]
  exact forall_congr' fun r ↦ forall_congr' fun s ↦ forall_congr' fun hs ↦
    forall_congr' fun hr ↦ by rw [half_eq (squarefree_areaClass hs hr)]

set_option maxRecDepth 100000 in
theorem examples : halfCertificate 33=16 ∧ halfCertificate 34=0 ∧
    halfCertificate 41=0 ∧ halfCertificate 65=0 ∧ halfCertificate 114=16 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem summands34 :
    (List.range 8).map (fun j ↦ jacobiSym (j+1:ℕ) 17 *
      (let z := evaluate (1/8+((j+1:ℕ):ℚ)/17); z.re+z.im)) =
      [2,2,-2,2,2,2,-2,-6] := by decide +kernel

end BSDJacobiPeriods

import Mathlib

/-! Admissible families for Sun's fourth conjecture in OEIS A232194.
The final implication uses the published Maynard--Tao theorem as an explicit premise. -/
namespace SunPrimeClusters
open Finset
private def stepSize (M k : ℕ) := M*k.factorial
private def seed (W b : ℕ) := ∏ p ∈ W.primeFactors.filter (fun p => ¬p ∣ b), p
private def first (a M k j : ℕ) := seed (stepSize M k) (a+M) + stepSize M k * (j+2)
private def slope (M x : ℕ) := M*(x^2+1)
private def intercept (b x : ℕ) := b*(x^2+1)-x
private theorem le_base {b : ℕ} (hb : 0<b) (x : ℕ) : x ≤ b*(x^2+1) := by
  nlinarith [Nat.mul_le_mul_right (x^2+1) (show 1≤b from hb), Nat.le_self_pow (by decide : 2≠0) x]
private theorem icast {b : ℕ} (hb : 0<b) (x : ℕ) {R : Type*} [Ring R] :
    (intercept b x : R) = (b:R)*((x:R)^2+1)-x := by
  simp [intercept,Nat.cast_sub (le_base hb x)]

private theorem seed_rule {W b p : ℕ} (hW : 0<W) (pr : p.Prime) (dv : p ∣ W) :
    p ∣ seed W b ↔ ¬p ∣ b := by
  constructor
  · intro h
    obtain ⟨q,hq,pq⟩ := (pr.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp h
    obtain ⟨hm,nd⟩ := mem_filter.mp hq
    rwa [(Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors hm)).mp pq]
  · intro nd
    exact dvd_prod_of_mem _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,hW.ne'⟩,nd⟩)

def Admissible {k : ℕ} (A B : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ j, ¬p ∣ A j*t+B j

theorem admissible_forms (a M k : ℕ) (hm : 0<M) :
    Admissible (fun j : Fin k => slope M (first a M k j))
      (fun j => intercept (a+M) (first a M k j)) := by
  let W := stepSize M k
  let b := a+M
  have hw : 0<W := Nat.mul_pos hm (Nat.factorial_pos _)
  have hb : 0<b := by dsimp [b]; omega
  intro p pr
  let _ : Fact p.Prime := ⟨pr⟩
  by_cases dw : p ∣ W
  · refine ⟨0,fun j dv => ?_⟩
    let x := first a M k j
    have hx : (x:ZMod p) = (seed W b:ℕ) := by
      have hwz := (ZMod.natCast_eq_zero_iff W p).mpr dw
      change ((seed W b+W*(j.val+2):ℕ):ZMod p) = _
      push_cast; rw [hwz]; ring
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr dv
    change ((slope M x*0 + intercept b x:ℕ):ZMod p) = 0 at hz
    simp only [mul_zero,zero_add,icast hb,hx] at hz
    by_cases pb : p ∣ b
    · rw [(ZMod.natCast_eq_zero_iff b p).mpr pb] at hz
      have sz : ((seed W b:ℕ):ZMod p) = 0 := by simpa using hz
      exact (seed_rule hw pr dw |>.mp ((ZMod.natCast_eq_zero_iff _ p).mp sz)) pb
    · have sz := (ZMod.natCast_eq_zero_iff _ p).mpr ((seed_rule hw pr dw).mpr pb)
      rw [sz] at hz
      exact pb ((ZMod.natCast_eq_zero_iff _ p).mp (by simpa using hz))
  · have pk : k<p := by
      by_contra! small
      exact dw ((Nat.dvd_factorial pr.pos small).trans (dvd_mul_left ..))
    have mp : ¬p ∣ M := fun d => dw (d.trans (dvd_mul_right ..))
    have mz : (M:ZMod p) ≠ 0 := fun e => mp ((ZMod.natCast_eq_zero_iff _ p).mp e)
    let X (j : Fin k) : ZMod p := (first a M k j:ℕ)
    let root (j : Fin k) := (X j - (b:ZMod p)*(X j^2+1))/((M:ZMod p)*(X j^2+1))
    have small : (univ.image root).card < Fintype.card (ZMod p) := by
      simpa using (card_image_le (s := univ) (f := root)).trans_lt (by simpa using pk)
    obtain ⟨t,ht⟩ : ∃ t, t ∉ univ.image root := by
      by_contra! all
      have eq : univ.image root = univ := eq_univ_of_forall all
      simp [eq] at small
    refine ⟨t.val, fun j dv => ht (mem_image.mpr ⟨j,mem_univ _,?_⟩)⟩
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr dv
    simp only [Nat.cast_add,Nat.cast_mul,slope,Nat.cast_pow,Nat.cast_one,icast (show 0<a+M by omega),ZMod.natCast_zmod_val] at hz
    rw [← Nat.cast_add] at hz
    change (M:ZMod p)*(X j^2+1)*t + ((b:ZMod p)*(X j^2+1)-X j) = 0 at hz
    have nz : X j^2+1 ≠ 0 := by
      intro h; rw [h] at hz
      have z : X j = 0 := by simpa using hz
      simp [z] at h
    exact (div_eq_iff (mul_ne_zero mz nz)).mpr (by linear_combination -hz)

/-- Fixed-coefficient, nonnegative-intercept consequence of the published
Maynard--Tao theorem (Banks, Freiberg and Turnage-Butterbaugh, 2015, p. 261).
It is passed as a hypothesis to keep the boundary of the Lean proof explicit. -/
def MaynardTao : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ k : ℕ, ∀ A B : Fin k → ℕ,
    (∀ j, 0 < A j) → (∀ i j, i ≠ j → A i * B j ≠ A j * B i) →
    Admissible A B → ∀ T : ℕ, ∃ t > T,
      m ≤ (univ.filter (fun j => (A j*t+B j).Prime)).card

/-- In every progression there are arbitrarily large bases for which at least m
different first summands from a single fixed finite set all give prime values. -/
theorem clusters_on_progressions (mt : MaynardTao) (m a M : ℕ) (hm : 0<M) :
    ∃ F : Finset ℕ, ∀ N : ℕ, ∃ n > N, n ≡ a [MOD M] ∧
      m ≤ (F.filter (fun x => 0<x ∧ x<n ∧ (n*x^2+(n-x)).Prime)).card := by
  obtain ⟨k,cluster⟩ := mt (max 2 m) (le_max_left ..)
  let b := a+M
  let W := stepSize M k
  let X (j : Fin k) := first a M k j
  let A (j : Fin k) := slope M (X j)
  let B (j : Fin k) := intercept b (X j)
  have hb : 0 < b := by dsimp [b]; omega
  have hw : 0 < W := Nat.mul_pos hm (Nat.factorial_pos _)
  have xeq (j : Fin k) : X j = seed W b + W*(j.val+2) := rfl
  have xpos (j : Fin k) : 2 ≤ X j := by rw [xeq]; nlinarith
  have inj : Function.Injective X := by
    intro i j eq
    rw [xeq,xeq] at eq
    exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel eq); omega)
  have det (i j : Fin k) (ne : i ≠ j) : A i * B j ≠ A j * B i := by
    intro e
    have z := congrArg (fun u : ℕ => (u:ℤ)) e
    change ((slope M (X i)*intercept b (X j):ℕ):ℤ) =
      ((slope M (X j)*intercept b (X i):ℕ):ℤ) at z
    simp only [Nat.cast_mul,slope,Nat.cast_add,Nat.cast_pow,Nat.cast_one,icast hb] at z
    have fact : (M:ℤ)*((X i:ℤ)-(X j:ℤ))*(1-(X i:ℤ)*(X j:ℤ))=0 := by linear_combination z
    have nz1 : (M:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have nz2 : (X i:ℤ)-(X j:ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (fun he => ne (inj he) : X i ≠ X j))
    have hi : (2:ℤ) ≤ X i := by exact_mod_cast xpos i
    have hj : (2:ℤ) ≤ X j := by exact_mod_cast xpos j
    exact (mul_ne_zero (mul_ne_zero nz1 nz2) (by nlinarith [mul_le_mul_of_nonneg_left hj (by linarith : 0≤(X i:ℤ))])) fact
  let F := univ.image X
  refine ⟨F,fun N => ?_⟩
  obtain ⟨t,ht,num⟩ := cluster A B (fun j => Nat.mul_pos hm (Nat.succ_pos _)) det
    (admissible_forms a M k hm) (N + F.sup id)
  let n := b+M*t
  have tn : t ≤ n := by dsimp [n]; nlinarith [Nat.mul_le_mul_right t (show 1≤M from hm)]
  refine ⟨n,by omega,?_,?_⟩
  · simp [n,b,Nat.ModEq,Nat.add_mod]
  let G := univ.filter (fun j => (A j*t+B j).Prime)
  have embed : G.image X ⊆ F.filter (fun x => 0<x ∧ x<n ∧ (n*x^2+(n-x)).Prime) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have jf : X j ∈ F := mem_image_of_mem X (mem_univ _)
    have upper : X j ≤ F.sup id := le_sup (f := id) jf
    have xn : X j < n := by omega
    have eq : A j*t+B j = n*(X j)^2+(n-X j) := by
      have e := Nat.sub_add_cancel (le_base hb (X j))
      have e' := Nat.sub_add_cancel xn.le
      dsimp [n] at e'
      dsimp [A,B,slope,intercept,n]
      nlinarith
    exact mem_filter.mpr ⟨jf,by have := xpos j; omega,xn,eq ▸ (mem_filter.mp hj).2⟩
  exact (le_max_right 2 m).trans (num.trans ((card_image_of_injective G inj) ▸ card_le_card embed))
/-- In every progression, a subprogression rules out an entire finite initial
segment of first summands by fixed prime divisors. -/
theorem blocked_prefix (K a M : ℕ) (hm : 0<M) :
    ∃ b W T : ℕ, 0<W ∧ ∀ n>T, n ≡ b [MOD W] →
      n ≡ a [MOD M] ∧ ∀ x, 0<x → x≤K → ¬ (n*x^2+(n-x)).Prime := by
  induction K with
  | zero => exact ⟨a,M,0,hm,fun _ _ h => ⟨h,by omega⟩⟩
  | succ K ih =>
    obtain ⟨b,W,T,hw,old⟩ := ih
    let x := K+1
    let d := x^2+1
    have hd : 0<d := Nat.succ_pos _
    obtain ⟨p,big,hp⟩ := Nat.exists_infinite_primes (max W d+1)
    let _ : Fact p.Prime := ⟨hp⟩
    have cop := (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hw h; omega)).symm
    let u : ZMod p := (x:ZMod p)/(d:ZMod p)
    let c := Nat.chineseRemainder cop b u.val
    refine ⟨c,W*p,max (max T x) p,Nat.mul_pos hw hp.pos,fun n hn h => ?_⟩
    have keep := old n (by omega) ((h.of_dvd (dvd_mul_right ..)).trans c.property.1)
    refine ⟨keep.1,fun j hj lim prime => ?_⟩
    by_cases prev : j≤K
    · exact keep.2 j hj prev prime
    have jx : j=x := by dsimp [x]; omega
    subst j
    have eq := (h.of_dvd (dvd_mul_left ..)).trans c.property.2
    have nz : (d:ZMod p) ≠ 0 := fun e => by
      have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ p).mp e)
      omega
    have modn : (n:ZMod p)=u := by
      rw [← ZMod.natCast_zmod_val u, ZMod.natCast_eq_natCast_iff]
      exact eq
    have dvd : p ∣ n*x^2+(n-x) := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast [Nat.cast_sub (show x≤n by omega)]
      have key : (n:ZMod p)*(d:ZMod p) = x := by rw [modn]; exact div_mul_cancel₀ _ nz
      dsimp [d] at key
      push_cast at key
      linear_combination key
    have same := (Nat.prime_dvd_prime_iff_eq hp prime).mp dvd
    have xpow : 1≤x^2 := by exact Nat.one_le_pow _ _ hj
    have bound : n ≤ n*x^2 := by simpa using Nat.mul_le_mul_left n xpow
    omega

/-- The number of valid decompositions is unbounded even among bases with no
small first summand, in every prescribed arithmetic progression. -/
theorem clusters_after_failures (mt : MaynardTao) (m K a M : ℕ) (hm : 0<M) :
    ∃ F : Finset ℕ, ∀ N : ℕ, ∃ n > N, n ≡ a [MOD M] ∧
      (∀ x, 0<x → x≤K → ¬ (n*x^2+(n-x)).Prime) ∧
      m ≤ (F.filter (fun x => 0<x ∧ x<n ∧ (n*x^2+(n-x)).Prime)).card := by
  obtain ⟨b,W,T,hw,block⟩ := blocked_prefix K a M hm
  obtain ⟨F,cluster⟩ := clusters_on_progressions mt m b W hw
  refine ⟨F,fun N => ?_⟩
  obtain ⟨n,large,congr,hits⟩ := cluster (max T N)
  exact ⟨n,by omega,(block n (by omega) congr).1,(block n (by omega) congr).2,hits⟩
#print axioms blocked_prefix
#print axioms clusters_after_failures
end SunPrimeClusters

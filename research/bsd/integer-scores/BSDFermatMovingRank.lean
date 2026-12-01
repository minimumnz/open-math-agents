import BSDFermatMovingTable
import BSDFermatShiftedPencil
import BSDFermatLucas

/-! Rank two on the shifted pencil from two moving descent primes. -/
namespace BSDFermatMovingRank
open BSDFermatMovingFactors BSDFermatSplitTable BSDFermatSievedRank BSDFermatIdealKummer
open BSDFermatTwistParity BSDFermatCongruentProducts
open BSDFermatShiftedPencil (s)

def primes (p q : ℕ) : Fin 2 → ℕ := ![p,q]
def tables (P Q : Table) : Fin 2 → Table := ![P,Q]

theorem squarefree_three {u p q : ℕ} (hu : u.Prime) (hp : p.Prime) (hq : q.Prime)
    (up : u≠p) (uq : u≠q) (pq : p≠q) : Squarefree (u*p*q) := by
  have cop {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (ne : a≠b) : a.Coprime b :=
    ha.coprime_iff_not_dvd.mpr (fun h ↦ ne ((Nat.prime_dvd_prime_iff_eq ha hb).mp h))
  exact (Nat.squarefree_mul ((cop hu hq uq).mul_left (cop hp hq pq))).mpr
    ⟨(Nat.squarefree_mul (cop hu hp up)).mpr ⟨hu.squarefree,hp.squarefree⟩,hq.squarefree⟩

/-- The moving cubic and sextic primes account for all nontrivial descent labels
when the squarefree part of the parameter has only cubic nonresidue factors. -/
theorem rank_two {v u k p q : ℕ} (vp : 0<v) (kp : 0<k) (vm : v ≡ 1 [MOD 301])
    (vshape : v=k^2*u) (cp : cubic (s (v:ℤ)) (v:ℤ)=2*(p:ℤ))
    (cq : sextic (s (v:ℤ)) (v:ℤ)=(q:ℤ)) (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (odd : Odd (u*p*q)) (sf : Squarefree (u*p*q))
    (nc : ∀ l : ℕ, l.Prime → l∣u → ∀ x : ZMod l, x^3≠2)
    (P Q : Table) (accP : Accurate p P) (accQ : Accurate q Q)
    (card : (survivingLabels (↑(u*p*q):ℤ) (primes p q) (tables P Q)).card ≤ 4) :
    Module.finrank ℤ (E ((u*p*q:ℕ):ℤ)).Point=2 := by
  let d := u*p*q
  have eqn : BSDFermatShiftedPencil.D (v:ℤ)=((2*k:ℕ):ℤ)^2*d := by
    rw [BSDFermatShiftedPencil.decomposition,cp,cq]
    change 2*(v:ℤ)*(2*p)*q=(_ : ℤ)^2*(↑(u*p*q):ℤ)
    rw [vshape]; push_cast; ring
  have low := BSDFermatShiftedPencil.lower vp (show 0<2*k by omega) vm eqn
  have supply : Supported (d:ℤ) (primes p q) := by
    intro l hl hd ⟨r,hr⟩
    change l ∣ u*p*q at hd
    rcases hl.dvd_mul.mp hd with h | h
    · rcases hl.dvd_mul.mp h with h | h
      · exact (nc l hl h r hr).elim
      · exact ⟨0,((Nat.prime_dvd_prime_iff_eq hl hp).mp h).symm⟩
    · exact ⟨1,((Nat.prime_dvd_prime_iff_eq hl hq).mp h).symm⟩
  let : ∀ t, Fact ((primes p q t).Prime) := fun t ↦ ⟨by fin_cases t <;> first | exact hp | exact hq⟩
  have inj : Function.Injective (primes p q) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact (pq e).elim | exact (pq e.symm).elim
  have div (t : Fin 2) : primes p q t ∣ d := by
    fin_cases t
    · exact (dvd_mul_left p u).trans (dvd_mul_right (u*p) q)
    · exact dvd_mul_left q (u*p)
  have p2 (t : Fin 2) : primes p q t≠2 := by
    intro h
    have hd := h ▸ div t
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hd)
  have up := bound_labels (D:=(d:ℤ)) (p:=primes p q) (A:=tables P Q)
    (by exact_mod_cast odd) sf inj p2 (fun t ↦ Int.natCast_dvd_natCast.mpr (div t)) supply
    (fun t ↦ by fin_cases t <;> first | exact accP | exact accQ)
  have eqmodel : E (d:ℤ)=model (d:ℤ) := by simp [E,model]
  rw [←eqmodel] at up
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^Module.finrank ℤ (E (d:ℤ)).Point≤2^2 from up.trans card) |>.antisymm low

theorem analytic_target {d : ℕ} (dm : d%12=1) (sf : Squarefree d)
    (hr : Module.finrank ℤ (E (d:ℤ)).Point=2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (E (d:ℤ)) ↔
      BSDFermatCentralTest.score d=0 ∧ BSDFermatSecondOrderTest.second d≠0 := by
  have away : BSDFermatTwistCoefficients.Away d := by
    intro l hl hd
    by_contra! small
    have h4 : l ≠ 4 := fun h ↦ (by decide : ¬Nat.Prime 4) (h ▸ hl)
    have := hl.two_le
    have h : l=2 ∨ l=3 := by omega
    rcases h with rfl|rfl <;> omega
  exact BSDFermatSecondOrderTest.weakBSD_rank_two_iff (D:=(d:ℤ)) (by omega) sf away
    (show d%3=1 by omega) hr

end BSDFermatMovingRank

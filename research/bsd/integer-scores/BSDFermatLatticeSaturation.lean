import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! Finite reduction tests for a candidate Mordell–Weil basis. -/
namespace BSDFermatLatticeSaturation

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Independence after reduction and absence of rational p-torsion
exclude p-torsion in the cokernel of the candidate generators. -/
theorem quotient_saturated (f : A →+ B) (p : ℕ)
    (tors : ∀ x : B, p • x=0 → x=0)
    (red : ∀ a y, f a=p • y → ∃ b, a=p • b)
    (x : B ⧸ f.range) (hx : p • x=0) : x=0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  have hmem : p • y ∈ f.range := (QuotientAddGroup.eq_zero_iff _).mp (by
    change (QuotientAddGroup.mk' f.range) (p • y)=0
    rw [map_nsmul]; exact hx)
  obtain ⟨a,ha⟩ := hmem
  obtain ⟨b,rfl⟩ := red a y ha
  rw [map_nsmul] at ha
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨b,sub_eq_zero.mp (tors _ (by rw [nsmul_sub,ha,sub_self]))⟩

/-- An index bound makes the local independence checks a finite certificate
that the candidate subgroup is the full group. -/
theorem surjective_of_index_bound (f : A →+ B) [Finite (B ⧸ f.range)] (N : ℕ)
    (bound : Nat.card (B ⧸ f.range)<N)
    (tors : ∀ p : ℕ, p.Prime → p<N → ∀ x : B, p • x=0 → x=0)
    (red : ∀ p : ℕ, p.Prime → p<N → ∀ a y, f a=p • y → ∃ b, a=p • b) :
    Function.Surjective f := by
  have hc : Nat.card (B ⧸ f.range)=1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have hsmall := (Nat.le_of_dvd Nat.card_pos hd).trans_lt bound
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
    have hz := quotient_saturated f p (tors p hp hsmall) (red p hp hsmall) x
      (by rw [←hx]; exact addOrderOf_nsmul_eq_zero x)
    simpa [hz] using hx.trans_ne hp.ne_one
  have hs := (Nat.card_eq_one_iff_unique.mp hc).1
  intro y
  exact (QuotientAddGroup.eq_zero_iff y).mp (@Subsingleton.elim _ hs _ _)

end BSDFermatLatticeSaturation

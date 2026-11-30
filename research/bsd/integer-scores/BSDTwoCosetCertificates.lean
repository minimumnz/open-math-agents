import BSDWeierstrassHalving
import BSDMordellTripling

/-! Counting rational point classes modulo doubling, with explicit representatives
and the exact rational two-torsion correction on every rational elliptic curve. -/
namespace BSDTwoCosetCertificates
open WeierstrassCurve WeierstrassCurve.Affine Polynomial BSDWeierstrassHalving
noncomputable section

variable (E : Affine ℚ) [E.IsElliptic]
abbrev two := nsmulAddMonoidHom (α:=E.Point) 2
def roots := E.twoTorsionPolynomial.toPoly.roots.toFinset

omit [E.IsElliptic] in
private theorem root_iff (x : ℚ) : x∈roots E ↔ E.Equation x (-(E.a₁*x+E.a₃)/2) := by
  have hn : E.twoTorsionPolynomial.toPoly≠0 := Cubic.ne_zero_of_a_ne_zero (by change (4:ℚ)≠0; norm_num)
  rw [roots,Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot,Affine.equation_iff]
  simp only [twoTorsionPolynomial,Cubic.toPoly,eval_add,eval_mul,eval_pow,eval_X,eval_C,b₂,b₄,b₆]
  constructor <;> intro h
  · linear_combination -h/4
  · linear_combination -4*h

private def torsionPoint : Option {x : ℚ // x∈roots E} → (two E).ker
  | none => 0
  | some x => ⟨Point.mk ((root_iff E x).mp x.2),by
      change 2 • (Point.some _ _ _ : E.Point)=0
      rw [two_nsmul,←neg_eq_iff_add_eq_zero,Point.neg_some,Point.some.injEq]
      exact ⟨rfl,by simp [Affine.negY]; ring⟩⟩

theorem torsion_card : Nat.card (two E).ker=(roots E).card+1 := by
  classical
  have hb : Function.Bijective (torsionPoint E) := by
    constructor
    · intro i j h
      have e := congrArg Subtype.val h
      cases i with
      | none => cases j with
                | none => rfl
                | some y => cases e
      | some x =>
        cases j with
        | none => cases e
        | some y => exact congrArg some (Subtype.ext (Point.some.inj e).1)
    · rintro ⟨P,h⟩
      change 2 • P=0 at h
      cases P with
      | zero => exact ⟨none,rfl⟩
      | some x y H =>
        rw [two_nsmul,←neg_eq_iff_add_eq_zero,Point.neg_some,Point.some.injEq] at h
        have he := h.2
        simp only [Affine.negY] at he
        have hy : y= -(E.a₁*x+E.a₃)/2 := by linarith only [he]
        subst y
        exact ⟨some ⟨x,(root_iff E x).mpr H.1⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective _ hb),Nat.card_eq_fintype_card]
  simp

theorem coset_count : Nat.card (E.Point ⧸ (two E).range)=
    2^Module.finrank ℤ E.Point*((roots E).card+1) := by
  let : AddGroup.FG E.Point := Affine.fg_point_of_numberField
  let : Module.Finite ℤ E.Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact (AddSubgroup.index_range_nsmul_of_fg E.Point (by decide : (2:ℕ)≠0)).trans (by rw [torsion_card])

def Separated (S : Finset E.Point) : Prop := ∀ P∈S, ∀ Q∈S, test E (P-Q)=true → P=Q
def Covers (S : Finset E.Point) : Prop := ∀ P : E.Point, ∃ Q∈S, test E (P-Q)=true

theorem size_le {S : Finset E.Point} (h : Separated E S) :
    S.card≤2^Module.finrank ℤ E.Point*((roots E).card+1) := by
  let G := E.Point ⧸ (two E).range
  let : Finite G := Nat.finite_of_card_ne_zero (by change Nat.card (E.Point ⧸ (two E).range)≠0; rw [coset_count]; positivity)
  rw [←coset_count]
  let f : S → G := fun p ↦ QuotientAddGroup.mk p.val
  simpa using Nat.card_le_card_of_injective f (fun i j e ↦ Subtype.ext (h _ i.2 _ j.2 ((same_coset E _ _).mpr e)))

theorem size_eq {S : Finset E.Point} (h : Separated E S) (hc : Covers E S) :
    S.card=2^Module.finrank ℤ E.Point*((roots E).card+1) := by
  let G := E.Point ⧸ (two E).range
  let f : S → G := fun p ↦ QuotientAddGroup.mk p.val
  have bij : Function.Bijective f := by
    refine ⟨fun i j e ↦ Subtype.ext (h _ i.2 _ j.2 ((same_coset E _ _).mpr e)),?_⟩
    intro g
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨q,hq,hpq⟩ := hc p
    exact ⟨⟨q,hq⟩,((same_coset E _ _).mp hpq).symm⟩
  rw [←coset_count]
  simpa using Nat.card_congr (Equiv.ofBijective f bij)

theorem exists_representatives : ∃ S : Finset E.Point, Separated E S ∧ Covers E S := by
  classical
  let G := E.Point ⧸ (two E).range
  let : Finite G := Nat.finite_of_card_ne_zero (by change Nat.card (E.Point ⧸ (two E).range)≠0; rw [coset_count]; positivity)
  let := Fintype.ofFinite G
  let rep (g : G) : E.Point := Classical.choose (QuotientAddGroup.mk_surjective (s:=(two E).range) g)
  have hr (g : G) : (rep g:G)=g := Classical.choose_spec (QuotientAddGroup.mk_surjective (s:=(two E).range) g)
  refine ⟨Finset.univ.image rep,?_,?_⟩
  · intro P hp Q hq h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    have e := (same_coset E _ _).mp h
    rw [hr,hr] at e; rw [e]
  · intro P
    exact ⟨rep (P:G),Finset.mem_image_of_mem _ (Finset.mem_univ _),(same_coset E _ _).mpr (hr _).symm⟩

theorem weakBSD_iff : NumberField.WeakBSD E ↔ ∃ (L : ℂ → ℂ) (r : ℕ) (S : Finset E.Point),
    HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1=r ∧
    Separated E S ∧ Covers E S ∧ S.card=2^r*((roots E).card+1) := by
  constructor
  · rintro ⟨L,hL,ho⟩
    obtain ⟨S,h,hc⟩ := exists_representatives E
    exact ⟨L,_,S,hL,ho,h,hc,size_eq E h hc⟩
  · rintro ⟨L,r,S,hL,ho,h,hc,hsize⟩
    have eq := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) ((size_eq E h hc).symm.trans hsize)
    exact ⟨L,hL,by rwa [Nat.pow_right_injective (by decide : 1<(2:ℕ)) eq]⟩

end
end BSDTwoCosetCertificates

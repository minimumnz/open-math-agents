import BSDPrimePairBinary

/-! Pairing of quadratic residue classes at primes 3 modulo 8. -/
namespace BSDPrimeQuadrants
noncomputable section
abbrev Pos (p : ℕ) [Fact p.Prime] := {x : ZMod p // quadraticChar (ZMod p) x=1}

theorem nonzero {p : ℕ} [Fact p.Prime] (x : Pos p) : x.1≠0 := by
  intro h
  have H := x.2
  rw [h,quadraticChar_zero] at H
  norm_num at H

theorem chi_neg {p : ℕ} [Fact p.Prime] (hp : p%4=3) (x : ZMod p) :
    quadraticChar (ZMod p) (-x) = -quadraticChar (ZMod p) x := by
  have h : quadraticChar (ZMod p) (-1) = -1 := by
    simpa [legendreSym,Int.cast_neg,Int.cast_one] using
      (legendreSym.at_neg_one (p:=p) (by omega)).trans (ZMod.χ₄_nat_three_mod_four hp)
  rw [neg_eq_neg_one_mul,map_mul,h,neg_one_mul]

private def encode {p : ℕ} [Fact p.Prime] : Unit ⊕ (Bool × Pos p) → ZMod p
  | .inl _ => 0
  | .inr (true,x) => x
  | .inr (false,x) => -x.1

private theorem encode_bij {p : ℕ} [Fact p.Prime] (hp : p%4=3) : Function.Bijective (encode (p:=p)) := by
  constructor
  · rintro (u|⟨s,x⟩) (v|⟨t,y⟩) h
    · rfl
    · cases t <;> simp [encode,nonzero,Ne.symm (nonzero y)] at h
    · cases s <;> simp [encode,nonzero] at h
    · cases s <;> cases t <;> simp only [encode,neg_inj] at h
      · simp [Subtype.ext h]
      · have H := congrArg (quadraticChar (ZMod p)) h
        simp [chi_neg hp,x.2,y.2] at H
      · have H := congrArg (quadraticChar (ZMod p)) h
        simp [chi_neg hp,x.2,y.2] at H
      · simp [Subtype.ext h]
  · intro x
    by_cases h0 : x=0
    · exact ⟨.inl (),h0.symm⟩
    have H := quadraticChar_sq_one h0
    by_cases h1 : quadraticChar (ZMod p) x=1
    · exact ⟨.inr (true,⟨x,h1⟩),rfl⟩
    · have hneg : quadraticChar (ZMod p) x= -1 := by
        rcases (sq_eq_one_iff.mp H) with h|h <;> tauto
      exact ⟨.inr (false,⟨-x,by rw [chi_neg hp,hneg,neg_neg]⟩),by simp [encode]⟩

theorem split_sum {p : ℕ} [Fact p.Prime] (hp : p%4=3) {G : Type*} [AddCommMonoid G] (f : ZMod p → G) :
    (∑ x, f x)=f 0+∑ x : Pos p, (f x.val+f (-x.val)) := by
  let e := Equiv.ofBijective encode (encode_bij hp)
  rw [← e.sum_comp f]
  simp [e,Equiv.ofBijective_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,encode,Finset.sum_add_distrib]

theorem pos_card {p : ℕ} [Fact p.Prime] (hp : p%4=3) : 1+2*Fintype.card (Pos p)=p := by
  have H := Fintype.card_congr (Equiv.ofBijective encode (encode_bij hp))
  simpa using H

theorem root {p : ℕ} [Fact p.Prime] (hp : p%8=3) (q : ZMod p) (hq : q≠0) :
    ∃ r : Pos p, 32*q^2*r.1^2 = -1 := by
  obtain ⟨w,hw⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr (Or.inr hp)
  have h2 : (2:ZMod p)≠0 := by
    exact_mod_cast (show ((2:ℕ):ZMod p)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h8 : (8:ZMod p)≠0 := by
    rw [show (8:ZMod p)=2^3 by norm_num]; exact pow_ne_zero _ h2
  let t := w/(8*q)
  have he : 32*q^2*t^2= -1 := by
    dsimp [t]; field_simp; linear_combination -32*hw
  have ht : t≠0 := by rintro hh; simp [hh] at he
  by_cases h : quadraticChar (ZMod p) t=1
  · exact ⟨⟨t,h⟩,he⟩
  · obtain he'|he' := sq_eq_one_iff.mp (quadraticChar_sq_one ht)
    · contradiction
    exact ⟨⟨-t,by rw [chi_neg (by omega),he',neg_neg]⟩,by simpa using he⟩

def partner {p : ℕ} [Fact p.Prime] (r x : Pos p) : Pos p :=
  ⟨r.1^2/x.1,by
    apply (quadraticChar_one_iff_isSquare (div_ne_zero (pow_ne_zero _ (nonzero r)) (nonzero x))).mpr
    exact (IsSquare.sq _).div ((quadraticChar_one_iff_isSquare (nonzero x)).mp x.2)⟩

theorem partner_invol {p : ℕ} [Fact p.Prime] (r x : Pos p) : partner r (partner r x)=x := by
  apply Subtype.ext
  change r.1^2/(r.1^2/x.1)=x.1
  field_simp [nonzero r,nonzero x]

theorem partner_fixed {p : ℕ} [Fact p.Prime] (hp : p%4=3) (r x : Pos p) :
    partner r x=x ↔ x=r := by
  constructor
  · intro he
    have h1 := congrArg Subtype.val he
    change r.1^2/x.1=x.1 at h1
    have h2 := (div_eq_iff (nonzero x)).mp h1
    rw [← sq] at h2
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp h2) with h|h
    · exact Subtype.ext h.symm
    · have H := congrArg (quadraticChar (ZMod p)) h
      simp [r.2,x.2,chi_neg hp] at H
  · intro hx; subst x; apply Subtype.ext
    change r.1^2/r.1=r.1
    field_simp [nonzero r]

/-- All paired terms contribute 2 modulo 8. The unique fixed term determines the rest. -/
theorem paired_sum {α : Type*} [Fintype α] (τ : α → α) (o : α) (f : α → ℤ)
    (hinv : Function.Involutive τ) (hfix : ∀ x, τ x=x ↔ x=o)
    (hs : ∀ x, f (τ x)=f x) (h4 : ∀ x, f x%4=1) :
    (∑ x, f x)%8 = ((Fintype.card α:ℤ)-1+f o)%8 := by
  classical
  let g (x : α) := (f x-1)/4
  have hg (x : α) : f x=1+4*g x := by dsimp [g]; have := h4 x; omega
  let h (x : α) : ZMod 2 := if x=o then 0 else (g x:ZMod 2)
  have hc : ∑ x, h x=0 := by
    apply Finset.sum_ninvolution τ
    · intro x
      have he : (τ x=o) ↔ x=o := by
        constructor
        · intro he
          have := congrArg τ he
          rwa [hinv x,(hfix o).mpr rfl] at this
        · intro hx; subst x; exact (hfix o).mpr rfl
      have h' : h (τ x)=h x := by simp [h,he,g,hs]
      rw [h']; exact (by decide : ∀ v : ZMod 2, v+v=0) _
    · intro x hx he; exact hx (by simp [h,(hfix x).mp he])
    · simp
    · exact hinv
  have hsum : (∑ x, (g x:ZMod 2))=g o := by
    have hr (x : α) : (g x:ZMod 2) = h x + (if x=o then (g o:ZMod 2) else 0) := by
      by_cases h0 : x=o <;> simp [h,h0]
    calc
      _ = ∑ x, (h x + (if x=o then (g o:ZMod 2) else 0)) := Finset.sum_congr rfl fun x _ ↦ hr x
      _ = _ := by simp [Finset.sum_add_distrib,hc]
  have hd : (2:ℤ)∣(∑ x, g x)-g o := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; rw [hsum,sub_self]
  obtain ⟨k,hk⟩ := hd
  have hall : (∑ x, f x)=(Fintype.card α:ℤ)+4*∑ x, g x := by
    calc
      _ = ∑ x, (1+4*g x) := Finset.sum_congr rfl fun x _ ↦ hg x
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  have := hg o
  omega

end
end BSDPrimeQuadrants

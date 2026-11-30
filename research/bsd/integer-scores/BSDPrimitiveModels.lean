import BSDModelInvariance

/-! Each nonsingular rational Weierstrass equation has a unique pair of
integral short coefficients with no simultaneous fourth/sixth prime powers. -/

open WeierstrassCurve BSDModelInvariance

namespace BSDPrimitiveModels

/-- Primitivity for the weights 4 and 6 of the two short coefficients. -/
def Primitive (a b : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p:ℤ)^4 ∣ a ∧ (p:ℤ)^6 ∣ b)

private theorem scale_down (a b : ℤ) (p : ℕ) (hp : p.Prime) :
    ∃ D : VariableChange ℚ, D • integralShort ((p:ℤ)^4*a) ((p:ℤ)^6*b)=integralShort a b := by
  let D : VariableChange ℚ := ⟨Units.mk0 (p:ℚ) (by exact_mod_cast hp.ne_zero),0,0,0⟩
  refine ⟨D,?_⟩
  have hn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  ext <;> simp [D,integralShort,variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,hn]

private theorem normalize (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ (D : VariableChange ℚ) (i j : ℤ), Primitive i j ∧ D • integralShort a b=integralShort i j := by
  classical
  by_cases H : Primitive a b
  · exact ⟨1,a,b,H,one_smul _ _⟩
  unfold Primitive at H
  push Not at H
  obtain ⟨p,hp,⟨i,hi⟩,⟨j,hj⟩⟩ := H
  have hij : i≠0 ∨ j≠0 := by by_contra! h; simp_all
  obtain ⟨T,hT⟩ := scale_down i j p hp
  obtain ⟨D,u,v,Huv,hD⟩ := normalize i j hij
  exact ⟨D*T,u,v,Huv,by rw [hi,hj,mul_smul,hT,hD]⟩
termination_by a.natAbs+b.natAbs
decreasing_by
  rw [hi,hj,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  simp only [Int.natAbs_natCast]
  have h4 : 2 ≤ p^4 := (hp.two_le.trans (Nat.le_self_pow (by decide) p))
  have h6 : 2 ≤ p^6 := (hp.two_le.trans (Nat.le_self_pow (by decide) p))
  have hsum : 0 < i.natAbs+j.natAbs := by rcases hij with h|h <;> omega
  nlinarith only [Nat.mul_le_mul_right i.natAbs h4,Nat.mul_le_mul_right j.natAbs h6,hsum]

theorem exists_primitiveShort (E : WeierstrassCurve.Affine ℚ) [hE : E.IsElliptic] :
    ∃ (D : VariableChange ℚ) (a b : ℤ), Primitive a b ∧ D • E=integralShort a b := by
  obtain ⟨T,i,j,hT⟩ := exists_integralShort E
  have hns : i≠0 ∨ j≠0 := by
    by_contra! hh
    rcases hh with ⟨rfl,rfl⟩
    have he := ((T • E).isElliptic_iff.mp (inferInstance : (T • E).IsElliptic)).ne_zero
    apply he; rw [hT]; norm_num [integralShort,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  obtain ⟨D,a,b,hP,hD⟩ := normalize i j hns
  exact ⟨D*T,a,b,hP,by rw [mul_smul,hT,hD]⟩

private theorem scale_dvd (u : ℚ) (a b : ℤ) (k : ℕ) (h : (a:ℚ)=u^k*b) :
    u.num.natAbs^k ∣ a.natAbs ∧ u.den^k ∣ b.natAbs := by
  have hn : (u.den:ℚ)≠0 := by exact_mod_cast u.den_ne_zero
  have hr := u.num_div_den
  have he : (a:ℚ)*u.den^k=(u.num:ℚ)^k*b := by
    rw [← hr] at h; rw [h,div_pow]; field_simp
  have hi : a*(u.den:ℤ)^k=u.num^k*b := by exact_mod_cast he
  have hnat := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hnat
  have hc : (u.num.natAbs^k).Coprime (u.den^k) := (u.reduced.pow_left k).pow_right k
  exact ⟨hc.dvd_mul_right.mp (hnat ▸ dvd_mul_right _ _),
    hc.symm.dvd_mul_left.mp (hnat.symm ▸ dvd_mul_left _ _)⟩

/-- Primitivity on both sides forces the rational scale to be a sign. -/
theorem primitiveShort_unique {a b c d : ℤ} (h₁ : Primitive a b) (h₂ : Primitive c d)
    (D : VariableChange ℚ) (h : D • integralShort a b=integralShort c d) : a=c ∧ b=d := by
  have hs0 := congrArg WeierstrassCurve.a₁ h
  have hr0 := congrArg WeierstrassCurve.a₂ h
  have ht0 := congrArg WeierstrassCurve.a₃ h
  have hs : D.s=0 := by simpa [integralShort,variableChange_a₁] using hs0
  have hr : D.r=0 := by simpa [integralShort,variableChange_a₂,hs] using hr0
  have ht : D.t=0 := by simpa [integralShort,variableChange_a₃,hr] using ht0
  let u := (D.u:ℚ)
  have hu : u≠0 := D.u.ne_zero
  have hrel4 : (a:ℚ)=u^4*c := by
    have hh := congrArg WeierstrassCurve.a₄ h
    simp [integralShort,variableChange_a₄,hs,hr,ht,Units.val_inv_eq_inv_val] at hh
    dsimp [u]; field_simp at hh; linarith
  have hrel6 : (b:ℚ)=u^6*d := by
    have hh := congrArg WeierstrassCurve.a₆ h
    simp [integralShort,variableChange_a₆,hr,ht,Units.val_inv_eq_inv_val] at hh
    dsimp [u]; field_simp at hh; linarith
  have h4 := scale_dvd u a c 4 hrel4
  have h6 := scale_dvd u b d 6 hrel6
  have hone (x : ℕ) (i j : ℤ) (H : Primitive i j) (h4 : x^4 ∣ i.natAbs) (h6 : x^6 ∣ j.natAbs) : x=1 := by
    by_contra hx
    obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx
    apply H p hp
    constructor
    · apply Int.natAbs_dvd_natAbs.mp; simpa using (pow_dvd_pow_of_dvd hpx 4).trans h4
    · apply Int.natAbs_dvd_natAbs.mp; simpa using (pow_dvd_pow_of_dvd hpx 6).trans h6
  have hm := hone _ _ _ h₁ h4.1 h6.1
  have hn := hone _ _ _ h₂ h4.2 h6.2
  have hm' : u.num=1 ∨ u.num= -1 := by omega
  have hv : u=1 ∨ u= -1 := by
    rcases hm' with he|he <;> rw [← u.num_div_den,he,hn] <;> norm_num
  rcases hv with he|he <;> rw [he] at hrel4 hrel6 <;> constructor <;> norm_num at * <;> assumption

/-- A primitive integral pair represents exactly one rational isomorphism
class. Every rational elliptic curve is covered by this criterion. -/
theorem weakBSD_iff_primitiveShort :
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], WeierstrassCurve.Affine.NumberField.WeakBSD E) ↔
    (∀ (a b : ℤ) [(integralShort a b).IsElliptic], Primitive a b →
      WeierstrassCurve.Affine.NumberField.WeakBSD (integralShort a b)) := by
  refine ⟨fun h a b _ _ ↦ h _,?_⟩
  intro h E _
  obtain ⟨D,a,b,hP,hD⟩ := exists_primitiveShort E
  have : (integralShort a b).IsElliptic := hD ▸ (inferInstance : (D • E).IsElliptic)
  exact (weakBSD_change E D).mp (hD ▸ h a b hP)

end BSDPrimitiveModels

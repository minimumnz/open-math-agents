import Mathlib

/-! The two Weyl constant-term integration identities used in the proof of
OEIS A266734, proved using Euler derivatives of Laurent polynomials. -/
open AddMonoidAlgebra
namespace TorusMoments
abbrev I := ℤ × ℤ
abbrev T := AddMonoidAlgebra ℚ I
noncomputable def delta (w : I →+ ℚ) : T →ₗ[ℚ] T :=
  (Finsupp.linearCombination ℚ (fun i:I => single i (w i) : I → T)).comp
    (coeffLinearEquiv ℚ (S:=ℚ) (M:=I)).toLinearMap
theorem single_rule (w : I →+ ℚ) (i : I) (r : ℚ) :
    delta w (single i r) = single i (r*w i) := by
  simp [delta, coeffLinearEquiv, smul_single,smul_eq_mul]
theorem ct_delta (w:I →+ ℚ) (f:T) : (delta w f).coeff 0=0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add,coeff_add,hf,hg]
  | single i r =>
    rw [single_rule]; by_cases h:i=0
    · subst i; simp
    · simp [h]
theorem leibniz (w:I →+ ℚ) (f g:T) :
    delta w (f*g) = delta w f*g+f*delta w g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh => simp only [add_mul,map_add,hf,hh]; ring
  | single i r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => simp only [mul_add,map_add,hg,hh]; ring
    | single j s =>
      simp only [single_mul_single,single_rule,map_add,← single_add]
      congr 1; ring
noncomputable def w₁ : I →+ ℚ := (Int.castAddHom ℚ).comp (AddMonoidHom.fst ℤ ℤ)
noncomputable def w₂ : I →+ ℚ := (Int.castAddHom ℚ).comp (AddMonoidHom.snd ℤ ℤ)
noncomputable def xx : T := single (1,0) 1
noncomputable def yy : T := single (0,1) 1
noncomputable def zz : T := single (-1,-1) 1
theorem xyz : xx*yy*zz = 1 := by
  simp only [xx,yy,zz,single_mul_single,one_mul]
  rfl
theorem factors :
    delta w₁ xx=xx ∧ delta w₁ yy=0 ∧ delta w₁ zz= -zz ∧
    delta w₂ xx=0 ∧ delta w₂ yy=yy ∧ delta w₂ zz= -zz := by
  simp [xx,yy,zz,single_rule,w₁,w₂,← single_neg]
noncomputable def su : T := xx+yy+zz
noncomputable def sv : T := xx*yy+xx*zz+yy*zz
noncomputable def W : T := ((-(1/6):ℚ) • ((xx-yy)^2*(xx-zz)^2*(yy-zz)^2))
abbrev R := MvPolynomial (Fin 2) ℚ
noncomputable def sub : R →ₐ[ℚ] T := MvPolynomial.aeval (fun i:Fin 2 => if i=0 then su else sv)
open MvPolynomial
theorem dconst (w:I →+ ℚ) (c:ℚ) : delta w (algebraMap ℚ T c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  have h : delta w (1:T)=0 := by
    change delta w (single 0 1)=0
    simp [single_rule]
  rw [h,smul_zero]
theorem chain (w:I →+ ℚ) (f:R) :
    delta w (sub f) = delta w su * sub (pderiv 0 f) + delta w sv * sub (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [sub,single_rule]
  | add f g hf hg => simp only [map_add,hf,hg]; ring
  | mul_X f i hf =>
    dsimp [sub] at hf
    fin_cases i <;> simp only [map_mul,leibniz,hf,pderiv_mul,map_add,sub,aeval_X,
      pderiv_X,Pi.single_apply] <;> norm_num <;> ring
theorem su_deriv :
    delta w₁ su=xx-zz ∧ delta w₂ su=yy-zz ∧
    delta w₁ sv=xx*yy-yy*zz ∧ delta w₂ sv=xx*yy-xx*zz := by
  obtain ⟨a,b,c,d,e,f⟩ := factors
  simp only [su,sv,map_add,leibniz,a,b,c,d,e,f]
  exact ⟨by ring,by ring,by ring,by ring⟩
noncomputable def gpair (a b:T) := 2*delta w₁ a*delta w₁ b-delta w₁ a*delta w₂ b
  -delta w₂ a*delta w₁ b+2*delta w₂ a*delta w₂ b
theorem gram : gpair su su=2*su^2-6*sv ∧ gpair su sv=su*sv-9 ∧ gpair sv sv=2*sv^2-6*su := by
  obtain ⟨a,b,c,d⟩ := su_deriv
  simp only [gpair,a,b,c,d]
  unfold su sv
  constructor
  · ring
  constructor
  · linear_combination -9*xyz
  · linear_combination -6*(xx+yy+zz)*xyz
noncomputable def drift (s:T) :=
  delta w₁ (W*(2*delta w₁ s-delta w₂ s)) + delta w₂ (W*(2*delta w₂ s-delta w₁ s))
theorem drifts : drift su=8*su*W ∧ drift sv=8*sv*W := by
  obtain ⟨sx,sy,vx,vy⟩ := su_deriv
  obtain ⟨a,b,c,d,e,f⟩ := factors
  have two (w:I →+ ℚ) : delta w 2=0 := by
    have h := dconst w 2
    norm_num only [map_ofNat] at h
    exact h
  simp only [drift,sx,sy,vx,vy]
  simp only [W,su,sv,pow_two,leibniz,map_sub,map_add,map_smul,
    two,a,b,c,d,e,f]
  simp only [Algebra.smul_def]
  push_cast
  constructor <;> ring

theorem haar_part (w:T) (f α β:R)
    (hα : gpair w su = sub α) (hβ : gpair w sv = sub β)
    (hw : drift w = 8*w*W) :
    (W*(sub (α*pderiv 0 f+β*pderiv 1 f)+8*w*sub f)).coeff 0=0 := by
  let l := 2*delta w₁ w-delta w₂ w
  let r := 2*delta w₂ w-delta w₁ w
  have identity : W*(sub (α*pderiv 0 f+β*pderiv 1 f)+8*w*sub f) =
      delta w₁ (W*l*sub f) + delta w₂ (W*r*sub f) := by
    rw [leibniz w₁ (W*l) (sub f), leibniz w₂ (W*r) (sub f),chain w₁ f,chain w₂ f]
    simp only [map_add,map_mul]
    change delta w₁ (W*l)+delta w₂ (W*r)=8*w*W at hw
    unfold gpair at hα hβ
    dsimp only [l,r] at hw ⊢
    linear_combination -(sub f)*hw-W*sub (pderiv 0 f)*hα-W*sub (pderiv 1 f)*hβ
  rw [identity,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ct_delta,ct_delta,add_zero]
noncomputable def L : R →ₗ[ℚ] ℚ :=
  (Finsupp.lapply 0).comp ((coeffLinearEquiv ℚ (S:=ℚ) (M:=I)).toLinearMap.comp
    ((LinearMap.mulLeft ℚ W).comp sub.toLinearMap))
theorem haar_all (f:R) :
    L ((2*(X 0)^2-6*X 1)*pderiv 0 f+(X 0*X 1-9)*pderiv 1 f+8*X 0*f)=0 ∧
    L ((X 0*X 1-9)*pderiv 0 f+(2*(X 1)^2-6*X 0)*pderiv 1 f+8*X 1*f)=0 := by
  obtain ⟨hu,huv,hv⟩ := gram
  have vu : gpair sv su = su*sv-9 := by
    rw [← huv]; unfold gpair; ring
  have a₁ : sub (2*(X 0)^2-6*X 1) = 2*su^2-6*sv := by simp [sub]
  have a₂ : sub (X 0*X 1-9) = su*sv-9 := by simp [sub]
  have a₃ : sub (2*(X 1)^2-6*X 0) = 2*sv^2-6*su := by simp [sub]
  have sf0 : sub (X 0)=su := by simp [sub]
  have sf1 : sub (X 1)=sv := by simp [sub]
  constructor
  · change (W*sub _).coeff 0=0
    have h := haar_part su f _ _ (hu.trans a₁.symm) (huv.trans a₂.symm) drifts.1
    simpa only [map_add,map_mul,map_ofNat,sf0,sf1] using h
  · change (W*sub _).coeff 0=0
    have h := haar_part sv f _ _ (vu.trans a₂.symm) (hv.trans a₃.symm) drifts.2
    simpa only [map_add,map_mul,map_ofNat,sf0,sf1] using h

/-- The exact integration hypothesis from the project reduction. -/
theorem torus_constant_term :
  let e (i : ℤ × ℤ) : AddMonoidAlgebra ℚ (ℤ × ℤ) := AddMonoidAlgebra.single i 1
  let x := e (1,0)
  let y := e (0,1)
  let z := e (-1,-1)
  let weight := (-(1/6):ℚ) • ((x-y)^2*(x-z)^2*(y-z)^2)
  let sub := MvPolynomial.aeval (R:=ℚ) (fun i : Fin 2 => if i=0 then x+y+z else x*y+x*z+y*z)
  let L : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ :=
    (Finsupp.lapply (0,0)).comp ((AddMonoidAlgebra.coeffLinearEquiv ℚ (S:=ℚ) (M:=ℤ × ℤ)).toLinearMap.comp
      ((LinearMap.mulLeft ℚ weight).comp sub.toLinearMap))
  let U := (X (0:Fin 2) : MvPolynomial (Fin 2) ℚ)
  let V := (X (1:Fin 2) : MvPolynomial (Fin 2) ℚ)
  let g₁ (f : MvPolynomial (Fin 2) ℚ) := (2*U^2-6*V)*pderiv 0 f+(U*V-9)*pderiv 1 f
  let g₂ (f : MvPolynomial (Fin 2) ℚ) := (U*V-9)*pderiv 0 f+(2*V^2-6*U)*pderiv 1 f
  ∀ f : MvPolynomial (Fin 2) ℚ, L (g₁ f+8*U*f)=0 ∧ L (g₂ f+8*V*f)=0 := by
  exact haar_all

end TorusMoments

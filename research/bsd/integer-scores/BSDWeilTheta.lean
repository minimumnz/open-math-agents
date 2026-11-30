import Mathlib
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-! Complex Poisson inversion for the real-part harmonic theta series of a shifted square lattice. -/

open Complex Real

namespace BSDWeilTheta

noncomputable def shifted (s z : ℂ) : ℂ :=
  exp (π * I * s^2 * z) * jacobiTheta₂ (s*z) z

noncomputable def moment (s z : ℂ) : ℂ :=
  exp (π * I * s^2 * z) * (s * jacobiTheta₂ (s*z) z + jacobiTheta₂' (s*z) z / (2*π*I))

noncomputable def dualMoment (s z : ℂ) := jacobiTheta₂' s z / (2*π*I)

noncomputable def harmonic (s t z : ℂ) :=
  moment s z * shifted t z - shifted s z * moment t z

private lemma sqrt_sq (z : ℂ) : (z^(1/2:ℂ))^2=z := by
  rw [← Complex.cpow_mul_nat]; norm_num

theorem poisson_pair (s z : ℂ) (hz : z≠0) :
    shifted s (-1/z) = (-I*z)^(1/2:ℂ)*jacobiTheta₂ s z ∧
    moment s (-1/z) = -z*((-I*z)^(1/2:ℂ))*dualMoment s z := by
  let H := (-I*z)^(1/2:ℂ)
  have hH : H≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz))
  have hπ : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he := jacobiTheta₂_functional_equation s z
  have hd := jacobiTheta₂'_functional_equation s z
  change _ = 1/H * _ * _ at he
  change _ = 1/H * _ / z * _ at hd
  unfold shifted moment dualMoment
  rw [show s*(-1/z)= -(s/z) by ring,jacobiTheta₂_neg_left,jacobiTheta₂'_neg_left,
    show (π:ℂ)*I*s^2*(-1/z) = -π*I*s^2/z by ring]
  change _ = H*_ ∧ _ = -z*H*_
  constructor
  · rw [he]; field_simp
  · rw [hd]; field_simp; ring

/-- The two one-variable square roots cancel, giving the full weight-two inversion on the complex upper half-plane. -/
theorem harmonic_inversion (s t z : ℂ) (hz : z≠0) :
    harmonic s t (-1/z) = I*z^2*
      (dualMoment s z * jacobiTheta₂ t z - jacobiTheta₂ s z * dualMoment t z) := by
  obtain ⟨hs,ds⟩ := poisson_pair s z hz
  obtain ⟨ht,dt⟩ := poisson_pair t z hz
  unfold harmonic
  rw [ds,ht,hs,dt]
  linear_combination (-z)*(dualMoment s z * jacobiTheta₂ t z - jacobiTheta₂ s z * dualMoment t z) * sqrt_sq (-I*z)

noncomputable def atom (s z : ℂ) (n : ℤ) : ℂ := exp (π*I*((n:ℂ)+s)^2*z)

theorem shifted_hasSum (s z : ℂ) (hz : 0<z.im) :
    HasSum (atom s z) (shifted s z) := by
  apply ((hasSum_jacobiTheta₂_term (s*z) hz).mul_left (exp (π*I*s^2*z))).congr_fun
  intro n
  dsimp [atom,jacobiTheta₂_term]
  rw [← Complex.exp_add]
  congr 1; ring

theorem moment_hasSum (s z : ℂ) (hz : 0<z.im) :
    HasSum (fun n : ℤ ↦ ((n:ℂ)+s)*atom s z n) (moment s z) := by
  have h := (((hasSum_jacobiTheta₂_term (s*z) hz).mul_left s).add
    ((hasSum_jacobiTheta₂'_term (s*z) hz).div_const (2*π*I))).mul_left (exp (π*I*s^2*z))
  have hπ : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  apply h.congr_fun
  intro n
  dsimp [atom,jacobiTheta₂'_term,jacobiTheta₂_term]
  rw [show (π:ℂ)*I*((n:ℂ)+s)^2*z = π*I*s^2*z + (2*π*I*n*(s*z)+π*I*n^2*z) by ring,Complex.exp_add]
  field_simp; ring

private def split16 : Fin 16 × ℤ ≃ ℤ where
  toFun p := 16*p.2 + p.1.val
  invFun n := (⟨(n%16).toNat, by omega⟩,n/16)
  left_inv := by rintro ⟨j,n⟩; ext <;> simp <;> omega
  right_inv := by intro n; simp; omega

noncomputable def phase (r j : ℤ) := exp ((r*j:ℤ) * (2*π*I/16:ℂ))

private theorem term_split (r : ℤ) (j : Fin 16) (n : ℤ) (z : ℂ) :
    jacobiTheta₂_term (split16 (j,n)) ((r:ℂ)/16) (z/16) =
    phase r j.val * atom ((j.val:ℂ)/16) (16*z) n := by
  unfold jacobiTheta₂_term phase atom
  change Complex.exp (2*π*I*((16*n+(j.val:ℤ):ℤ):ℂ)*((r:ℂ)/16)+ π*I*((16*n+(j.val:ℤ):ℤ):ℂ)^2*(z/16))=_
  rw [← Complex.exp_add]
  calc
    _ = Complex.exp (((n*r:ℤ):ℂ)*(2*π*I) +
      (((r*(j.val:ℤ):ℤ):ℂ)*(2*π*I/16:ℂ) + π*I*((n:ℂ)+(j.val:ℂ)/16)^2*(16*z))) := by
      congr 1; push_cast; ring
    _ = _ := by rw [Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem split_fourier (r : ℤ) (z : ℂ) (hz : 0<z.im) :
    jacobiTheta₂ ((r:ℂ)/16) (z/16) =
      ∑ j : Fin 16, phase r j.val * shifted ((j.val:ℂ)/16) (16*z) ∧
    dualMoment ((r:ℂ)/16) (z/16) =
      16* ∑ j : Fin 16, phase r j.val * moment ((j.val:ℂ)/16) (16*z) := by
  have h1 : 0<(z/16).im := by simpa using (div_pos hz (by norm_num : (0:ℝ)<16))
  have h2 : 0<(16*z).im := by simpa using (mul_pos (by norm_num : (0:ℝ)<16) hz)
  have hπ : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := split16.hasSum_iff.mpr (hasSum_jacobiTheta₂_term ((r:ℂ)/16) h1)
  have hd := split16.hasSum_iff.mpr ((hasSum_jacobiTheta₂'_term ((r:ℂ)/16) h1).div_const (2*π*I))
  constructor
  · apply (h.prod_fiberwise (g:=fun j : Fin 16 ↦ phase r j.val * shifted ((j.val:ℂ)/16) (16*z)) ?_).unique
      (hasSum_fintype _)
    intro j
    exact ((shifted_hasSum ((j.val:ℂ)/16) _ h2).mul_left _).congr_fun fun n ↦ term_split r j n z
  · rw [Finset.mul_sum]
    apply (hd.prod_fiberwise (g:=fun j : Fin 16 ↦ 16*(phase r j.val * moment ((j.val:ℂ)/16) (16*z))) ?_).unique
      (hasSum_fintype _)
    intro j
    refine (((moment_hasSum ((j.val:ℂ)/16) _ h2).mul_left _).mul_left _).congr_fun fun n ↦ ?_
    change (2*π*I*(split16 (j,n):ℂ)*jacobiTheta₂_term _ _ _)/(2*π*I) = _
    rw [term_split]
    change (2*π*I*((16*n+(j.val:ℤ):ℤ):ℂ)*_)/_ = _
    push_cast; field_simp

/-- Component of the harmonic theta vector on the discriminant group (ℤ/16)². -/
noncomputable def component (r s : ℤ) (z : ℂ) := harmonic ((r:ℂ)/16) ((s:ℂ)/16) (16*z)

/-- The Fourier matrix of modular inversion, with the weight-two sign and normalization. -/
theorem component_S (r s : ℤ) (z : ℂ) (hz : 0<z.im) :
    component r s (-1/z) = z^2 * (I/16) *
      ∑ j : Fin 16, ∑ k : Fin 16,
        (phase r j.val * phase s k.val) * component j.val k.val z := by
  have hn : z≠0 := fun h ↦ by simp [h] at hz
  unfold component
  rw [show 16*(-1/z) = -1/(z/16) by ring,harmonic_inversion _ _ _ (div_ne_zero hn (by norm_num))]
  obtain ⟨hr,dr⟩ := split_fourier r z hz
  obtain ⟨hs,ds⟩ := split_fourier s z hz
  rw [hr,dr,hs,ds]
  let e (j : Fin 16) := shifted ((j.val:ℂ)/16) (16*z)
  let m (j : Fin 16) := moment ((j.val:ℂ)/16) (16*z)
  let R (j : Fin 16) := phase r j.val
  let S (j : Fin 16) := phase s j.val
  change I*(z/16)^2*(16*(∑ j, R j*m j)*(∑ k, S k*e k) -
    (∑ j, R j*e j)*(16*∑ k, S k*m k)) =
    z^2*(I/16)*∑ j, ∑ k, (R j*S k)*(m j*e k-e j*m k)
  have h (f g : Fin 16 → ℂ) : (∑ j, R j*f j)*(∑ k, S k*g k) =
      ∑ j, ∑ k, (R j*S k)*(f j*g k) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [mul_assoc 16,show (∑ j, R j*e j)*(16*∑ k, S k*m k)=16*((∑ j, R j*e j)*(∑ k, S k*m k)) by ring,h,h]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

noncomputable def root32 (r : ℤ) := Complex.exp ((r:ℂ)*(2*π*I/32))

private theorem atom_T (r n : ℤ) (z : ℂ) :
    atom ((r:ℂ)/16) (16*(z+1)) n = root32 (r^2) * atom ((r:ℂ)/16) (16*z) n := by
  unfold atom root32
  rw [← Complex.exp_add]
  have e : (π:ℂ)*I*((n:ℂ)+(r:ℂ)/16)^2*(16*(z+1)) =
      ((8*n^2+n*r:ℤ):ℂ)*(2*π*I)+(((r^2:ℤ):ℂ)*(2*π*I/32)+(π:ℂ)*I*((n:ℂ)+(r:ℂ)/16)^2*(16*z)) := by
    push_cast; ring
  rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]

private theorem shift_T (r : ℤ) (z : ℂ) (hz : 0<z.im) :
    shifted ((r:ℂ)/16) (16*(z+1)) = root32 (r^2)*shifted ((r:ℂ)/16) (16*z) ∧
    moment ((r:ℂ)/16) (16*(z+1)) = root32 (r^2)*moment ((r:ℂ)/16) (16*z) := by
  have h2 : 0<(16*z).im := by simpa using (mul_pos (by norm_num : (0:ℝ)<16) hz)
  have h3 : 0<(16*(z+1)).im := by simpa using h2
  constructor
  · exact (shifted_hasSum _ _ h3).unique (((shifted_hasSum _ _ h2).mul_left _).congr_fun fun n ↦ atom_T r n z)
  · apply (moment_hasSum _ _ h3).unique
    apply ((moment_hasSum _ _ h2).mul_left _).congr_fun; intro n
    rw [atom_T]; ring

theorem component_T (r s : ℤ) (z : ℂ) (hz : 0<z.im) :
    component r s (z+1) = root32 (r^2+s^2)*component r s z := by
  unfold component harmonic
  obtain ⟨er,mr⟩ := shift_T r z hz
  obtain ⟨es,ms⟩ := shift_T s z hz
  rw [mr,es,er,ms]
  have ha : root32 (r^2+s^2) = root32 (r^2)*root32 (s^2) := by
    unfold root32; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [ha]; ring

private theorem coset_translate (s z : ℂ) (hz : 0<z.im) :
    shifted (s+1) z = shifted s z ∧ moment (s+1) z = moment s z := by
  let e := Equiv.addRight (1:ℤ)
  have H (n : ℤ) : atom (s+1) z n = atom s z (n+1) := by
    unfold atom; push_cast; congr 1; ring
  constructor
  · apply (shifted_hasSum _ _ hz).unique
    apply (e.hasSum_iff.mpr (shifted_hasSum s z hz)).congr_fun
    exact H
  · apply (moment_hasSum _ _ hz).unique
    apply (e.hasSum_iff.mpr (moment_hasSum s z hz)).congr_fun
    intro n; change _ = (((n+1:ℤ):ℂ)+s)*atom s z (n+1)
    rw [H]; push_cast; ring

private theorem coset_neg (s z : ℂ) (hz : 0<z.im) :
    shifted (-s) z = shifted s z ∧ moment (-s) z = -moment s z := by
  let e := Equiv.neg ℤ
  have H (n : ℤ) : atom (-s) z n = atom s z (-n) := by unfold atom; push_cast; congr 1; ring
  constructor
  · apply (shifted_hasSum _ _ hz).unique
    exact (e.hasSum_iff.mpr (shifted_hasSum s z hz)).congr_fun H
  · apply (moment_hasSum _ _ hz).unique
    apply (e.hasSum_iff.mpr (moment_hasSum s z hz).neg).congr_fun
    intro n; change _ = -((((-n:ℤ):ℂ)+s)*atom s z (-n))
    rw [H]; push_cast; ring

theorem component_congr (r s : ℤ) (z : ℂ) (hz : 0<z.im) :
    component (r+16) s z = component r s z ∧ component r (s+16) z = component r s z := by
  have h : 0<(16*z).im := by simpa using (mul_pos (by norm_num : (0:ℝ)<16) hz)
  unfold component harmonic; push_cast
  have H (a : ℂ) : (a+16)/16=a/16+1 := by ring
  rw [H,H]
  obtain ⟨er,mr⟩ := coset_translate ((r:ℂ)/16) _ h
  obtain ⟨es,ms⟩ := coset_translate ((s:ℂ)/16) _ h
  rw [er,es,mr,ms]; exact ⟨rfl,rfl⟩

theorem component_neg (r s : ℤ) (z : ℂ) (hz : 0<z.im) :
    component (-r) (-s) z = -component r s z := by
  have h : 0<(16*z).im := by simpa using (mul_pos (by norm_num : (0:ℝ)<16) hz)
  unfold component harmonic; push_cast; simp only [neg_div]
  obtain ⟨er,mr⟩ := coset_neg ((r:ℂ)/16) _ h
  obtain ⟨es,ms⟩ := coset_neg ((s:ℂ)/16) _ h
  rw [er,es,mr,ms]; ring

end BSDWeilTheta

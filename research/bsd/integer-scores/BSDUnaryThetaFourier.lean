import BSDWeilTheta

/-! Fourier transformation of unary theta components for any positive modulus. -/
namespace BSDUnaryThetaFourier
open Complex Real BSDWeilTheta
noncomputable section

def component (m : ℕ) (r : ℤ) (z : ℂ) := shifted ((r:ℂ)/m) (m*z)
def phase (m : ℕ) (r j : ℤ) := Complex.exp ((r*j:ℤ)*(2*π*Complex.I/(m:ℂ)))

private def index (m : ℕ) [NeZero m] : Fin m × ℤ ≃ ℤ :=
  (Equiv.prodComm _ _).trans (Int.divModEquiv m).symm

private theorem term (m : ℕ) [NeZero m] (r : ℤ) (j : Fin m) (n : ℤ) (z : ℂ) :
    jacobiTheta₂_term (index m (j,n)) ((r:ℂ)/m) (z/m)=
      phase m r j.val*atom ((j.val:ℂ)/m) (m*z) n := by
  unfold jacobiTheta₂_term phase atom
  change Complex.exp (2*π*Complex.I*((n*m+(j.val:ℤ):ℤ):ℂ)*((r:ℂ)/m)+
    π*Complex.I*((n*m+(j.val:ℤ):ℤ):ℂ)^2*(z/m))=_
  rw [← Complex.exp_add]
  calc
    _ = Complex.exp (((n*r:ℤ):ℂ)*(2*π*Complex.I)+
        (((r*(j.val:ℤ):ℤ):ℂ)*(2*π*Complex.I/(m:ℂ))+
        π*Complex.I*((n:ℂ)+(j.val:ℂ)/m)^2*(m*z))) := by
      congr 1; push_cast
      have hn : (m:ℂ)≠0 := by exact_mod_cast (NeZero.ne m)
      field_simp; ring
    _ = _ := by rw [Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem decomposition (m : ℕ) [NeZero m] (r : ℤ) (z : ℂ) (hz : 0<z.im) :
    jacobiTheta₂ ((r:ℂ)/m) (z/m)=∑ j : Fin m, phase m r j.val*component m j.val z := by
  have hm : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h₁ : 0<(z/m).im := by simpa using div_pos hz hm
  have h₂ : 0<((m:ℂ)*z).im := by simpa [Complex.mul_im] using mul_pos hm hz
  have h := (index m).hasSum_iff.mpr (hasSum_jacobiTheta₂_term ((r:ℂ)/m) h₁)
  apply (h.prod_fiberwise (g:=fun j : Fin m ↦ phase m r j.val * component m j.val z) ?_).unique
    (hasSum_fintype _)
  intro j; exact ((shifted_hasSum ((j.val:ℂ)/m) _ h₂).mul_left _).congr_fun (fun n ↦ term m r j n z)

theorem inversion (m : ℕ) [NeZero m] (r : ℤ) (z : ℂ) (hz : 0<z.im) :
    component m r (-1/z)=(-Complex.I*(z/m))^(1/2:ℂ)*
      ∑ j : Fin m, phase m r j.val*component m j.val z := by
  have hn : (m:ℂ)≠0 := by exact_mod_cast (NeZero.ne m)
  have nz : z≠0 := by intro e; simp [e] at hz
  have h := (poisson_pair ((r:ℂ)/m) (z/m) (div_ne_zero nz hn)).1
  rw [decomposition m r z hz] at h
  simpa only [component,show (-1:ℂ)/(z/m)=m*(-1/z) by field_simp] using h

end
end BSDUnaryThetaFourier

import BSDCongruentContinuation
import BSDWeilTheta

/-! The coefficients of the conductor-32 curve as a single coset of a Gaussian lattice. -/

open OMATW OMARN

namespace BSDPrimaryTheta

def primary (a b : ℤ) : Prop := b % 2 = 0 ∧ (a+b) % 4 = 1

instance (a b : ℤ) : Decidable (primary a b) := by unfold primary; infer_instance

theorem primary_iff (a b : ℤ) :
    primary a b ↔ ∃ k l : ℤ, a=1+2*k-2*l ∧ b=2*k+2*l := by
  unfold primary
  constructor
  · intro h; exact ⟨(a+b-1)/4, (b-a+1)/4, by omega, by omega⟩
  · rintro ⟨k,l,rfl,rfl⟩; constructor <;> omega

private def flip (v : ℤ × ℤ) : ℤ × ℤ := if v.2%4=2 then (-v.1,v.2) else v

private lemma flip_flip (v : ℤ × ℤ) : flip (flip v) = v := by
  rcases v with ⟨a,b⟩; by_cases h : b%4=2 <;> simp [flip,h]

def shell (m : ℕ) := ((Finset.Icc (-(m:ℤ)) (m:ℤ)) ×ˢ (Finset.Icc (-(m:ℤ)) (m:ℤ))).filter
  (fun v : ℤ × ℤ ↦ v.1^2+v.2^2=m)

private lemma flip_mem {m : ℕ} {v : ℤ × ℤ} (h : v ∈ shell m) : flip v ∈ shell m := by
  rcases v with ⟨a,b⟩
  by_cases hb : b%4=2
  · simp only [flip,hb,if_true,shell,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,
      neg_sq] at h ⊢
    exact ⟨⟨⟨by omega,by omega⟩,h.1.2⟩,h.2⟩
  · simpa [flip,hb] using h

/-- The weight-one homogeneous polynomial Re(z) on the single coset
1+(2+2i) Z[i] gives all Hasse–Weil coefficients of y²=x³−x. -/
theorem coeff_eq_primary (m : ℕ) :
    twCoeff 1 1 m = ∑ v ∈ shell m, if primary v.1 v.2 then v.1 else 0 := by
  have h := leadN_twCoeff_odd (n:=1) (by decide) m
  change twCoeff 1 1 m = _ at h
  rw [h]; unfold latticeCoeff
  apply Finset.sum_nbij' flip flip (fun _ hv ↦ flip_mem hv) (fun _ hv ↦ flip_mem hv)
    (fun v _ ↦ flip_flip v) (fun v _ ↦ flip_flip v)
  rintro ⟨a,b⟩ _
  simp only [leadN_phi,leadN_bo,leadN_al,jacobiSym.one_right,mul_one,zero_mul,add_zero,primary,flip]
  split_ifs <;> simp_all <;> omega

open BSDWeilTheta Complex Real

private def coords (v : ℤ × ℤ) : ℤ × ℤ := (1+2*v.1-2*v.2,2*v.1+2*v.2)

private theorem coords_inj : Function.Injective coords := by
  rintro ⟨k,l⟩ ⟨u,v⟩ h; simp only [coords,Prod.mk.injEq] at h ⊢; omega

private def degree (v : ℤ × ℤ) := (v.1^2+v.2^2).toNat

private theorem cast_degree (v : ℤ × ℤ) : (degree v : ℤ) = v.1^2+v.2^2 :=
  Int.toNat_of_nonneg (by positivity)

private noncomputable def term (z : ℂ) (v : ℤ × ℤ) : ℂ :=
  if primary v.1 v.2 then (v.1:ℂ)*Complex.exp (2*π*I*(degree v)*z) else 0

private theorem mul_sums {f g : ℤ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun v : ℤ × ℤ ↦ f v.1 * g v.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm (f:=f) (g:=g) hf.summable.norm hg.summable.norm)

private theorem primary_sum (z : ℂ) (hz : 0<z.im) :
    HasSum (term z) (2*component 4 (-4) z) := by
  have h16 : 0<(16*z).im := by simpa using (mul_pos (by norm_num : (0:ℝ)<16) hz)
  let s : ℂ := ((4:ℤ):ℂ)/16
  let t : ℂ := ((-4:ℤ):ℂ)/16
  have es := shifted_hasSum s _ h16
  have et := shifted_hasSum t _ h16
  have ms := moment_hasSum s _ h16
  have mt := moment_hasSum t _ h16
  have A := mul_sums ms et
  have B := mul_sums es mt
  apply (coords_inj.hasSum_iff (f:=term z) ?_).mp
  · change HasSum (term z ∘ coords) (2*(moment s (16*z)*shifted t (16*z)-shifted s (16*z)*moment t (16*z)))
    apply ((A.sub B).mul_left 2).congr_fun
    rintro ⟨k,l⟩
    have hp : primary (coords (k,l)).1 (coords (k,l)).2 := (primary_iff _ _).mpr ⟨k,l,rfl,rfl⟩
    simp only [Function.comp_apply,term,hp,if_true,atom]
    have H : (degree (coords (k,l)):ℂ)=
        ((1+2*(k:ℂ)-2*l)^2+(2*k+2*l)^2) := by exact_mod_cast cast_degree (coords (k,l))
    change ((1+2*k-2*l:ℤ):ℂ)*Complex.exp (2*π*I*(degree (coords (k,l)))*z) = _
    rw [H]
    dsimp [s,t]
    push_cast
    have e : (2:ℂ)*π*I*((1+2*(k:ℂ)-2*l)^2+(2*k+2*l)^2)*z =
      π*I*((k:ℂ)+4/16)^2*(16*z)+π*I*((l:ℂ)+(-4)/16)^2*(16*z) := by ring
    rw [e,Complex.exp_add]; ring
  · rintro ⟨a,b⟩ h
    have hp : ¬primary a b := by
      intro hh; obtain ⟨k,l,rfl,rfl⟩ := (primary_iff a b).mp hh; exact h ⟨(k,l),rfl⟩
    simp [term,hp]

private theorem mem_shell (v : ℤ × ℤ) (m : ℕ) : v∈shell m ↔ degree v=m := by
  simp only [shell,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  have hc := cast_degree v
  constructor
  · rintro ⟨_,h⟩; omega
  · intro h
    rw [h] at hc
    have H (a b : ℤ) (he : (m:ℤ)=a^2+b^2) : -(m:ℤ)≤a ∧ a ≤ (m : ℤ) := by
      have h1 : 0≤a*(a-1) := by
        by_cases h : 0 < a
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have h2 : 0≤a*(a+1) := by
        by_cases h : 0 ≤ a
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      constructor <;> nlinarith [sq_nonneg b]
    exact ⟨⟨H _ _ hc,H _ _ (by rw [add_comm]; exact hc)⟩,hc.symm⟩

/-- The primary harmonic theta component is the holomorphic q-series with the literal
Hasse–Weil coefficients of the conductor-32 curve, throughout the upper half-plane. -/
theorem hasSum_LFunction (z : ℂ) (hz : 0<z.im) :
    HasSum (fun m : ℕ ↦ ((ETw 1 1).LFunction m : ℂ)*Complex.exp (2*π*I*m*z))
      (2*component 4 (-4) z) := by
  apply ((primary_sum z hz).tsum_fiberwise degree).congr_fun
  intro m
  rw [tsum_subtype, tsum_eq_sum (s:=shell m) (fun v hv ↦ ?_)]
  · rw [LFunction_ETw 1 (by decide) 1 squarefree_one (by decide),coeff_eq_primary]
    push_cast; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v hv
    have hd := (mem_shell v m).mp hv
    by_cases h : primary v.1 v.2 <;> simp [h,Set.mem_preimage,hd,term]
  · apply Set.indicator_of_notMem; simpa using (mem_shell v m).not.mp hv

/-- The antisymmetric vector used by the finite level-32 calculation has exactly
the Hasse–Weil q-expansion, including its scalar normalization. -/
theorem hasSum_primary_vector (z : ℂ) (hz : 0<z.im) :
    HasSum (fun m : ℕ ↦ ((ETw 1 1).LFunction m : ℂ)*Complex.exp (2*π*I*m*z))
      (component 4 12 z - component 12 4 z) := by
  have h1 := (component_congr 4 (-4) z hz).2
  have h2 := (component_congr (-4) 4 z hz).1
  have h3 := component_neg 4 (-4) z hz
  norm_num at h1 h2 h3
  rw [h1,h2,h3,sub_neg_eq_add,← two_mul]
  exact hasSum_LFunction z hz

end BSDPrimaryTheta

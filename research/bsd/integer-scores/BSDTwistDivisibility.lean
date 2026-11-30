import BSDOddPairFamily

/-! Divisibility of iterated quadratic twists of the integral level-32 cusp
periods. Each odd prime contributes a factor of two to both coordinates. -/
namespace BSDTwistDivisibility
open BSDJacobiPeriods BSDCuspEvaluator BSDFivePairQuadrant OMACM8

abbrev Functions := ℚ → ℤ
abbrev Periodic (f : Functions) := ∀ (r : ℚ) (k : ℤ), f (r+k)=f r

def dil (m : ℕ) : Functions →ₗ[ℤ] Functions where
  toFun f r := f (m*r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def op {p : ℕ} [NeZero p] (w : ZMod p → ℤ) : Functions →ₗ[ℤ] Functions where
  toFun f r := ∑ x, w x * f (r+pt x)
  map_add' f g := by ext r; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a f := by ext r; simp [Finset.mul_sum,mul_left_comm]

theorem op_periodic {p : ℕ} [NeZero p] (w : ZMod p → ℤ) {f : Functions} (hf : Periodic f) :
    Periodic (op w f) := by
  intro r k; change (∑ x, w x*f (r+k+pt x))=_
  simp only [add_right_comm r (k:ℚ),hf]; rfl

theorem commute {p q : ℕ} [NeZero p] [NeZero q] (w : ZMod p → ℤ) (v : ZMod q → ℤ) (f : Functions) :
    op w (op v f)=op v (op w f) := by
  ext r; change (∑ x, w x*(∑ y, v y*f (r+pt x+pt y)))=∑ y, v y*(∑ x, w x*f (r+pt y+pt x))
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro x _
  rw [add_right_comm]; ring

private theorem rescale {p : ℕ} [ip : Fact p.Prime] {f : Functions} (hf : Periodic f)
    (r : ℚ) (m : ℕ) (x : ZMod p) : f (r+(m:ℚ)*pt x)=f (r+pt ((m:ZMod p)*x)) := by
  let a := m*x.val
  have ha : ((m:ZMod p)*x).val=a%p := by
    have h : ((a:ℕ):ZMod p)=(m:ZMod p)*x := by simp [a]
    rw [← h,ZMod.val_natCast]
  have he : (m:ℚ)*pt x = pt ((m:ZMod p)*x)+((a/p:ℕ):ℚ) := by
    unfold pt; rw [ha]
    field_simp [show (p:ℚ)≠0 by exact_mod_cast ip.out.ne_zero]
    have H := congrArg (Nat.cast : ℕ → ℚ) (Nat.mod_add_div a p)
    dsimp only [a] at H ⊢
    push_cast at H; linear_combination -H
  rw [he,← add_assoc]
  exact hf _ (a/p:ℕ)

theorem scale_op {p : ℕ} [Fact p.Prime] {w : ZMod p → ℤ} (m : ℕ) (hm : (m:ZMod p)≠0)
    {e : ℤ} (he : e^2=1) (hw : ∀ x, w ((m:ZMod p)*x)=e*w x) (f : Functions) (hf : Periodic f) :
    op w (dil m f)=e • dil m (op w f) := by
  ext r
  change (∑ x, w x*f ((m:ℚ)*(r+pt x)))=e*(∑ x, w x*f ((m:ℚ)*r+pt x))
  simp only [mul_add,rescale hf]
  exact BSDFivePairHecke.twist_permute w (fun x ↦ f ((m:ℚ)*r+pt x)) hm he hw

abbrev Prime := {p : ℕ // p.Prime}
instance (p : Prime) : Fact p.val.Prime := ⟨p.property⟩
def quad (p : Prime) := op (χ p.val)
def nonsq (p : Prime) := op (fun x : ZMod p.val ↦ if χ p.val x= -1 then 1 else 0)
def total (p : Prime) := op (fun _ : ZMod p.val ↦ (1:ℤ))

private theorem split_weight (p : Prime) (f : Functions) :
    quad p f=total p f-f-(2:ℤ) • nonsq p f := by
  ext r
  have H (x : ZMod p.val) :
      χ p.val x*f (r+pt x)=f (r+pt x)-(if x=0 then f r else 0)-
        2*((if χ p.val x= -1 then 1 else 0)*f (r+pt x)) := by
    by_cases hx : x=0
    · subst x; simp [pt,χ]
    · rcases quadraticChar_dichotomy hx with h|h <;> change χ p.val x=_ at h
      · simp [hx,h]
      · simp [hx,h]; ring
  change (∑ x, χ p.val x*f (r+pt x))=(∑ x : ZMod p.val, 1*f (r+pt x))-f r-
    2*∑ x : ZMod p.val, (if χ p.val x= -1 then 1 else 0)*f (r+pt x)
  simp only [H,Finset.sum_sub_distrib,← Finset.mul_sum,one_mul]
  simp

private theorem nonzero_cast {p q : Prime} (h : p≠q) : (p.val:ZMod q.val)≠0 :=
  ZMod.prime_ne_zero q.val p.val (fun e ↦ h (Subtype.ext e.symm))

private theorem sq_scale {p : Prime} (w : ZMod p.val → ℤ) (q : Prime) (h : q≠p)
    (hw : ∀ x, w (((q.val:ZMod p.val)^2)*x)=w x) (f : Functions) (hf : Periodic f) :
    op w (dil (q.val^2) f)=dil (q.val^2) (op w f) := by
  simpa using scale_op (w:=w) (q.val^2) (by push_cast; exact pow_ne_zero _ (nonzero_cast h))
    (e:=1) (by decide) (by simpa using hw) f hf

private theorem sq_quad {p q : Prime} (h : q≠p) (x : ZMod p.val) :
    χ p.val (((q.val:ZMod p.val)^2)*x)=χ p.val x := by
  rw [map_mul,map_pow,quadraticChar_sq_one (nonzero_cast h),one_mul]

def iter : List Prime → Functions → Functions
  | [], f => f
  | p::ps, f => quad p (iter ps f)

theorem iter_periodic (ps : List Prime) (f : Functions) (hf : Periodic f) : Periodic (iter ps f) := by
  induction ps with
  | nil => exact hf
  | cons p ps ih => exact op_periodic _ ih

def EvenHecke (p : Prime) (f : Functions) := ∃ a : ℤ, total p f = (2*a) • dil p.val f-dil (p.val^2) f

private theorem iter_hecke {p : Prime} (ps : List Prime) (hn : p∉ps) {f g : Functions}
    (hf : Periodic f) (hg : Periodic g)
    {a : ℤ} (h : total p f=(2*a) • dil p.val g-dil (p.val^2) f) :
    ∃ b : ℤ, total p (iter ps f)=(2*b) • dil p.val (iter ps g)-dil (p.val^2) (iter ps f) := by
  induction ps with
  | nil => exact ⟨a,h⟩
  | cons q ps ih =>
    simp only [List.mem_cons,not_or] at hn
    obtain ⟨b,hb⟩ := ih hn.2
    let e := χ q.val (p.val:ZMod q.val)
    have hm := nonzero_cast hn.1
    have H := scale_op (w:=χ q.val) p.val hm (quadraticChar_sq_one hm) (map_mul _ _) _ (iter_periodic ps g hg)
    have HS := sq_scale (χ q.val) p hn.1 (sq_quad hn.1) _ (iter_periodic ps f hf)
    refine ⟨b*e,?_⟩
    change op _ (op _ (iter ps f))=_
    rw [commute]; change quad q (total p (iter ps f))=_
    rw [hb,map_sub,map_smul]
    change (2*b) • op (χ q.val) (dil p.val (iter ps g))-op (χ q.val) (dil (p.val^2) (iter ps f))=_
    rw [H,HS,smul_smul]; congr 2; ring

abbrev Stable (T : Functions →ₗ[ℤ] ℤ) (p : Prime) :=
  ∀ f : Functions, Periodic f → T (dil (p.val^2) f)=T f

/-- Evaluating the twists against any integral linear functional invariant
under square dilations supplies one factor of two per distinct prime. -/
theorem iter_dvd_family {ι : Type*} (F : ι → Functions) (hf : ∀ i, Periodic (F i)) (ps : List Prime)
    (hd : ps.Nodup) (hh : ∀ p ∈ ps, ∀ i, ∃ (a : ℤ) (j : ι),
      total p (F i)=(2*a) • dil p.val (F j)-dil (p.val^2) (F i))
    (i : ι) (T : Functions →ₗ[ℤ] ℤ) (ht : ∀ p ∈ ps, Stable T p) :
    (2:ℤ)^ps.length ∣ T (iter ps (F i)) := by
  induction ps generalizing i T with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    let g := iter ps (F i)
    have hg : Periodic g := iter_periodic ps (F i) (hf i)
    obtain ⟨u,j,hu⟩ := hh p (by simp) i
    obtain ⟨a,hA⟩ := iter_hecke ps hne (hf i) (hf j) hu
    have ht' := fun q (hq : q∈ps) ↦ ht q (List.mem_cons_of_mem _ hq)
    have ih' := ih hnd (fun q hq ↦ hh q (List.mem_cons_of_mem _ hq))
    have h₁ := ih' i T ht'
    have h₂ := ih' j (T.comp (dil p.val)) (by
      intro q hq F hF
      change T (dil p.val (dil (q.val^2) F))=T (dil p.val F)
      rw [show dil p.val (dil (q.val^2) F)=dil (q.val^2) (dil p.val F) by
        ext r; change F (_*(_*r))=F (_*(_*r)); congr 1; ring]
      apply ht' q hq
      intro r k
      change F ((p.val:ℚ)*(r+k))=F ((p.val:ℚ)*r)
      rw [mul_add,show (p.val:ℚ)*(k:ℚ)=((p.val*(k:ℤ):ℤ):ℚ) by push_cast; rfl,hF])
    have h₃ := ih' i (T.comp (nonsq p)) (by
      intro q hq F hF
      have hqp : q≠p := fun e ↦ hne (e ▸ hq)
      change T (op _ (dil (q.val^2) F))=T (op _ F)
      rw [sq_scale _ q hqp (fun x ↦ by simp only [sq_quad hqp]) F hF]
      exact ht' q hq _ (op_periodic _ hF))
    change (2:ℤ)^ps.length∣T g at h₁
    change (2:ℤ)^ps.length∣T (dil p.val (iter ps (F j))) at h₂
    change (2:ℤ)^ps.length∣T (nonsq p g) at h₃
    obtain ⟨v,hi⟩ := h₁
    obtain ⟨w,hj⟩ := h₂
    obtain ⟨k,hk⟩ := h₃
    refine ⟨a*w-v-k,?_⟩
    change T (quad p g)=_
    rw [split_weight,show total p g=(2*a) • dil p.val (iter ps (F j))-dil (p.val^2) g from hA,
      map_sub,map_sub,map_sub,map_smul,map_smul,ht p (by simp) g hg,hi,hj,hk]
    simp only [smul_eq_mul,List.length_cons,pow_succ]; ring

theorem iter_dvd (ps : List Prime) (hd : ps.Nodup) (f : Functions) (hf : Periodic f)
    (hh : ∀ p ∈ ps, EvenHecke p f) (T : Functions →ₗ[ℤ] ℤ) (ht : ∀ p ∈ ps, Stable T p) :
    (2:ℤ)^ps.length ∣ T (iter ps f) := by
  apply iter_dvd_family (fun _ : Unit ↦ f) (fun _ ↦ hf) ps hd _ () T ht
  intro p hp _
  obtain ⟨a,ha⟩ := hh p hp
  exact ⟨a,(),ha⟩

end BSDTwistDivisibility

import BSDLevel92Theta

/-! The elementary norm calculus in the quadratic order of discriminant −23. -/
namespace BSDDiscriminant23Norm

abbrev Pair := ℤ × ℤ
def norm (u : Pair) : ℤ := u.1^2+u.1*u.2+6*u.2^2
def conj (u : Pair) : Pair := (u.1+u.2,-u.2)
def mul (u v : Pair) : Pair := (u.1*v.1-6*u.2*v.2,u.1*v.2+u.2*v.1+u.2*v.2)
def scale (k : ℤ) (u : Pair) : Pair := (k*u.1,k*u.2)

private theorem norm_mul (u v : Pair) : norm (mul u v)=norm u*norm v := by
  dsimp [norm,mul]; ring

private theorem norm_conj (u : Pair) : norm (conj u)=norm u := by
  dsimp [conj,norm]; ring

private theorem small (w : Pair) (h : norm w ≤ 4) : w.2=0 := by
  have sq : w.2^2 ≤ 0 := by
    dsimp [norm] at h
    by_contra! e
    nlinarith [sq_nonneg (2*w.1+w.2)]
  nlinarith [sq_nonneg w.2]

private theorem multiple (p : ℕ) [Fact p.Prime] (u v : Pair) (hu : (p:ℤ)∣norm u) (hv : (p:ℤ)∣norm v) :
    (∃ w, mul u v=scale p w) ∨ (∃ w, mul (conj u) v=scale p w) := by
  have cast (t : ℤ) : ((t:ZMod p)=0) ↔ (p:ℤ)∣t := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have h (b : Pair) (hb : (p:ℤ)∣norm b) (hz : ((b.2:ℤ):ZMod p)=0) : ∃ w, b=scale p w := by
    have z := (cast _).mpr hb
    simp only [norm,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hz,mul_zero,
      zero_pow (by decide : 2≠0),add_zero,sq_eq_zero_iff] at z
    obtain ⟨x,hx⟩ := (cast _).mp z
    obtain ⟨y,hy⟩ := (cast _).mp hz
    exact ⟨(x,y),Prod.ext hx hy⟩
  have hm (a : Pair) : (p:ℤ) ∣ norm (mul a v) := by rw [norm_mul]; exact dvd_mul_of_dvd_right hv _
  have identity : (mul u v).2*(mul (conj u) v).2=v.2^2*norm u-u.2^2*norm v := by
    dsimp [mul,norm,conj]; ring
  have e : ((mul u v).2:ZMod p)*((mul (conj u) v).2:ZMod p)=0 := by
    rw [←Int.cast_mul,identity,Int.cast_sub,Int.cast_mul,Int.cast_mul,(cast _).mpr hu,(cast _).mpr hv]
    ring
  exact (mul_eq_zero.mp e).imp (h _ (hm _)) (h _ (hm _))

private theorem inverse_mul (u v : Pair) : mul (conj u) (mul u v)=scale (norm u) v := by
  apply Prod.ext <;> dsimp [mul,conj,scale,norm] <;> ring

private theorem cancel_scale {n : ℤ} (hn : n≠0) {a b : Pair} (h : scale n a=scale n b) : a=b := by
  exact Prod.ext (mul_left_cancel₀ hn (congrArg Prod.fst h)) (mul_left_cancel₀ hn (congrArg Prod.snd h))

private theorem oriented (p : ℕ) [Fact p.Prime] (k : ℤ) (hk : 0<k) (hk' : k≤2)
    (u v : Pair) (hu : norm u=k*p) (hv : norm v=k*p) (hm : ∃ w, mul u v=scale p w) :
    v=conj u ∨ v= -(conj u) := by
  obtain ⟨w,hw⟩ := hm
  have hp : 0<(p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have n := congrArg norm hw
  rw [norm_mul,hu,hv] at n
  have ns : norm (scale p w)=(p:ℤ)^2*norm w := by dsimp [norm,scale]; ring
  rw [ns] at n
  have nw : norm w=k^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne' : (p:ℤ)^2≠0)
    linear_combination -n
  have wy := small w (by rw [nw]; nlinarith [mul_nonneg (sub_nonneg.mpr hk') (by omega : 0≤2+k)])
  have xx : w.1^2=k^2 := by simpa [norm,wy] using nw
  have e := congrArg (mul (conj u)) hw
  rw [inverse_mul,hu] at e
  have nz := (mul_pos hk hp).ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp xx with pos | neg
  · left; apply cancel_scale nz
    rw [e]; apply Prod.ext <;> dsimp [mul,scale,conj] <;> rw [wy,pos] <;> ring
  · right; apply cancel_scale nz
    rw [e]; apply Prod.ext <;> dsimp [mul,scale,conj] <;> rw [wy,neg] <;> ring

theorem orbit (p : ℕ) [Fact p.Prime] (k : ℤ) (hk : 0<k) (hk' : k≤2)
    (u v : Pair) (hu : norm u=k*p) (hv : norm v=k*p) :
    v=u ∨ v= -u ∨ v=conj u ∨ v= -(conj u) := by
  obtain h | h := multiple p u v (hu ▸ dvd_mul_left _ _) (hv ▸ dvd_mul_left _ _)
  · exact Or.inr (Or.inr (oriented p k hk hk' u v hu hv h))
  · have e := oriented p k hk hk' (conj u) v ((norm_conj u).trans hu) hv h
    have cc : conj (conj u)=u := by apply Prod.ext <;> simp [conj]
    rw [cc] at e
    tauto

theorem exclusive (p : ℕ) [Fact p.Prime] (u v : Pair) (hu : norm u=p) (hv : norm v=2*p) : False := by
  have hp : 0<(p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain h | h := multiple p u v (hu ▸ dvd_refl _) (hv ▸ dvd_mul_left _ _)
  all_goals
    obtain ⟨w,hw⟩ := h
    have e := congrArg norm hw
    simp only [norm_mul,norm_conj,hu,hv] at e
    have ns : norm (scale p w)=(p:ℤ)^2*norm w := by dsimp [norm,scale]; ring
    rw [ns] at e
    have nw : norm w=2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne' : (p:ℤ)^2≠0)
      linear_combination -e
    have wy := small w (by omega)
    simp [norm,wy] at nw
    have cases : w.1 ≤ -2 ∨ w.1 = -1 ∨ w.1 = 0 ∨ w.1 = 1 ∨ 2 ≤ w.1 := by omega
    rcases cases with h | h | h | h | h <;> first | rw [h] at nw; norm_num at nw | nlinarith [mul_self_nonneg (w.1+1),mul_self_nonneg (w.1-1),mul_nonneg (by omega : 0≤w.1-2) (by omega : 0≤w.1+2)] | nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : w.1-2≤0) (by omega : w.1+2≤0)]

end BSDDiscriminant23Norm

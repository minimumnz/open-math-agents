import BSDMordellScaling

/-! The difference of the two cubic rotations gives rational coordinates
after scaling by a square root of −3. -/
namespace BSDMordellThreeChord
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling
noncomputable section

def X {K : Type*} [Field K] (b x : K) := (x^3+4*b)/x^2
def Y {K : Type*} [Field K] (b x y : K) := y*(x^3-8*b)/x^3

theorem mapped {K : Type*} [Field K] {b x y : K} (hp : (curve b).toAffine.Equation x y) (hx : x≠0) :
    (curve (-27*b)).toAffine.Equation (X b x) (Y b x y) := by
  rw [equation] at hp ⊢
  unfold X Y
  field_simp [hx]
  linear_combination (x^3-8*b)^2*hp

def z (d : ℂ) := (d-1)/2
def w (d : ℂ) := (-d-1)/2

theorem roots {d : ℂ} (hd : d^2= -3) :
    (z d)^2=w d ∧ (w d)^2=z d ∧ (z d)^3=1 ∧ (w d)^3=1 := by
  have hz : (z d)^2=w d := by unfold z w; linear_combination hd/4
  have hw : (w d)^2=z d := by unfold z w; linear_combination hd/4
  have hp : z d*w d=1 := by unfold z w; linear_combination -hd/4
  refine ⟨hz,hw,?_,?_⟩
  · rw [pow_succ,hz,mul_comm,hp]
  · rw [pow_succ,hw,hp]

theorem rotation {b u : ℂ} [(curve b).IsElliptic] (h : u^3=1) :
    ∃ T : (curve b).toAffine.Point ≃+ (curve b).toAffine.Point,
      ∀ x y (p : (curve b).toAffine.Nonsingular x y), ∃ h, T (.some x y p)=.some (u^2*x) y h := by
  have hn : u≠0 := by rintro rfl; norm_num at h
  have h6 : u^6=1 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,h,one_pow]
  refine ⟨scale hn (by rw [h6,one_mul]),?_⟩
  intro x y p
  simpa [h] using (scale_some hn (b:=b) (c:=b) (by rw [h6,one_mul]) p)

private theorem line {d b x y : ℂ} (hd : d^2= -3) (hx : x≠0) (hp : y^2=x^3+b) :
    let m := (2*y)/(d*x)
    let xx := m^2-z d*x-w d*x
    d^2*xx=X b x ∧ d^3*(m*(z d*x-xx)-y)=Y b x y := by
  dsimp only
  have hd0 : d≠0 := by rintro rfl; norm_num at hd
  have hsum : z d+w d= -1 := by unfold z w; ring
  have hs : -z d*x-w d*x=x := by linear_combination -x*hsum
  have xx : (2*y/(d*x))^2-z d*x-w d*x=(2*y/(d*x))^2+x := by linear_combination hs
  rw [xx]
  have hX : d^2*((2*y/(d*x))^2+x)=X b x := by
    unfold X
    field_simp [hd0,hx]
    linear_combination 4*hp+x^3*hd
  refine ⟨hX,?_⟩
  have hy : d^3*(2*y/(d*x)*(z d*x-((2*y/(d*x))^2+x))-y)=
      2*y/x*(d^2*(z d*x)-X b x)-d^3*y := by
    rw [←hX]; field_simp [hd0,hx]
  rw [hy,hd]
  unfold z X Y
  field_simp [hx]
  linear_combination -x^3*y*d*hd

private theorem some_at {E : Affine ℂ} {x y x' y' : ℂ} (hp : E.Nonsingular x y)
    (hx : x=x') (hy : y=y') : ∃ h, (.some x y hp : E.Point)=.some x' y' h := by
  subst x'; subst y'; exact ⟨hp,rfl⟩

theorem chord {d b x y : ℂ} (hd : d^2= -3) (hx : x≠0) (hp : y^2=x^3+b)
    (P : (curve b).toAffine.Nonsingular (z d*x) y) (Q : (curve b).toAffine.Nonsingular (w d*x) y) :
    ∃ h, (.some (z d*x) y P : (curve b).toAffine.Point)-.some (w d*x) y Q =
      .some ((X b x)/d^2) ((Y b x y)/d^3) h := by
  have hd0 : d≠0 := by rintro rfl; norm_num at hd
  have hdiff : z d*x-w d*x=d*x := by unfold z w; ring
  have hne : z d*x≠w d*x := by
    intro h
    exact (mul_ne_zero hd0 hx) (hdiff.symm.trans (sub_eq_zero.mpr h))
  let m := (2*y)/(d*x)
  have hm : (curve b).toAffine.slope (z d*x) (w d*x) y ((curve b).toAffine.negY (w d*x) y)=m := by
    rw [slope_of_X_ne hne,hdiff]
    unfold Affine.negY m; simp [curve]; ring
  have hs := line hd hx hp
  let xx := m^2-z d*x-w d*x
  change d^2*xx=X b x ∧ d^3*(m*(z d*x-xx)-y)=Y b x y at hs
  have h1 : xx=X b x/d^2 := (eq_div_iff (pow_ne_zero _ hd0)).mpr ((mul_comm ..).trans hs.1)
  have h2 : m*(z d*x-xx)-y=Y b x y/d^3 := (eq_div_iff (pow_ne_zero _ hd0)).mpr ((mul_comm ..).trans hs.2)
  rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hne]
  have hxx : (curve b).toAffine.addX (z d*x) (w d*x) m=xx := by simp [Affine.addX,curve,xx]
  have hyy : (curve b).toAffine.addY (z d*x) (w d*x) y m=m*(z d*x-xx)-y := by
    simp [Affine.addY,Affine.negY,Affine.negAddY,curve]; ring
  apply some_at _
  · rw [hm]; exact hxx.trans h1
  · rw [hm]; exact hyy.trans h2

end
end BSDMordellThreeChord

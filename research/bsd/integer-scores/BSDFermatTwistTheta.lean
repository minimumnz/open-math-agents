import BSDFermatTwistTransform

/-! Weight-two inversion at level 27 d² for twists of the Fermat cubic. -/
namespace BSDFermatTwistTheta
open BSDMordellScaling BSDMordellPrior OMAJ0 OMAF36
open BSDFermatCubicDual BSDFermatCubicTheta BSDFermatTwistTransform BSDFermatTwistCoefficients
noncomputable section

def c (d m : ℕ) : ℤ := jacobiSym m d*(curve (16:ℚ)).LFunction m

def theta (d : ℕ) (u : ℝ) := ∑' m : ℕ, (c d m:ℝ)*Real.exp (-Real.pi*m*u)

private theorem collectJ (d : ℕ) (F : ℤ × ℤ → ℤ) {t S : ℝ}
    (h : HasSum (fun w ↦ ((jacobiSym (normE w) d*F w:ℤ):ℝ)*Real.exp (-Real.pi*(normE w:ℝ)*t)) S) :
    HasSum (fun m : ℕ ↦ ((jacobiSym m d*(∑ w ∈ leadE_fiber m,F w):ℤ):ℝ)*Real.exp (-Real.pi*m*t)) S := by
  refine (collect _ h).congr_fun fun n ↦ ?_
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w hw ↦ by rw [show normE w=n from leadE_mem_fiber.mp hw]

private theorem primal {d : ℕ} (hd : Squarefree d) (ha : Away d) {t : ℝ} (ht : 0<t) :
    leadF_G (6*d) (twistWeight d) t=2*theta d (4*t) := by
  have hdpos := Nat.pos_of_ne_zero hd.ne_zero
  have hr := leadF_hasSum_W (by omega : 0<6*d) (periodic d) ht
  have h := rect_inj.hasSum_iff (a := leadF_G (6*d) (twistWeight d) t) (f := fun w : ℤ × ℤ ↦
    (twistWeight d w.1 w.2:ℝ)*w.1*Real.exp (-Real.pi*((w.1:ℝ)^2+3*(w.2:ℝ)^2)*t)) (by
      rintro ⟨x,y⟩ hout
      have hp : ¬(x%6=2 ∧ y%6=0 ∨ x%6=5 ∧ y%6=3) := by
        intro he
        exact hout ⟨((x+y)/2,y),Prod.ext (by dsimp [toRect]; omega) rfl⟩
      simp only [twistWeight,weight,if_neg hp,zero_mul,Int.cast_zero])
  let F (w : ℤ × ℤ) := if w.1%3=1 ∧ w.2%3=0 then 2*w.1-w.2 else 0
  have hc := collectJ d F (t:=4*t) ((h.mpr hr).congr_fun (by
    rintro ⟨u,v⟩
    have he : ((2*u-v)%6=2 ∧ v%6=0 ∨ (2*u-v)%6=5 ∧ v%6=3) ↔ u%3=1 ∧ v%3=0 := by omega
    dsimp [Function.comp_def,toRect,twistWeight,weight,normE,F]
    rw [show (2*u-v)^2+3*v^2=4*(u^2-u*v+v^2) by ring,jacobi_four_mul ha]
    simp only [he]
    split_ifs <;> push_cast <;> ring))
  have hs : HasSum (fun m : ℕ ↦ 2*((c d m:ℝ)*Real.exp (-Real.pi*m*(4*t)))) (leadF_G (6*d) (twistWeight d) t) := by
    refine hc.congr_fun fun m ↦ ?_
    dsimp only [F,c]
    rw [primary_sum]
    push_cast; ring
  rw [← hs.tsum_eq,tsum_mul_left,theta]

private theorem inversion_raw {d : ℕ} (hd : Squarefree d) (ha : Away d) {t : ℝ} (ht : 0<t) :
    theta d (1/(27*(d:ℝ)^2*t))=(sign d:ℝ)*108*(d:ℝ)^2*t^2*theta d (4*t) := by
  have hdpos : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
  have hn := Nat.pos_of_ne_zero hd.ne_zero
  let S := Real.sqrt 3*((6*d:ℕ):ℝ)^3*t^2*leadF_G (6*d) (twistWeight d) t
  have hh := leadF_inversion (by omega : 0<6*d) (twistWeight d) ht
  let G (p : ℤ × ℤ) : ℝ := BSDMordellPrior.OMARN.leadN_T (6*d) (twistWeight d) p.1 p.2 * p.1 *
        Real.exp (-Real.pi*((p.1:ℝ)^2+(p.2:ℝ)^2/3)*(1/(((6*d:ℕ):ℝ)^2*t)))
  have h : HasSum (G ∘ toDual) S := (dual_inj.hasSum_iff (f:=G) (by
    rintro ⟨x,y⟩ hout
    have hp : (x-y)%2≠0 := fun he ↦ hout ⟨((x+y)/2,x),Prod.ext rfl (by dsimp [toDual]; omega)⟩
    simp only [G,transform hd ha,if_neg hp,zero_mul])).mpr hh
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsign := sign_cases d
  have hsig : (sign d:ℝ) ≠ 0 := by rcases hsign with he|he <;> rw [he] <;> norm_num
  let F (w : ℤ × ℤ) := leadF_leg3 w.2 * w.2
  have hc := collectJ d F (t:=1/(27*(d:ℝ)^2*t)) ((h.div_const ((d:ℝ)*(sign d:ℝ)*Real.sqrt 3)).congr_fun (by
    rintro ⟨u,v⟩
    dsimp only [Function.comp_def,toDual,G,F,normE]
    rw [transform hd ha,if_pos (by omega),show 3*v^2+(2*u-v)^2=4*(u^2-u*v+v^2) by ring,jacobi_four_mul ha]
    push_cast
    have he : -Real.pi*((v:ℝ)^2+(2*(u:ℝ)-v)^2/3)*(1/((6*d)^2*t)) =
        -Real.pi*((u:ℝ)^2-u*v+v^2)*(1/(27*(d:ℝ)^2*t)) := by ring
    rw [he]
    field_simp))
  have hs : HasSum (fun m : ℕ ↦ 4*((c d m:ℝ)*Real.exp (-Real.pi*m*(1/(27*(d:ℝ)^2*t)))))
      (S/((d:ℝ)*(sign d:ℝ)*Real.sqrt 3)) := by
    refine hc.congr_fun fun m ↦ ?_
    dsimp only [F,c]
    rw [dual_sum]
    push_cast; ring
  have eq := hs.tsum_eq
  rw [tsum_mul_left] at eq
  change 4*theta d _=S/_ at eq
  dsimp only [S] at eq
  rw [primal hd ha ht] at eq
  push_cast at eq
  field_simp at eq
  rcases hsign with he|he
  · simp only [he,Int.cast_one,mul_one,one_mul] at eq ⊢
    linear_combination eq/4
  · simp only [he,Int.cast_neg,Int.cast_one,mul_neg,neg_mul,mul_one,one_mul] at eq ⊢
    linear_combination -eq/4

def scale (d : ℕ) := 2*Real.pi/(Real.sqrt 27*d)

theorem scale_pos {d : ℕ} (hd : Squarefree d) : 0<scale d := by
  have hp : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  unfold scale
  positivity

theorem inversion {d : ℕ} (hd : Squarefree d) (ha : Away d) {t : ℝ} (ht : 0<t) :
    (∑' n : ℕ, (c d n:ℝ)*Real.exp (-scale d*n/t)) =
      (sign d:ℝ)*t^2*∑' n : ℕ, (c d n:ℝ)*Real.exp (-scale d*n*t) := by
  have hdpos : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
  have hR : 0<Real.sqrt 27 := by positivity
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤27)
  have h := inversion_raw hd ha (t:=t/(2*Real.sqrt 27*d)) (by positivity)
  have e : 1/(27*(d:ℝ)^2*(t/(2*Real.sqrt 27*d)))=2/(Real.sqrt 27*d*t) := by
    field_simp; nlinarith
  have e' : (sign d:ℝ)*108*(d:ℝ)^2*(t/(2*Real.sqrt 27*d))^2=(sign d:ℝ)*t^2 := by
    field_simp; rw [sq]; ring
  rw [e,e'] at h
  convert h using 1
  · apply tsum_congr; intro n; unfold scale; congr 2; ring
  · congr 1; apply tsum_congr; intro n; unfold scale; congr 2; ring

end
end BSDFermatTwistTheta

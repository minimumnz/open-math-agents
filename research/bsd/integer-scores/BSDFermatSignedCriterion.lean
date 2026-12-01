import BSDSignedSplineMoment
import BSDFermatQuadraticCriterion

/-! A quantitative second-moment bound which admits negative intervals of
the unadjusted spline for an even Fermat twist. -/
namespace BSDFermatSignedCriterion
open BSDSignedSplineMoment BSDFermatMomentCutoff BSDFermatTwistTheta BSDFermatTwistParity
open BSDFermatSecondOrderTest BSDSecondIntegral MeasureTheory Set

private theorem tail_scale {d N : ℕ} (hd : 84≤d) (hn : d*blocks d≤N+1) {k : ℝ}
    (hk : 1/(d:ℝ)≤k) :
    Real.exp (-(k*(N+1))) ≤ 1/(32*(d:ℝ)) := by
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have e : Real.exp (-k) ≤ 1/(1+1/(d:ℝ)) := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp k])
  have p := pow_le_pow_left₀ (Real.exp_pos _).le e (N+1)
  rw [←Real.exp_nat_mul] at p
  have bound := (Rat.cast_le (K:=ℝ)).mpr (geometric_decay hd hn)
  push_cast at bound p
  rw [show -(k*((N:ℝ)+1))=((N:ℝ)+1)* -k by ring]
  exact p.trans bound

/-- The certified lower bound is at least one eighth of the inverse scale. -/
theorem positive_margin {d A B N P : ℕ} (hd : 84≤d) (hn : d*blocks d≤N+1)
    (small : 4*(A+1)≤d) (large : 4*d≤B+1) (hab : A<B) (hbn : B<N) (hp : 0<P)
    (floors : Floors P A B N (fun j ↦ c d (j+1)))
    (cost : let r := BSDQuadraticSpline.run P (fun j ↦ c d (j+1)) N
            2*max 0 (-r.linear)+max 0 (-r.mass)≤(P:ℤ)) :
    1/8 ≤ scale d * second d := by
  let k := scale d
  let M : ℝ := N+1
  let D : ℝ := d
  have dp : 0<D := by dsimp [D]; exact_mod_cast (show 0<d by omega)
  have d1 : 1≤D := by dsimp [D]; exact_mod_cast (show 1≤d by omega)
  obtain ⟨kl,ku⟩ := BSDFermatTwoMoments.scale_interval d (1/d) (2/d)
    (by omega) (by positivity) (by positivity) (by field_simp; linarith) (by field_simp; linarith)
  push_cast at kl ku
  change 1/D≤k at kl
  change k≤2/D at ku
  have kp := (one_div_pos.mpr dp).trans_le kl
  have km : 1≤k*M := by
    have h : 1≤blocks d := by unfold blocks; omega
    have dm : D≤M := by dsimp [D,M]; exact_mod_cast (Nat.le_mul_of_pos_right d h).trans hn
    calc 1 = 1/D*D := by field_simp
         _ ≤ k*M := mul_le_mul kl dm dp.le kp.le
  have hA : 1/2 ≤ Real.exp (-k*(A+1)) := by
    have sm : 4*((A:ℝ)+1)≤D := by dsimp [D]; exact_mod_cast small
    have kt := (le_div_iff₀ dp).mp ku
    nlinarith only [Real.add_one_le_exp (-k*(A+1)),kt,mul_nonneg kp.le (sub_nonneg.mpr sm)]
  have hB : Real.exp (-k*(B+1)) ≤ 1/16 := by
    have bg : 4*D≤(B:ℝ)+1 := by dsimp [D]; exact_mod_cast large
    have kt := (div_le_iff₀ dp).mp kl
    have one : (2:ℝ)^4 ≤ (Real.exp 1)^4 := by gcongr; exact Real.exp_one_gt_two.le
    rw [←Real.exp_nat_mul] at one
    rw [neg_mul,Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    apply le_trans (by norm_num at one ⊢; exact one : (16:ℝ)≤Real.exp 4)
    apply Real.exp_le_exp.mpr
    nlinarith only [kt,mul_nonneg kp.le (sub_nonneg.mpr bg)]
  have tm : Real.exp (-(k*M))≤1/(32*D) := tail_scale hd hn kl
  have q : Real.exp (-k)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have qbd : 1/(1-Real.exp (-k)) ≤ 1+D := by
    have inv : Real.exp (-k)≤1/(1+k) := by
      rw [Real.exp_neg,←one_div]; apply one_div_le_one_div_of_le (by linarith); linarith [Real.add_one_le_exp k]
    have g : 1/(1-Real.exp (-k)) ≤ 1/(1-1/(1+k)) := by
      apply one_div_le_one_div_of_le _ (sub_le_sub_left inv 1)
      apply sub_pos.mpr; apply (div_lt_one (by linarith)).mpr; linarith
    have ki := (div_le_iff₀ dp).mp kl
    have eq : 1/(1-1/(1+k))=(1+k)/k := by field_simp [kp.ne',show 1+k≠0 by linarith]; ring
    rw [eq] at g
    apply g.trans; apply (div_le_iff₀ kp).mpr; linarith
  have H := prefix_lower (L:=1) hp hab hbn (fun j ↦ c d (j+1)) floors (by simpa using cost) kp
  have hb : ∀ n, |(c d n:ℝ)|≤3*n := fun n ↦ by exact_mod_cast bound d n
  have T := BSDLogSplineTail.tail hb kp le_rfl le_rfl q (M:=N+1) (by omega)
  obtain ⟨summ,id⟩ := series kp hb
  change 1/8≤k*(∫ t in Ioi (1:ℝ), (∑' n : ℕ, (c d n:ℝ)*Real.exp (-k*n*t))*(Real.log t)^2)
  rw [id,←summ.sum_add_tsum_nat_add (N+1),Finset.sum_range_succ']
  have c0 : c d 0=0 := by have h := bound d 0; simpa using h
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,c0,Int.cast_zero,zero_mul,add_zero] at T ⊢
  rw [←Real.exp_nat_mul] at T
  push_cast at T
  change -(3*Real.exp (_ * -k)/(k^2*M*(1-Real.exp (-k)))) ≤ _ at T
  rw [show ((N:ℝ)+1)* -k= -(k*M) by dsimp [M]; ring] at T
  have mp : 0<M := by dsimp [M]; positivity
  let e := Real.exp (-(k*M))
  have loss : k*(e/(M*k^2)+3*e/(k^2*M*(1-Real.exp (-k))))≤1/4 := by
    calc _ = (e/(k*M))*(1+3*(1/(1-Real.exp (-k)))) := by field_simp
         _ ≤ (1/(32*D))*(1+3*(1+D)) := by
              apply mul_le_mul _ (by linarith only [qbd]) (by positivity) (by positivity)
              exact (div_le_self (Real.exp_pos _).le km).trans tm
         _ ≤ 1/4 := by field_simp; linarith
  have total := mul_le_mul_of_nonneg_left (add_le_add H T) kp.le
  have ek : k*((Real.exp (-k*(A+1))-2*Real.exp (-k*(B+1)))/k) =
      Real.exp (-k*(A+1))-2*Real.exp (-k*(B+1)) := by field_simp
  dsimp only [e,M] at loss
  dsimp only [M] at total
  push_cast at total
  linarith only [total,loss,ek,hA,hB]

end BSDFermatSignedCriterion

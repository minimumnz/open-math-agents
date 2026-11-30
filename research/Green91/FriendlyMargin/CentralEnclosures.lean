import Central
import MidpointBounds
import RationalBoxes

namespace FriendlyGaussian
open Real Set
namespace CentralEnclosure
open Box

private abbrev C := Box.point
private def piBox : Box := ⟨3.14159,3.14160⟩
private def rootBox : Box := ⟨1.77245,1.77246⟩
private def aspects : Box := ⟨0.979,1.021⟩
private def overlaps : Box := ⟨0.49,0.51⟩
private def weights : Box := ⟨0.49,0.51⟩
private def phases : Box := ⟨-0.01,0.01⟩

private theorem hp : piBox.Holds π := by
  norm_num [piBox,Holds]; constructor <;> linarith [pi_gt_d20,pi_lt_d20]
private theorem hr : rootBox.Holds (√π) := by
  norm_num [rootBox,Holds]; constructor <;> linarith [rootpi_enclosure.1,rootpi_enclosure.2]

private theorem b_range {b : ℝ} (hb : b∈Icc 0.49 (1-0.49)) :
    overlaps.Holds b ∧ weights.Holds (√(b*(1-b))) ∧ aspects.Holds (aspect b) := by
  obtain ⟨l,r⟩ := hb
  have u : b ≤ 0.51 := by linarith
  have s : 0<b := by linarith
  have ab : (aspect b)^2=(1-b)/b := sq_sqrt (div_nonneg (by linarith) s.le)
  have a0 : 0≤aspect b := sqrt_nonneg _
  have al : 0.979^2 ≤ (1-b)/b := (le_div_iff₀ s).mpr (by linarith)
  have au : (1-b)/b ≤ 1.021^2 := (div_le_iff₀ s).mpr (by linarith)
  have wl := mul_le_mul l (show 0.49 ≤ 1-b by linarith) (by norm_num) s.le
  have wu := mul_le_mul u (show 1-b ≤ 0.51 by linarith) (by linarith) (by norm_num)
  have ws := sq_sqrt (show 0≤b*(1-b) from mul_nonneg s.le (by linarith))
  norm_num [Holds,overlaps,weights,aspects]
  exact ⟨⟨by linarith,by linarith⟩,⟨by nlinarith [sqrt_nonneg (b*(1-b))],by nlinarith [sqrt_nonneg (b*(1-b))]⟩,
    by nlinarith,by nlinarith⟩

private def qBox (t : Box) : Box :=
  let low := (C (1/2)).add ((t.sub (((t.mul t).mul t).div (C 3))).div rootBox)
  let high := (C (1/2)).add (t.div rootBox)
  ⟨low.lo,high.hi⟩

private theorem q_bound {T : Box} {t : ℝ} (h : T.Holds t) (pos : 0≤t) : (qBox T).Holds (Q (-t)) := by
  have one := holds_point (1/2)
  have three := holds_point 3
  have low := one.add ((h.sub (((h.mul h).mul h).div three (by decide +kernel))).div hr (by decide +kernel))
  have high := one.add (h.div hr (by decide +kernel))
  have q := q_negative_bounds pos
  constructor
  · apply low.1.trans; simpa [pow_succ,mul_assoc] using q.1
  · exact q.2.trans (by simpa [qBox,C] using high.2)

private def expBox (u : Box) : Box :=
  let low := (C 1).sub u
  let high := low.add ((u.mul u).div (C 2))
  ⟨low.lo,high.hi⟩

private theorem exp_bound_box {U : Box} {u : ℝ} (h : U.Holds u) (pos : 0≤u) : (expBox U).Holds (exp (-u)) := by
  have low := (holds_point 1).sub h
  have high := low.add ((h.mul h).div (holds_point 2) (by decide +kernel))
  have d (x : ℝ) := (((hasDerivAt_id x).const_sub 1).add (((hasDerivAt_id x).pow 2).div_const 2)).sub
    ((hasDerivAt_id x).neg.exp)
  have m := monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) (fun x => by
    rw [(d x).deriv]; simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.neg_apply]
    linarith [add_one_le_exp (-x)])
  have v := m pos
  simp [Pi.sub_apply,Pi.add_apply] at v
  constructor
  · apply low.1.trans; simpa using (exp_neg_bounds pos).1
  · apply le_trans _ high.2; push_cast; nlinarith

private def barBox (t : Box) := expBox ((t.mul t).div overlaps)
private def fbBox (t : Box) := (barBox t).div (((C 2).mul piBox).mul weights)
private def densityBox (t : Box) :=
  (((C 2).mul (expBox (t.mul t))).mul (qBox (aspects.mul t))).div rootBox

private theorem primitives {T : Box} {t b : ℝ} (h : T.Holds t) (pos : 0≤t)
    (hb : b∈Icc 0.49 (1-0.49)) :
    (barBox T).Holds (exp (-(-t)^2/b)) ∧ (fbBox T).Holds (fb b (-t)) ∧
      (densityBox T).Holds (-fz b (-t)) := by
  obtain ⟨hb',hw,ha⟩ := b_range hb
  have sq := h.mul h
  have ep := exp_bound_box sq (mul_self_nonneg _)
  have epb := exp_bound_box (sq.div hb' (by decide +kernel)) (div_nonneg (mul_self_nonneg _) (by linarith [hb.1]))
  have eq : -(t*t/b) = -(-t)^2/b := by ring
  rw [eq] at epb
  have f := epb.div (((holds_point 2).mul hp).mul hw) (by decide +kernel)
  have z := ((((holds_point 2).mul ep).mul (q_bound (ha.mul h) (mul_nonneg (sqrt_nonneg _) pos))).div hr (by decide +kernel))
  refine ⟨epb,?_,?_⟩
  · simpa [fb,fbBox,barBox,C] using f
  · unfold fz
    simpa [densityBox,C,pow_two, mul_neg,neg_div] using z

private def probBox (t : Box) := ((qBox t).mul (qBox t)).add (phases.mul (fbBox t))

private theorem prob_bound {T : Box} {b t : ℝ} (h : T.Holds t) (pos : 0≤t)
    (hb : b∈Icc 0.49 (1-0.49)) : (probBox T).Holds (overlap b (-t)) := by
  obtain ⟨s,hs,eq⟩ := overlap_secant (by norm_num) (by norm_num) hb
    (by constructor <;> norm_num) (-t)
  have ph : phases.Holds (b-1/2) := by norm_num [phases,Holds]; constructor <;> linarith [hb.1,hb.2]
  have q := q_bound h pos
  rw [eq,pow_two]
  exact (q.mul q).add (ph.mul (primitives h pos hs).2.1)

private def allT : Box := ⟨0.1815,0.2116⟩
private def leftT : Box := ⟨0.2115,0.2116⟩
private def rightT : Box := ⟨0.1815,0.1816⟩

theorem face_bounds {γ s : ℝ} (hg : γ∈Icc 0.24841950 0.24841960) (hs : s∈Icc 0.49 (1-0.49)) :
    0≤thresholdSlope γ s (-0.46) ∧ thresholdSlope γ s (-0.43)≤0 := by
  have hB := (b_range hs).1
  have face {T : Box} {x : ℝ} (h : T.Holds (-(γ+x))) (pos : 0≤ -(γ+x))
      (valid : 0 < (probBox T).lo) := by
    have f := prob_bound h pos hs
    have d := (primitives h pos hs).2.2
    simp only [neg_neg] at d f
    exact ((holds_point 2).mul hB).mul (d.div f valid)
  have ll : leftT.Holds (-(γ+(-0.46))) := by norm_num [leftT,Holds]; constructor <;> linarith [hg.1,hg.2]
  have rr : rightT.Holds (-(γ+(-0.43))) := by norm_num [rightT,Holds]; constructor <;> linarith [hg.1,hg.2]
  have l := face ll (by linarith [hg.2]) (by decide +kernel)
  have r := face rr (by linarith [hg.2]) (by decide +kernel)
  have lu := l.widen (b := ⟨0,1.84⟩) (by decide +kernel) (by decide +kernel)
  have rl := r.widen (b := ⟨1.72,3⟩) (by decide +kernel) (by decide +kernel)
  unfold thresholdSlope
  have left := lu.2
  have right := rl.1
  norm_num [neg_div,mul_neg] at left right ⊢
  constructor <;> linarith

/-- One uniform rational enclosure handles the entire central rectangle. -/
theorem curvature_bounds {γ s x : ℝ} (hg : γ∈Icc 0.24841950 0.24841960)
    (hs : s∈Icc 0.49 (1-0.49)) (hx : x∈Icc (-0.46) (-0.43)) :
    Gxx s (γ+x)<0 ∧ Gbb s (γ+x)-(Gbx s (γ+x))^2/Gxx s (γ+x)<4 := by
  let t := -(γ+x)
  have tpos : 0≤t := by dsimp [t]; linarith [hg.2,hx.2]
  have ht : allT.Holds t := by norm_num [allT,Holds,t]; constructor <;> linarith [hg.1,hg.2,hx.1,hx.2]
  have ⟨B,_,A⟩ := b_range hs
  obtain ⟨bar,fb',d⟩ := primitives ht tpos hs
  have f := prob_bound ht tpos hs
  have F := f.widen (b := ⟨0.357,0.388⟩) (by decide +kernel) (by decide +kernel)
  have D := d.widen (b := ⟨0.644,0.681⟩) (by decide +kernel) (by decide +kernel)
  have P := fb'.widen (b := ⟨0.283,0.307⟩) (by decide +kernel) (by decide +kernel)
  have E := bar.widen (b := ⟨0.908,0.941⟩) (by decide +kernel) (by decide +kernel)
  have one := holds_point 1
  have two := holds_point 2
  have four := holds_point 4
  have L := D.div F (by decide +kernel)
  have M := P.div F (by decide +kernel)
  have zz := (((two.mul A).div hp (by decide +kernel)).mul E).sub ((two.mul ht).mul D)
  have bz := (((two.mul ht).div B (by decide +kernel)).mul P)
  have bb := P.mul ((((ht.mul ht).div (B.mul B) (by decide +kernel)).sub
    (one.div (two.mul B) (by decide +kernel))).add
    (one.div (two.mul (one.sub B)) (by decide +kernel)))
  have xx := ((two.mul B).mul ((zz.div F (by decide +kernel)).sub (L.mul L))).sub four
  have bx := ((two.mul B).mul ((bz.div F (by decide +kernel)).add (L.mul M))).sub (two.mul L)
  have hh := (four.mul M).add ((two.mul B).mul ((bb.div F (by decide +kernel)).sub (M.mul M)))
  have xx' := xx.widen (b := ⟨-7,-5.65⟩) (by decide +kernel) (by decide +kernel)
  have bx' := bx.widen (b := ⟨-2.13,-0.88⟩) (by decide +kernel) (by decide +kernel)
  have hh' := hh.widen (b := ⟨2.22,3.12⟩) (by decide +kernel) (by decide +kernel)
  have Hxx : Box.Holds ⟨-7,-5.65⟩ (Gxx s (-t)) := by
    unfold Gxx fzz
    convert xx' using 1; push_cast; ring
  have Hbx : Box.Holds ⟨-2.13,-0.88⟩ (Gbx s (-t)) := by
    unfold Gbx fbz
    convert bx' using 1; push_cast; ring
  have Hbb : Box.Holds ⟨2.22,3.12⟩ (Gbb s (-t)) := by
    unfold Gbb fbb
    convert hh' using 1; push_cast; ring
  have e : -t=γ+x := neg_neg _
  rw [e] at Hxx Hbx Hbb
  norm_num [Holds] at Hxx Hbx Hbb
  have nx : Gxx s (γ+x)<0 := by linarith [Hxx.2]
  refine ⟨nx,?_⟩
  rw [sub_lt_comm,lt_div_iff_of_neg nx]
  nlinarith [mul_nonneg (sub_nonneg.mpr Hbx.1) (sub_nonneg.mpr Hbx.2),
    mul_nonneg (show 0≤4-Gbb s (γ+x) by linarith [Hbb.2])
      (show 0≤ -5.65-Gxx s (γ+x) by linarith [Hxx.2]),Hbb.2,Hbx.1]

#print axioms face_bounds
#print axioms curvature_bounds
end CentralEnclosure
end FriendlyGaussian

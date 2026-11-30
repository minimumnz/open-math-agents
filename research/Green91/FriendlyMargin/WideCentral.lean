import Central
import MidpointBounds
import RationalBoxes

namespace FriendlyGaussian
open Real Set
namespace WideCentral
open Box

private abbrev C := Box.point
private def piBox : Box := ⟨3.14159,3.14160⟩
private def rootBox : Box := ⟨1.77245,1.77246⟩
private def aspects : Box := ⟨0.90,1.11⟩
private def overlaps : Box := ⟨0.45,0.55⟩
private def weights : Box := ⟨0.497,0.50⟩
private theorem hp : piBox.Holds π := by
  norm_num [piBox,Holds]; constructor <;> linarith [pi_gt_d20,pi_lt_d20]
private theorem hr : rootBox.Holds (√π) := by
  norm_num [rootBox,Holds]; constructor <;> linarith [rootpi_enclosure.1,rootpi_enclosure.2]

private theorem b_range {b : ℝ} (hb : b∈Icc 0.45 (1-0.45)) :
    overlaps.Holds b ∧ weights.Holds (√(b*(1-b))) ∧ aspects.Holds (aspect b) := by
  obtain ⟨l,r⟩ := hb
  have u : b ≤ 0.55 := by linarith
  have s : 0<b := by linarith
  have ab : (aspect b)^2=(1-b)/b := sq_sqrt (div_nonneg (by linarith) s.le)
  have a0 : 0≤aspect b := sqrt_nonneg _
  have al : 0.90^2 ≤ (1-b)/b := (le_div_iff₀ s).mpr (by linarith)
  have au : (1-b)/b ≤ 1.11^2 := (div_le_iff₀ s).mpr (by linarith)
  have wl : 0.497^2 ≤ b*(1-b) := by nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
  have wu : b*(1-b)≤0.50^2 := by nlinarith [sq_nonneg (b-1/2)]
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
    (hb : b∈Icc 0.45 (1-0.45)) :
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


private def probability (B T : Box) :=
  ((qBox T).mul (qBox T)).add ((B.sub (C (1/2))).mul (fbBox T))

private theorem probability_sound {B T : Box} {b t : ℝ} (cell : B.Holds b) (h : T.Holds t)
    (pos : 0≤t) (hb : b∈Icc 0.45 (1-0.45)) : (probability B T).Holds (overlap b (-t)) := by
  obtain ⟨s,hs,eq⟩ := overlap_secant (by norm_num) (by norm_num) hb (by constructor <;> norm_num) (-t)
  have q := q_bound h pos
  rw [eq,pow_two]
  exact (q.mul q).add ((cell.sub (by simpa using holds_point (1/2))).mul (primitives h pos hs).2.1)

private def ratio (B T : Box) := ((C 2).mul B).mul ((densityBox T).div (probability B T))

theorem ratio_sound {B T : Box} {b t : ℝ} (cell : B.Holds b) (h : T.Holds t)
    (pos : 0≤t) (hb : b∈Icc 0.45 (1-0.45)) (valid : 0<(probability B T).lo) :
    (ratio B T).Holds (2*b*(-fz b (-t)/overlap b (-t))) := by
  simpa only [ratio,C,Rat.cast_ofNat] using ((holds_point 2).mul cell).mul
    ((primitives h pos hb).2.2.div (probability_sound cell h pos hb) valid)

private structure HessianBoxes where
  xx : Box
  bx : Box
  bb : Box

private def coeffs (B T : Box) : HessianBoxes :=
  let F := probability B T
  let D := densityBox T
  let P := fbBox T
  let E := barBox T
  let L := D.div F
  let M := P.div F
  let zz := ((((C 2).mul aspects).div piBox).mul E).sub (((C 2).mul T).mul D)
  let bz := (((C 2).mul T).div B).mul P
  let bb := P.mul ((((T.mul T).div (B.mul B)).sub ((C 1).div ((C 2).mul B))).add
       ((C 1).div ((C 2).mul ((C 1).sub B))))
  ⟨(((C 2).mul B).mul ((zz.div F).sub (L.mul L))).sub (C 4),
    (((C 2).mul B).mul ((bz.div F).add (L.mul M))).sub ((C 2).mul L),
    ((C 4).mul M).add (((C 2).mul B).mul ((bb.div F).sub (M.mul M)))⟩

def validCell (B T : Box) : Prop :=
  0<(probability B T).lo ∧ 0<B.lo ∧ 0<(B.mul B).lo ∧ 0<((C 2).mul B).lo ∧
  0<((C 2).mul ((C 1).sub B)).lo ∧
  let H := coeffs B T
  H.xx.hi<0 ∧ ((H.bx.mul H.bx).add (((C 4).sub H.bb).mul H.xx)).hi<0
instance (B T : Box) : Decidable (validCell B T) := by unfold validCell; infer_instance

theorem curvature_cell {B T : Box} {b t : ℝ} (cell : B.Holds b) (h : T.Holds t)
    (pos : 0≤t) (hb : b∈Icc 0.45 (1-0.45)) (valid : validCell B T) :
    Gxx b (-t)<0 ∧ Gbb b (-t)-(Gbx b (-t))^2/Gxx b (-t)<4 := by
  obtain ⟨fpos,bpos,bbpos,tbpos,tcpos,xneg,disc⟩ := valid
  obtain ⟨_,_,A⟩ := b_range hb
  obtain ⟨E,P,D⟩ := primitives h pos hb
  have F := probability_sound cell h pos hb
  have one := holds_point 1
  have two := holds_point 2
  have four := holds_point 4
  have L := D.div F fpos
  have M := P.div F fpos
  have zz := (((two.mul A).div hp (by decide +kernel)).mul E).sub ((two.mul h).mul D)
  have bz := (((two.mul h).div cell bpos).mul P)
  have bb := P.mul ((((h.mul h).div (cell.mul cell) bbpos).sub
    (one.div (two.mul cell) tbpos)).add (one.div (two.mul (one.sub cell)) tcpos))
  have xx := ((two.mul cell).mul ((zz.div F fpos).sub (L.mul L))).sub four
  have bx := ((two.mul cell).mul ((bz.div F fpos).add (L.mul M))).sub (two.mul L)
  have hh := (four.mul M).add ((two.mul cell).mul ((bb.div F fpos).sub (M.mul M)))
  have X : (coeffs B T).xx.Holds (Gxx b (-t)) := by
    unfold Gxx fzz; convert xx using 1 <;> first | rfl | (norm_num; ring)
  have Y : (coeffs B T).bx.Holds (Gbx b (-t)) := by
    unfold Gbx fbz; convert bx using 1 <;> first | rfl | (norm_num; ring)
  have Z : (coeffs B T).bb.Holds (Gbb b (-t)) := by
    unfold Gbb fbb; convert hh using 1 <;> first | rfl | (norm_num; ring)
  have neg : Gxx b (-t)<0 := X.2.trans_lt (by exact_mod_cast xneg)
  have cert := ((Y.mul Y).add ((four.sub Z).mul X)).2
  have lt : Gbx b (-t)*Gbx b (-t)+(4-Gbb b (-t))*Gxx b (-t)<0 :=
    cert.trans_lt (by exact_mod_cast disc)
  refine ⟨neg,?_⟩
  rw [sub_lt_comm,lt_div_iff_of_neg neg]; nlinarith


def leftFace : Box := ⟨0.2315,0.2316⟩
def rightFace : Box := ⟨0.1615,0.1616⟩

def validFaces (B : Box) : Prop :=
  0<(probability B leftFace).lo ∧ (ratio B leftFace).hi≤1.92 ∧
  0<(probability B rightFace).lo ∧ 1.64≤(ratio B rightFace).lo

instance (B : Box) : Decidable (validFaces B) := by unfold validFaces; infer_instance

theorem faces_cell {B : Box} {b γ : ℝ} (cell : B.Holds b) (hb : b∈Icc 0.45 (1-0.45))
    (hg : γ∈Icc 0.24841950 0.24841960) (check : validFaces B) :
    0≤thresholdSlope γ b (-0.48) ∧ thresholdSlope γ b (-0.41)≤0 := by
  obtain ⟨lp,ll,rp,rr⟩ := check
  have l : leftFace.Holds (-(γ+(-0.48))) := by
    norm_num [leftFace,Holds]; constructor <;> linarith [hg.1,hg.2]
  have r : rightFace.Holds (-(γ+(-0.41))) := by
    norm_num [rightFace,Holds]; constructor <;> linarith [hg.1,hg.2]
  have left := (ratio_sound cell l (by linarith [hg.2]) hb lp).2.trans (show ((ratio B leftFace).hi:ℝ)≤1.92 by simpa only [show ((1.92:ℚ):ℝ)=1.92 by norm_num] using (Rat.cast_le (K := ℝ)).mpr ll)
  have right := (show (1.64:ℝ)≤(ratio B rightFace).lo by simpa only [show ((1.64:ℚ):ℝ)=1.64 by norm_num] using (Rat.cast_le (K := ℝ)).mpr rr).trans (ratio_sound cell r (by linarith [hg.2]) hb rp).1
  simp only [neg_neg,neg_div,mul_neg] at left right
  unfold thresholdSlope; constructor <;> linarith

#print axioms curvature_cell
end WideCentral
end FriendlyGaussian

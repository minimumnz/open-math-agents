import BSDRamifiedLattice

/-! At index 23n, the level-92 theta convolution only receives contributions from
the pairs (23i,23j). This gives the exact U₂₃ eigenvalue +1. -/
namespace BSDRamifiedTheta
open BSDBinaryTheta BSDBinaryRepresentations BSDThetaProducts BSDBinaryDissection BSDLevel92Theta
open BSDOddThetaCoefficients BSDRamifiedLattice Finset.HasAntidiagonal
noncomputable section

private structure Stable (f : ℕ → ℤ) : Prop where
  same : ∀ n, f (23*n)=f n
  vanish : ∀ n : ℕ, ¬IsSquare (n:ZMod 23) → f n=0

private theorem data (v : Bool) (d : ℕ) (hd : 0<d) (unit : (d:ZMod 23)≠0) (sq : IsSquare (d:ZMod 23)) :
    Stable (r (dilate d (form v))) := by
  constructor
  · intro n; unfold r; rw [ramified_rep v hd unit]
  · intro n h; unfold r; simp only [Nat.cast_eq_zero]; by_contra ne; exact h (square_support v hd sq ne)

private theorem odd_stable (v : Bool) : Stable (oddHalf (form v)) := by
  have eq : dilate 1 (form v)=form v := by cases v <;> decide
  have h := data v 1 (by decide) (by decide) (by exact ⟨1,by decide⟩)
  rw [eq] at h
  constructor
  · intro n; simp only [oddHalf,h.same,show 23*n%2=n%2 by omega]
  · intro n hn; simp [oddHalf,h.vanish n hn]

private theorem weights : Stable weightU ∧ Stable weightV := by
  have hu2 := data false 2 (by decide) (by decide) ⟨5,by decide⟩
  have hv2 := data true 2 (by decide) (by decide) ⟨5,by decide⟩
  have hu4 := data false 4 (by decide) (by decide) ⟨2,by decide⟩
  have hv4 := data true 4 (by decide) (by decide) ⟨2,by decide⟩
  change Stable (r (twice U)) at hu2; change Stable (r (twice V)) at hv2
  change Stable (r (four U)) at hu4; change Stable (r (four V)) at hv4
  constructor
  · exact ⟨fun n ↦ by simp [weightU,hu2.same,hv4.same], fun n h ↦ by simp [weightU,hu2.vanish n h,hv4.vanish n h]⟩
  · exact ⟨fun n ↦ by simp [weightV,hu2.same,hv2.same,hu4.same],
      fun n h ↦ by simp [weightV,hu2.vanish n h,hv2.vanish n h,hu4.vanish n h]⟩

private theorem anisotropic : ∀ x y : ZMod 23, x*x+y*y=0 → x*x=0 ∧ y*y=0 := by decide +kernel

private theorem convolution (a b : ℕ → ℤ) (ha : Stable a) (hb : Stable b) (n : ℕ) :
    conv a b (23*n)=conv a b n := by
  classical
  let m (p : ℕ × ℕ) := (23*p.1,23*p.2)
  have inj : Function.Injective m := by rintro ⟨i,j⟩ ⟨k,l⟩ e; injection e with x y; congr 1 <;> omega
  let T := (antidiagonal n).image m
  have sub : T⊆antidiagonal (23*n) := by
    intro q hq; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [mem_antidiagonal] at hp ⊢; dsimp [m]; omega
  unfold conv
  calc
    _ = ∑ q ∈ T, a q.1*b q.2 := by
      symm; apply Finset.sum_subset sub
      intro p hp ht
      by_contra ne
      obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp ne
      obtain ⟨x,hx⟩ : IsSquare (p.1:ZMod 23) := by_contra fun h ↦ na (ha.vanish p.1 h)
      obtain ⟨y,hy⟩ : IsSquare (p.2:ZMod 23) := by_contra fun h ↦ nb (hb.vanish p.2 h)
      have e := mem_antidiagonal.mp hp
      have z := congrArg (Nat.castRingHom (ZMod 23)) e
      change ((p.1+p.2:ℕ):ZMod 23)=((23*n:ℕ):ZMod 23) at z
      push_cast at z; rw [hx,hy,show (23:ZMod 23)=0 by decide,zero_mul] at z
      obtain ⟨ex,ey⟩ := anisotropic x y z
      obtain ⟨i,hi⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hx.trans ex)
      obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hy.trans ey)
      exact ht (Finset.mem_image.mpr ⟨(i,j),mem_antidiagonal.mpr (by dsimp; omega),Prod.ext hi.symm hj.symm⟩)
    _ = _ := by rw [Finset.sum_image (by exact fun _ _ _ _ h ↦ inj h)]; simp [m,ha.same,hb.same]

theorem coefficient_23 (n : ℕ) : coefficient (23*n)=coefficient n := by
  unfold coefficient
  exact congrArg₂ (·+·) (convolution _ _ (odd_stable false) weights.1 n) (convolution _ _ (odd_stable true) weights.2 n)

end
end BSDRamifiedTheta

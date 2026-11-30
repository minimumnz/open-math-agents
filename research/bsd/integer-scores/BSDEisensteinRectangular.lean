import BSDMordellPrior

/-! A single rectangular lattice weight for any pair of periodic weights on the Eisenstein lattice. -/
namespace BSDEisensteinRectangular
open BSDMordellPrior OMAJ0 OMAF36
abbrev Weight := ℤ → ℤ → ℤ
abbrev Pair := ℤ × ℤ

def combined (a b : Weight) (u v : ℤ) : ℤ :=
  2*a u v + b u v + a v u + 2*b v u

def rectangular (a b : Weight) (x y : ℤ) : ℤ :=
  if (x-y)%2=0 then combined a b ((x+y)/2) y else 0

theorem periodic {M : ℕ} {a b : Weight} (ha : OMATW.IsPeriodic2 M a) (hb : OMATW.IsPeriodic2 M b) :
    OMATW.IsPeriodic2 (2*M) (rectangular a b) := by
  intro x y
  have h (u v : ℤ) : combined a b (u+M) v = combined a b u v ∧
      combined a b u (v+M) = combined a b u v := by
    simp only [combined,(ha _ _).1,(ha _ _).2,(hb _ _).1,(hb _ _).2,and_self]
  have hx : (x+↑(2*M:ℕ)-y)%2 = (x-y)%2 := by push_cast; omega
  have hy : (x-(y+↑(2*M:ℕ)))%2 = (x-y)%2 := by push_cast; omega
  have ex : (x+↑(2*M:ℕ)+y)/2 = (x+y)/2 + M := by push_cast; omega
  have ey : (x+(y+↑(2*M:ℕ)))/2 = (x+y)/2 + M := by push_cast; omega
  simp only [rectangular,hx,hy,ex,ey,(h _ _).1]
  rw [show y+↑(2*M:ℕ) = y+M+M by push_cast; ring,(h _ _).2,(h _ _).2]
  simp

private def forward (w : Pair) : Pair := (2*w.1-w.2,w.2)
private def backward (w : Pair) : Pair := ((w.1+w.2)/2,w.2)

theorem weighted_shell (a b : Weight) (m : ℕ) :
    ∑ w ∈ leadE_fiber m, combined a b w.1 w.2*(2*w.1-w.2) = 3*leadE_latticeCoeff a b m := by
  let F (w : Pair) := (a w.2 w.1+2*b w.2 w.1)*(2*w.1-w.2)
  have he := leadF_sum_reindex (s := leadE_fiber m) (t := leadE_fiber m) F Prod.swap Prod.swap
    (by intro w hw _; exact ⟨leadE_mem_fiber.mpr (by dsimp; linear_combination leadE_mem_fiber.mp hw), rfl⟩)
    (by intro w hw _; exact ⟨leadE_mem_fiber.mpr (by dsimp; linear_combination leadE_mem_fiber.mp hw), rfl⟩)
  rw [leadE_latticeCoeff_eq, Finset.mul_sum]
  calc
    _ = (∑ w ∈ leadE_fiber m, (2*a w.1 w.2+b w.1 w.2)*(2*w.1-w.2)) +
        ∑ w ∈ leadE_fiber m, F w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [combined,F]; ring
    _ = _ := by
      rw [he, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp [F]; ring

theorem rectangular_four (a b : Weight) (m : ℕ) :
    leadF_lat (rectangular a b) (4*m) = 3*leadE_latticeCoeff a b m := by
  rw [← weighted_shell]
  unfold leadF_lat
  let F (v : Pair) := rectangular a b v.1 v.2 * v.1
  have he := leadF_sum_reindex (s := leadE_fiber m) (t := leadF_Q (4*m)) F forward backward
    (by
      rintro ⟨u,v⟩ hw _
      have hn := leadE_mem_fiber.mp hw
      constructor
      · apply leadF_mem_Q.mpr
        dsimp [forward] at *; push_cast; linear_combination 4*hn
      · dsimp [forward,backward]; congr 1 <;> omega)
    (by
      rintro ⟨x,y⟩ hw h
      have hn := leadF_mem_Q.mp hw
      have hp : (x-y)%2=0 := by
        by_contra hh
        exact h (by dsimp [F,rectangular]; rw [if_neg hh,zero_mul])
      have hd : 2*((x+y)/2)=x+y := by omega
      constructor
      · apply leadE_mem_fiber.mpr
        dsimp [backward] at *
        push_cast at hn
        nlinarith [congrArg (fun z : ℤ ↦ z^2) hd, congrArg (fun z : ℤ ↦ z*y) hd]
      · dsimp [forward,backward]; congr 1 <;> omega)
  rw [he]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ _
  simp only [F,forward,rectangular,if_pos (show (2*u-v-v)%2=0 by omega),
    show (2*u-v+v)/2=u by omega]

theorem rectangular_zero (a b : Weight) {n : ℕ} (hn : n%4 ≠ 0) :
    leadF_lat (rectangular a b) n = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨x,y⟩ hw
  have h := leadF_mem_Q.mp hw
  have hp : (x-y)%2 ≠ 0 := by
    intro he
    have hd : 2*((x+y)/2) = x+y := by omega
    have hu : x=2*((x+y)/2)-y := by omega
    have eq : (n:ℤ)=4*(((x+y)/2)^2-((x+y)/2)*y+y^2) := by
      dsimp at h
      calc (n:ℤ) = x^2+3*y^2 := h.symm
           _ = _ := by
             conv_lhs => rw [hu]
             ring
    omega
  simp only [rectangular,if_neg hp,zero_mul]

end BSDEisensteinRectangular

import BSDLevel92Theta

/-! Orbit counting modulo four in the binary theta formula at level 92. -/
namespace BSDBinaryRepParity
open BSDBinaryTheta BSDBinaryRepresentations BSDThetaProducts BSDLevel92Theta
noncomputable section

private theorem split {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (f : α → α)
    (maps : ∀ x ∈ S, f x∈S) (invol : ∀ x ∈ S, f (f x)=x) (flip : ∀ x ∈ S, P (f x) ↔ ¬P x) :
    S.card = 2*(S.filter P).card := by
  classical
  have eq : (S.filter P).card=(S.filter (fun x ↦ ¬P x)).card := by
    apply Finset.card_bij' (fun x _ ↦ f x) (fun x _ ↦ f x)
    · intro x hx; obtain ⟨h,p⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨maps x h,fun q ↦ (flip x h).mp q p⟩
    · intro x hx; obtain ⟨h,p⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨maps x h,(flip x h).mpr p⟩
    · intro x hx; exact invol x (Finset.mem_filter.mp hx).1
    · intro x hx; exact invol x (Finset.mem_filter.mp hx).1
  have h := Finset.card_filter_add_card_filter_not (p:=P) (s:=S)
  omega

theorem rep_zero (F : Form) : rep F 0=1 := by
  simp [rep,shell,value,Finset.filter_singleton]

theorem rep_even (F : Form) (hr : Reduced F) {n : ℕ} (hn : 0<n) : 2 ∣ rep F n := by
  let f (p : ℤ × ℤ) := (-p.1,-p.2)
  let P (p : ℤ × ℤ) := 0<p.2 ∨ p.2=0 ∧ 0<p.1
  classical
  refine ⟨_,split (shell F n) P f ?_ ?_ ?_⟩
  · intro p hp; rw [mem_shell F hr] at hp ⊢
    dsimp [f]; unfold value at hp ⊢; linear_combination hp
  · intro p _; simp [f]
  · intro p hp; rw [mem_shell F hr] at hp
    by_cases hy : p.2=0
    · have hx : p.1≠0 := by intro e; simp [value,e,hy] at hp; omega
      dsimp [f,P]; omega
    · dsimp [f,P]; omega

/-- A change of variables identifies even second coordinates in V with Z.
The remaining vectors come in orbits of four. -/
theorem principal_congruence (n : ℕ) : rep V n % 4 = rep Z n % 4 := by
  classical
  have rv : Reduced V := by norm_num [Reduced,V]
  have rz : Reduced Z := by norm_num [Reduced,Z]
  let S := shell V n
  let E (p : ℤ × ℤ) := p.2 % 2=0
  let O := S.filter (fun p ↦ ¬E p)
  have evenCount : (S.filter E).card=rep Z n := by
    refine Finset.card_bij' (s:=S.filter E) (t:=shell Z n) (fun p _ ↦ (p.1+p.2/2,p.2/2)) (fun p _ ↦ (p.1-p.2,2*p.2)) ?_ ?_ ?_ ?_
    · intro p hp; obtain ⟨h,e⟩ := Finset.mem_filter.mp hp
      have h' := (mem_shell V rv n p).mp h
      have y : p.2=2*(p.2/2) := by dsimp [E] at e; omega
      rw [mem_shell Z rz]; simp only [value,V,Z] at h' ⊢
      conv at h' => rw [y]
      linear_combination h'
    · intro p hp; refine Finset.mem_filter.mpr ⟨?_,by simp [E]⟩
      rw [mem_shell V rv]; have h := (mem_shell Z rz n p).mp hp
      simp only [value,V,Z] at h ⊢; linear_combination h
    · intro p hp; obtain ⟨_,e⟩ := Finset.mem_filter.mp hp
      dsimp [E] at e; exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · intro p _; apply Prod.ext <;> dsimp <;> omega
  let neg (p : ℤ × ℤ) := (-p.1,-p.2)
  have negMap (p : ℤ × ℤ) (hp : p ∈ O) : neg p ∈ O := by
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · have h' := (mem_shell V rv n p).mp h
      rw [mem_shell V rv]; dsimp [value,neg] at *; linear_combination h'
    · dsimp [E,neg] at *; omega
  have first := split O (fun p ↦ 0<p.2) neg negMap (by simp [neg]) (by
    intro p hp; have h := (Finset.mem_filter.mp hp).2; dsimp [E,neg] at *; omega)
  let half := O.filter (fun p ↦ 0<p.2)
  let conj (p : ℤ × ℤ) := (-p.1-p.2,p.2)
  have second := split half (fun p ↦ 0<2*p.1+p.2) conj (by
    intro p hp; obtain ⟨o,y⟩ := Finset.mem_filter.mp hp
    obtain ⟨h,e⟩ := Finset.mem_filter.mp o
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,e⟩,y⟩
    have h' := (mem_shell V rv n p).mp h
    rw [mem_shell V rv]; dsimp [value,conj,V] at *; linear_combination h') (by
    intro p _; apply Prod.ext <;> dsimp [conj] <;> omega) (by
    intro p hp; have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    dsimp [E,conj] at *; omega)
  have total := Finset.card_filter_add_card_filter_not (p:=E) (s:=S)
  change O.card=2*half.card at first
  change (S.filter E).card+O.card=rep V n at total
  omega

end
end BSDBinaryRepParity

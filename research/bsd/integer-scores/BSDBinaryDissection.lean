import BSDBinaryRepParity

/-! Even coefficients of the two reduced theta series of discriminant −23. -/
namespace BSDBinaryDissection
open BSDBinaryTheta BSDBinaryRepresentations BSDThetaProducts BSDLevel92Theta
noncomputable section
abbrev Pair := ℤ × ℤ

def twice := dilate 2
def four := dilate 4

private theorem count_image (F G : Form) (rf : Reduced F) (rg : Reduced G) (n : ℕ)
    (P : Pair → Prop) [DecidablePred P] (i j : Pair → Pair)
    (im : ∀ x, P (i x)) (eq : ∀ x, value F (i x)=value G x)
    (left : ∀ x, j (i x)=x) (right : ∀ x, P x → i (j x)=x) :
    ((shell F n).filter P).card=rep G n := by
  symm
  refine Finset.card_bij' (s:=shell G n) (t:=(shell F n).filter P)
    (fun x _ ↦ i x) (fun x _ ↦ j x) ?_ ?_ (fun x _ ↦ left x) ?_
  · intro x hx; exact Finset.mem_filter.mpr ⟨(mem_shell F rf _ _).mpr ((eq x).trans ((mem_shell G rg _ _).mp hx)),im x⟩
  · intro x hx; obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    apply (mem_shell G rg _ _).mpr
    rw [←eq,right x b]; exact (mem_shell F rf _ _).mp a
  · intro x hx; exact right x (Finset.mem_filter.mp hx).2

private theorem overlap (F : Form) (rf : Reduced F) (n : ℕ) :
    ((shell F n).filter (fun p ↦ p.1%2=0 ∧ p.2%2=0)).card = rep (four F) n := by
  refine count_image F _ rf (reduced_dilate (by decide : 0<4) rf) n _
    (fun p ↦ (2*p.1,2*p.2)) (fun p ↦ (p.1/2,p.2/2)) ?_ ?_ ?_ ?_
  · simp
  · intro p; dsimp [four,dilate,value]; ring
  · intro p; apply Prod.ext <;> (dsimp; omega)
  · intro p hp; apply Prod.ext <;> dsimp at * <;> omega

private theorem partition (F G H : Form) (rf : Reduced F) (n : ℕ) (P Q : Pair → Prop)
    [DecidablePred P] [DecidablePred Q]
    (cover : ∀ p ∈ shell F n, P p ∨ Q p)
    (meet : ∀ p, P p ∧ Q p ↔ p.1%2=0 ∧ p.2%2=0)
    (cP : ((shell F n).filter P).card=rep G n) (cQ : ((shell F n).filter Q).card=rep H n) :
    rep F n+rep (four F) n=rep G n+rep H n := by
  classical
  let S := shell F n
  have u : S.filter P ∪ S.filter Q=S := by ext p; simp only [Finset.mem_union,Finset.mem_filter]; specialize cover p; tauto
  have i : S.filter P ∩ S.filter Q=S.filter (fun p ↦ p.1%2=0 ∧ p.2%2=0) := by
    ext p; simp only [Finset.mem_inter,Finset.mem_filter,←meet]; tauto
  have H := Finset.card_union_add_card_inter (S.filter P) (S.filter Q)
  rw [u,i,overlap,cP,cQ] at H
  · exact H
  · exact rf

private theorem redU : Reduced U := by norm_num [Reduced,U]
private theorem redV : Reduced V := by norm_num [Reduced,V]

theorem even_U {n : ℕ} (hn : 2∣n) :
    rep U n + rep (four U) n = rep (twice V) n + rep (twice U) n := by
  refine partition U _ _ redU n (fun p ↦ p.2%2=0) (fun p ↦ (p.1-p.2)%2=0) ?_ ?_ ?_ ?_
  · intro p hp; have h := (mem_shell U redU _ _).mp hp
    by_contra! neg; obtain ⟨k,rfl⟩ := hn
    have x : p.1%2=0 := by omega
    have y : p.2%2=1 := by omega
    have xm : (p.1:ZMod 2)=0 := by
      rw [←ZMod.intCast_mod p.1 2]; change (((p.1%2:ℤ):ZMod 2))=_; rw [x]; norm_num
    have ym : (p.2:ZMod 2)=1 := by
      rw [←ZMod.intCast_mod p.2 2]; change (((p.2%2:ℤ):ZMod 2))=_; rw [y]; norm_num
    have mod := congrArg (Int.castRingHom (ZMod 2)) h
    norm_num [value,U,xm,ym,show (2:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide] at mod
    rw [show (2:ZMod 2)=0 by decide,zero_mul] at mod
    exact (by decide : (3:ZMod 2)≠0) mod
  · intro p; omega
  · refine count_image U _ redU (reduced_dilate (by decide : 0<2) redV) n _
      (fun p ↦ (p.1,2*p.2)) (fun p ↦ (p.1,p.2/2)) ?_ ?_ ?_ ?_
    · simp
    · intro p; dsimp [twice,dilate,value,U,V]; ring
    · simp
    · intro p hp; apply Prod.ext <;> dsimp at * <;> omega
  · refine count_image U _ redU (reduced_dilate (by decide : 0<2) redU) n _
      (fun p ↦ (p.1-p.2,-p.1-p.2)) (fun p ↦ ((p.1-p.2)/2,-(p.1-p.2)/2-p.2)) ?_ ?_ ?_ ?_
    · intro p; dsimp; omega
    · intro p; dsimp [twice,dilate,value,U]; ring
    · intro p; apply Prod.ext <;> (dsimp; omega)
    · intro p hp; apply Prod.ext <;> dsimp at * <;> omega

theorem even_V {n : ℕ} (hn : 2∣n) :
    rep V n + rep (four V) n = 2*rep (twice U) n := by
  rw [two_mul]
  refine partition V _ _ redV n (fun p ↦ p.1%2=0) (fun p ↦ (p.1-p.2)%2=0) ?_ ?_ ?_ ?_
  · intro p hp; have h := (mem_shell V redV _ _).mp hp
    by_contra! neg; obtain ⟨k,rfl⟩ := hn
    have x : p.1%2=1 := by omega
    have y : p.2%2=0 := by omega
    have xm : (p.1:ZMod 2)=1 := by
      rw [←ZMod.intCast_mod p.1 2]; change (((p.1%2:ℤ):ZMod 2))=_; rw [x]; norm_num
    have ym : (p.2:ZMod 2)=0 := by
      rw [←ZMod.intCast_mod p.2 2]; change (((p.2%2:ℤ):ZMod 2))=_; rw [y]; norm_num
    have mod := congrArg (Int.castRingHom (ZMod 2)) h
    norm_num [value,V,xm,ym,show (2:ZMod 2)=0 by decide] at mod
    rw [show (2:ZMod 2)=0 by decide,zero_mul] at mod
    exact (by decide : (1:ZMod 2)≠0) mod
  · intro p; omega
  · refine count_image V _ redV (reduced_dilate (by decide : 0<2) redU) n _
      (fun p ↦ (2*p.1,p.2)) (fun p ↦ (p.1/2,p.2)) ?_ ?_ ?_ ?_
    · simp
    · intro p; dsimp [twice,dilate,value,U,V]; ring
    · simp
    · intro p hp; apply Prod.ext <;> dsimp at * <;> omega
  · refine count_image V _ redV (reduced_dilate (by decide : 0<2) redU) n _
      (fun p ↦ (2*p.1+p.2,-p.2)) (fun p ↦ ((p.1+p.2)/2,-p.2)) ?_ ?_ ?_ ?_
    · intro p; dsimp; omega
    · intro p; dsimp [twice,dilate,value,U,V]; ring
    · intro p; apply Prod.ext <;> (dsimp; omega)
    · intro p hp; apply Prod.ext <;> dsimp at * <;> omega

end
end BSDBinaryDissection

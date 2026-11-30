import BSDCuspAction

/-! The affine action modulo four factors through the matrix entries modulo eight.
All table entries are certified by the generator transitions. -/
namespace BSDPeriodResidues
noncomputable section
open BSDPeriodMatrices BSDCuspAction Complex

structure Aff where
  k : ZMod 4
  r : ℤ
  i : ℤ

def realUnit (k : ZMod 4) : ℤ := if k=0 then 1 else if k=2 then -1 else 0
def imagUnit (k : ZMod 4) : ℤ := if k=1 then 1 else if k=3 then -1 else 0
def phase (k : ZMod 4) : ℂ := (realUnit k:ℂ)+(imagUnit k:ℂ)*I
def shift (a : Aff) : ℂ := (a.r:ℂ)+(a.i:ℂ)*I

def next (g : Op) (e : Aff) : Aff :=
  match g with
  | .t => ⟨e.k+1,-e.i,e.r⟩
  | .ti => ⟨e.k-1,e.i,-e.r⟩
  | .u => ⟨e.k-1,1+e.i,1-e.r⟩
  | .ui => ⟨e.k+1,1-e.i,e.r-1⟩
  | .neg => e

def affine : List Op → Aff
  | [] => ⟨0,0,0⟩
  | g::w => next g (affine w)

private theorem phase_add (k : ZMod 4) : phase (k+1)=I*phase k := by
  have h : ∀ j, realUnit (j+1)= -imagUnit j ∧ imagUnit (j+1)=realUnit j := by decide
  simp only [phase,(h k).1,(h k).2,Int.cast_neg]
  ring_nf
  simp [I_sq]
private theorem phase_sub (k : ZMod 4) : phase (k-1)= -I*phase k := by
  have h : ∀ j, realUnit (j-1)=imagUnit j ∧ imagUnit (j-1)= -realUnit j := by decide
  simp only [phase,(h k).1,(h k).2,Int.cast_neg]
  ring_nf
  simp [I_sq]

theorem affine_action (w : List Op) (z : ℂ) : act w z = phase (affine w).k*z+shift (affine w) := by
  induction w with
  | nil => simp [act,affine,phase,show realUnit 0=1 by decide,show imagUnit 0=0 by decide,shift]
  | cons g w ih =>
    cases g <;> simp only [act,ih,affine,next,BSDCuspAction.Op.act,phase_add,phase_sub,shift] <;>
      push_cast <;> ring_nf <;> simp [I_sq] <;> ring

structure Residue where
  k : ZMod 4
  r : ZMod 4
  i : ZMod 4
deriving DecidableEq

def residue (a : Aff) : Residue := ⟨a.k,a.r,a.i⟩
private def stepR (g : Op) (z : Residue) : Residue :=
  match g with
  | .t => ⟨z.k+1,-z.i,z.r⟩
  | .ti => ⟨z.k-1,z.i,-z.r⟩
  | .u => ⟨z.k-1,1+z.i,1-z.r⟩
  | .ui => ⟨z.k+1,1-z.i,z.r-1⟩
  | .neg => z

private theorem res_next (g : Op) (e : Aff) : residue (next g e)=stepR g (residue e) := by
  cases g <;> simp [residue,next,stepR]

private def table : Array ℕ := #[
  0,0,0,40,0,40,0,0,0,23,0,29,0,63,0,53,0,10,0,34,0,34,0,10,0,53,0,63,0,29,0,23,
  0,0,0,40,0,40,0,0,0,23,0,29,0,63,0,53,0,10,0,34,0,34,0,10,0,53,0,63,0,29,0,23,
  0,1,0,43,0,41,0,3,0,28,0,20,0,52,0,60,0,35,0,9,0,11,0,33,0,22,0,30,0,62,0,54,
  0,1,0,43,0,41,0,3,0,28,0,20,0,52,0,60,0,35,0,9,0,11,0,33,0,22,0,30,0,62,0,54,
  0,2,0,42,0,42,0,2,0,61,0,55,0,21,0,31,0,8,0,32,0,32,0,8,0,31,0,21,0,55,0,61,
  0,2,0,42,0,42,0,2,0,61,0,55,0,21,0,31,0,8,0,32,0,32,0,8,0,31,0,21,0,55,0,61,
  0,3,0,41,0,43,0,1,0,54,0,62,0,30,0,22,0,33,0,11,0,9,0,35,0,60,0,52,0,20,0,28,
  0,3,0,41,0,43,0,1,0,54,0,62,0,30,0,22,0,33,0,11,0,9,0,35,0,60,0,52,0,20,0,28,
  0,0,0,40,0,40,0,0,0,23,0,29,0,63,0,53,0,10,0,34,0,34,0,10,0,53,0,63,0,29,0,23,
  0,0,0,40,0,40,0,0,0,23,0,29,0,63,0,53,0,10,0,34,0,34,0,10,0,53,0,63,0,29,0,23,
  0,1,0,43,0,41,0,3,0,28,0,20,0,52,0,60,0,35,0,9,0,11,0,33,0,22,0,30,0,62,0,54,
  0,1,0,43,0,41,0,3,0,28,0,20,0,52,0,60,0,35,0,9,0,11,0,33,0,22,0,30,0,62,0,54,
  0,2,0,42,0,42,0,2,0,61,0,55,0,21,0,31,0,8,0,32,0,32,0,8,0,31,0,21,0,55,0,61,
  0,2,0,42,0,42,0,2,0,61,0,55,0,21,0,31,0,8,0,32,0,32,0,8,0,31,0,21,0,55,0,61,
  0,3,0,41,0,43,0,1,0,54,0,62,0,30,0,22,0,33,0,11,0,9,0,35,0,60,0,52,0,20,0,28,
  0,3,0,41,0,43,0,1,0,54,0,62,0,30,0,22,0,33,0,11,0,9,0,35,0,60,0,52,0,20,0,28]

private def lookup (b c d : ZMod 8) : Residue :=
  let v := table[64*b.val+8*c.val+d.val]!
  ⟨((v%4:ℕ):ZMod 4),(((v/4)%4:ℕ):ZMod 4),(((v/16)%4:ℕ):ZMod 4)⟩

private def ref (m : Mat) := lookup m.b m.c m.d

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem coords : ∀ a b c d : ZMod 8, a*d-2*b*c=1 →
    a=(1+2*b*c)*d ∧ d.val%2=1 := by decide +kernel

private def triple (g : Op) (b c d : ZMod 8) : ZMod 8 × ZMod 8 × ZMod 8 :=
  let a := (1+2*b*c)*d
  match g with
  | .t => (b+d,c,d)
  | .ti => (b-d,c,d)
  | .u => (b,c+a,d+2*b)
  | .ui => (b,c-a,d-2*b)
  | .neg => (-b,-c,-d)

private theorem transitions (g : Op) : ∀ b c d : ZMod 8, d.val%2=1 →
    let e := triple g b c d
    lookup e.1 e.2.1 e.2.2=stepR g (lookup b c d) := by
  cases g <;> decide +kernel

theorem residues (w : List Op) : residue (affine w)=ref (matrix w) := by
  induction w with
  | nil => decide +kernel
  | cons g w ih =>
    let m := matrix w
    have hd : (m.a:ZMod 8)*m.d-2*(m.b:ZMod 8)*m.c=1 := by
      have H : m.a*m.d-2*m.b*m.c=1 := matrix_det w
      exact_mod_cast (congrArg (fun z : ℤ ↦ (z:ZMod 8)) H)
    obtain ⟨ha,ho⟩ := coords _ _ _ _ hd
    rw [affine,res_next,ih,matrix]
    have H := transitions g m.b m.c m.d ho
    change stepR g (lookup m.b m.c m.d)=ref (mul g.mat m)
    cases g <;> simp [ref,mul,Op.mat,triple] at H ⊢ <;>
      (try rw [ha]) <;> simp only [add_comm,sub_eq_add_neg] at * <;> exact H.symm

private theorem regular_check : ∀ b c d : ZMod 8, b.val%4=0 → c.val%4=0 → d.val%2=1 →
    (lookup b c d).k=0 := by decide +kernel

private theorem ordinary_check : ∀ b c d : ZMod 8, b.val%4=0 → d.val=1 →
    (realUnit (lookup b c d).k+((lookup b c d).r.val:ℤ))%4=1 := by decide +kernel

private theorem fixed_check : ∀ b c d : ZMod 8, d.val%2=1 →
    let a := (1+2*b*c)*d
    let N : ℤ := 2*(c.val:ℤ)^2+(d.val:ℤ)^2
    (a*c+b*d).val%4=0 → N%8=1 →
      (2*(realUnit (lookup b c d).k+2*((lookup b c d).r.val:ℤ))-(N+1))%16=0 := by decide +kernel

private theorem mod_sq (z : ℤ) : z^2%16=(((z:ZMod 8).val:ℤ)^2)%16 := by
  rw [ZMod.val_intCast]
  change z^2%16=(z%8)^2%16
  have hz := Int.emod_add_mul_ediv z 8
  have H : z^2=(z%8)^2+16*((z%8)*(z/8)+4*(z/8)^2) := by
    conv_lhs => rw [← hz]
    ring
  omega

theorem regular_phase (w : List Op) (hb : (matrix w).b%4=0) (hc : (matrix w).c%4=0) :
    (affine w).k=0 := by
  let m := matrix w
  have hd := matrix_det w
  change m.a*m.d-2*m.b*m.c=1 at hd
  have hz : (m.a:ZMod 8)*m.d-2*(m.b:ZMod 8)*m.c=1 := by
    exact_mod_cast congrArg (fun t : ℤ ↦ (t:ZMod 8)) hd
  have H := (coords _ _ _ _ hz).2
  have bval := ZMod.val_intCast (n:=8) m.b
  have cval := ZMod.val_intCast (n:=8) m.c
  change m.b%4=0 at hb
  change m.c%4=0 at hc
  have h := congrArg Residue.k (residues w)
  have hr := regular_check (m.b:ZMod 8) m.c m.d (by omega) (by omega) H
  exact h.trans hr

private theorem ordinary_coords_check : ∀ b c d : ZMod 8, b.val%4=0 → c.val%4=0 → d.val%2=1 →
    (lookup b c d).r=(if d.val=3 ∨ d.val=5 then 2 else 0) ∧
    (lookup b c d).i=(if d.val=3 ∨ d.val=5 then 2 else 0) := by decide +kernel

theorem ordinary_coords (w : List Op) (hb : (matrix w).b%4=0) (hc : (matrix w).c%4=0)
    (hd : (matrix w).d%2=1) :
    (affine w).r%4=(if (matrix w).d%8=3 ∨ (matrix w).d%8=5 then 2 else 0) ∧
    (affine w).i%4=(if (matrix w).d%8=3 ∨ (matrix w).d%8=5 then 2 else 0) := by
  let m := matrix w
  have vb := ZMod.val_intCast (n:=8) m.b
  have vc := ZMod.val_intCast (n:=8) m.c
  have vd := ZMod.val_intCast (n:=8) m.d
  change m.b%4=0 at hb
  change m.c%4=0 at hc
  change m.d%2=1 at hd
  obtain ⟨hr,hi⟩ := ordinary_coords_check (m.b:ZMod 8) m.c m.d (by omega) (by omega) (by omega)
  have a := congrArg Residue.r (residues w)
  have b := congrArg Residue.i (residues w)
  change ((affine w).r:ZMod 4)=(lookup (m.b:ZMod 8) m.c m.d).r at a
  change ((affine w).i:ZMod 4)=(lookup (m.b:ZMod 8) m.c m.d).i at b
  rw [hr] at a; rw [hi] at b
  split at a <;> rename_i h
  · rw [if_pos h] at b; rw [if_pos (show m.d%8=3 ∨ m.d%8=5 by omega)]
    exact ⟨(ZMod.intCast_eq_intCast_iff _ (2:ℤ) 4).mp a,(ZMod.intCast_eq_intCast_iff _ (2:ℤ) 4).mp b⟩
  · rw [if_neg h] at b; rw [if_neg (show ¬(m.d%8=3 ∨ m.d%8=5) by omega)]
    exact ⟨(ZMod.intCast_eq_intCast_iff _ (0:ℤ) 4).mp a,(ZMod.intCast_eq_intCast_iff _ (0:ℤ) 4).mp b⟩

theorem ordinary_imag (w : List Op) (hb : (matrix w).b%4=0) (hc : (matrix w).c%4=0)
    (hd : (matrix w).d%8=3) : (affine w).i%4=2 := by
  simpa [hd] using (ordinary_coords w hb hc (by omega)).2

theorem ordinary (w : List Op) (hb : (matrix w).b%4=0) (hd : (matrix w).d%8=1) :
    (realUnit (affine w).k+(affine w).r)%4=1 := by
  let m := matrix w
  have bval := ZMod.val_intCast (n:=8) m.b
  have dval := ZMod.val_intCast (n:=8) m.d
  change m.b%4=0 at hb
  change m.d%8=1 at hd
  have H := ordinary_check (m.b:ZMod 8) m.c m.d (by omega) (by omega)
  change (realUnit (ref (matrix w)).k+((ref (matrix w)).r.val:ℤ))%4=1 at H
  rw [← residues] at H
  change (realUnit (affine w).k+((((affine w).r:ZMod 4).val):ℤ))%4=1 at H
  rw [ZMod.val_intCast] at H
  omega

theorem fixed (w : List Op) (hb : ((matrix w).a*(matrix w).c+(matrix w).b*(matrix w).d)%4=0)
    (hn : (2*(matrix w).c^2+(matrix w).d^2)%8=1) :
    (2*(realUnit (affine w).k+2*(affine w).r)-(2*(matrix w).c^2+(matrix w).d^2+1))%16=0 := by
  let m := matrix w
  have hd := matrix_det w
  change m.a*m.d-2*m.b*m.c=1 at hd
  have hz : (m.a:ZMod 8)*m.d-2*(m.b:ZMod 8)*m.c=1 := by
    exact_mod_cast congrArg (fun t : ℤ ↦ (t:ZMod 8)) hd
  obtain ⟨ha,ho⟩ := coords _ _ _ _ hz
  change (m.a*m.c+m.b*m.d)%4=0 at hb
  change (2*m.c^2+m.d^2)%8=1 at hn
  have hcast := ZMod.val_intCast (n:=8) (m.a*m.c+m.b*m.d)
  push_cast at hcast
  have modc := mod_sq m.c
  have modd := mod_sq m.d
  have H := fixed_check (m.b:ZMod 8) m.c m.d ho (by rw [← ha]; omega) (by omega)
  change (2*(realUnit (ref (matrix w)).k+2*((ref (matrix w)).r.val:ℤ))-
    (2*((m.c:ZMod 8).val:ℤ)^2+((m.d:ZMod 8).val:ℤ)^2+1))%16=0 at H
  rw [← residues] at H
  change (2*(realUnit (affine w).k+2*((((affine w).r:ZMod 4).val):ℤ))-
    (2*((m.c:ZMod 8).val:ℤ)^2+((m.d:ZMod 8).val:ℤ)^2+1))%16=0 at H
  rw [ZMod.val_intCast] at H
  change (2*(realUnit (affine w).k+2*(affine w).r)-(2*m.c^2+m.d^2+1))%16=0
  omega

private theorem translated_check : ∀ b c d : ZMod 8, b.val%4=0 → c=d → d.val%2=1 →
    (lookup b c d).r=(if d.val=1 ∨ d.val=7 then 1 else 3) ∧
    (lookup b c d).i=(if d.val=1 ∨ d.val=7 then 1 else 3) := by decide +kernel

theorem translated (w : List Op) (hb : (matrix w).b%4=0)
    (hc : (matrix w).c%8=(matrix w).d%8) (hd : (matrix w).d%2=1) :
    (affine w).r%4=(if (matrix w).d%8=1 ∨ (matrix w).d%8=7 then 1 else 3) ∧
    (affine w).i%4=(if (matrix w).d%8=1 ∨ (matrix w).d%8=7 then 1 else 3) := by
  let m := matrix w
  have hbv := ZMod.val_intCast (n:=8) m.b
  have hcv := ZMod.val_intCast (n:=8) m.c
  have hdv := ZMod.val_intCast (n:=8) m.d
  change m.b%4=0 at hb
  change m.c%8=m.d%8 at hc
  change m.d%2=1 at hd
  have hcd : (m.c:ZMod 8)=(m.d:ZMod 8) := ZMod.val_injective 8 (by omega)
  obtain ⟨hr,hi⟩ := translated_check (m.b:ZMod 8) m.c m.d (by omega) hcd (by omega)
  have h₁ := congrArg Residue.r (residues w)
  have h₂ := congrArg Residue.i (residues w)
  change ((affine w).r:ZMod 4)=(lookup (m.b:ZMod 8) m.c m.d).r at h₁
  change ((affine w).i:ZMod 4)=(lookup (m.b:ZMod 8) m.c m.d).i at h₂
  rw [hr] at h₁; rw [hi] at h₂
  split at h₁ <;> rename_i hh
  · rw [if_pos hh] at h₂
    rw [if_pos (show m.d%8=1 ∨ m.d%8=7 by omega)]
    exact ⟨(ZMod.intCast_eq_intCast_iff _ (1:ℤ) 4).mp h₁,
      (ZMod.intCast_eq_intCast_iff _ (1:ℤ) 4).mp h₂⟩
  · rw [if_neg hh] at h₂
    rw [if_neg (show ¬(m.d%8=1 ∨ m.d%8=7) by omega)]
    exact ⟨(ZMod.intCast_eq_intCast_iff _ (3:ℤ) 4).mp h₁,
      (ZMod.intCast_eq_intCast_iff _ (3:ℤ) 4).mp h₂⟩

@[simp] theorem phase_zero : phase 0=1 := by
  simp [phase,show realUnit 0=1 by decide,show imagUnit 0=0 by decide]

@[simp] theorem re_phase (k : ZMod 4) : (phase k).re=(realUnit k:ℝ) := by simp [phase]
@[simp] theorem re_shift (e : Aff) : (shift e).re=(e.r:ℝ) := by simp [shift]

end
end BSDPeriodResidues

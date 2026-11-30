import Interior
import Lean

namespace FriendlyGaussian
open Set

/-- The two natural numbers encode candidate thresholds in units of -1/8192.
Each split bisects its parent interval exactly. -/
inductive Mesh where
  | box (a b : Nat)
  | split (left right : Mesh)
  deriving Lean.FromJson

structure Partitions where
  reduced : Mesh
  full : Mesh
  deriving Lean.FromJson

def readPartitions : Except String Partitions := do
  let json ← Lean.Json.parse (include_str "partitions.json")
  Lean.fromJson? json

private def Mesh.size : Mesh → Nat
  | .box .. => 1
  | .split left right => left.size + right.size

run_cmd
  match readPartitions with
  | .error err => throwError "partition data: {err}"
  | .ok p => unless p.reduced.size == 6 && p.full.size == 440 do
      throwError "unexpected number of interval witnesses"

def Mesh.All (test : ℝ → ℝ → ℝ → ℝ → Prop) : Mesh → ℝ → ℝ → Prop
  | .box a b, l, u => test l u (-(a:ℝ)/8192) (-(b:ℝ)/8192)
  | .split left right, l, u =>
    left.All test l ((l+u)/2) ∧ right.All test ((l+u)/2) u

/-- Every real point in the root interval belongs to a tested leaf. -/
theorem Mesh.cover {test : ℝ → ℝ → ℝ → ℝ → Prop} (mesh : Mesh)
    {l u : ℝ} (valid : mesh.All test l u) {t : ℝ} (ht : t ∈ Icc l u) :
    ∃ a b x y, l≤a ∧ a≤t ∧ t≤b ∧ b≤u ∧ test a b x y := by
  induction mesh generalizing l u with
  | box a b => exact ⟨l,u,_,_,le_rfl,ht.1,ht.2,le_rfl,valid⟩
  | split left right ihl ihr =>
    have mid₁ : l≤(l+u)/2 := by linarith [ht.1,ht.2]
    have mid₂ : (l+u)/2≤u := by linarith [ht.1,ht.2]
    by_cases side : t≤(l+u)/2
    · obtain ⟨a,b,x,y,la,at',tb,bu,h⟩ := ihl valid.1 ⟨ht.1,side⟩
      exact ⟨a,b,x,y,la,at',tb,bu.trans mid₂,h⟩
    · obtain ⟨a,b,x,y,la,at',tb,bu,h⟩ := ihr valid.2 ⟨le_of_not_ge side,ht.2⟩
      exact ⟨a,b,x,y,mid₁.trans la,at',tb,bu,h⟩

def gridCell (k : ℝ) (i : Nat) := Icc ((k+i)/1000) ((k+i+1)/1000)

/-- Both endpoints of the uniform grid are included. -/
theorem grid_cover (n : Nat) (hn : 0<n) (k x : ℝ)
    (hx : x∈Icc (k/1000) ((k+n)/1000)) : ∃ i : Fin n, x∈gridCell k i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases right : (k+n)/1000≤x
    · refine ⟨⟨n,Nat.lt_succ_self _⟩,right,?_⟩
      simpa only [Nat.cast_succ,add_assoc] using hx.2
    · have pos : 0<n := by
        by_contra! h
        have eq : n=0 := by omega
        subst n; simp at right; linarith [hx.1]
      obtain ⟨i,cell⟩ := ih pos ⟨hx.1,(lt_of_not_ge right).le⟩
      exact ⟨i.castSucc,cell⟩

end FriendlyGaussian

import Mathlib

/-! Integral Manin relation certificates for quadratic twists of the conductor-32 form. -/

namespace BSDManinTwists

abbrev Row := Fin 48
abbrev Chain := Row → ℤ

/-- Canonical representative of a projective bottom row modulo 32. An odd u has inverse u^7. -/
def index (c d : ℤ) : Row :=
  if c%2=1 then ⟨((d*c^7)%32).toNat,by omega⟩
  else ⟨32+((c*d^7)%32).toNat/2, by omega⟩

def bottom (i : Row) : ℤ × ℤ :=
  if i.val < 32 then (1,i.val) else (2*((i.val:ℤ)-32),1)

def S (i : Row) := let (c,d) := bottom i; index d (-c)
def U (i : Row) := let (c,d) := bottom i; index d (-c-d)

def walk (a b : ℕ) (previous current sign : ℤ) : List Row :=
  if _h : b=0 then [] else
    let next := ↑(a/b)*current+previous
    index current (sign*next) :: walk b (a%b) current next (-sign)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

/-- Integer coefficients of the weighted Farey path from infinity to a/D,
summed over all numerators modulo D. -/
def weightedPath (D : ℕ) (chi : Fin D → ℤ) (j : Row) : ℤ :=
  ∑ a : Fin D, chi a * ((walk a.val D 1 0 1).count j : ℤ)

def dot (w : Chain) (F : Row → ℂ) := ∑ j, (w j : ℂ)*F j

def delta (i j : Row) : ℤ := if i=j then 1 else 0

def relations (a b : Chain) (j : Row) : ℤ :=
  ∑ i, (a i*(delta i j+delta (S i) j)+b i*(delta i j+delta (U i) j+delta (U (U i)) j))

private theorem dot_delta (i : Row) (F : Row → ℂ) : dot (delta i) F = F i := by
  simp [dot,delta,apply_ite,ite_mul]

/-- A coefficient certificate using the two Manin relations applies to any complex-valued period functional. -/
theorem eval_zero (w a b : Chain) (hw : ∀ i, w i=relations a b i) (F : Row → ℂ)
    (hs : ∀ i, F i+F (S i)=0) (hu : ∀ i, F i+F (U i)+F (U (U i))=0) : dot w F=0 := by
  have eqn : dot w F = ∑ i, ((a i : ℂ)*(F i+F (S i))+(b i : ℂ)*(F i+F (U i)+F (U (U i)))) := by
    unfold dot; simp_rw [hw,relations,Int.cast_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have h (k : Row) : (∑ j, (delta k j : ℂ)*F j)=F k := dot_delta k F
    simp only [Int.cast_add,Int.cast_mul,mul_add,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,h]
  simp [eqn,hs,hu]

def table (l : List ℤ) (i : Row) := l[i.val]?.getD 0

private def chi41 (i : Fin 41) : ℤ := ([0,1,1,-1,1,1,-1,-1,1,1,1,-1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1] : List ℤ)[i.val]?.getD 0

theorem chi41_eq (i : Fin 41) : chi41 i = jacobiSym (i.val:ℤ) 41 := by
  fin_cases i <;> norm_num [chi41,List.getElem?_cons_succ]

private def a41 : Chain := table [1,2,1,4,9,3,4,8,11,0,2,-4,-6,-7,0,0,3,0,3,0,8,0,-2,-7,-9,0,-4,0,-5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def b41 : Chain := table [-1,-1,-2,-8,-8,-4,-6,-11,0,0,0,6,6,2,-1,-1,0,0,0,0,0,0,4,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxHeartbeats 4000000 in
private theorem cert41 : ∀ i, weightedPath 41 chi41 i=relations a41 b41 i := by decide +kernel

theorem vanishing41 (F : Row → ℂ) (hs : ∀ i, F i+F (S i)=0)
    (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot (weightedPath 41 (fun i ↦ jacobiSym (i.val:ℤ) 41)) F = 0 := by
  simpa only [← chi41_eq] using eval_zero _ _ _ cert41 F hs hu

private def chi65 (i : Fin 65) : ℤ := ([0,1,1,-1,1,0,-1,1,1,1,0,-1,-1,0,1,0,1,-1,1,-1,0,-1,-1,-1,-1,0,0,-1,1,1,0,-1,1,1,-1,0,1,1,-1,0,0,-1,-1,-1,-1,0,-1,1,-1,1,0,1,0,-1,-1,0,1,1,1,-1,0,1,-1,1,1] : List ℤ)[i.val]?.getD 0

theorem chi65_eq (i : Fin 65) : chi65 i = jacobiSym (i.val:ℤ) 65 := by
  fin_cases i <;> norm_num [chi65,List.getElem?_cons_succ]

private def a65 : Chain := table [4,2,2,3,9,4,3,6,5,0,0,-3,-3,-5,1,-1,4,0,5,0,6,0,0,0,-3,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def b65 : Chain := table [-2,-2,-4,-6,-7,-6,-4,-6,0,0,0,2,3,2,-2,-2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxHeartbeats 4000000 in
private theorem cert65 : ∀ i, weightedPath 65 chi65 i=relations a65 b65 i := by decide +kernel

theorem vanishing65 (F : Row → ℂ) (hs : ∀ i, F i+F (S i)=0)
    (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot (weightedPath 65 (fun i ↦ jacobiSym (i.val:ℤ) 65)) F = 0 := by
  simpa only [← chi65_eq] using eval_zero _ _ _ cert65 F hs hu


/-- The real character of discriminant 4p for an odd prime p congruent to 3 mod 4.
The factors are the characters of discriminants -4 and -p. -/
def primeCharacter (p n : ℕ) : ℤ :=
  if n%2=0 then 0 else (if n%4=1 then 1 else -1)*jacobiSym (↑(n%p):ℤ) p

private def tabCharacter (p : ℕ) (l : List ℤ) (n : ℕ) : ℤ :=
  if n%2=0 then 0 else (if n%4=1 then 1 else -1)*(l[n%p]?.getD 0)

private theorem dot_sub (w v : Chain) (r : ℤ) (F : Row → ℂ) :
    dot (fun i ↦ w i-r*v i) F = dot w F-(r:ℂ)*dot v F := by
  simp only [dot,Int.cast_sub,Int.cast_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

private theorem comparison (w v a b : Chain) (r : ℤ)
    (h : ∀ i, w i-r*v i=relations a b i) (F : Row → ℂ)
    (hs : ∀ i, F i+F (S i)=0) (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot w F=(r:ℂ)*dot v F := by
  apply sub_eq_zero.mp
  rw [← dot_sub]
  exact eval_zero _ _ _ h F hs hu

private def residues3 : List ℤ := [0,1,-1]
private theorem character3 (n : ℕ) :
    primeCharacter 3 n = tabCharacter 3 residues3 n := by
  have h : ∀ i : Fin 3, residues3[i.val]?.getD 0 = jacobiSym (i.val:ℤ) 3 := by
    intro i; fin_cases i <;> norm_num [residues3,List.getElem?_cons_succ]
  simp only [primeCharacter,tabCharacter,h ⟨n%3,Nat.mod_lt _ (by decide)⟩]

private def residues11 : List ℤ := [0,1,-1,1,1,1,-1,-1,-1,1,-1]
private theorem character11 (n : ℕ) :
    primeCharacter 11 n = tabCharacter 11 residues11 n := by
  have h : ∀ i : Fin 11, residues11[i.val]?.getD 0 = jacobiSym (i.val:ℤ) 11 := by
    intro i; fin_cases i <;> norm_num [residues11,List.getElem?_cons_succ]
  simp only [primeCharacter,tabCharacter,h ⟨n%11,Nat.mod_lt _ (by decide)⟩]

private def posA11 : Chain := table [1,1,2,3,4,2,2,0,1,0,-1,-2,-1,-1,0,1,1,0,1,0,4,0,0,0,3,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def posB11 : Chain := table [-1,-1,-3,-4,-3,-2,-2,0,0,0,1,2,1,0,-1,-1,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 6000000 in
private theorem posCert11 : ∀ i,
    weightedPath 44 (fun a ↦ tabCharacter 11 residues11 a.val) i -
    1*weightedPath 12 (fun a ↦ tabCharacter 3 residues3 a.val) i = relations posA11 posB11 i := by
  decide +kernel

theorem multiple11 (F : Row → ℂ) (hs : ∀ i, F i+F (S i)=0)
    (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot (weightedPath 44 (fun a ↦ primeCharacter 11 a.val)) F =
      1*dot (weightedPath 12 (fun a ↦ primeCharacter 3 a.val)) F := by
  simpa only [character11,character3,Int.cast_ofNat,Int.cast_one] using
    comparison _ _ _ _ 1 posCert11 F hs hu

private def residues19 : List ℤ := [0,1,-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1,1,-1]
private theorem character19 (n : ℕ) :
    primeCharacter 19 n = tabCharacter 19 residues19 n := by
  have h : ∀ i : Fin 19, residues19[i.val]?.getD 0 = jacobiSym (i.val:ℤ) 19 := by
    intro i; fin_cases i <;> norm_num [residues19,List.getElem?_cons_succ]
  simp only [primeCharacter,tabCharacter,h ⟨n%19,Nat.mod_lt _ (by decide)⟩]

private def posA19 : Chain := table [0,0,-1,-1,1,2,1,-1,-1,0,-1,-1,-1,-2,-2,0,0,0,0,0,2,0,-3,-1,1,0,-2,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def posB19 : Chain := table [0,0,1,-1,-2,-2,-1,1,0,0,-1,1,2,2,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 6000000 in
private theorem posCert19 : ∀ i,
    weightedPath 76 (fun a ↦ tabCharacter 19 residues19 a.val) i -
    1*weightedPath 12 (fun a ↦ tabCharacter 3 residues3 a.val) i = relations posA19 posB19 i := by
  decide +kernel

theorem multiple19 (F : Row → ℂ) (hs : ∀ i, F i+F (S i)=0)
    (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot (weightedPath 76 (fun a ↦ primeCharacter 19 a.val)) F =
      1*dot (weightedPath 12 (fun a ↦ primeCharacter 3 a.val)) F := by
  simpa only [character19,character3,Int.cast_ofNat,Int.cast_one] using
    comparison _ _ _ _ 1 posCert19 F hs hu

private def residues43 : List ℤ := [0,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1,1,1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1,-1,-1,-1,-1,1,-1,-1,-1,1,1,-1,1,-1,1,1,-1]
private theorem character43 (n : ℕ) :
    primeCharacter 43 n = tabCharacter 43 residues43 n := by
  have h : ∀ i : Fin 43, residues43[i.val]?.getD 0 = jacobiSym (i.val:ℤ) 43 := by
    intro i; fin_cases i <;> norm_num [residues43,List.getElem?_cons_succ]
  simp only [primeCharacter,tabCharacter,h ⟨n%43,Nat.mod_lt _ (by decide)⟩]

private def posA43 : Chain := table [-1,3,2,0,-1,-4,4,-1,2,0,-2,1,3,3,0,-1,1,0,0,0,-7,0,0,-1,2,0,4,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def posB43 : Chain := table [-1,-1,-3,2,6,-1,-1,-1,0,0,1,-4,-8,-1,-1,-1,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 6000000 in
private theorem posCert43 : ∀ i,
    weightedPath 172 (fun a ↦ tabCharacter 43 residues43 a.val) i -
    9*weightedPath 12 (fun a ↦ tabCharacter 3 residues3 a.val) i = relations posA43 posB43 i := by
  decide +kernel

theorem multiple43 (F : Row → ℂ) (hs : ∀ i, F i+F (S i)=0)
    (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot (weightedPath 172 (fun a ↦ primeCharacter 43 a.val)) F =
      9*dot (weightedPath 12 (fun a ↦ primeCharacter 3 a.val)) F := by
  simpa only [character43,character3,Int.cast_ofNat,Int.cast_one] using
    comparison _ _ _ _ 9 posCert43 F hs hu

private def residues59 : List ℤ := [0,1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1,1,1,1,-1,1,1,1,1,-1,-1,1,1,1,1,1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,-1,1,-1]
private theorem character59 (n : ℕ) :
    primeCharacter 59 n = tabCharacter 59 residues59 n := by
  have h : ∀ i : Fin 59, residues59[i.val]?.getD 0 = jacobiSym (i.val:ℤ) 59 := by
    intro i; fin_cases i <;> norm_num [residues59,List.getElem?_cons_succ]
  simp only [primeCharacter,tabCharacter,h ⟨n%59,Nat.mod_lt _ (by decide)⟩]

private def posA59 : Chain := table [1,1,3,7,18,13,2,0,0,0,0,-12,-16,-8,-4,-1,1,0,1,0,16,0,2,0,2,0,-4,0,-14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def posB59 : Chain := table [-1,-1,-4,-17,-17,-6,-2,0,0,0,2,15,15,4,-1,-1,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 6000000 in
private theorem posCert59 : ∀ i,
    weightedPath 236 (fun a ↦ tabCharacter 59 residues59 a.val) i -
    1*weightedPath 12 (fun a ↦ tabCharacter 3 residues3 a.val) i = relations posA59 posB59 i := by
  decide +kernel

theorem multiple59 (F : Row → ℂ) (hs : ∀ i, F i+F (S i)=0)
    (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot (weightedPath 236 (fun a ↦ primeCharacter 59 a.val)) F =
      1*dot (weightedPath 12 (fun a ↦ primeCharacter 3 a.val)) F := by
  simpa only [character59,character3,Int.cast_ofNat,Int.cast_one] using
    comparison _ _ _ _ 1 posCert59 F hs hu

private def residues67 : List ℤ := [0,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1,-1,1,1,1,1,-1,1,-1,1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1,-1,1,1,1,-1,1,1,-1,-1,-1,-1,-1,-1,1,-1,1,-1,-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,-1,1,1,-1]
private theorem character67 (n : ℕ) :
    primeCharacter 67 n = tabCharacter 67 residues67 n := by
  have h : ∀ i : Fin 67, residues67[i.val]?.getD 0 = jacobiSym (i.val:ℤ) 67 := by
    intro i; fin_cases i <;> norm_num [residues67,List.getElem?_cons_succ]
  simp only [primeCharacter,tabCharacter,h ⟨n%67,Nat.mod_lt _ (by decide)⟩]

private def posA67 : Chain := table [7,7,8,8,3,13,8,6,7,0,0,4,10,1,1,7,7,0,10,0,9,0,9,6,5,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def posB67 : Chain := table [-7,-7,-15,-3,-10,-16,-6,-8,0,0,1,-11,-4,2,-7,-7,0,0,0,0,0,0,-8,-6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 6000000 in
private theorem posCert67 : ∀ i,
    weightedPath 268 (fun a ↦ tabCharacter 67 residues67 a.val) i -
    1*weightedPath 12 (fun a ↦ tabCharacter 3 residues3 a.val) i = relations posA67 posB67 i := by
  decide +kernel

theorem multiple67 (F : Row → ℂ) (hs : ∀ i, F i+F (S i)=0)
    (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot (weightedPath 268 (fun a ↦ primeCharacter 67 a.val)) F =
      1*dot (weightedPath 12 (fun a ↦ primeCharacter 3 a.val)) F := by
  simpa only [character67,character3,Int.cast_ofNat,Int.cast_one] using
    comparison _ _ _ _ 1 posCert67 F hs hu

private def residues83 : List ℤ := [0,1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1,1,1,1,1,-1,1,-1,-1,1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1,-1,-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1,1,-1]
private theorem character83 (n : ℕ) :
    primeCharacter 83 n = tabCharacter 83 residues83 n := by
  have h : ∀ i : Fin 83, residues83[i.val]?.getD 0 = jacobiSym (i.val:ℤ) 83 := by
    intro i; fin_cases i <;> norm_num [residues83,List.getElem?_cons_succ]
  simp only [primeCharacter,tabCharacter,h ⟨n%83,Nat.mod_lt _ (by decide)⟩]

private def posA83 : Chain := table [11,9,6,14,20,16,7,5,12,0,2,-2,2,0,1,9,9,0,7,0,22,0,8,5,12,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def posB83 : Chain := table [-9,-9,-15,-19,-19,-15,-9,-9,0,0,-3,1,1,-3,-9,-9,0,0,0,0,0,0,-9,-9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 6000000 in
private theorem posCert83 : ∀ i,
    weightedPath 332 (fun a ↦ tabCharacter 83 residues83 a.val) i -
    1*weightedPath 12 (fun a ↦ tabCharacter 3 residues3 a.val) i = relations posA83 posB83 i := by
  decide +kernel

theorem multiple83 (F : Row → ℂ) (hs : ∀ i, F i+F (S i)=0)
    (hu : ∀ i, F i+F (U i)+F (U (U i))=0) :
    dot (weightedPath 332 (fun a ↦ primeCharacter 83 a.val)) F =
      1*dot (weightedPath 12 (fun a ↦ primeCharacter 3 a.val)) F := by
  simpa only [character83,character3,Int.cast_ofNat,Int.cast_one] using
    comparison _ _ _ _ 1 posCert83 F hs hu

end BSDManinTwists

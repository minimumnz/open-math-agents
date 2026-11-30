import BSDExplicitCusps

/-! Finite words for all the cusps in the quadratic twists at 41 and 65.
The word and each rational endpoint are checked by the kernel. -/
namespace BSDExplicitCusps

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

def decode (n : ℕ) : List Move :=
  (Nat.digits 4 n).map fun d ↦ if d=1 then .plus else if d=2 then .minus else .fricke

def entry (words : Array ℕ) (a : ℕ) := atWord (decode words[a]!)

def words41 : Array ℕ := #[0,1407659,11893675,11451115,2841979,23456248059259,11238109,45791069,8055645,11187549,
  199378108503389,45001389,44740269,32418733,32370157,129324525,99527541,760576885,2863312245,47691125,
  2908050805,1588243125,32209589,1431658165,514504629,182278069,3081416149,770567637,768964053,357946837,
  366302677,2157974821448405,89631445,190675669,391625429,91971285,12009599006324565,397326165,1568003925,2058835797,
  716527445]

def words65 : Array ℕ := #[0,188139,506589,742749,22445,2796405,177525,96949,1398709,701909,
  8039125,12017365,32364373,2909,182381229,89634285,719150453,6505443797685,131712333749,3082153429,
  93773452757,8299133653,12171523925,45813159765,11725941589,100743818301219097901909,11125,763057525,716660405,788842327509,
  91626001877,1568385749,2058706645,187649984485205,23063079765,8279259989,187547737429,856322455560362332085589,46085680469,6069,
  1465742805,36204809702000613305045,6263651029,12326516565,45857724245,93824992275285,48715455829,46900010325,2932031270229,8475402169685,
  92269278549,131930436949,31445,201487636602438195787605,6272014165,22907104085,8232729429,196852800853,2949210877269,33146400085,
  49844529624405,3049312247706965,94198740309,733226063189,407440315733]


theorem points41 : ∀ a : Fin 41, (entry words41 a.val).point=(a.val:ℚ)/41 := by decide +kernel
theorem points65 : ∀ (a : Fin 5) (b : Fin 13),
    (entry words65 (a.val*13+b.val)).point=(a.val:ℚ)/5+(b.val:ℚ)/13 := by decide +kernel

private def w41 (a : ℕ) : ℤ := ([0, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1] : List ℤ)[a]?.getD 0

private theorem chi41 (a : Fin 41) : legendreSym 41 a.val=w41 a.val := by
  rw [jacobiSym.legendreSym.to_jacobiSym]; fin_cases a <;> norm_num [w41,List.getElem?_cons_succ]

private def w5 (a : ℕ) : ℤ := ([0, 1, -1, -1, 1] : List ℤ)[a]?.getD 0

private theorem chi5 (a : Fin 5) : legendreSym 5 a.val=w5 a.val := by
  rw [jacobiSym.legendreSym.to_jacobiSym]; fin_cases a <;> norm_num [w5,List.getElem?_cons_succ]

private def w13 (a : ℕ) : ℤ := ([0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1] : List ℤ)[a]?.getD 0

private theorem chi13 (a : Fin 13) : legendreSym 13 a.val=w13 a.val := by
  rw [jacobiSym.legendreSym.to_jacobiSym]; fin_cases a <;> norm_num [w13,List.getElem?_cons_succ]


set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem coordinates41 :
    (∑ a : Fin 41, w41 a.val*(entry words41 a.val).re)=0 ∧
    (∑ a : Fin 41, w41 a.val*(entry words41 a.val).im)=0 := by decide +kernel

private theorem coordinates65 :
    (∑ a : Fin 5, ∑ b : Fin 13, (w5 a.val*w13 b.val)*(entry words65 (a.val*13+b.val)).re)=0 ∧
    (∑ a : Fin 5, ∑ b : Fin 13, (w5 a.val*w13 b.val)*(entry words65 (a.val*13+b.val)).im)=0 := by
  decide +kernel

open OMABL Complex

theorem sum41 :
    (∑ a : Fin 41, (legendreSym 41 a.val:ℂ)*value (entry words41 a.val))=0 := by
  simp_rw [chi41]
  have hr := congrArg (fun z : ℤ ↦ (z:ℂ)) coordinates41.1
  have hi := congrArg (fun z : ℤ ↦ (z:ℂ)) coordinates41.2
  push_cast at hr hi
  simp only [value,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,hr,hi,zero_mul,add_zero]

theorem sum65 :
    (∑ a : Fin 5, ∑ b : Fin 13, ((legendreSym 5 a.val*legendreSym 13 b.val:ℤ):ℂ)*
      value (entry words65 (a.val*13+b.val)))=0 := by
  simp_rw [chi5,chi13]
  have hr := congrArg (fun z : ℤ ↦ (z:ℂ)) coordinates65.1
  have hi := congrArg (fun z : ℤ ↦ (z:ℂ)) coordinates65.2
  push_cast at hr hi ⊢
  simp only [value,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,hr,hi,zero_mul,add_zero]

end BSDExplicitCusps

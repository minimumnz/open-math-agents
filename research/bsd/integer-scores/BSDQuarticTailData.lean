import BSDQuarticTailBounds
import BSDQuarticBlockMasses

/-! Rounded upper bounds for consecutive blocks and the infinite geometric remainder. -/
namespace BSDQuarticTailData
open BSDMomentBlocks BSDQuarticCoefficients BSDQuarticTailBounds BSDQuarticBlockMasses

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def U (j : ℕ) : ℚ :=
  (((#[159907224, 6796913, 4800016, 4417562, 4313151, 4309206, 3666312, 3182201, 2817068,
    2530162, 2293932, 2099035, 1941960, 1798621, 1674725, 1566550, 1477724, 1393036,
    1316523, 1251214, 1192639, 1137781, 1087346, 1042773, 1001171, 964653, 929718,
    897280, 866744, 841183, 815296, 791518, 771077, 749948, 732257, 714377,
    698957, 684804, 671541, 658966, 647658, 638019, 628173, 619710, 612243,
    606724, 601453, 595100, 590997, 588219, 585380, 584385, 583729, 583570,
    584432, 584969, 587591, 590571, 595348, 599836, 606011, 612505, 620636,
    629485, 638704, 650086, 661520, 674944, 689053, 704424, 721403, 739262,
    758759, 779743, 802005, 826140, 852579, 879899, 909052, 940436, 973972,
    1009336, 1046740, 1086738, 1129498, 1174705, 1222451, 1273082, 1327091, 1384118,
    1444174, 1508068, 1576051, 1647522, 1723400, 1803361, 1887798, 1977311, 2072142,
    2172461, 2277935, 2389820, 2507648, 2632567, 2763930, 2902974, 3049734, 3205030,
    3368823, 3541589, 3724226, 3917048, 4120753, 4335098, 4561822, 4801040, 5053634,
    5320348, 5601397, 5898302, 6211792, 6542394, 6891238, 7259610, 7648230, 8058081,
    8490670, 8947249, 9428867, 9936900, 10473476, 11039162, 11636108, 12266175, 12930559,
    13631681, 14371488, 15152040, 15975481, 16844195, 17760952, 18727821, 19747966, 20824559,
    21960097, 23158271, 24422262, 25755666, 27162247, 28646327, 30211976, 31863814, 33606319,
    35444670, 37384195, 39430159, 41588661, 43866029, 46268278, 48802506, 51476255, 54296760,
    57272259, 60411418, 63722887, 67216608, 70902246, 74790293, 78892111, 83219028, 87783935,
    92599644, 97679820, 103039547, 108693495, 114657934, 120950269, 127588250, 134590985, 141978384,
    149771700, 157993263, 166666449, 175816402, 185468573, 195651261, 206393483, 217725826, 229680788,
    242292434, 255596979, 269632531, 284439087] : Array ℕ)[j]! : ℕ) : ℚ)/1000000000

theorem U_nonneg (j : ℕ) : 0≤U j := by unfold U; positivity

theorem head : block coeff 1 0 1024 + factor*U 1≤U 0 := by decide +kernel

private def step (j : ℕ) : Prop := (sums j:ℚ)/((j*1024:ℕ):ℚ)^2+factor*U (j+1)≤U j
private noncomputable instance (j : ℕ) : Decidable (step j) := inferInstanceAs (Decidable (_≤_))

private theorem g0 : ∀ i : Fin 16, 0 < 0*16+i.val → step (0*16+i.val) := by decide +kernel
private theorem g1 : ∀ i : Fin 16, 0 < 1*16+i.val → step (1*16+i.val) := by decide +kernel
private theorem g2 : ∀ i : Fin 16, 0 < 2*16+i.val → step (2*16+i.val) := by decide +kernel
private theorem g3 : ∀ i : Fin 16, 0 < 3*16+i.val → step (3*16+i.val) := by decide +kernel
private theorem g4 : ∀ i : Fin 16, 0 < 4*16+i.val → step (4*16+i.val) := by decide +kernel
private theorem g5 : ∀ i : Fin 16, 0 < 5*16+i.val → step (5*16+i.val) := by decide +kernel
private theorem g6 : ∀ i : Fin 16, 0 < 6*16+i.val → step (6*16+i.val) := by decide +kernel
private theorem g7 : ∀ i : Fin 16, 0 < 7*16+i.val → step (7*16+i.val) := by decide +kernel
private theorem g8 : ∀ i : Fin 16, 0 < 8*16+i.val → step (8*16+i.val) := by decide +kernel
private theorem g9 : ∀ i : Fin 16, 0 < 9*16+i.val → step (9*16+i.val) := by decide +kernel
private theorem g10 : ∀ i : Fin 16, 0 < 10*16+i.val → step (10*16+i.val) := by decide +kernel
private theorem g11 : ∀ i : Fin 16, 0 < 11*16+i.val → step (11*16+i.val) := by decide +kernel

theorem numeric (j : Fin 192) (hj : 0 < j.val) :
    (sums j.val:ℚ)/((j.val*1024:ℕ):ℚ)^2+factor*U (j.val+1)≤U j.val := by
  let r : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
  let k := j.val/16
  have he : k*16+r.val=j.val := by dsimp [k,r]; omega
  have hk : k≤11 := by dsimp [k]; omega
  change step j.val
  rw [←he]
  have hp : 0 < k*16+r.val := by omega
  interval_cases k
  · exact g0 r hp
  · exact g1 r hp
  · exact g2 r hp
  · exact g3 r hp
  · exact g4 r hp
  · exact g5 r hp
  · exact g6 r hp
  · exact g7 r hp
  · exact g8 r hp
  · exact g9 r hp
  · exact g10 r hp
  · exact g11 r hp

theorem last : 3/((192*1024:ℕ)*(1-q))≤U 192 := by decide +kernel

theorem total : U 0<4/25 := by decide +kernel

end BSDQuarticTailData

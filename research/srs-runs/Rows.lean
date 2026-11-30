import OMAStatements.S_oeis_a395533

namespace OMA.SRSChecks
open OMA.S_oeis_a395533

lemma parts_odd_iff {n : ℕ} (hn : 1≤n) : Odd (parts n) ↔ T n (rowLen n) ≠ 0 := by
  have hl : 1≤rowLen n := by
    have h : 3 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
    unfold rowLen
    omega
  have hfirst : T n 1 = 1 := by simp [T,A237048]
  have hr : 0 < runs n := by
    apply Finset.card_pos.mpr
    refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hl⟩,?_,Or.inl rfl⟩⟩
    simp [hfirst]
  unfold parts
  by_cases h : T n (rowLen n) ≠ 0
  · rw [if_pos h]
    exact ⟨fun _ => h,fun _ => ⟨runs n-1,by omega⟩⟩
  · rw [if_neg h]
    constructor
    · rintro ⟨j,hj⟩; omega
    · exact fun hh => (h hh).elim

def term (n j : ℕ) : ℤ :=
  if j%2=1 then if n%j=0 then 1 else 0
  else if (n-j/2)%j=0 then -1 else 0

lemma term_correct (n j : ℕ) : (-1:ℤ)^(j+1)*A237048 n j = term n j := by
  unfold term A237048
  split_ifs <;> simp_all [Nat.dvd_iff_mod_eq_zero,Nat.even_iff,Nat.odd_iff]


def candidates : List ℕ → Finset ℕ
  | [] => {1}
  | p::ps => candidates ps ∪ (candidates ps).image (p*·)

lemma mem_candidates (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (d : ℕ) :
    d ∈ candidates ps ↔ d ∣ ps.prod := by
  induction ps generalizing d with
  | nil => simp [candidates]
  | cons p ps ih =>
    have prime : p.Prime := hp _ (by simp)
    have tail : ∀ q ∈ ps, Nat.Prime q := fun q h => hp q (by simp [h])
    simp only [candidates,List.prod_cons,Finset.mem_union,Finset.mem_image,ih tail]
    constructor
    · rintro (h|⟨x,h,rfl⟩)
      · exact h.trans (dvd_mul_left _ _)
      · exact Nat.mul_dvd_mul_left p h
    · intro h
      obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
      rcases (Nat.dvd_prime prime).mp ha with rfl|rfl
      · left; simpa using hb
      · exact Or.inr ⟨b,hb,rfl⟩

lemma row_large_enough {n j : ℕ} (hj : j≤rowLen n) : j*(j+1) ≤ 2*n := by
  have h : 2*j+1 ≤ Nat.sqrt (8*n+1) := by
    unfold rowLen at hj
    have ho : 1≤Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
    omega
  have hh := Nat.le_sqrt.mp h
  nlinarith

lemma term_dvd {n j : ℕ} (hj : j≤rowLen n) (ht : term n j ≠ 0) : j∣2*n := by
  by_cases odd : j%2=1
  · unfold term at ht
    have h : n%j=0 := by by_contra hn; simp [odd,hn] at ht
    exact (Nat.dvd_of_mod_eq_zero h).trans (dvd_mul_left n 2)
  · unfold term at ht
    have h : (n-j/2)%j=0 := by by_contra hn; simp [odd,hn] at ht
    have hh := row_large_enough hj
    have hle : j/2≤n := by nlinarith [Nat.div_mul_le_self j 2]
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
    refine ⟨2*k+1,?_⟩
    have half : 2*(j/2)=j := by omega
    have eq : n=j*k+j/2 := by omega
    rw [eq]
    nlinarith

def certifiedRow (ps : List ℕ) (n : ℕ) : ℤ :=
  ∑ j ∈ candidates ps, if 1≤j ∧ j≤rowLen n then term n j else 0

lemma certifiedRow_correct (ps : List ℕ) (n : ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (he : ps.prod=2*n) : T n (rowLen n) = certifiedRow ps n := by
  let I := Finset.Icc 1 (rowLen n)
  let D := candidates ps
  let C := I ∩ D
  have hsub : C⊆I := Finset.inter_subset_left
  unfold T certifiedRow
  simp only [term_correct]
  change ∑ j ∈ I, term n j = _
  rw [←Finset.sum_subset hsub (by
    intro j hj outside
    by_contra ht
    exact outside (Finset.mem_inter.mpr ⟨hj,(mem_candidates ps hp j).mpr
      (he ▸ term_dvd (Finset.mem_Icc.mp hj).2 ht)⟩))]
  rw [←Finset.sum_filter]
  congr 1
  ext j
  simp [C,I,D,and_comm]

-- Certified endpoint computations.
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402377 : T 2477402377 (rowLen 2477402377) = 0 := by
  rw [certifiedRow_correct [2, 37, 66956821] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402378 : T 2477402378 (rowLen 2477402378) = 2 := by
  rw [certifiedRow_correct [2, 2, 11, 5309, 21211] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402379 : T 2477402379 (rowLen 2477402379) = 2 := by
  rw [certifiedRow_correct [2, 3, 3, 229, 251, 4789] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402380 : T 2477402380 (rowLen 2477402380) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 5, 3037, 40787] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402381 : T 2477402381 (rowLen 2477402381) = 2 := by
  rw [certifiedRow_correct [2, 19, 23, 157, 36109] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402382 : T 2477402382 (rowLen 2477402382) = 4 := by
  rw [certifiedRow_correct [2, 2, 3, 7, 13, 541, 8387] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402383 : T 2477402383 (rowLen 2477402383) = 2 := by
  rw [certifiedRow_correct [2, 47, 1201, 43889] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402384 : T 2477402384 (rowLen 2477402384) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 2, 2, 17, 547, 16651] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402385 : T 2477402385 (rowLen 2477402385) = 2 := by
  rw [certifiedRow_correct [2, 3, 5, 67, 173, 14249] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402386 : T 2477402386 (rowLen 2477402386) = 2 := by
  rw [certifiedRow_correct [2, 2, 31, 181, 257, 859] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402387 : T 2477402387 (rowLen 2477402387) = 2 := by
  rw [certifiedRow_correct [2, 43, 73, 773, 1021] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402388 : T 2477402388 (rowLen 2477402388) = 4 := by
  rw [certifiedRow_correct [2, 2, 2, 3, 3, 3, 1933, 11867] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402389 : T 2477402389 (rowLen 2477402389) = 2 := by
  rw [certifiedRow_correct [2, 7, 11, 59, 587, 929] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_2477402390 : T 2477402390 (rowLen 2477402390) = 0 := by
  rw [certifiedRow_correct [2, 2, 5, 247740239] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723859 : T 5591723859 (rowLen 5591723859) = 0 := by
  rw [certifiedRow_correct [2, 3, 3, 31, 1259, 15919] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723860 : T 5591723860 (rowLen 5591723860) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 5, 10093, 27701] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723861 : T 5591723861 (rowLen 5591723861) = 2 := by
  rw [certifiedRow_correct [2, 17, 73, 83, 54287] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723862 : T 5591723862 (rowLen 5591723862) = 2 := by
  rw [certifiedRow_correct [2, 2, 3, 89, 181, 57853] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723863 : T 5591723863 (rowLen 5591723863) = 2 := by
  rw [certifiedRow_correct [2, 11, 5519, 92107] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723864 : T 5591723864 (rowLen 5591723864) = 4 := by
  rw [certifiedRow_correct [2, 2, 2, 2, 19, 37, 809, 1229] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723865 : T 5591723865 (rowLen 5591723865) = 2 := by
  rw [certifiedRow_correct [2, 3, 5, 7, 13, 131, 31271] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723866 : T 5591723866 (rowLen 5591723866) = 2 := by
  rw [certifiedRow_correct [2, 2, 113, 113, 347, 631] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723867 : T 5591723867 (rowLen 5591723867) = 2 := by
  rw [certifiedRow_correct [2, 23, 2543, 95603] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723868 : T 5591723868 (rowLen 5591723868) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 3, 3, 3, 3, 439, 39313] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723869 : T 5591723869 (rowLen 5591723869) = 2 := by
  rw [certifiedRow_correct [2, 41, 1913, 71293] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723870 : T 5591723870 (rowLen 5591723870) = 2 := by
  rw [certifiedRow_correct [2, 2, 5, 43, 1979, 6571] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723871 : T 5591723871 (rowLen 5591723871) = 2 := by
  rw [certifiedRow_correct [2, 3, 109, 211, 81043] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723872 : T 5591723872 (rowLen 5591723872) = 4 := by
  rw [certifiedRow_correct [2, 2, 2, 2, 2, 2, 7, 53, 449, 1049] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723873 : T 5591723873 (rowLen 5591723873) = 2 := by
  rw [certifiedRow_correct [2, 60017, 93169] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_5591723874 : T 5591723874 (rowLen 5591723874) = 0 := by
  rw [certifiedRow_correct [2, 2, 3, 11, 11, 7702099] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646439 : T 11890646439 (rowLen 11890646439) = 0 := by
  rw [certifiedRow_correct [2, 3, 7, 29, 19524871] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646440 : T 11890646440 (rowLen 11890646440) = 4 := by
  rw [certifiedRow_correct [2, 2, 2, 2, 5, 31, 457, 20983] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646441 : T 11890646441 (rowLen 11890646441) = 4 := by
  rw [certifiedRow_correct [2, 89, 139, 881, 1091] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646442 : T 11890646442 (rowLen 11890646442) = 2 := by
  rw [certifiedRow_correct [2, 2, 3, 3, 11213, 58913] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646443 : T 11890646443 (rowLen 11890646443) = 2 := by
  rw [certifiedRow_correct [2, 13, 19, 4421, 10889] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646444 : T 11890646444 (rowLen 11890646444) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 23, 1093, 118249] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646445 : T 11890646445 (rowLen 11890646445) = 4 := by
  rw [certifiedRow_correct [2, 3, 5, 67, 439, 26951] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646446 : T 11890646446 (rowLen 11890646446) = 2 := by
  rw [certifiedRow_correct [2, 2, 7, 7, 821, 147787] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646447 : T 11890646447 (rowLen 11890646447) = 2 := by
  rw [certifiedRow_correct [2, 17, 41, 3217, 5303] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646448 : T 11890646448 (rowLen 11890646448) = 4 := by
  rw [certifiedRow_correct [2, 2, 2, 2, 2, 3, 79, 97, 32327] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646449 : T 11890646449 (rowLen 11890646449) = 2 := by
  rw [certifiedRow_correct [2, 11, 13781, 78439] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646450 : T 11890646450 (rowLen 11890646450) = 2 := by
  rw [certifiedRow_correct [2, 2, 5, 5, 2069, 114941] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646451 : T 11890646451 (rowLen 11890646451) = 2 := by
  rw [certifiedRow_correct [2, 3, 3, 3, 37, 2473, 4813] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646452 : T 11890646452 (rowLen 11890646452) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 20717, 143489] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_11890646453 : T 11890646453 (rowLen 11890646453) = 0 := by
  rw [certifiedRow_correct [2, 7, 151, 11249429] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764981 : T 17609764981 (rowLen 17609764981) = 0 := by
  rw [certifiedRow_correct [2, 17609764981] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764982 : T 17609764982 (rowLen 17609764982) = 2 := by
  rw [certifiedRow_correct [2, 2, 73877, 119183] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764983 : T 17609764983 (rowLen 17609764983) = 2 := by
  rw [certifiedRow_correct [2, 3, 41, 4079, 35099] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764984 : T 17609764984 (rowLen 17609764984) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 2, 7, 19, 163, 101537] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764985 : T 17609764985 (rowLen 17609764985) = 2 := by
  rw [certifiedRow_correct [2, 5, 31, 743, 152909] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764986 : T 17609764986 (rowLen 17609764986) = 2 := by
  rw [certifiedRow_correct [2, 2, 3, 3, 3, 3, 11, 307, 32189] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764987 : T 17609764987 (rowLen 17609764987) = 2 := by
  rw [certifiedRow_correct [2, 59, 3121, 95633] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764988 : T 17609764988 (rowLen 17609764988) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 23, 223, 733, 1171] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764989 : T 17609764989 (rowLen 17609764989) = 2 := by
  rw [certifiedRow_correct [2, 3, 71, 557, 148429] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764990 : T 17609764990 (rowLen 17609764990) = 2 := by
  rw [certifiedRow_correct [2, 2, 5, 197, 313, 28559] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764991 : T 17609764991 (rowLen 17609764991) = 2 := by
  rw [certifiedRow_correct [2, 7, 7, 13, 293, 94351] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764992 : T 17609764992 (rowLen 17609764992) = 4 := by
  rw [certifiedRow_correct [2, 2, 2, 2, 2, 2, 2, 2, 3, 61, 89, 8447] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764993 : T 17609764993 (rowLen 17609764993) = 2 := by
  rw [certifiedRow_correct [2, 17, 97, 109, 97973] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764994 : T 17609764994 (rowLen 17609764994) = 2 := by
  rw [certifiedRow_correct [2, 2, 283, 599, 51941] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764995 : T 17609764995 (rowLen 17609764995) = 2 := by
  rw [certifiedRow_correct [2, 3, 3, 5, 8161, 47951] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764996 : T 17609764996 (rowLen 17609764996) = 2 := by
  rw [certifiedRow_correct [2, 2, 2, 50989, 86341] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem width_17609764997 : T 17609764997 (rowLen 17609764997) = 0 := by
  rw [certifiedRow_correct [2, 11, 47, 131, 260011] _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num) (by decide)]
  decide +kernel

theorem start_12 : IsStart 12 2477402378 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    apply (parts_odd_iff (by omega)).mpr
    interval_cases i <;> norm_num only [Nat.reduceAdd, width_2477402378,width_2477402379,width_2477402380,width_2477402381,width_2477402382,width_2477402383,width_2477402384,width_2477402385,width_2477402386,width_2477402387,width_2477402388,width_2477402389]
  · apply Nat.not_odd_iff_even.mp
    rw [parts_odd_iff (by decide)]
    norm_num only [Nat.reduceSub,width_2477402377,not_not]
  · apply Nat.not_odd_iff_even.mp
    rw [parts_odd_iff (by decide)]
    norm_num only [Nat.reduceAdd,width_2477402390,not_not]

theorem start_14 : IsStart 14 5591723860 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    apply (parts_odd_iff (by omega)).mpr
    interval_cases i <;> norm_num only [Nat.reduceAdd, width_5591723860,width_5591723861,width_5591723862,width_5591723863,width_5591723864,width_5591723865,width_5591723866,width_5591723867,width_5591723868,width_5591723869,width_5591723870,width_5591723871,width_5591723872,width_5591723873]
  · apply Nat.not_odd_iff_even.mp
    rw [parts_odd_iff (by decide)]
    norm_num only [Nat.reduceSub,width_5591723859,not_not]
  · apply Nat.not_odd_iff_even.mp
    rw [parts_odd_iff (by decide)]
    norm_num only [Nat.reduceAdd,width_5591723874,not_not]

theorem start_13 : IsStart 13 11890646440 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    apply (parts_odd_iff (by omega)).mpr
    interval_cases i <;> norm_num only [Nat.reduceAdd, width_11890646440,width_11890646441,width_11890646442,width_11890646443,width_11890646444,width_11890646445,width_11890646446,width_11890646447,width_11890646448,width_11890646449,width_11890646450,width_11890646451,width_11890646452]
  · apply Nat.not_odd_iff_even.mp
    rw [parts_odd_iff (by decide)]
    norm_num only [Nat.reduceSub,width_11890646439,not_not]
  · apply Nat.not_odd_iff_even.mp
    rw [parts_odd_iff (by decide)]
    norm_num only [Nat.reduceAdd,width_11890646453,not_not]

theorem start_15 : IsStart 15 17609764982 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    apply (parts_odd_iff (by omega)).mpr
    interval_cases i <;> norm_num only [Nat.reduceAdd, width_17609764982,width_17609764983,width_17609764984,width_17609764985,width_17609764986,width_17609764987,width_17609764988,width_17609764989,width_17609764990,width_17609764991,width_17609764992,width_17609764993,width_17609764994,width_17609764995,width_17609764996]
  · apply Nat.not_odd_iff_even.mp
    rw [parts_odd_iff (by decide)]
    norm_num only [Nat.reduceSub,width_17609764981,not_not]
  · apply Nat.not_odd_iff_even.mp
    rw [parts_odd_iff (by decide)]
    norm_num only [Nat.reduceAdd,width_17609764997,not_not]

theorem disproof_of_finite_scan
    (noEarlier : ∀ k ≤ 5591723860, ¬ IsStart 13 k) :
    ¬ (∀ n : ℕ, 2 ≤ n → a n < a (n+1)) := by
  intro increasing
  have last : a 14 ≤ 5591723860 := Nat.sInf_le start_14
  have first : IsStart 13 (a 13) := Nat.sInf_mem (s:={k : ℕ | IsStart 13 k}) ⟨_,start_13⟩
  have lt : a 13 < a 14 := increasing 13 (by decide)
  exact noEarlier _ (by omega) first

end OMA.SRSChecks

namespace OMA.SRSChecks
open OMA.S_oeis_a395533

private lemma odd_factor {u d : ℕ} (hu : Odd u) (hd : d ∣ u) : Odd d :=
  (Nat.Coprime.of_dvd_right hd hu.coprime_two_left).odd_of_left

private lemma negative_term {v u j : ℕ} (hu : Odd u) (hj : j≤rowLen (2^v*u)) :
    Even j ∧ j ∣ 2^v*u-j/2 ↔ ∃ d, d∣u ∧ (2*2^v)*d=j := by
  constructor
  · rintro ⟨ej,k,eq⟩
    have narrow := row_large_enough hj
    have le : j/2≤2^v*u := by nlinarith [Nat.div_mul_le_self j 2]
    have two : j/2*2=j := by obtain ⟨t,ht⟩ := ej; omega
    have all : j*(2*k+1)=(2*2^v)*u := by
      have hn : 2^v*u=j*k+j/2 := by omega
      nlinarith [congrArg (2*·) hn]
    have hodd : Odd (2*k+1) := ⟨k,rfl⟩
    have unit := hodd.coprime_two_right.mul_right (hodd.coprime_two_right.pow_right v)
    have dvd : 2*k+1 ∣ u := unit.dvd_of_dvd_mul_left (all ▸ dvd_mul_left _ _)
    obtain ⟨d,hd⟩ := dvd
    refine ⟨d,⟨2*k+1,by simpa [Nat.mul_comm] using hd⟩,?_⟩
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2*k+1)
    rw [all,hd]; ring
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨b,hb⟩ := hd
    have ob : Odd b := odd_factor hu ⟨d,by simpa [Nat.mul_comm] using hb⟩
    obtain ⟨k,hk⟩ := ob
    have half : 2*2^v*d/2=2^v*d := by rw [Nat.mul_assoc]; omega
    constructor
    · exact ⟨2^v*d,by ring⟩
    · refine ⟨k,?_⟩
      rw [half,hb,hk]
      have id : 2^v*(d*(2*k+1)) = 2*2^v*d*k+2^v*d := by ring
      omega

private lemma term_split {v u j : ℕ} (hu : Odd u) (hj : j≤rowLen (2^v*u)) :
    term (2^v*u) j = (if j∣u then (1:ℤ) else 0) -
      (if ∃ d ∈ u.divisors, (2*2^v)*d=j then 1 else 0) := by
  have hu0 : u≠0 := by rintro rfl; simp at hu
  have neg := negative_term hu hj
  classical
  have hn : (∃ d ∈ u.divisors, (2*2^v)*d=j) ↔ ∃ d, d∣u ∧ (2*2^v)*d=j := by simp [Nat.mem_divisors,hu0]
  simp_rw [hn]
  by_cases oj : Odd j
  · have e : ¬ Even j := Nat.not_even_iff_odd.mpr oj
    have no : ¬∃ d, d∣u ∧ (2*2^v)*d=j := fun h => e (neg.mpr h).1
    have div : j ∣ 2^v*u ↔ j∣u := ⟨fun h => (oj.coprime_two_right.pow_right v).dvd_of_dvd_mul_left h,
      fun h => h.trans (dvd_mul_left _ _)⟩
    simp [term,Nat.odd_iff.mp oj,←Nat.dvd_iff_mod_eq_zero,div,no]
  · have ej := Nat.not_odd_iff_even.mp oj
    have no : ¬j∣u := fun h => oj (odd_factor hu h)
    rw [←neg]
    simp [term,Nat.even_iff.mp ej,←Nat.dvd_iff_mod_eq_zero,no,ej]
    split <;> simp_all


/-- Positive center width is equivalent to an odd divisor left over after pairing the signs. -/
theorem center_divisor {v u : ℕ} (hu : Odd u) :
    T (2^v*u) (rowLen (2^v*u)) ≠ 0 ↔
    ∃ d ∈ u.divisors, d≤rowLen (2^v*u) ∧ rowLen (2^v*u)<(2*2^v)*d := by
  classical
  let L := rowLen (2^v*u)
  let h := 2*2^v
  let I := Finset.Icc 1 L
  let P := u.divisors.filter (·≤L)
  let N := u.divisors.filter (fun d => h*d≤L)
  let M := N.image (h*·)
  have hu0 : 0<u := by obtain ⟨j,hj⟩ := hu; omega
  have hh : 0<h := by dsimp [h]; positivity
  have pin : P⊆I := by
    intro j hj
    obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hu0,hl⟩
  have minc : M⊆I := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hh (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hu0),hl⟩
  have np : N⊆P := by
    intro d hd
    obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hd,(Nat.le_mul_of_pos_left d hh).trans hl⟩
  have indicator (A : Finset ℕ) (hA : A⊆I) :
      (∑ j ∈ I, if j∈A then (1:ℤ) else 0) = A.card := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hA]
    simp
  have weight : T (2^v*u) L = (P.card:ℤ)-N.card := by
    have ev : ∀ j ∈ I, (-1:ℤ)^(j+1)*A237048 (2^v*u) j =
        (if j∈P then (1:ℤ) else 0) - (if j∈M then 1 else 0) := by
      intro j hj
      have hl := (Finset.mem_Icc.mp hj).2
      rw [term_correct,term_split hu hl]
      have eqP : j∈P ↔ j∣u := by simp [P,hl,Nat.mem_divisors,hu0.ne']
      have eqM : j∈M ↔ ∃ d ∈ u.divisors, h*d=j := by
        constructor
        · rintro hm
          obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hm
          exact ⟨d,(Finset.mem_filter.mp hd).1,he⟩
        · rintro ⟨d,hd,he⟩
          exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,he ▸ hl⟩,he⟩
      simp_rw [eqP,eqM]
      rfl
    change ∑ j ∈ I, _ = _
    rw [Finset.sum_congr rfl ev, Finset.sum_sub_distrib,indicator P pin,indicator M minc]
    have card : M.card=N.card := Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hh he)
    rw [card]
  rw [weight]
  constructor
  · intro hn
    have ex : ∃ j ∈ P, j∉N := by
      by_contra! non
      have eq := Finset.Subset.antisymm np non
      rw [eq] at hn; simp at hn
    obtain ⟨d,hd,hn⟩ := ex
    obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hd
    exact ⟨d,hd,hl,lt_of_not_ge (fun hle => hn (Finset.mem_filter.mpr ⟨hd,hle⟩))⟩
  · rintro ⟨d,hd,hl,hg⟩
    have ss : N ⊂ P := (Finset.ssubset_iff_of_subset np).mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hl⟩,
      fun hm => (not_le_of_gt hg) (Finset.mem_filter.mp hm).2⟩
    have := Finset.card_lt_card ss
    omega

private lemma rowLen_iff (j n : ℕ) : j≤rowLen n ↔ j*(j+1)≤2*n := by
  constructor
  · exact row_large_enough
  · intro h
    have hi : 2*j+1≤Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by nlinarith)
    unfold rowLen
    omega

theorem balanced_pair {v u : ℕ} (hu : Odd u) :
    Odd (parts (2^v*u)) ↔ ∃ a b : ℕ, u=a*b ∧ a≤b ∧ b<(2*2^v)*a := by
  let h := 2*2^v
  have hu0 : 0<u := by obtain ⟨j,hj⟩ := hu; omega
  have hh : 0<h := by dsimp [h]; positivity
  rw [parts_odd_iff (Nat.mul_pos (pow_pos (by decide) _) hu0),center_divisor hu]
  have pair (a b : ℕ) (eq : u=a*b) :
      (a≤rowLen (2^v*u) ↔ a<h*b) ∧ (rowLen (2^v*u)<h*a ↔ b≤h*a) := by
    have ha : 0<a := Nat.pos_of_mul_pos_right (eq ▸ hu0 : 0<a*b)
    have scale : 2*(2^v*u) = a*(h*b) := by rw [eq]; dsimp [h]; ring
    have scale' : 2*(2^v*u) = (h*a)*b := by rw [eq]; dsimp [h]; ring
    constructor
    · rw [rowLen_iff,scale,Nat.mul_le_mul_left_iff ha]; omega
    · rw [←not_le,rowLen_iff,scale',Nat.mul_le_mul_left_iff (Nat.mul_pos hh ha)]; omega
  have neq (a b : ℕ) (eq : u=a*b) : b≠h*a := by
    have hb : Odd b := odd_factor hu ⟨a,eq.trans (Nat.mul_comm _ _)⟩
    have hev : Even (h*a) := ⟨2^v*a,by dsimp [h];ring⟩
    exact fun he => (Nat.not_even_iff_odd.mpr hb) (he ▸ hev)
  constructor
  · rintro ⟨d,hd,hl,hg⟩
    obtain ⟨b,eq⟩ := Nat.dvd_of_mem_divisors hd
    have H := pair d b eq
    have db := H.1.mp hl
    have bd := lt_of_le_of_ne (H.2.mp hg) (neq d b eq)
    by_cases ord : d≤b
    · exact ⟨d,b,eq,ord,bd⟩
    · exact ⟨b,d,eq.trans (Nat.mul_comm _ _),by omega,db⟩
  · rintro ⟨a,b,eq,hab,hb⟩
    have ha : 0<a := Nat.pos_of_mul_pos_right (eq ▸ hu0 : 0<a*b)
    have hb0 : 0<b := by omega
    have more : b<h*b := by
      have two : 2≤h := Nat.le_mul_of_pos_right 2 (pow_pos (by decide) _)
      nlinarith
    have H := pair a b eq
    exact ⟨a,Nat.mem_divisors.mpr ⟨⟨b,eq⟩,hu0.ne'⟩,H.1.mpr (hab.trans_lt more),H.2.mpr hb.le⟩


/-- Each even index cancels its half precisely when that half divides n.
This removes the need to split the input into its odd and binary parts. -/
private lemma divisor_term {j n : ℕ} (jpos : 0<j) (hj : j≤rowLen n) :
    term n j = (if j∣n then (1:ℤ) else 0) -
      (if Even j ∧ j/2∣n then 1 else 0) := by
  by_cases oj : Odd j
  · simp [term,Nat.odd_iff.mp oj,Nat.not_even_iff_odd.mpr oj,Nat.dvd_iff_mod_eq_zero]
  have ej := Nat.not_odd_iff_even.mp oj
  have half : 2*(j/2)=j := by obtain ⟨t,ht⟩ := ej; omega
  have narrow := row_large_enough hj
  have le : j/2≤n := by nlinarith [Nat.div_mul_le_self j 2]
  by_cases hd : j/2∣n
  · obtain ⟨k,eq⟩ := hd
    by_cases k0 : k=0
    · subst k; simp at eq; subst n
      have j0 : j=0 := by nlinarith
      omega
    have hhalf : j/2 ∣ n := ⟨k,eq⟩
    have pos : 0<j/2 := by
      by_contra! h
      have : j=0 := by omega
      omega
    have pred : n-j/2 = j/2*(k-1) := by rw [eq,Nat.mul_sub,Nat.mul_one]
    have flip (z : ℕ) : j∣j/2*z ↔ 2∣z := by
      conv_lhs => lhs; rw [←half,Nat.mul_comm]
      exact Nat.mul_dvd_mul_iff_left pos
    have div : j ∣ n ↔ 2∣k := eq ▸ flip k
    have prev : j∣n-j/2 ↔ 2∣k-1 := pred ▸ flip (k-1)
    simp only [term,Nat.even_iff.mp ej,zero_ne_one,if_false,←Nat.dvd_iff_mod_eq_zero,
      prev,div,ej,hhalf,and_self,if_true]
    split_ifs <;> omega
  · have notj : ¬j∣n := fun h => hd ((show j/2∣j from ⟨2,by omega⟩).trans h)
    have prev : ¬j∣n-j/2 := by
      intro h
      have hd' : j/2∣n-j/2 := (show j/2∣j from ⟨2,by omega⟩).trans h
      exact hd (by simpa [Nat.sub_add_cancel le] using Nat.dvd_add hd' (dvd_refl (j/2)))
    simp [term,Nat.even_iff.mp ej,←Nat.dvd_iff_mod_eq_zero,hd,notj,prev]

/-- The terminal width counts the middle divisors in the triangular row convention. -/
theorem middle_divisor_count (n : ℕ) (hn : 0<n) :
    T n (rowLen n) = ((n.divisors.filter fun d => d ≤ rowLen n ∧ rowLen n<2*d).card : ℤ) := by
  classical
  let L := rowLen n
  let I := Finset.Icc 1 L
  let P := n.divisors.filter (·≤L)
  let N := n.divisors.filter (fun d => 2*d≤L)
  let M := N.image (2*·)
  have pin : P⊆I := fun j hj => Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hj).1) hn,(Finset.mem_filter.mp hj).2⟩
  have minc : M⊆I := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by decide) (Nat.pos_of_dvd_of_pos
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn),(Finset.mem_filter.mp hd).2⟩
  have np : N⊆P := by
    intro j hj
    obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hd,by omega⟩
  have ind (A : Finset ℕ) (hA : A⊆I) :
      (∑ j ∈ I, if j∈A then (1:ℤ) else 0)=A.card := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hA]; simp
  have weights : ∀ j ∈ I, (-1:ℤ)^(j+1)*A237048 n j =
      (if j∈P then (1:ℤ) else 0)-(if j∈M then 1 else 0) := by
    intro j hj
    have le := (Finset.mem_Icc.mp hj).2
    rw [term_correct,divisor_term (Finset.mem_Icc.mp hj).1 le]
    have first : j∈P ↔ j∣n := by simp [P,le,Nat.mem_divisors,hn.ne']
    have second : j∈M ↔ Even j ∧ j/2∣n := by
      constructor
      · intro h
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
        exact ⟨⟨d,by omega⟩,by simpa using Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1⟩
      · rintro ⟨⟨d,hd⟩,div⟩
        have eq : 2*d=j := by omega
        have eq' : j/2=d := by omega
        exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨eq' ▸ div,hn.ne'⟩,eq ▸ le⟩,eq⟩
    simp_rw [first,second]
  change ∑ j ∈ I, _ = _
  rw [Finset.sum_congr rfl weights,Finset.sum_sub_distrib,ind P pin,ind M minc]
  have card : M.card=N.card := Finset.card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq)
  have diff : P \ N=n.divisors.filter fun d => d≤L ∧ L<2*d := by
    ext d
    simp [P,N]
    omega
  have cc := Finset.card_sdiff_add_card_eq_card np
  rw [diff] at cc
  change (P.card:ℤ) - M.card = ((n.divisors.filter fun d => d≤L ∧ L<2*d).card : ℤ)
  rw [card]
  omega

/-- An unconditional factor criterion valid at every positive index. -/
theorem middle_pair (n : ℕ) (hn : 0<n) :
    Odd (parts n) ↔ ∃ a b : ℕ, n=a*b ∧ 0<a ∧ a≤b ∧ b≤2*a := by
  rw [parts_odd_iff hn,middle_divisor_count n hn]
  have scale (a b : ℕ) (eq : n=a*b) (ap : 0<a) :
      (a≤rowLen n ↔ a<2*b) ∧ (rowLen n<2*a ↔ b≤2*a) := by
    constructor
    · rw [rowLen_iff,eq,show 2*(a*b)=a*(2*b) by ring,Nat.mul_le_mul_left_iff ap]
      omega
    · rw [←not_le,rowLen_iff,eq,show 2*(a*b)=(2*a)*b by ring,Nat.mul_le_mul_left_iff (Nat.mul_pos (by decide) ap)]
      omega
  constructor
  · intro count
    have ne : 0 < (n.divisors.filter fun d => d≤rowLen n ∧ rowLen n<2*d).card := by omega
    obtain ⟨d,hd⟩ := Finset.card_pos.mp ne
    obtain ⟨hd,hl,hg⟩ := Finset.mem_filter.mp hd
    obtain ⟨b,eq⟩ := Nat.dvd_of_mem_divisors hd
    have dp := Nat.pos_of_mul_pos_right (eq ▸ hn : 0<d*b)
    have bp := Nat.pos_of_mul_pos_left (eq ▸ hn : 0<d*b)
    obtain ⟨x,y⟩ := scale d b eq dp
    by_cases order : d≤b
    · exact ⟨d,b,eq,dp,order,y.mp hg⟩
    · exact ⟨b,d,eq.trans (Nat.mul_comm _ _),bp,by omega,(x.mp hl).le⟩
  · rintro ⟨a,b,eq,ap,ord,ratio⟩
    obtain ⟨x,y⟩ := scale a b eq ap
    have mem : a ∈ n.divisors.filter fun d => d≤rowLen n ∧ rowLen n<2*d :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b,eq⟩,hn.ne'⟩,x.mpr (by omega),y.mpr ratio⟩
    have hc := Finset.card_pos.mpr ⟨a,mem⟩
    omega

end OMA.SRSChecks


namespace OMA.SRSPacked
open OMA.SRSChecks OMA.S_oeis_a395533
-- Return a length-count progression of set bits with the chosen stride.
def progression (step : Nat) : Nat → Nat → Nat
  | 0, count => if count=0 then 0 else 1
  | fuel+1, count =>
    if count≤1 then count else
      let k := count/2
      let m := progression step fuel k
      let t := m ||| (m <<< (step*k))
      if count%2=0 then t else t ||| (1 <<< (2*k*step))

def one (lo hi a : Nat) : Nat :=
  let b := max a ((lo+a-1)/a)
  let z := min (2*a) (hi/a)
  if z<b then 0 else (progression a 24 (z+1-b)) <<< (a*b-lo)

def combine (lo hi : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => one lo hi a
  | fuel+1, a, b =>
    if a=b then one lo hi a
    else
      let m := (a+b)/2
      combine lo hi fuel a m ||| combine lo hi fuel (m+1) b

def mask (lo hi : Nat) : Nat :=
  combine lo hi 20 ((lo/2).sqrt) hi.sqrt

def runMask (v : Nat) : Nat :=
  let r := v &&& (v >>> 1)
  let s := r &&& (r >>> 2)
  let t := s &&& (s >>> 4)
  t &&& (s >>> 8) &&& (v >>> 12)

private lemma progression_bit {step fuel count i : ℕ} (hc : count≤2^fuel) (hi : i<count) :
    (progression step fuel count).testBit (step*i) = true := by
  induction fuel generalizing count i with
  | zero =>
    have c : count=1 := by simp at hc; omega
    have j : i=0 := by omega
    simp [progression,c,j]
  | succ fuel ih =>
    rw [progression]
    by_cases base : count≤1
    · have c : count=1 := by omega
      have j : i=0 := by omega
      simp [c,j]
    rw [if_neg base]
    let k:=count/2
    have small : k≤2^fuel := by rw [pow_succ] at hc;dsimp [k];omega
    let m:=progression step fuel k
    let t:=m ||| (m <<< (step*k))
    change (if count%2=0 then t else t ||| (1 <<< (2*k*step))).testBit (step*i) = true
    by_cases mid : i<2*k
    · have good : t.testBit (step*i) = true := by
        by_cases lk : i<k
        · simp only [t,Nat.testBit_or,ih small lk,Bool.true_or,m]
        · have idx : i-k<k := by omega
          have le : step*k≤ step*i := Nat.mul_le_mul_left _ (by omega)
          have v := ih small idx
          simp only [t,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true le,Bool.true_and]
          rw [←Nat.mul_sub]
          simp [m,v]
      split <;> simp [good]
    · have last : i=2*k := by dsimp [k] at *;omega
      have parity : count%2≠0 := by dsimp [k] at *;omega
      rw [if_neg parity,Nat.testBit_or,Nat.testBit_shiftLeft,last]
      simp [Nat.mul_comm]

private lemma one_bit {lo hi a b : ℕ} (ha : 0<a) (hab : a≤b) (h2 : b≤2*a)
    (low : lo≤a*b) (high : a*b≤hi) (cap : a+1≤2^24) :
    (one lo hi a).testBit (a*b-lo) = true := by
  let left := max a ((lo+a-1)/a)
  let right := min (2*a) (hi/a)
  have lefta : a≤left := le_max_left _ _
  have leftb : left≤b := by
    apply max_le hab
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    rw [Nat.add_one_mul,Nat.mul_comm b a]; omega
  have rightb : b≤right := le_min h2 ((Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using high))
  have start : lo≤a*left := by
    have h := Nat.mod_add_div (lo+a-1) a
    have r := Nat.mod_lt (lo+a-1) ha
    have l : (lo+a-1)/a≤left := le_max_right _ _
    have t := Nat.mul_le_mul_left a l
    omega
  have le : a*left≤a*b := Nat.mul_le_mul_left _ leftb
  change (if right<left then 0 else (progression a 24 (right+1-left)) <<< (a*left-lo)).testBit (a*b-lo)=true
  rw [if_neg (by omega),Nat.testBit_shiftLeft]
  have m : a*b-lo-(a*left-lo)=a*(b-left) := by rw [Nat.mul_sub];omega
  rw [m]
  have bound : right≤2*a := min_le_left _ _
  simp [show a*left-lo≤a*b-lo by omega,progression_bit (by omega : right+1-left≤2^24) (by omega : b-left<right+1-left)]

private lemma combine_bit {lo hi a b d i fuel : ℕ} (ha : a≤d) (hb : d≤b)
    (width : b-a<2^fuel) (bit : (one lo hi d).testBit i=true) :
    (combine lo hi fuel a b).testBit i=true := by
  induction fuel generalizing a b with
  | zero =>
    have eq : a=d := by simp at width;omega
    simpa [combine,eq] using bit
  | succ fuel ih =>
    rw [combine]
    split
    · rename_i e
      have ed : a=d := by omega
      simpa [ed] using bit
    · rw [Nat.testBit_or]
      rw [pow_succ] at width
      by_cases mid : d≤(a+b)/2
      · simp [ih ha mid (by omega)]
      · simp [ih (by omega : (a+b)/2+1≤d) hb (by omega)]

theorem mask_contains {lo hi n : ℕ} (hn : 0<n) (low : lo≤n) (high : n≤hi)
    (cap : hi.sqrt<2^20) (odd : Odd (parts n)) :
    (mask lo hi).testBit (n-lo)=true := by
  obtain ⟨a,b,eq,ha,hab,hb⟩ := (middle_pair n hn).mp odd
  have amax : a≤hi.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hab).trans (eq ▸ high))
  have amin : (lo/2).sqrt≤a := by
    have q : lo/2≤a*a := by
      have h := Nat.mul_le_mul_left a hb
      rw [eq] at low
      nlinarith [Nat.div_mul_le_self lo 2]
    simpa using Nat.sqrt_le_sqrt q
  apply combine_bit amin amax (by omega : hi.sqrt-(lo/2).sqrt<2^20)
  rw [eq]
  exact one_bit ha hab hb (eq ▸ low) (eq ▸ high) (by omega)

theorem no_start_of_zero_mask {lo hi n : ℕ} (hlo : lo≤n) (hhi : n+12≤hi)
    (cap : hi.sqrt<2^20) (zero : runMask (mask lo hi)=0) : ¬ IsStart 13 n := by
  rintro ⟨hn,all,_,_⟩
  let bits:=mask lo hi
  have good (i : ℕ) (hi' : i<13) : bits.testBit (i+(n-lo))=true := by
    have v := mask_contains (lo:=lo) (hi:=hi) (n:=n+i) (by omega) (by omega) (by omega) cap (all i hi')
    rwa [show i+(n-lo)=n+i-lo by omega]
  have h : (runMask bits).testBit (n-lo)=true := by
    simp only [runMask,Nat.testBit_and,Nat.testBit_shiftRight,←Nat.add_assoc,Nat.reduceAdd]
    have h0 := good 0 (by decide)
    simp only [Nat.zero_add] at h0
    simp [good,h0]
  change runMask bits=0 at zero
  simp [zero] at h


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem early_mask : runMask (mask 1 1000012)=0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem late_mask : runMask (mask 5591658324 5591723871)=0 := by decide +kernel

theorem no_early_start {k : ℕ} (hk : k≤1000000) : ¬ IsStart 13 k := by
  by_cases h : 1≤k
  · exact no_start_of_zero_mask h (by omega) (Nat.sqrt_lt.mpr (by decide)) early_mask
  · exact fun hs => h hs.1

theorem no_late_start {k : ℕ} (low : 5591658324≤k) (high : k<5591723860) : ¬ IsStart 13 k :=
  no_start_of_zero_mask low (by omega) (Nat.sqrt_lt.mpr (by decide)) late_mask

end OMA.SRSPacked

namespace OMA.SRSPacked
open OMA.SRSChecks OMA.S_oeis_a395533

/-- This is the remaining finite computation for a kernel-only refutation. -/
theorem disproof_of_remaining
    (interior : ∀ k, 1000000 < k → k < 5591658324 → ¬ IsStart 13 k) :
    ¬ (∀ n : ℕ, 2 ≤ n → a n < a (n+1)) := by
  apply disproof_of_finite_scan
  intro k hk
  by_cases first : k≤1000000
  · exact no_early_start first
  by_cases mid : k<5591658324
  · exact interior k (by omega) mid
  by_cases last : k=5591723860
  · subst k
    intro h
    have o := start_14.2.1 13 (by decide)
    exact (Nat.not_odd_iff_even.mpr h.2.2.2) o
  exact no_late_start (by omega) (by omega)
end OMA.SRSPacked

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

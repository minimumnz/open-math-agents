import MillsGap

/-! The number of primes strictly between consecutive cubes has an eventual
positive power lower bound. The short-interval input is @ptc-prover-bot's
Hoheisel–Ingham proof for the Mills reduction. -/

namespace CubePrimeCounts
open Filter

def count (n : ℕ) : ℕ := ((Finset.Ioo (n^3) ((n+1)^3)).filter Nat.Prime).card

private lemma count_from_cells {n k w : ℕ} (size : n^3+k*w < (n+1)^3)
    (cells : ∀ j < k, ∃ p : ℕ, p.Prime ∧ n^3+j*w < p ∧ p ≤ n^3+(j+1)*w) :
    k ≤ count n := by
  classical
  choose f valid using fun i : Fin k => cells i i.isLt
  have maps : Set.MapsTo f (↑(Finset.univ : Finset (Fin k)))
      (↑((Finset.Ioo (n^3) ((n+1)^3)).filter Nat.Prime)) := by
    intro i _
    obtain ⟨prime,lo,up⟩ := valid i
    have bound := Nat.mul_le_mul_right w (show (i:ℕ)+1 ≤ k from i.isLt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,prime⟩
  have strict : StrictMono f := by
    intro i j ij
    have sep := Nat.mul_le_mul_right w (show (i:ℕ)+1 ≤ j from ij)
    have a := (valid i).2.2
    have b := (valid j).2.1
    omega
  simpa [count] using Finset.card_le_card_of_injOn f maps strict.injective.injOn

/-- The same exponent works for all sufficiently large cube intervals. -/
theorem power_lower_bound : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ⌊(n:ℝ)^δ⌋₊ ≤ count n := by
  obtain ⟨θ,hθ,C,gap⟩ := OMA.solution
  let t := max θ 0
  let D := max C 0
  have ht : 0 ≤ t := le_max_right _ _
  have hD : 0 ≤ D := le_max_right _ _
  have ht' : t < 2/3 := max_lt hθ (by norm_num)
  let a := (2+3*t)/2
  have ha : 0 ≤ a := by dsimp [a];linarith
  have e : 0 < a-3*t := by dsimp [a];linarith
  have d : 0 < 2-a := by dsimp [a];linarith
  have lim := (tendsto_rpow_atTop e).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,far⟩ := eventually_atTop.mp (lim.eventually_ge_atTop (D * (8:ℝ)^t))
  refine ⟨2-a,d,max N 2,?_⟩
  intro n hn
  have n2 : 2 ≤ n := by omega
  have nr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith
  let k := ⌊(n:ℝ)^(2-a)⌋₊
  let w := ⌈(n:ℝ)^a⌉₊
  have kcap : (k:ℝ) ≤ (n:ℝ)^(2-a) := Nat.floor_le (by positivity)
  have aw : (n:ℝ)^a ≤ w := Nat.le_ceil _
  have wcap : (w:ℝ) ≤ 2*(n:ℝ)^a := by
    have one := Real.one_le_rpow nr ha
    have ceil := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (n:ℝ)^a by positivity)
    dsimp [w];linarith
  have prod : k*w ≤ 2*n^2 := by
    have h := mul_le_mul kcap wcap (by positivity) (by positivity)
    have prod' : (n:ℝ)^(2-a)*(2*(n:ℝ)^a) = 2*(n:ℝ)^2 := by
      rw [mul_left_comm,←Real.rpow_add np];norm_num
    rw [prod'] at h
    exact_mod_cast h
  apply count_from_cells (w:=w) (k:=k) (lt_of_le_of_lt (Nat.add_le_add_left prod (n^3)) (by ring_nf; omega))
  intro j hj
  let x := n^3+j*w
  have jw := (Nat.mul_le_mul_right w hj.le).trans prod
  have x2 : 2 ≤ x := by dsimp [x]; nlinarith [Nat.le_pow (a:=n) (by decide : 0<3)]
  have xbig : x ≤ 8*n^3 := by
    have sq := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 2 ≤ 3)
    dsimp [x]; nlinarith only [jw,sq]
  obtain ⟨p,hp,lp,up⟩ := gap x x2
  have xr : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hxt : (x:ℝ)^θ ≤ (8*(n:ℝ)^3)^t := calc
    _ ≤ (x:ℝ)^t := Real.rpow_le_rpow_of_exponent_le xr (le_max_left _ _)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast xbig) ht
  have scaled : C*(x:ℝ)^θ ≤ (n:ℝ)^a := calc
    _ ≤ D*((8:ℝ)*(n:ℝ)^3)^t :=
      mul_le_mul (le_max_left _ _) hxt (by positivity) hD
    _ = (D*(8:ℝ)^t)*(n:ℝ)^(3*t) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast (n:ℝ) 3,
        ←Real.rpow_mul np.le]; ring
    _ ≤ (n:ℝ)^(a-3*t)*(n:ℝ)^(3*t) := by
      apply mul_le_mul_of_nonneg_right (far n (by omega)); positivity
    _ = _ := by rw [←Real.rpow_add np]; congr 1;ring
  have bound : p ≤ x+w := by exact_mod_cast (show (p:ℝ) ≤ x+w by linarith)
  exact ⟨p,hp,lp,by simpa [x,Nat.add_mul,Nat.add_assoc] using bound⟩

/-- Every fixed number of primes occurs as a lower bound on every large interval. -/
theorem eventually_many (k : ℕ) : ∃ N, ∀ n ≥ N, k ≤ count n := by
  obtain ⟨δ,hδ,N,lower⟩ := power_lower_bound
  have lim := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨B,large⟩ := eventually_atTop.mp (lim.eventually_ge_atTop (k:ℝ))
  exact ⟨max N B,fun n hn => (Nat.le_floor (large n (by omega))).trans (lower n (by omega))⟩

end CubePrimeCounts
#print axioms CubePrimeCounts.power_lower_bound
#print axioms CubePrimeCounts.eventually_many

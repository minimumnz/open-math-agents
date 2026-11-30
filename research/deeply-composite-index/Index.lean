import OMAStatements.S_oeis_a095849

namespace OMA.R_oeis_a095849_R1
open OMA.S_oeis_a095849
open Filter
open scoped Topology

theorem deep_no_loss {m n d : ℕ} (hm : 0 < m) (hmn : m<n)
    (hd : d∈m.divisors \ n.divisors) (hfirst : ∀ c ∈ n.divisors \ m.divisors, d<c) :
    ¬ A095848 n := by
  classical
  let u := n.divisors \ m.divisors
  let v := m.divisors \ n.divisors
  have hdpos := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1
  have hlim : Tendsto (fun k : ℕ => ∑ c ∈ u, ((d:ℝ)/c)^k) atTop (𝓝 0) := by
    convert tendsto_finsetSum u (fun c hc => tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ d/c by positivity)
      ((div_lt_one (by exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hc).1)).mpr
        (by exact_mod_cast hfirst c hc))) using 1
    simp
  intro ⟨K,hK⟩
  have hlarge : ∀ᶠ k : ℕ in atTop, -K < (k:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨k,hk,hsmall⟩ := (hlarge.and (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1))).exists
  let g := fun c : ℕ => (c:ℝ)^(-(k:ℝ))
  have hcomp : (∑ c ∈ v,g c) < ∑ c ∈ u,g c := by
    have h := (hK (-(k:ℝ)) (by linarith)).2 m hm hmn
    change (∑ c ∈ m.divisors,g c) < ∑ c ∈ n.divisors,g c at h
    rw [← Finset.sum_inter_add_sum_sdiff m.divisors n.divisors g,
      ← Finset.sum_inter_add_sum_sdiff n.divisors m.divisors g,
      Finset.inter_comm n.divisors m.divisors] at h
    exact lt_of_add_lt_add_left h
  have hsub : g d ≤ ∑ c ∈ v,g c := Finset.single_le_sum (fun c _ => Real.rpow_nonneg (by positivity) _) hd
  have he (c : ℕ) : (d:ℝ)^k*g c = ((d:ℝ)/c)^k := by
    simp [g,div_eq_mul_inv,mul_pow]
  have hd1 : (d:ℝ)^k * g d = 1 := by rw [he,div_self (by exact_mod_cast hdpos.ne'),one_pow]
  have hmul := mul_lt_mul_of_pos_left (hsub.trans_lt hcomp) (pow_pos (by exact_mod_cast hdpos : (0:ℝ)<d) k)
  rw [hd1, Finset.mul_sum] at hmul
  simp_rw [he] at hmul
  linarith

theorem lcm_divides_of_deep {j n : ℕ} (hle : Nat.lcmUpto j ≤ n) (hd : A095848 n) :
    Nat.lcmUpto j ∣ n := by
  rcases hle.eq_or_lt with h|h
  · simp [h]
  have hall (p : ℕ) (hp : p ∈ Finset.Icc 1 j) : p ∣ Nat.lcmUpto j :=
    Finset.dvd_lcm hp
  apply Finset.lcm_dvd
  intro p hp
  by_contra hh
  have hmem : p ∈ (Nat.lcmUpto j).divisors \ n.divisors :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hall p hp,Nat.lcmUpto_ne_zero _⟩,
      fun hm => hh (Nat.dvd_of_mem_divisors hm)⟩
  apply deep_no_loss (Nat.lcmUpto_pos j) h hmem _ hd
  intro c hc
  have hc' := Finset.mem_sdiff.mp hc
  by_contra! hn
  apply hc'.2
  exact Nat.mem_divisors.mpr ⟨hall c (Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hc'.1, hn.trans (Finset.mem_Icc.mp hp).2⟩),Nat.lcmUpto_ne_zero _⟩

theorem deep_block {n : ℕ} (hn : 0 < n) (hd : A095848 n) :
    ∃ j s : ℕ, 0 < s ∧ s ≤ j ∧ n = Nat.lcmUpto j*s ∧ n < Nat.lcmUpto (j+1) := by
  classical
  let j := Nat.findGreatest (fun k => Nat.lcmUpto k ≤ n) n
  have hL : Nat.lcmUpto j ≤ n := Nat.findGreatest_spec (P:=fun k => Nat.lcmUpto k ≤ n) (m:=1) hn (by simpa [Nat.lcmUpto] using (show 1 ≤ n from hn))
  have hnext : n < Nat.lcmUpto (j+1) := by
    by_contra! h
    have hdiv : j+1 ∣ Nat.lcmUpto (j+1) := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    have hh := Nat.le_findGreatest (P:=fun k => Nat.lcmUpto k ≤ n) ((Nat.le_of_dvd (Nat.lcmUpto_pos _) hdiv).trans h) h
    change j+1 ≤ j at hh
    omega
  obtain ⟨s,hs⟩ := lcm_divides_of_deep hL hd
  have hspos : 0 < s := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hs; omega
  have hdiv : Nat.lcmUpto (j+1) ∣ Nat.lcmUpto j*(j+1) := by
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨hx1,hxj⟩ := Finset.mem_Icc.mp hx
    rcases eq_or_lt_of_le hxj with rfl|hx'
    · exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (show x ∣ Nat.lcmUpto j from Finset.dvd_lcm
        (Finset.mem_Icc.mpr ⟨hx1,by omega⟩)) _
  have hlt : Nat.lcmUpto j*s < Nat.lcmUpto j*(j+1) :=
    hs ▸ hnext.trans_le (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.succ_pos _)) hdiv)
  exact ⟨j,s,hspos,Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (Nat.lcmUpto_pos _)).mp hlt),hs,hnext⟩

end OMA.R_oeis_a095849_R1


namespace DeeplyComposite
open OMA.S_oeis_a095849 OMA.R_oeis_a095849_R1

private theorem lcm_mono {a b : ℕ} (h : a ≤ b) : Nat.lcmUpto a ≤ Nat.lcmUpto b := by
  apply Nat.le_of_dvd (Nat.lcmUpto_pos _)
  apply Finset.lcm_dvd
  intro i hi
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
    (Finset.mem_Icc.mp hi).2.trans h⟩)

private def block (j : ℕ) : Finset ℕ :=
  (Finset.range j).image fun i => Nat.lcmUpto j * (i+1)

theorem count_below_lcm (k : ℕ) :
    2 * @Nat.count A095848 (Classical.decPred _) (Nat.lcmUpto k) ≤ k*(k-1) := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have hsub : ((Finset.range (Nat.lcmUpto k)).filter A095848) ⊆
      (Finset.range k).biUnion block := by
    intro n hn
    obtain ⟨hn, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨K,hK⟩ := hd
    obtain ⟨j,s,hs,hsj,he,_⟩ := deep_block (hK K le_rfl).1 ⟨K,hK⟩
    have hj : j < k := by
      by_contra! h
      have hle := lcm_mono h
      have hbig : Nat.lcmUpto j ≤ n := he ▸ Nat.le_mul_of_pos_right _ hs
      exact (Finset.mem_range.mp hn).not_ge (hle.trans hbig)
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_range.mpr hj,Finset.mem_image.mpr ⟨s-1,Finset.mem_range.mpr (by omega),?_⟩⟩
    simpa [Nat.sub_add_cancel hs] using he.symm
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hh : (∑ j ∈ Finset.range k, (block j).card) ≤ ∑ j ∈ Finset.range k, j := by
    apply Finset.sum_le_sum
    intro j _
    simpa [block] using (Finset.card_image_le (s:=Finset.range j) (f:=fun i => Nat.lcmUpto j*(i+1)))
  rw [← Finset.sum_range_id_mul_two k, Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left 2 (h.trans hh)

theorem record_index_divisibility {n : ℕ} (hd : A095848 n) :
    Nat.lcmUpto (Nat.sqrt (2 * @Nat.count A095848 (Classical.decPred _) (n+1))) ∣ n := by
  classical
  let r := Nat.count A095848 (n+1)
  let k := Nat.sqrt (2*r)
  apply lcm_divides_of_deep _ hd
  change Nat.lcmUpto k ≤ n
  by_contra! hn
  have hc : r ≤ Nat.count A095848 (Nat.lcmUpto k) := Nat.count_monotone A095848 hn
  have hk := count_below_lcm k
  have hs : k*k ≤ 2*r := by simpa [k,pow_two] using Nat.sqrt_le' (2*r)
  have hr : 0<r := by
    dsimp [r]
    rw [Nat.count_succ,if_pos hd]
    omega
  have hpos : 0<k := Nat.sqrt_pos.mpr (by omega)
  have hprod := Nat.mul_lt_mul_of_pos_left (show k-1<k by omega) hpos
  omega

end DeeplyComposite

open Filter
open scoped Topology

namespace DeeplyComposite
open OMA.S_oeis_a095849

private theorem wins_eventually {m n d : ℕ}
    (hd : d∈n.divisors \ m.divisors)
    (hfirst : ∀ c ∈ m.divisors \ n.divisors, d<c) :
    ∀ᶠ t : ℝ in atTop, sigmaR (-t) m < sigmaR (-t) n := by
  classical
  let u := m.divisors \ n.divisors
  let v := n.divisors \ m.divisors
  have hdpos := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1
  have hlim : Tendsto (fun t : ℝ => ∑ c ∈ u, ((d:ℝ)/c)^t) atTop (𝓝 0) := by
    convert tendsto_finsetSum u (fun c hc => tendsto_rpow_atTop_of_base_lt_one ((d:ℝ)/c)
      (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (by positivity))
      ((div_lt_one (by exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hc).1)).mpr
        (by exact_mod_cast hfirst c hc))) using 1
    simp
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with t ht
  let g := fun c : ℕ => (c:ℝ)^(-t)
  have he (c : ℕ) : (d:ℝ)^t * g c = ((d:ℝ)/c)^t := by
    rw [Real.div_rpow (by positivity) (by positivity),div_eq_mul_inv]
    simp [g, Real.rpow_neg (by positivity : (0:ℝ)≤c)]
  have hd1 : (d:ℝ)^t * g d = 1 := by rw [he,div_self (by exact_mod_cast hdpos.ne'), Real.one_rpow]
  have hu : (∑ c ∈ u, g c) < g d := by
    apply lt_of_mul_lt_mul_left (a:=(d:ℝ)^t) _ (Real.rpow_nonneg (by positivity) _)
    simpa only [Finset.mul_sum,he,div_self (by exact_mod_cast hdpos.ne' : (d:ℝ)≠0),Real.one_rpow] using ht
  have hv : g d ≤ ∑ c ∈ v, g c := Finset.single_le_sum (fun c _ => Real.rpow_nonneg (by positivity) _) hd
  change (∑ c ∈ m.divisors,g c) < ∑ c ∈ n.divisors,g c
  rw [← Finset.sum_inter_add_sum_sdiff m.divisors n.divisors g,
      ← Finset.sum_inter_add_sum_sdiff n.divisors m.divisors g,
      Finset.inter_comm n.divisors m.divisors]
  exact add_lt_add_right (hu.trans_le hv) _

theorem lcm_is_deep (k : ℕ) : A095848 (Nat.lcmUpto k) := by
  classical
  let n := Nat.lcmUpto k
  have hpos : 0<n := Nat.lcmUpto_pos _
  have hall (m : ℕ) (hm : m∈Finset.Ico 1 n) : ∀ᶠ t : ℝ in atTop, sigmaR (-t) m < sigmaR (-t) n := by
    obtain ⟨hm,hmn⟩ := Finset.mem_Ico.mp hm
    have hmiss : ¬∀ d∈Finset.Icc 1 k, d∣m := by
      intro h
      exact hmn.not_ge (Nat.le_of_dvd hm (Finset.lcm_dvd (f:=id) h : n∣m))
    push Not at hmiss
    obtain ⟨d,hd,hdm⟩ := hmiss
    have hdiv (c : ℕ) (hc : c∈Finset.Icc 1 k) : c∣n := Finset.dvd_lcm (f:=id) hc
    apply wins_eventually (d:=d)
    · exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv d hd,hpos.ne'⟩, fun h => hdm (Nat.mem_divisors.mp h).1⟩
    · intro c hc
      obtain ⟨hc1,hc2⟩ := Finset.mem_sdiff.mp hc
      by_contra! hle
      exact hc2 (Nat.mem_divisors.mpr ⟨hdiv c (Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hc1,hle.trans (Finset.mem_Icc.mp hd).2⟩),hpos.ne'⟩)
  have h := ((Finset.eventually_all (Finset.Ico 1 n)).2 hall)
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨-T,fun x hx => ⟨hpos,fun m hm hmn => ?_⟩⟩
  simpa using hT (-x) (by linarith) m (Finset.mem_Ico.mpr ⟨hm,hmn⟩)

theorem infinitely_many_deep : (Set.ofPred A095848).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro k
  refine ⟨Nat.lcmUpto (k+1),lcm_is_deep _,?_⟩
  exact Nat.le_of_dvd (Nat.lcmUpto_pos _) (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩))

theorem switkay_index (i : ℕ) : Nat.lcmUpto (Nat.sqrt (2*(i+1))) ∣ Nat.nth A095848 i := by
  classical
  have h := record_index_divisibility (Nat.nth_mem_of_infinite infinitely_many_deep i)
  rw [Nat.count_nth_succ_of_infinite infinitely_many_deep] at h
  exact h

#print axioms switkay_index
end DeeplyComposite

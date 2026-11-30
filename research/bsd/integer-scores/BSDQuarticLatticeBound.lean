import BSDQuarticCoefficients

/-! An integer upper bound for all negative coefficients in an annulus, obtained by
counting lattice points one vertical line at a time. -/
namespace BSDQuarticLatticeBound
open BSDQuarticCoefficients BSDCentralCertificate Finset

private theorem abs_sum {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i∈s, f i).natAbs ≤ ∑ i∈s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

private theorem character (p n : ℕ) : (primeCharacter p n).natAbs≤1 := by
  unfold primeCharacter; split_ifs <;> decide

private theorem loss_fiber (n : ℕ) :
    (-(coeff n)).toNat ≤ ∑ v∈OMACM2.cm2Ib_fiber n, v.1.natAbs := by
  have ht : (coeff n).natAbs≤(gaussianCoeff n).natAbs := by
    unfold coeff
    dsimp only
    split_ifs <;> try exact Nat.zero_le _
    simp only [Int.natAbs_mul,BSDFastGaussianTrace.trace_eq]
    have hc p := character p n
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hc 3) (hc 7)) (hc 17)) (hc 41)
    simpa only [one_mul] using Nat.mul_le_mul_right (gaussianCoeff n).natAbs hh
  have hneg : (-(coeff n)).toNat≤(coeff n).natAbs := by omega
  rw [gaussianCoeff_eq] at ht
  exact hneg.trans (ht.trans (abs_sum _ _))

private def rad (s b : ℕ) := (s+b).sqrt
private def xs (s b : ℕ) := (Icc (-(rad s b:ℤ)) (rad s b:ℤ)).filter (fun x ↦ x%4=1)
private def hi (s b : ℕ) (x : ℤ) := ((s+b)-x.natAbs^2).sqrt/2
private def lo (s : ℕ) (x : ℤ) := ((s-1)-x.natAbs^2).sqrt/2
private def ys (s b : ℕ) (x : ℤ) : Finset ℤ :=
  ((Icc (lo s x:ℤ) (hi s b x:ℤ)) ∪ (Icc (-(hi s b x:ℤ)) (-(lo s x:ℤ)))).image (fun z ↦ 2*z)

private def box (s b : ℕ) := (xs s b).biUnion (fun x ↦ ({x}:Finset ℤ) ×ˢ ys s b x)

private theorem inside {s b i : ℕ} (h : i<b) {v : ℤ × ℤ}
    (hv : v∈OMACM2.cm2Ib_fiber (s+i)) : v∈box s b := by
  rcases v with ⟨x,y⟩
  rw [OMACM2.cm2Ib_mem_fiber] at hv
  rcases hv with ⟨hxy,hx,hy⟩
  have hn : x.natAbs^2+y.natAbs^2=s+i := by exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2=↑(s+i) by simpa using hxy)
  have hx' : x.natAbs≤rad s b := Nat.le_sqrt'.mpr (by omega)
  have hy' : y.natAbs≤((s+b)-x.natAbs^2).sqrt := Nat.le_sqrt'.mpr (by omega)
  have hlow : ((s-1)-x.natAbs^2).sqrt≤y.natAbs := by
    apply le_trans (Nat.sqrt_le_sqrt (show (s-1)-x.natAbs^2≤y.natAbs^2 by omega))
    simp
  apply mem_biUnion.mpr
  refine ⟨x,mem_filter.mpr ⟨mem_Icc.mpr (by omega),hx⟩,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
  apply mem_image.mpr
  refine ⟨y/2,?_,by omega⟩
  simp only [mem_union,mem_Icc]
  unfold lo hi
  omega

/-- Each vertical line contributes at most twice its interval length. -/
noncomputable def cap (s b : ℕ) : ℕ :=
  ∑ x∈xs s b, x.natAbs*(2*(hi s b x+1-lo s x))

private theorem box_sum (s b : ℕ) :
    ∑ v∈box s b, v.1.natAbs ≤ cap s b := by
  have hd : ∀ x∈xs s b, ∀ y∈xs s b, x≠y →
      Disjoint (({x}:Finset ℤ) ×ˢ ys s b x) (({y}:Finset ℤ) ×ˢ ys s b y) := by
    intro x _ y _ h
    apply disjoint_left.mpr
    intro z hx hy
    apply h
    simpa using (mem_singleton.mp (mem_product.mp hx).1).symm.trans (mem_singleton.mp (mem_product.mp hy).1)
  unfold box cap
  rw [sum_biUnion (fun x hx y hy h ↦ hd x hx y hy h)]
  apply sum_le_sum
  intro x hx
  rw [sum_product]
  simp only [sum_singleton,sum_const,smul_eq_mul]
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul_left
  unfold ys
  apply card_image_le.trans
  apply (card_union_le ..).trans
  simp only [Int.card_Icc]
  omega

theorem mass_le (s b : ℕ) : mass s b≤cap s b := by
  let f := fun i : ℕ ↦ OMACM2.cm2Ib_fiber (s+i)
  have hd : ∀ i∈range b, ∀ j∈range b, i≠j → Disjoint (f i) (f j) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro v hi hj
    have h1 := (OMACM2.cm2Ib_mem_fiber.mp hi).1
    have h2 := (OMACM2.cm2Ib_mem_fiber.mp hj).1
    omega
  calc
    _ ≤ ∑ i∈range b, ∑ v∈f i, v.1.natAbs := sum_le_sum fun i _ ↦ loss_fiber (s+i)
    _ = ∑ v∈(range b).biUnion f, v.1.natAbs := (sum_biUnion (fun i hi j hj h ↦ hd i hi j hj h)).symm
    _ ≤ ∑ v∈box s b, v.1.natAbs := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro v hv
        obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
        exact inside (mem_range.mp hi) hv
      · intros; omega
    _ ≤ _ := box_sum s b

end BSDQuarticLatticeBound

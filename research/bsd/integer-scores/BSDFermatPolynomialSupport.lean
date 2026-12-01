import BSDFermatStableSieve

/-! The rank-two polynomial construction with a fixed set of cube-root primes
reduces to finitely many square classes of a squarefree degree-nine polynomial. -/
namespace BSDFermatPolynomialSupport
open BSDFermatPolynomialTwists
open Polynomial

private theorem three : ∀ w : ZMod 3, ((12*w-1)^3+243*w^3)^3-2*243^3*w^9≠0 := by decide

private theorem residue {v : ℕ} {p : ℕ} (hp : p.Prime) (h : (p:ℤ) ∣ F (v:ℤ)) :
    ¬ p ∣ v ∧ p ≠ 3 := by
  let : Fact p.Prime := ⟨hp⟩
  have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  unfold F s at hf
  push_cast at hf
  constructor
  · intro hv
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hv
    simp [z] at hf
  · rintro rfl
    exact three _ hf

/-- If every prime dividing the twist that admits a cube root of 2 divides B,
the squarefree part of the polynomial cofactor divides 2B. -/
theorem cofactor_support {v d m B : ℕ} (hv : 0 < v)
    (eqn : D (v:ℤ) = (m:ℤ)^2*d)
    (support : ∀ p : ℕ, p.Prime → p ∣ d → (∃ r : ZMod p, r^3=2) → p ∣ B) :
    ∃ e y : ℕ, Squarefree e ∧ e ∣ 2*B ∧ F (v:ℤ) = (y:ℤ)^2*e := by
  have hF := F_pos (show 0 < (v:ℤ) by exact_mod_cast hv)
  let f := (F (v:ℤ)).toNat
  have hf : (f:ℤ) = F (v:ℤ) := Int.toNat_of_nonneg hF.le
  have fp : 0 < f := by omega
  obtain ⟨e,y,hy,se⟩ := Nat.sq_mul_squarefree f
  have form : 2*v*(y^2*e) = m^2*d := by
    rw [hy]
    exact_mod_cast (show (2:ℤ)*v*(f:ℤ) = (m:ℤ)^2*d by rw [hf]; exact eqn)
  have yn : y≠0 := by rintro rfl; simp_all
  have rhs : m^2*d ≠ 0 := by rw [←form,hy]; positivity
  have mn : m≠0 := fun h ↦ rhs (by simp [h])
  have dn : d≠0 := fun h ↦ rhs (by simp [h])
  have divides (p : ℕ) (hp : p.Prime) (de : p ∣ e) : p ∣ 2*B := by
    by_cases two : p = 2
    · exact two ▸ dvd_mul_right 2 B
    let : Fact p.Prime := ⟨hp⟩
    have df : p ∣ f := hy ▸ de.trans (dvd_mul_left e (y^2))
    have dz : (p:ℤ) ∣ F (v:ℤ) := hf ▸ (Int.natCast_dvd_natCast.mpr df)
    obtain ⟨nv,h3⟩ := residue hp dz
    have n2 : ¬p ∣ 2 := fun h ↦ two ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    have dd : p ∣ d := by
      by_contra h
      have vals := congrArg (fun n : ℕ ↦ n.factorization p) form
      simp only [Nat.factorization_mul (by positivity : 2*v ≠ 0) (mul_ne_zero (pow_ne_zero 2 yn) se.ne_zero),
        Nat.factorization_mul (by decide : 2 ≠ 0) hv.ne', Nat.factorization_mul (pow_ne_zero _ yn) se.ne_zero,
        Nat.factorization_mul (pow_ne_zero _ mn) dn, Nat.factorization_pow, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd nv,
        Nat.factorization_eq_zero_of_not_dvd n2, Nat.factorization_eq_zero_of_not_dvd h,
        Nat.factorization_eq_one_of_squarefree se hp de] at vals
      omega
    obtain ⟨r,_,hr,_⟩ := cofactor_residues (v:=(v:ℤ)) (q:=p) h3
      (fun h ↦ nv (Int.natCast_dvd_natCast.mp h)) dz
    exact (support p hp dd ⟨r,hr⟩).trans (dvd_mul_left B 2)
  refine ⟨e,y,se,?_,?_⟩
  · rw [←Nat.prod_primeFactors_of_squarefree se]
    exact Finset.prod_primes_dvd _ (fun _ h ↦ (Nat.mem_primeFactors.mp h).1.prime)
      (fun p h ↦ divides p (Nat.mem_primeFactors.mp h).1 (Nat.mem_primeFactors.mp h).2.1)
  · rw [← hf,←hy]; push_cast; rfl

/-- For the four-row family the squarefree part lies among the divisors of 21138218. -/
theorem four_row_support {v c m : ℕ} (hv : 0 < v) (hc : Squarefree c)
    (good : ∀ p ∈ c.primeFactors, BSDFermatCongruentProducts.GoodPrime p)
    (eqn : D (v:ℤ) = (m:ℤ)^2*((c*10569109:ℕ):ℤ)) :
    ∃ e y : ℕ, Squarefree e ∧ e ∣ 21138218 ∧ F (v:ℤ) = (y:ℤ)^2*e := by
  apply cofactor_support (B:=10569109) hv eqn
  intro p hp hd root
  rcases hp.dvd_mul.mp hd with h | h
  · obtain ⟨r,hr⟩ := root
    exact ((good p (Nat.mem_primeFactors.mpr ⟨hp,h,hc.ne_zero⟩)).2 r hr).elim
  · exact h

private theorem strip {p a n : ℕ} (hp : p.Prime) (hd : a ∣ p*n) :
    (∃ b, a=p*b ∧ b ∣ n) ∨ a ∣ n := by
  by_cases h : p ∣ a
  · obtain ⟨b,rfl⟩ := h
    exact Or.inl ⟨b,rfl,Nat.dvd_of_mul_dvd_mul_left hp.pos hd⟩
  · exact Or.inr ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

private theorem list {e : ℕ} (he : e ∣ 21138218) :
    e=1 ∨ e=2 ∨ e=31 ∨ e=62 ∨ e=340939 ∨ e=681878 ∨ e=10569109 ∨ e=21138218 := by
  change e ∣ 2*(31*340939) at he
  have last {a : ℕ} (h : a ∣ 340939) : a=1 ∨ a=340939 :=
    (Nat.dvd_prime (by norm_num)).mp h
  rcases strip (by decide : Nat.Prime 2) he with ⟨a,rfl,ha⟩ | ha
  all_goals rcases strip (by decide : Nat.Prime 31) ha with ⟨b,rfl,hb⟩ | hb
  all_goals rcases last hb with rfl | rfl <;> decide

/-- The polynomial family with the two certified independent descent classes and the
fixed four-row family are disjoint. The congruences used in the independence proof
already exclude each possible square class of the cofactor. -/
theorem disjoint {v c m : ℕ} (hv : 0 < v) (h7 : v ≡ 1 [MOD 7]) (h13 : v ≡ 1 [MOD 13])
    (hc : Squarefree c) (good : ∀ p ∈ c.primeFactors, BSDFermatCongruentProducts.GoodPrime p) :
    D (v:ℤ) ≠ (m:ℤ)^2*((c*10569109:ℕ):ℤ) := by
  intro eq
  obtain ⟨e,y,_,he,form⟩ := four_row_support hv hc good eq
  have transfer (q : ℕ) : F (v:ZMod q)=(y:ZMod q)^2*(e:ZMod q) := by
    have h := congrArg (fun z : ℤ ↦ (z:ZMod q)) form
    unfold F s at h ⊢
    push_cast at h
    linear_combination h
  have z7 : (v:ZMod 7)=1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr h7
  have z13 : (v:ZMod 13)=1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr h13
  have a3 : ∃ w : ZMod 3, w^2*(e:ZMod 3)=2 := ⟨y, (transfer 3).symm.trans
    ((by decide : ∀ z : ZMod 3, F z=2) _)⟩
  have a7 : ∃ w : ZMod 7, w^2*(e:ZMod 7)=1 := ⟨y, (transfer 7).symm.trans (by rw [z7]; decide)⟩
  have a13 : ∃ w : ZMod 13, w^2*(e:ZMod 13)=12 := ⟨y, (transfer 13).symm.trans (by rw [z13]; decide)⟩
  rcases list he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact (by decide : ¬ _) a3 | exact (by decide : ¬ _) a7 | exact (by decide : ¬ _) a13

/-- The polynomial cofactor has degree nine and has no repeated complex root. -/
theorem simple_degree_nine :
    (F (X : ℂ[X])).natDegree=9 ∧
    ∀ z : ℂ, F z=0 → (derivative (F (X:ℂ[X]))).eval z ≠ 0 := by
  constructor
  · unfold F s
    ring_nf
    compute_degree!
    norm_num [coeff_one]
  intro z hz hder
  let A := (s z)^3+243*z^3
  have hbez : z*(derivative (F (X:ℂ[X]))).eval z-9*F z = 9*A^2*(s z)^2 := by
    simp [F,s,A,derivative_sub,derivative_pow,derivative_mul,eval_sub]
    ring
  rw [hz,hder] at hbez
  have hzero : A=0 ∨ s z=0 := by
    have h : 9*A^2*(s z)^2=0 := by simpa using hbez.symm
    simpa using h
  rcases hzero with ha | hs
  · change A^3-2*243^3*z^9=0 at hz
    rw [ha] at hz
    have zz : z=0 := by simpa using hz
    simp [A,s,zz] at ha
  · unfold F at hz
    rw [hs] at hz
    have h : z^9=0 := by linear_combination -hz/(243^3)
    have zz : z=0 := by simpa using h
    simp [s,zz] at hs

end BSDFermatPolynomialSupport

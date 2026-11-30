import BSDManinParityData

/-! Antisymmetric periods at arbitrary primitive rational cusps. -/

namespace BSDAntisymmetricPeriods
open BSDManinTwists

private theorem ref_index (c d : ℤ) : refl (index c d) = index c (-d) := by
  have H : ∀ i j : Fin 32, refl (index i.val j.val) = index i.val (-(j.val:ℤ)) := by decide +kernel
  let r (n : ℤ) : Fin 32 := ⟨(n%32).toNat,by omega⟩
  have er (n : ℤ) : ((r n).val:ℤ)=n%32 := Int.toNat_of_nonneg (by omega)
  have hh := H (r c) (r d)
  simp only [er,period32] at hh
  rw [hh,← period32 (c%32) (-(d%32)),← period32 c (-d)]
  simp only [Int.emod_emod]; congr 1; omega

private theorem initial (a : ℤ) (ha : a=1 ∨ a = -1) : potential a 0=⟨0,0,0⟩ := by
  rcases ha with rfl|rfl <;> decide +kernel

private theorem oddPotential (a c : ℤ) (hc : c%8=3 ∨ c%8=5) :
    potential a c=⟨1,1,0⟩ := by
  have H : ∀ (i : Fin 8) (j : Fin 32), j.val%8=3 ∨ j.val%8=5 →
      potential i.val j.val=⟨1,1,0⟩ := by decide +kernel
  let i : Fin 8 := ⟨(a%8).toNat,by omega⟩
  let j : Fin 32 := ⟨(c%32).toNat,by omega⟩
  have hi : (i.val:ℤ)=a%8 := Int.toNat_of_nonneg (by omega)
  have hj : (j.val:ℤ)=c%32 := Int.toNat_of_nonneg (by omega)
  have h8 : j.val%8=3 ∨ j.val%8=5 := by omega
  simpa only [hi,hj,potential,Int.emod_emod] using H i j h8

/-- The algebraic data of integrating a weight-two cusp form on oriented Farey edges.
The cusp pair (a,c) denotes a/c including infinity. -/
structure Periods where
  F : Row → ℂ
  reversal : ∀ i, F i+F (S i)=0
  triangle : ∀ i, F i+F (U i)+F (U (U i))=0
  cusp : ℤ → ℤ → ℂ
  sign : ∀ a c, cusp (-a) (-c)=cusp a c
  adjacent : ∀ a b c d : ℤ, a*d-b*c=1 → cusp b d-cusp a c=F (index c d)

noncomputable def period (P : Periods) := value ⟨1,1,0⟩ P.F
private def centered (P : Periods) (a c : ℤ) := P.cusp a c-P.cusp (-a) c-value (potential a c) P.F

private theorem step (P : Periods) {a b c d : ℤ} (h : a*d-b*c=1) :
    ∃ m : ℤ, centered P b d-centered P a c=(2*m:ℤ)*period P := by
  have h1 := P.adjacent a b c d h
  have h2 := P.adjacent (-a) b c (-d) (by linear_combination h)
  have he := reflect_edge P.F P.reversal P.triangle (index c d)
  rw [ref_index] at he
  rw [show P.cusp b (-d)=P.cusp (-b) d by simpa using (P.sign (-b) d)] at h2
  let e := edgeWeight (index c d)
  let u := potential a c
  let v := potential b d
  obtain ⟨hxy,hz,hm⟩ := good_edge a b c d h
  change e.x+u.x-v.x=e.y+u.y-v.y at hxy
  change e.z+u.z=v.z at hz
  change (e.x+u.x-v.x)%2=0 at hm
  let m := (e.x+u.x-v.x)/2
  have hx : e.x+u.x-v.x=2*m := by dsimp [m]; omega
  have hy : e.y+u.y-v.y=2*m := hxy ▸ hx
  have hv : value e P.F + value u P.F-value v P.F = ((2*m:ℤ):ℂ)*period P := by
    have hxc : ((e.x:ℂ)+u.x-v.x)=(2:ℂ)*m := by exact_mod_cast hx
    have hyc : ((e.y:ℂ)+u.y-v.y)=(2:ℂ)*m := by exact_mod_cast hy
    have hzc : ((e.z:ℂ)+u.z)=v.z := by exact_mod_cast hz
    unfold value period; push_cast
    dsimp only [value]
    linear_combination (P.F 34-P.F 46)*hxc+(P.F 38-P.F 42)*hyc+(P.F 36-P.F 44)*hzc
  refine ⟨m,?_⟩
  change _ = _ * _ at hv
  unfold centered; change _=value e P.F at he
  change P.cusp b d-P.cusp (-b) d-value v P.F -
        (P.cusp a c-P.cusp (-a) c-value u P.F)=_
  linear_combination h1-h2+he+hv

private theorem centered_multiple (P : Periods) (a : ℤ) (n : ℕ) (h : IsCoprime a (n:ℤ)) :
    ∃ m : ℤ, centered P a n=((2*m:ℤ):ℂ)*period P := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases n with _|n
    · refine ⟨0,?_⟩
      have hsign := P.sign a 0
      simp only [neg_zero] at hsign
      have ha := Int.isUnit_iff.mp (isCoprime_zero_right.mp h)
      simp [centered,hsign,initial a ha,value]
    · obtain ⟨x,y,hxy⟩ := h
      let d := (-x)%((n+1:ℕ):ℤ)
      let q := (-x)/((n+1:ℕ):ℤ)
      let b := y-a*q
      have hn : 0<((n+1:ℕ):ℤ) := by positivity
      have hd0 : 0≤d := Int.emod_nonneg _ hn.ne'
      have hdn : d<((n+1:ℕ):ℤ) := Int.emod_lt_of_pos _ hn
      have hd : d + (n+1:ℕ)*q = -x := Int.emod_add_mul_ediv _ _
      have det : b*(n+1:ℕ)-a*d=1 := by dsimp only [b]; linear_combination hxy - a*hd
      have hd' : (d.toNat:ℤ)=d := Int.toNat_of_nonneg hd0
      have hc : IsCoprime b (d.toNat:ℤ) := ⟨(n+1:ℕ),-a,by rw [hd']; linear_combination det⟩
      obtain ⟨k,hk⟩ := ih d.toNat (by omega) b hc
      rw [hd'] at hk
      obtain ⟨m,hm⟩ := step P det
      exact ⟨k+m,by push_cast at hk hm ⊢; linear_combination hk+hm⟩

/-- All primitive numerators at an odd denominator congruent to 3 or 5 modulo 8
give an odd integral multiple of the same antisymmetric period. -/
theorem odd_difference (P : Periods) (a : ℤ) (n : ℕ) (h : IsCoprime a (n:ℤ))
    (hn : n%8=3 ∨ n%8=5) :
    ∃ m : ℤ, P.cusp a n-P.cusp (-a) n=((2*m+1:ℤ):ℂ)*period P := by
  obtain ⟨m,hm⟩ := centered_multiple P a n h
  have hn' : (n:ℤ)%8=3 ∨ (n:ℤ)%8=5 := by exact_mod_cast hn
  unfold centered at hm; rw [oddPotential _ _ hn'] at hm
  change _ - period P = _ at hm
  exact ⟨m,by push_cast at hm ⊢; linear_combination hm⟩

/-- The unnormalized twist sum after pairing a with -a. -/
noncomputable def halfSum (P : Periods) (p : ℕ) :=
  ∑ i : Fin (p/2), (jacobiSym (↑(i.val+1):ℤ) p : ℂ)*
    (P.cusp (i.val+1) p - P.cusp (-(i.val+1:ℤ)) p)

theorem odd_halfSum (P : Periods) {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    ∃ m : ℤ, halfSum P p=((2*m+1:ℤ):ℂ)*period P := by
  have H (i : Fin (p/2)) : ∃ k : ℤ,
      (jacobiSym (↑(i.val+1):ℤ) p : ℂ)*(P.cusp (i.val+1) p-P.cusp (-(i.val+1:ℤ)) p)=
        ((2*k+1:ℤ):ℂ)*period P := by
    have hi := i.isLt
    have hc : (i.val+1).Coprime p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hci : IsCoprime (↑(i.val+1):ℤ) (p:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
    obtain ⟨k,hk⟩ := odd_difference P (↑(i.val+1)) p hci (Or.inl hr)
    push_cast at hk ⊢
    rw [hk]
    rcases jacobiSym.eq_one_or_neg_one (a:=((i.val:ℤ)+1)) (b:=p) (by exact_mod_cast hc.gcd_eq_one) with h|h
    · exact ⟨k,by rw [h]; push_cast; ring⟩
    · exact ⟨-k-1,by rw [h]; push_cast; ring⟩
  choose k hk using H
  unfold halfSum; simp_rw [hk]; rw [← Finset.sum_mul]
  refine ⟨(∑ i, k i)+(p/2:ℕ)/2,?_⟩
  congr 1
  have hp' : (p/2:ℕ) = 2*(p/4)+1 := by omega
  have eqn : (∑ i : Fin (p/2), (2*k i+1)) = 2*((∑ i, k i)+(p/4:ℕ))+1 := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp; omega
  have hk' : ((p/2:ℕ):ℤ)/2=(p/4:ℕ) := by omega
  rw [hk']; exact_mod_cast eqn

/-- One reference nonvanishing at the negative fundamental discriminant -3
suffices for the entire prime family. -/
theorem halfSum_ne_zero (P : Periods) (h3 : halfSum P 3≠0) {p : ℕ}
    (hp : p.Prime) (hr : p%8=3) : halfSum P p≠0 := by
  obtain ⟨k,hk⟩ := odd_halfSum P (p:=3) (by decide) (by decide)
  have hB : period P≠0 := fun h ↦ h3 (by rw [hk,h,mul_zero])
  obtain ⟨m,hm⟩ := odd_halfSum P hp hr
  rw [hm]; exact mul_ne_zero (by exact_mod_cast (by omega : 2*m+1≠0)) hB

noncomputable def signedSum (P : Periods) (p : ℕ) :=
  ∑ a ∈ Finset.range p, (jacobiSym (a:ℤ) p : ℂ)*P.cusp a p

private theorem split_pairs (p : ℕ) (hp : p%2=1) (f : ℕ → ℂ) :
    (∑ a ∈ Finset.range p, f a)=f 0 +
      ∑ i ∈ Finset.range (p/2), (f (i+1)+f (p-(i+1))) := by
  let k := p/2
  have he : p=(k+k)+1 := by dsimp [k]; omega
  calc
    _ = (∑ i ∈ Finset.range (k+k), f (i+1))+f 0 := by rw [he,Finset.sum_range_succ']
    _ = (∑ i ∈ Finset.range k, f (i+1))+(∑ i ∈ Finset.range k, f (k+i+1))+f 0 := by
      rw [Finset.sum_range_add]
    _ = _ := by
      rw [← Finset.sum_range_reflect (fun i ↦ f (k+i+1)) k,Finset.sum_add_distrib]
      have hh : (∑ j ∈ Finset.range k, f (k+(k-1-j)+1))=
          ∑ j ∈ Finset.range k, f (p-(j+1)) := by
        apply Finset.sum_congr rfl; intro j hj; have := Finset.mem_range.mp hj; congr 1; omega
      rw [hh]; dsimp only [k]; ring

theorem signedSum_eq_halfSum (P : Periods) (hT : ∀ a n : ℤ, P.cusp (a+n) n=P.cusp a n)
    {p : ℕ} (hp : p.Prime) (hr : p%8=3) : signedSum P p=halfSum P p := by
  have ho := hp.odd_of_ne_two (by omega)
  have h4 : p%4=3 := by omega
  unfold signedSum halfSum
  rw [split_pairs p (by omega)]
  push_cast
  rw [jacobiSym.zero_left hp.one_lt]
  simp only [Int.cast_zero,zero_mul,zero_add,Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl; intro i hi
  have hil := Finset.mem_range.mp hi
  simp only [dif_pos hil]
  have he : ((p-(i+1):ℕ):ℤ)=(-(i+1:ℤ))+(p:ℤ) := by omega
  rw [he,hT]
  rw [jacobiSym.mod_left' (a₁:=-(i+1:ℤ)+(p:ℤ)) (a₂:=-(i+1:ℤ)) (by simp),
    jacobiSym.neg _ ho,ZMod.χ₄_nat_three_mod_four h4]
  push_cast; ring

theorem signedSum_ne_zero (P : Periods) (hT : ∀ a n : ℤ, P.cusp (a+n) n=P.cusp a n)
    (h3 : signedSum P 3≠0) {p : ℕ} (hp : p.Prime) (hr : p%8=3) : signedSum P p≠0 := by
  rw [signedSum_eq_halfSum P hT hp hr]
  rw [signedSum_eq_halfSum P hT (p:=3) (by decide) (by decide)] at h3
  exact halfSum_ne_zero P h3 hp hr

end BSDAntisymmetricPeriods

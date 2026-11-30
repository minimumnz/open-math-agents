import BSDPureCubicUnits

/-! A congruence at two eliminates the nontrivial positive unit square class. -/
namespace BSDFermatTwoUnitTest
open BSDPureCubicField BSDPureCubicIntegers BSDPureCubicUnits

private theorem even_coords : ∀ a b c : ZMod 4,
    2*a*b+2*c^2=b^2+2*a*c → 2*((a^2+4*b*c)-(2*a*b+2*c^2))=0 →
    (a^2+4*b*c)-(2*a*b+2*c^2)=0 ∧ 2*(b^2+2*a*c)-(a^2+4*b*c)=0 := by decide +kernel

private theorem unit_coords {m s : ℤ} {v : R} (h : element m s 0=(epsilon:R)*v^2)
    (hs : 2∣s) : 4∣m ∧ 4∣s := by
  obtain ⟨a,b,c,rfl⟩ := coordinates v
  have he : (epsilon:R)=element (-1) 1 0 := by change root-1=_; simp [element]; ring
  rw [he,pow_two,product,product] at h
  obtain ⟨h1,h2,h3⟩ := unique h
  obtain ⟨k,hk⟩ := hs
  have F (a : ℤ) : (a:ZMod 4)=0 ↔ (4:ℤ)∣a := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have eq1 : (2*a*b+2*c^2:ℤ)=b^2+2*a*c := by linear_combination -h3
  have eq2 : (a^2+4*b*c)-(2*a*b+2*c^2)=s := by linear_combination -h2
  have eq3 : 2*(b^2+2*a*c)-(a^2+4*b*c)=m := by linear_combination -h1
  have hc1 := congrArg (Int.castRingHom (ZMod 4)) eq1
  have hc2 := congrArg (Int.castRingHom (ZMod 4)) eq2
  have hc3 := congrArg (Int.castRingHom (ZMod 4)) eq3
  simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] at hc1 hc2 hc3
  obtain ⟨hs0,hm0⟩ := even_coords a b c hc1 (by rw [hc2,hk]; push_cast; rw [←mul_assoc,show (2:ZMod 4)*2=0 by decide,zero_mul])
  exact ⟨(F _).mp (hc3 ▸ hm0),(F _).mp (hc2 ▸ hs0)⟩

theorem exclude {D m : ℤ} {n : ℕ} (hD : Odd D) (hc : m.natAbs.Coprime n) (w : R) :
    element m (2*D*n^2) 0 ≠ (epsilon:R)*w^2 ∧
    element m (2*D*n^2) 0 ≠ -((epsilon:R)*w^2) := by
  let s : ℤ := 2*D*n^2
  have hs : 2∣s := ⟨D*n^2,by dsimp [s]; ring⟩
  have impossible (hm : (4:ℤ)∣m) (h : (4:ℤ)∣s) : False := by
    have hn2 : 2∣n := by
      have he : (2:ℤ)∣D*n^2 := by obtain ⟨z,hz⟩ := h; refine ⟨z,?_⟩; dsimp [s] at hz; linarith only [hz]
      have hn := (Int.prime_two.dvd_mul.mp he).resolve_left (by obtain ⟨j,hj⟩ := hD; omega)
      exact_mod_cast Int.prime_two.dvd_of_dvd_pow hn
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,Int.natCast_dvd.mp (dvd_trans (by decide : (2:ℤ)∣4) hm),hn2⟩) hc
  constructor
  · intro h; obtain ⟨h1,h2⟩ := unit_coords h hs; exact impossible h1 h2
  · intro h
    have eq : element (-m) (-s) 0=(epsilon:R)*w^2 := by
      rw [←neg_eq_iff_eq_neg.mpr h]; simp [element,s]; ring
    obtain ⟨h1,h2⟩ := unit_coords eq (dvd_neg.mpr hs)
    exact impossible (dvd_neg.mp h1) (dvd_neg.mp h2)

end BSDFermatTwoUnitTest

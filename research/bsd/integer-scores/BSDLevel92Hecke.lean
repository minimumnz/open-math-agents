import BSDLevel92Coordinate

/-! A criterion for weak BSD at 92b1 expressed entirely in theta coefficients
and power series. All elliptic inputs at the bad and small primes are discharged. -/
namespace BSDLevel92Hecke
open BSDRankZeroIsogenyClass BSDOddThetaCoefficients BSDLevel92Coordinate WeierstrassCurve
noncomputable section

private abbrev E := short (-1) 1
private instance : (short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]; norm_num [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]

private theorem small_prime (p : ℕ) (prime : p.Prime) (hp : p≤16) : coefficient p=E.LFunction p := by
  by_cases small : p≤8
  · exact prefix_agrees small
  have tab : ∀ i : Fin 17, 8 < i.val → i.val.Prime → i.val=11 ∨ i.val=13 := by decide
  have mem := tab ⟨p,by omega⟩ (by dsimp; omega) prime
  rcases mem with rfl|rfl
  · let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (show coefficient 11=BSDShortFourierCoefficients.trace (-1) 1 11 by decide +kernel).trans
      (BSDShortFourierCoefficients.good_trace (-1) 1 11 (by decide) (by decide)).symm
  · let : Fact (Nat.Prime 13) := ⟨by decide⟩
    exact (show coefficient 13=BSDShortFourierCoefficients.trace (-1) 1 13 by decide +kernel).trans
      (BSDShortFourierCoefficients.good_trace (-1) 1 13 (by decide) (by decide)).symm

private theorem good_equation (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) (n : ℕ) (hn : n≠0) :
    E.LFunction (p*n)=E.LFunction p*E.LFunction n - (if p∣n then (p:ℤ)*E.LFunction (n/p) else 0) := by
  have hp := (Fact.out : p.Prime)
  have gd : (BSDShortCubicIntegers.delta (-1) 1:ZMod p)≠0 := by
    norm_num [BSDShortCubicIntegers.delta]; intro h
    exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp ((ZMod.natCast_eq_zero_iff 23 p).mp h))
  have recurrence (k : ℕ) : E.LFunction (p^(k+2))=E.LFunction p*E.LFunction (p^(k+1))-(p:ℤ)*E.LFunction (p^k) := by
    simpa only [E,Int.cast_neg,Int.cast_one] using (BSDShortTwistCoefficients.prime_data (-1) 1 p h2 gd).2 k
  obtain ⟨j,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have cop := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
  have M (k : ℕ) : E.LFunction (p^k*m)=E.LFunction (p^k)*E.LFunction m :=
    (OMAHecke.isMultiplicative_LFunction _).map_mul_of_coprime (cop.pow_left k)
  cases j with
  | zero => simp [hm,(OMAHecke.isMultiplicative_LFunction E).map_mul_of_coprime cop]
  | succ j =>
    have e : p^(j+1)*m=p*(p^j*m) := by rw [pow_succ',mul_assoc]
    have dvd : p∣p^(j+1)*m := e ▸ dvd_mul_right _ _
    rw [if_pos dvd,show p*(p^(j+1)*m)=p^(j+2)*m by rw [pow_succ' p (j+1),mul_assoc],
      show p^(j+1)*m/p=p^j*m by rw [e,Nat.mul_div_cancel_left _ hp.pos],M,M,M,recurrence]
    ring

/-- The single Hecke relation used away from 46, at indices also prime to 46. -/
def Relations : Prop := ∀ (p n : ℕ), p.Prime → p≠2 → p≠23 → Odd n → ¬23∣n →
  coefficient (p*n)=coefficient p*coefficient n-(if p∣n then (p:ℤ)*coefficient (n/p) else 0)

theorem weakBSD (law : Identity) (hecke : Relations)
    (bound : ∀ p : ℕ, p.Prime → 16<p → p≠23 → 2*|coefficient p|<(p:ℤ)) :
    Affine.NumberField.WeakBSD E := by
  apply BSDLevel92Away.weakBSD_of_away
  have agrees (n : ℕ) : Odd n → ¬23∣n → coefficient n=E.LFunction n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro on away
      by_cases small : n≤8
      · exact prefix_agrees small
      obtain ⟨p,hp,m,eq⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
      let : Fact p.Prime := ⟨hp⟩
      have odd := Nat.odd_mul.mp (eq ▸ on)
      have h2 : p≠2 := by rintro rfl; exact (by decide : ¬Odd 2) odd.1
      have h23 : p≠23 := by rintro rfl; exact away ⟨m,eq⟩
      have am : ¬23∣m := fun dv ↦ away (eq ▸ dvd_mul_of_dvd_right dv p)
      have nz : m≠0 := by rintro rfl; simp at eq; omega
      have lower : m<n := by rw [eq]; have H := Nat.mul_le_mul_right m hp.two_le; omega
      have cp : coefficient p=E.LFunction p := by
        by_cases h : p≤16
        · exact small_prime p hp h
        · exact exact_prime law p (by omega) h23 (bound p hp (by omega) h23)
      rw [eq,hecke p m hp h2 h23 odd.2 am,good_equation p h2 h23 m nz,cp,ih m lower odd.2 am]
      by_cases dv : p∣m
      · have prod := Nat.mul_div_cancel' dv
        have oq := (Nat.odd_mul.mp (prod ▸ odd.2)).2
        have aq : ¬23∣m/p := fun z ↦ am (prod ▸ dvd_mul_of_dvd_right z p)
        rw [ih (m/p) (lt_of_le_of_lt (Nat.div_le_self ..) lower) oq aq]
      · rw [if_neg dv,if_neg dv]
  intro n _ on away; exact agrees n on away

end
end BSDLevel92Hecke

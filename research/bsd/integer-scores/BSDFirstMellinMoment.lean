import BSDSignedMellinModel

/-! Central order as the first nonzero half-line moment in the functional equation parity. -/
namespace BSDFirstMellinMoment
open BSDSignedMellinModel BSDMellinVariation BSDRankSampling MeasureTheory Set WeierstrassCurve.Affine
noncomputable section

def moment {E : WeierstrassCurve.Affine ℚ} {p : ℕ} (M : Model E p) (j : ℕ) : ℝ :=
  ∫ t in Ioi (1:ℝ), M.kernel.weight (p+2*j) t

theorem first_nonzero {E : WeierstrassCurve.Affine ℚ} {p i : ℕ} (M : Model E p)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hk : meromorphicOrderAt L 1=((p+2*i:ℕ):WithTop ℤ)) :
    (∀ j < i, moment M j=0) ∧ moment M i≠0 := by
  have hC := M.kernel.entire.analyticAt 1
  rw [M.order_eq L hL,hC.meromorphicOrderAt_eq] at hk
  have hA : analyticOrderAt M.kernel.completed 1=(p+2*i:ℕ) := by
    generalize hv : p+2*i=v at hk ⊢
    generalize he : analyticOrderAt M.kernel.completed 1=e at hk ⊢
    cases e using ENat.recTopCoe with
    | top => simp at hk
    | coe k => simpa using hk
  obtain ⟨hLow,hTop⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hC).mp hA
  have der (j : ℕ) : iteratedDeriv (p+2*j) M.kernel.completed 1 = ((2*moment M j:ℝ):ℂ) :=
    M.kernel.central_derivative j
  constructor
  · intro j hj
    have h := hLow (p+2*j) (by omega)
    rw [der] at h
    have := Complex.ofReal_eq_zero.mp h
    linarith
  · intro h
    rw [der,h] at hTop
    simp at hTop

theorem order_index {N : ℕ} (hs : Squarefree N) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve N) L) :
    ∃ i : ℕ, meromorphicOrderAt L 1=((parity N+2*i:ℕ):WithTop ℤ) := by
  obtain ⟨k,hk,hw⟩ := OMARN.leadN_congruentNumber_order_parity N hs L hL
  refine ⟨k/2,?_⟩
  have h : k=parity N+2*(k/2) := by
    unfold parity
    split_ifs with h
    · have hodd := Nat.odd_iff.mp (hw.mpr h); omega
    · have hEven := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (fun e ↦ h (hw.mp e)))
      omega
  rw [←h,hk]

theorem order_iff {N : ℕ} (hs : Squarefree N) (M : Model (congruentCurve N) (parity N))
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve N) L) (i : ℕ) :
    meromorphicOrderAt L 1=((parity N+2*i:ℕ):WithTop ℤ) ↔
      (∀ j < i, moment M j=0) ∧ moment M i≠0 := by
  refine ⟨first_nonzero M L hL,?_⟩
  rintro ⟨hz,hn⟩
  obtain ⟨j,hj⟩ := order_index hs L hL
  obtain ⟨hl,hj'⟩ := first_nonzero M L hL hj
  have he : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (hn (hl i h)).elim
    · exact h
    · exact (hj' (hz j h)).elim
  simpa [he] using hj

theorem weakBSD_iff {N : ℕ} (hs : Squarefree N) (M : Model (congruentCurve N) (parity N)) :
    NumberField.WeakBSD (congruentCurve N) ↔
      ∃ i : ℕ, Module.finrank ℤ (congruentCurve N).Point=parity N+2*i ∧
        (∀ j < i, moment M j=0) ∧ moment M i≠0 := by
  constructor
  · rintro ⟨L,hL,hr⟩
    obtain ⟨i,hi⟩ := order_index hs L hL
    refine ⟨i,?_,first_nonzero M L hL hi⟩
    exact_mod_cast hr.symm.trans hi
  · rintro ⟨i,hr,h⟩
    refine ⟨M.canonical,M.continuation,?_⟩
    rw [hr]; exact (order_iff hs M _ M.continuation i).mpr h

end
end BSDFirstMellinMoment

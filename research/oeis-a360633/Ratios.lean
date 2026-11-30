import Mathlib

namespace GreedyProducts

/-- The exact divisor test used in the finite census. The two ratios involve
integer factors only, so products m*b need never be stored in a large table. -/
theorem collision_ratio {m a b c : ℕ} (ha : 0 < a) (ham : a < m) (hb : 0 < b) :
    m*b = a*c ↔ ∃ g u v d : ℕ, 0 < g ∧ 0 < d ∧ 0 < v ∧ v < u ∧
      m = g*u ∧ a = g*v ∧ b = d*v ∧ c = d*u := by
  constructor
  · intro eq
    obtain ⟨g,u,v,hg,hcop,hm,hv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left a (by omega : 0 < m))
    rw [mul_comm u g] at hm
    rw [mul_comm v g] at hv
    have huv : v<u := Nat.lt_of_mul_lt_mul_left (hm ▸ hv ▸ ham)
    have vpos : 0<v := by
      by_contra! h
      have hz : v=0 := by omega
      simp [hz] at hv
      omega
    have core : u*b=v*c := by
      apply Nat.eq_of_mul_eq_mul_left hg
      simpa [← Nat.mul_assoc,← hm,← hv] using eq
    have vd : v ∣ u*b := core ▸ dvd_mul_right v c
    obtain ⟨d,hd⟩ := hcop.symm.dvd_of_dvd_mul_left vd
    have dp : 0<d := by
      by_contra! h
      have hz : d=0 := by omega
      simp [hz] at hd
      omega
    have cd : c=d*u := by
      apply Nat.eq_of_mul_eq_mul_left vpos
      rw [←core,hd]
      ring
    exact ⟨g,u,v,d,hg,dp,vpos,huv,hm,hv,hd.trans (Nat.mul_comm _ _),cd⟩
  · rintro ⟨g,u,v,d,_,_,_,_,rfl,rfl,rfl,rfl⟩
    ring

end GreedyProducts

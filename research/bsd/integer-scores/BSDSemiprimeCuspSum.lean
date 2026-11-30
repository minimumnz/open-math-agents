import BSDReflectedCusps
import BSDPrimeQuadrants

/-! The sum of the real cusp periods on one mixed quadratic-character quadrant. -/
namespace BSDSemiprimeCuspSum
noncomputable section
open BSDReflectedCusps BSDPrimeQuadrants

def pt (p : ℕ) (x : ZMod p) : ℚ := x.val/p
private def num {p q : ℕ} (x : ZMod p) (y : ZMod q) : ℤ := (x.val:ℤ)*q-(y.val:ℤ)*p

theorem denom_mod {p q : ℕ} (hp : p%8=3) (hq : q%8=3) : (p*q)%8=1 := by
  rw [Nat.mul_mod,hp,hq]

private theorem frac {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (x : ZMod p) (y : ZMod q) :
    ((num x y:ℤ):ℚ)/((p:ℤ)*q:ℤ)=pt p x-pt q y := by
  unfold num pt; push_cast; field_simp [show (p:ℚ)≠0 by exact_mod_cast hp.out.ne_zero,
    show (q:ℚ)≠0 by exact_mod_cast hq.out.ne_zero]

private theorem relation {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p≠q)
    (r : Pos p) (s : Pos q) (hr : 32*(q:ZMod p)^2*r.1^2= -1)
    (hs : 32*(p:ZMod q)^2*s.1^2= -1) (x : Pos p) (y : Pos q) :
    ∃ k : ℤ, k*((p:ℤ)*q)-32*num x.1 y.1*num (partner r x).1 (partner s y).1=1 := by
  let A := num x.1 y.1
  let B := num (partner r x).1 (partner s y).1
  have hpA : (A:ZMod p)=x.1*q := by simp [A,num]
  have hqA : (A:ZMod q)= -(y.1*p) := by simp [A,num]
  have hpB : (B:ZMod p)=r.1^2/x.1*q := by simp [B,num,partner]
  have hqB : (B:ZMod q)= -(s.1^2/y.1*p) := by simp [B,num,partner]
  have ip : (p:ℤ)∣32*A*B+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hpA,hpB]; field_simp [nonzero x]; linear_combination hr
  have iq : (q:ℤ)∣32*A*B+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hqA,hqB]; field_simp [nonzero y]; linear_combination hs
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes hp.out hq.out).mpr hne).isCoprime.mul_dvd ip iq
  exact ⟨k,by change k*((p:ℤ)*q)-32*A*B=1; linear_combination -hk⟩

theorem quadrant {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hp : p%8=3) (hq : q%8=3) :
    (∑ x : Pos p, ∑ y : Pos q, reInt (pt p x.1-pt q y.1))%8=5 := by
  obtain ⟨r,hr⟩ := root hp (q:ZMod p) (ZMod.prime_ne_zero p q hne)
  obtain ⟨s,hs⟩ := root hq (p:ZMod q) (ZMod.prime_ne_zero q p hne.symm)
  let τ (z : Pos p × Pos q) := (partner r z.1,partner s z.2)
  let f (z : Pos p × Pos q) := reInt (pt p z.1.1-pt q z.2.1)
  have hn : (0:ℤ)<(p:ℤ)*q := by exact_mod_cast Nat.mul_pos ip.out.pos iq.out.pos
  have h8 : ((p:ℤ)*q)%8=1 := by exact_mod_cast denom_mod hp hq
  have H (z : Pos p × Pos q) : f (τ z)=f z ∧ f z%4=1 := by
    obtain ⟨k,hk⟩ := relation hne r s hr hs z.1 z.2
    obtain ⟨he,h4⟩ := same_inverse hn hk
    rw [frac,frac] at he
    have he' := congrArg Complex.re he
    simp only [re_value] at he'
    exact ⟨by exact_mod_cast he'.symm,by simpa only [f,frac] using h4 h8⟩
  have hinv : Function.Involutive τ := fun z ↦ by simp [τ,partner_invol]
  have hfix (z : Pos p × Pos q) : τ z=z ↔ z=(r,s) := by
    rw [Prod.ext_iff,Prod.ext_iff]
    exact and_congr (partner_fixed (by omega) r z.1) (partner_fixed (by omega) s z.2)
  have hsum := paired_sum τ (r,s) f hinv hfix (fun z ↦ (H z).1) (fun z ↦ (H z).2)
  obtain ⟨k,hk⟩ := relation hne r s hr hs r s
  rw [(partner_fixed (by omega) r r).mpr rfl,(partner_fixed (by omega) s s).mpr rfl] at hk
  have hroot := fixed_inverse hn h8 (a:=num r.1 s.1) (k:=k) (by linear_combination hk)
  rw [frac] at hroot
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,f] at hsum
  have cp := pos_card (p:=p) (by omega)
  have cq := pos_card (p:=q) (by omega)
  let u : ℤ := Fintype.card (Pos p)
  let v : ℤ := Fintype.card (Pos q)
  have cap : (p:ℤ)=2*u+1 := by dsimp [u]; omega
  have caq : (q:ℤ)=2*v+1 := by dsimp [v]; omega
  have hu : u=4*(u/4)+1 := by dsimp [u]; omega
  have hv : v=4*(v/4)+1 := by dsimp [v]; omega
  have hnum : 2*(u*v-1)+((p:ℤ)*q+1)=16*(6*(u/4)*(v/4)+2*(u/4)+2*(v/4))+10 := by
    rw [cap,caq]; generalize (u/4)=a at hu ⊢; generalize (v/4)=b at hv ⊢; rw [hu,hv]; ring
  change _=(u*v-1+_)%8 at hsum
  omega

end
end BSDSemiprimeCuspSum

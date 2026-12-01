import BSDFermatMovingCharacters

/-! Quadratic reciprocity at a prime value of the sextic in the unit-denominator pencil. -/
namespace BSDFermatMovingNonresidue
open BSDFermatMovingFactors BSDFermatMovingCharacters

/-- For s ≡ 5 modulo 12 and q = sextic(s,1) prime, 3s is a nonsquare at q.
Reducing q modulo s gives the fixed square 243². -/
theorem three_times {s q : ℕ} [Fact q.Prime] (sm : s%12=5) (eqn : (q:ℤ)=sextic (s:ℤ) 1) :
    ¬IsSquare ((3:ZMod q)*s) := by
  have s12 : (s:ZMod 12)=5 := (ZMod.natCast_eq_natCast_iff' s 5 12).mpr sm
  have q12 : (q:ZMod 12)=7 := by
    have z := congrArg (fun n : ℤ ↦ (n:ZMod 12)) eqn
    unfold sextic at z
    push_cast at z
    rw [s12] at z
    exact z.trans (by decide)
  have qm := (ZMod.natCast_eq_natCast_iff' q 7 12).mp q12
  have hs : jacobiSym (s:ℤ) q=1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega : s%4=1) ⟨q/2,by omega⟩]
    have modq : (q:ℤ) ≡ (243:ℤ)^2 [ZMOD (s:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      use -((s:ℤ)^5+9*s^4+243*s^2+4374*s+19683)
      rw [eqn]; unfold sextic; ring
    rw [jacobiSym.mod_left' modq]
    apply jacobiSym.sq_one'
    change Nat.Coprime 243 s
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3∣s)).pow_left 5
  have h3 : jacobiSym (3:ℤ) q= -1 := by
    rw [show (3:ℤ)=((3:ℕ):ℤ) by rfl,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3%4=3) (by omega : q%4=3)]
    rw [jacobiSym.mod_left]
    have e : (q:ℤ)%3=1 := by omega
    rw [show ((3:ℕ):ℤ)=3 by rfl,e,jacobiSym.one_left]
  have non := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a:=3*(s:ℤ)) (b:=q)
    (by rw [jacobiSym.mul_left,hs,h3]; norm_num)
  simpa using non

/-- The distinguished linear factor of the sextic table sees a nonsquare unit. -/
theorem unit_at_root {s q : ℕ} [Fact q.Prime] (sm : s%12=5) (eqn : (q:ℤ)=sextic (s:ℤ) 1) :
    ¬IsSquare (root (s:ZMod q)-1) := by
  have non := three_times sm eqn
  have nz : (3:ZMod q)≠0 := by intro e; apply non; simp [e]
  have sn : (s:ZMod q)≠0 := by intro e; apply non; simp [e]
  have a : (243:ZMod q)≠0 := by rw [show (243:ZMod q)=3^5 by norm_num]; exact pow_ne_zero _ nz
  have b : (27:ZMod q)≠0 := by rw [show (27:ZMod q)=3^3 by norm_num]; exact pow_ne_zero _ nz
  have rel : root (s:ZMod q)-1=(3*s)*(s/27:ZMod q)^2 := by
    unfold root
    field_simp [a,b]
    ring
  rintro ⟨w,hw⟩
  apply non
  refine ⟨w/((s:ZMod q)/27),?_⟩
  rw [rel] at hw
  field_simp [sn,b] at hw ⊢
  linear_combination hw

end BSDFermatMovingNonresidue

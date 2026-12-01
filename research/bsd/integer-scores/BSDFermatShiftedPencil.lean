import BSDFermatMovingFactors

/-! A point-bearing pencil through the four-row example, with the cubic and
sextic primes free to vary. -/
namespace BSDFermatShiftedPencil
open BSDMordellScaling BSDFermatTwistParity BSDFermatMovingFactors BSDMordellRankWitness

def s {R : Type*} [CommRing R] (v : R) := 12*v-7
def f {R : Type*} [CommRing R] (v : R) := ((s v)^3+243*v^3)^3-2*243^3*v^9
def D {R : Type*} [CommRing R] (v : R) := 2*v*f v
private def scaleFactor {R : Type*} [CommRing R] (v : R) := 9*s v*v
private def b {R : Type*} [CommRing R] (v : R) := 16*(scaleFactor v^2*D v)^3
private def x {R : Type*} [CommRing R] (v : R) := 36*v^2*f v*(s v^3-243*v^3)
private def X {R : Type*} [CommRing R] (v : R) := 4*s v^2*f v*(s v^3+243*v^3)

theorem decomposition (v : ℤ) : D v=2*v*cubic (s v) v*sextic (s v) v := by
  rw [D,f,BSDFermatMovingFactors.factorization]; ring

private theorem points (v : ℤ) :
    (216*v^3*f v^2)^2=x v^3+b v ∧ (8*s v^3*f v^2)^2=X v^3-27*b v := by
  unfold x X b scaleFactor D f
  constructor <;> ring

private theorem positive {v : ℤ} (hv : 0<v) : 0<f v := by
  have h : 5*v≤ s v := by unfold s; omega
  have hc := pow_le_pow_left₀ (by positivity : 0≤5*v) h 3
  have a : 368*v^3≤ s v^3+243*v^3 := by nlinarith only [hc]
  have c := pow_le_pow_left₀ (by positivity : 0≤368*v^3) a 3
  unfold f
  nlinarith only [c,pow_pos hv 9]

/-- The two explicit points are independent throughout the progression,
including after removal of any rational square factor. -/
theorem lower {v d n : ℕ} (hv : 0<v) (hn : 0<n) (h : v ≡ 1 [MOD 301])
    (eqn : D (v:ℤ)=(n:ℤ)^2*d) : 2≤Module.finrank ℤ (E (d:ℤ)).Point := by
  have hvz : 0<(v:ℤ) := by exact_mod_cast hv
  have h7 : (v:ZMod 7)=1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (h.of_dvd (by decide : 7∣301))
  have h43 : (v:ZMod 43)=1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (h.of_dvd (by decide : 43∣301))
  have b7 : ((b (v:ℤ):ℤ):ZMod 7)=5 := by unfold b scaleFactor D f s; push_cast; rw [h7]; decide
  have b43 : ((b (v:ℤ):ℤ):ZMod 43)=1 := by unfold b scaleFactor D f s; push_cast; rw [h43]; decide
  have x43 : ((x (v:ℤ):ℤ):ZMod 43)=((-89795150064:ℤ):ZMod 43) := by unfold x f s; push_cast; rw [h43]; decide
  have X43 : ((X (v:ℤ):ℤ):ZMod 43)=(777886422400:ZMod 43) := by unfold X f s; push_cast; rw [h43]; decide
  have sp : 0<s (v:ℤ) := by unfold s; omega
  have dp : 0<D (v:ℤ) := by unfold D; exact mul_pos (by positivity) (positive hvz)
  have bp : 0<b (v:ℤ) := by unfold b scaleFactor; positivity
  let := elliptic (b:=((b (v:ℤ):ℤ):ℚ)) (by exact_mod_cast bp.ne')
  have fac : scaleFactor (v:ℤ) ≠ 0 := by unfold scaleFactor; positivity
  have iso := scale (b:=((16*(d:ℤ)^3:ℤ):ℚ)) (c:=((b (v:ℤ):ℤ):ℚ))
    (u:=(((scaleFactor (v:ℤ))*(n:ℤ):ℤ):ℚ)) (by exact_mod_cast mul_ne_zero fac (Int.natCast_ne_zero.mpr hn.ne'))
    (by unfold b; rw [eqn]; push_cast; ring)
  change 2≤Module.finrank ℤ (curve ((16*(d:ℤ)^3:ℤ):ℚ)).toAffine.Point
  rw [iso.toIntLinearEquiv.finrank_eq]
  apply integral_rank_two (x:=x (v:ℤ)) (X:=X (v:ℤ)) (y:=216*(v:ℤ)^3*f (v:ℤ)^2)
    (Y:=8*s (v:ℤ)^3*f (v:ℤ)^2) (p:=43) (q:=43)
  · apply BSDMordellRankFamily.nonsquare (q:=7); rw [b7]; decide
  · have hh : ¬IsSquare (((-27*b (v:ℤ)):ℤ):ℚ) := by
      apply BSDMordellRankFamily.nonsquare (q:=7); push_cast; rw [b7]; decide
    simpa using hh
  · exact (points _).1
  · simpa only [sub_eq_add_neg,neg_mul] using (points _).2
  · rw [b43,x43]; decide
  · rw [b43,X43]; decide

/-- Each fresh prime in the progression survives squarefree normalization,
because the constant term of f is a power of seven. -/
theorem of_prime_residue {p r : ℕ} (hp : p.Prime) (gt : 7<p)
    (h301 : p ≡ 1 [MOD 301]) (hr : r=1 ∨ r=5) (h12 : p ≡ r [MOD 12]) :
    ∃ d n : ℕ, p∣d ∧ Squarefree d ∧ d%12=r ∧
      D (p:ℤ)=(n:ℤ)^2*d ∧ 2≤Module.finrank ℤ (E (d:ℤ)).Point := by
  let : Fact p.Prime := ⟨hp⟩
  have pos := positive (show (0:ℤ)<p by exact_mod_cast hp.pos)
  have dp : 0<D (p:ℤ) := by unfold D; exact mul_pos (by exact_mod_cast (show 0<2*p by have := hp.pos; omega)) pos
  have modD : ((D (p:ℤ):ℤ):ZMod 48)=((4*(r:ℤ):ℤ):ZMod 48) := by
    have h : ((p:ZMod 48).val)%12=r := by
      rw [ZMod.val_natCast,Nat.mod_mod_of_dvd p (by decide : 12∣48)]
      rcases hr with rfl|rfl <;> exact h12
    have check : ∀ z : ZMod 48, ∀ m : Fin 12, (m.val=1 ∨ m.val=5) →
        z.val%12=m.val → D z=4*m.val := by decide
    have hcheck := check p ⟨r,by omega⟩ hr h
    unfold D f s at hcheck ⊢
    push_cast
    exact hcheck
  have rem := (ZMod.intCast_eq_intCast_iff' (D (p:ℤ)) (4*r) 48).mp modD
  let a := (D (p:ℤ)/4).toNat
  have ha : (a:ℤ)=D (p:ℤ)/4 := Int.toNat_of_nonneg (by omega)
  have eq : D (p:ℤ)=4*(a:ℤ) := by rcases hr with rfl|rfl <;> omega
  have am : a%12=r := by rcases hr with rfl|rfl <;> omega
  obtain ⟨d,k,hk,sf⟩ := Nat.sq_mul_squarefree a
  have hm : (k:ZMod 12)^2*d=r := by
    have z := congrArg (fun x : ℕ ↦ (x:ZMod 12)) hk
    push_cast at z
    exact z.trans ((ZMod.natCast_eq_natCast_iff' a r 12).mpr (by rcases hr with rfl|rfl <;> exact am))
  have dm : d%12=r := by
    have go (m : Fin 12) : m.val=1 ∨ m.val=5 →
        ∀ x y : ZMod 12, x^2*y=m.val → y=m.val :=
      (by decide : ∀ q : Fin 12, q.val=1 ∨ q.val=5 → ∀ x y : ZMod 12, x^2*y=q.val → y=q.val) m
    have z := (ZMod.natCast_eq_natCast_iff' d r 12).mp (go ⟨r,by omega⟩ hr k d hm)
    rcases hr with rfl|rfl <;> exact z
  have kp : k≠0 := by
    intro zero
    have az : a=0 := by rw [←hk,zero]; simp
    omega
  have eql : D (p:ℤ)=((2*k:ℕ):ℤ)^2*d := by rw [eq,←hk]; push_cast; ring
  have e : ((2*f (p:ℤ):ℤ):ZMod p)= -2*7^9 := by unfold f s; push_cast; simp; ring
  have n7 : (7:ZMod p)≠0 := by
    change ((7:ℕ):ZMod p)≠0
    exact fun h ↦ (by omega : ¬p≤7) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp h))
  have n2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    exact fun h ↦ (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp h))
  have nd : ¬(p:ℤ)∣2*f (p:ℤ) := fun h ↦ mul_ne_zero (neg_ne_zero.mpr n2) (pow_ne_zero _ n7)
    (e ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have val : padicValRat p ((D (p:ℤ):ℤ):ℚ)=1 := by
    rw [show D (p:ℤ)=(p:ℤ)*(2*f (p:ℤ)) by unfold D;ring,Int.cast_mul,Int.cast_natCast,
      padicValRat.mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast (show 2*f (p:ℤ)≠0 by positivity)),
      padicValRat.self hp.one_lt,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd nd]; norm_num
  have pd : p∣d := by
    by_contra bad
    rw [eql] at val
    push_cast at val
    rw [padicValRat.mul (by positivity) (by exact_mod_cast sf.ne_zero),padicValRat.pow,
      padicValRat.mul (by norm_num) (by exact_mod_cast kp)] at val
    have z : padicValRat p (d:ℚ)=0 := by
      change padicValRat p (((d:ℤ):ℚ))=0
      rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd (by exact_mod_cast bad)]; rfl
    rw [z] at val
    omega
  exact ⟨d,2*k,pd,sf,dm,eql,lower hp.pos (by positivity) h301 eql⟩

theorem of_prime {p : ℕ} (hp : p.Prime) (gt : 7<p) (cong : p ≡ 1 [MOD 3612]) :
    ∃ d n : ℕ, p∣d ∧ Squarefree d ∧ d%12=1 ∧
      D (p:ℤ)=(n:ℤ)^2*d ∧ 2≤Module.finrank ℤ (E (d:ℤ)).Point :=
  of_prime_residue hp gt (cong.of_dvd (by decide : 301∣3612)) (Or.inl rfl)
    (cong.of_dvd (by decide : 12∣3612))

theorem unbounded (H : ℕ) : ∃ p d n : ℕ, H<d ∧ Squarefree d ∧ d%12=1 ∧
    p.Prime ∧ p ≡ 1 [MOD 3612] ∧ D (p:ℤ)=(n:ℤ)^2*d ∧ 2≤Module.finrank ℤ (E (d:ℤ)).Point := by
  obtain ⟨p,hp,gt,cong⟩ := Nat.exists_prime_gt_modEq_one (k:=3612) (H+8) (by decide)
  obtain ⟨d,n,pd,sf,dm,eq,rank⟩ := of_prime hp (by omega) cong
  exact ⟨p,d,n,(show H<p by omega).trans_le (Nat.le_of_dvd sf.ne_zero.bot_lt pd),
    sf,dm,hp,cong,eq,rank⟩

end BSDFermatShiftedPencil

import BSDInertCubic
import BSDOddThetaCoefficients

/-! Parity comparison for primes inert in the quadratic field of discriminant -23. -/
namespace BSDLevel92PrimeParity
open BSDBinaryTheta BSDBinaryRepresentations BSDOddThetaCoefficients BSDLevel92Theta
open WeierstrassCurve WeierstrassCurve.Affine BSDRankZeroIsogenyClass BSDShortCubicIntegers
noncomputable section

private def W {T : Type*} [Ring T] (a b : T) : WeierstrassCurve T := ⟨0,0,0,a,b⟩

theorem elliptic_trace_odd (A B : ℤ) [(short A B).IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : p≠2) (hd : (delta A B:ZMod p)≠0) :
    Odd ((short A B).LFunction p) ↔ ∀ x : ZMod p, x^3+A*x+B≠0 := by
  have two : (2:ZMod p)≠0 := by
    intro h; have dv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp dv)
  have disc : (W A B).Δ=16*delta A B := by simp [W,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,delta]; ring
  have D : ¬(p:ℤ)∣(W A B).Δ := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,disc,Int.cast_mul,Int.cast_ofNat]
    exact mul_ne_zero (by convert pow_ne_zero 4 two using 1; norm_num) hd
  have base : (1:VariableChange ℚ) • short A B=(W A B).map (Int.castRingHom ℚ) := by rw [one_smul]; rfl
  have H := (OMABridge.LFunction_of_not_dvd_disc (short A B) (W A B) 1 base p Fact.out D).1
  have mapW : (W A B).map (Int.castRingHom (ZMod p))=W (A:ZMod p) (B:ZMod p) := by ext <;> simp [W]
  let E := (W (A:ZMod p) (B:ZMod p)).toAffine
  have sm : ((W A B).map (Int.castRingHom (ZMod p))).IsElliptic := by
    rw [isElliptic_iff,map_Δ,isUnit_iff_ne_zero]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr D
  rw [mapW] at H sm
  let : E.IsElliptic := sm
  change (short A B).LFunction p=(p:ℤ)+1-(Nat.card E.Point:ℤ) at H
  have parity : Odd ((short A B).LFunction p) ↔ ¬2∣Nat.card E.Point := by
    obtain ⟨a,ha⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    rw [Int.odd_iff]; omega
  have equation (x y : ZMod p) : E.Equation x y ↔ y^2=x^3+A*x+B := by simp [E,W,Affine.equation_iff]
  rw [parity]; constructor
  · intro h x hx
    have eq := (equation x 0).mpr (by simpa using hx.symm)
    let P : E.Point := Point.mk eq
    have hn : P≠0 := by change Point.some x 0 _ ≠ Point.zero; intro e; cases e
    have inv : -P=P := by change Point.neg (Point.mk eq)=Point.mk eq; simp [Point.mk,Point.neg,E,W]
    have ord : addOrderOf P=2 := addOrderOf_eq_prime (p:=2) (by rw [two_nsmul,←neg_eq_iff_add_eq_zero]; exact inv) hn
    exact h (ord ▸ addOrderOf_dvd_natCard P)
  · intro h dv
    obtain ⟨P,hP⟩ := exists_prime_addOrderOf_dvd_card' (G:=E.Point) 2 dv
    have neg : -P=P := by
      have H := addOrderOf_nsmul_eq_zero P; rw [hP,two_nsmul] at H; exact neg_eq_iff_add_eq_zero.mpr H
    cases P with
    | zero => change addOrderOf (0:E.Point)=2 at hP; simp at hP
    | some x y hy =>
      have eq := (equation _ _).mp hy.1
      have yy : -y=y := by
        change Point.neg (.some x y hy)=Point.some x y hy at neg
        simp only [Point.neg,Point.some.injEq] at neg; simpa [E,W] using neg.2
      have yz : y=0 := (mul_eq_zero.mp (show (2:ZMod p)*y=0 by linear_combination -yy)).resolve_left two
      exact h x (by simpa [yz] using eq.symm)

private theorem no_rep (F : Form) (rf : Reduced F) (df : disc F=23)
    (p : ℕ) [Fact p.Prime] (ha : (F.a:ZMod p)≠0) (ns : ¬IsSquare (-23:ZMod p)) : rep F p=0 := by
  apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr; rintro ⟨x,y⟩ h
  have eq := (mem_shell F rf p (x,y)).mp h
  change F.a*x^2+F.b*x*y+F.c*y^2=(p:ℤ) at eq
  have mod := congrArg (Int.castRingHom (ZMod p)) eq
  simp only [map_add,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_self] at mod
  have dc : 4*(F.a:ZMod p)*F.c-(F.b:ZMod p)^2=23 := by
    have hh := congrArg (Int.castRingHom (ZMod p)) (show 4*F.a*F.c-F.b^2=23 from df)
    simpa using hh
  by_cases hy : (y:ZMod p)=0
  · have hx : (x:ZMod p)=0 := by
      simp [hy] at mod; aesop
    obtain ⟨X,hX⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hx
    obtain ⟨Y,hY⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hy
    let q := F.a*X^2+F.b*X*Y+F.c*Y^2
    have e : (p:ℤ)*((p:ℤ)*q)=(p:ℤ)*1 := by dsimp [q]; rw [hX,hY] at eq; linear_combination eq
    have hz : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have one := mul_left_cancel₀ hz e
    have dv : (p:ℤ) ∣ 1 := ⟨q,one.symm⟩
    have bound := Int.le_of_dvd (by decide : (0:ℤ)<1) dv
    have := (Fact.out : p.Prime).two_le; omega
  · apply ns; refine ⟨(2*(F.a:ZMod p)*x+F.b*y)/y,?_⟩
    field_simp [hy]; linear_combination -(4*(F.a:ZMod p))*mod+(y:ZMod p)^2*dc

theorem inert (p : ℕ) [Fact p.Prime] (hp : p≠2) (ns : ¬IsSquare (-23:ZMod p)) :
    (coefficient p:ZMod 2)=((short (-1) 1).LFunction p:ZMod 2) := by
  have two : (2:ZMod p)≠0 := by
    intro h; exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have u := no_rep U (by norm_num [Reduced,U]) (by decide) p (by simpa [U] using two) ns
  have v := no_rep V (by norm_num [Reduced,V]) (by decide) p (by simp [V]) ns
  have cand : (coefficient p:ZMod 2)=0 := by rw [residue]; simp [oddHalf,r,u,v]
  have disc : (delta (-1) 1:ZMod p)≠0 := by
    norm_num [delta]; intro e; apply ns
    rw [show (-23:ZMod p)=0 by linear_combination -e]; exact ⟨0,by simp⟩
  obtain ⟨x,h⟩ := BSDInertCubic.root_of_nonsquare (-1:ZMod p) 1 (by convert ns using 1; norm_num)
  let : (short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; norm_num [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  have even : ¬Odd ((short (-1) 1).LFunction p) := fun hodd ↦
    (elliptic_trace_odd (-1) 1 p hp disc).mp hodd x (by simpa using h)
  rw [cand,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [Int.odd_iff] at even; omega

end
end BSDLevel92PrimeParity

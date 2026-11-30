import BSDMordellThreeChord

/-! The classical degree-three map on Mordell curves over the rationals.
Additivity follows by embedding the map into a difference of two cubic rotations. -/
namespace BSDMordellThreeIsogeny
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open BSDMordellScaling BSDMordellThreeChord
noncomputable section

def phi (b : ℚ) [(curve (-27*b)).IsElliptic] :
    (curve b).toAffine.Point → (curve (-27*b)).toAffine.Point
  | .zero => 0
  | .some x _ h => if hx : x=0 then 0 else Point.mk (mapped h.1 hx)

private theorem complex_map {b : ℚ} (hb : b≠0) [(curve (-27*b)).IsElliptic] :
    ∃ F : (curve b).toAffine.Point →+ (curve ((-27*b:ℚ):ℂ)).toAffine.Point,
      ∀ P, embed _ (phi b P)=F P := by
  classical
  let B := (b:ℂ)
  let C := ((-27*b:ℚ):ℂ)
  have hb' : B≠0 := by dsimp [B]; exact_mod_cast hb
  have hc' : (-27*b:ℚ)≠0 := mul_ne_zero (by norm_num) hb
  have := elliptic hb'
  have := elliptic (b:=C) (by dsimp [C]; exact_mod_cast hc')
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0<2)
  have hd0 : d≠0 := by rintro rfl; norm_num at hd
  have h6 : C=d^6*B := by
    dsimp [B,C]; push_cast; rw [show d^6=(d^2)^3 by ring,hd]; ring
  let S := scale hd0 h6
  obtain ⟨hz,hw,hz3,hw3⟩ := roots hd
  obtain ⟨T,hT⟩ := rotation (b:=B) hw3
  obtain ⟨U,hU⟩ := rotation (b:=B) hz3
  let F := S.toAddMonoidHom.comp ((T.toAddMonoidHom-U.toAddMonoidHom).comp (embed b))
  refine ⟨F,?_⟩
  intro P
  cases P with
  | zero => exact (_root_.map_zero _).trans (_root_.map_zero F).symm
  | some x y p =>
    obtain ⟨pc,he⟩ := embed_some b x y hb p
    obtain ⟨pt,ht⟩ : ∃ h, T (.some (x:ℂ) (y:ℂ) pc)=.some (z d*(x:ℂ)) (y:ℂ) h := by simpa [hw] using hT _ _ pc
    obtain ⟨pu,hu⟩ : ∃ h, U (.some (x:ℂ) (y:ℂ) pc)=.some (w d*(x:ℂ)) (y:ℂ) h := by simpa [hz] using hU _ _ pc
    change embed _ (phi b (.some x y p))= S (T (embed b (.some x y p))-U (embed b (.some x y p)))
    rw [he,ht,hu]
    by_cases hx : x=0
    · subst x
      have heq : (.some (z d*(0:ℚ)) (y:ℂ) pt : (curve B).toAffine.Point)=.some (w d*(0:ℚ)) (y:ℂ) pu := by
        rw [Point.some.injEq]; simp
      rw [heq,sub_self,_root_.map_zero,phi,dif_pos rfl,_root_.map_zero]
    · have hx' : (x:ℂ)≠0 := by exact_mod_cast hx
      obtain ⟨pq,hq⟩ := chord hd hx' (equation.mp pc.1) pt pu
      obtain ⟨ps,hs⟩ := scale_some hd0 h6 pq
      rw [hq,show S (.some _ _ pq)=_ from hs]
      rw [phi,dif_neg hx]
      obtain ⟨p',hp'⟩ := embed_some (-27*b) (X b x) (Y b x y) hc' (Affine.equation_iff_nonsingular.mp (mapped p.1 hx))
      rw [show (embed _ (Point.mk (mapped p.1 hx)))=_ from hp']
      rw [Point.some.injEq]
      simp [X,Y]
      constructor <;> field_simp [hd0,hx']

def hom (b : ℚ) (hb : b≠0) [(curve (-27*b)).IsElliptic] :
    (curve b).toAffine.Point →+ (curve (-27*b)).toAffine.Point where
  toFun := phi b
  map_zero' := rfl
  map_add' P Q := by
    obtain ⟨F,hF⟩ := complex_map hb
    apply embed_injective (-27*b)
    rw [map_add,hF,hF,hF,map_add]

theorem rank_le (b : ℚ) (hb : b≠0) :
    Module.finrank ℤ (curve b).toAffine.Point≤Module.finrank ℤ (curve (-27*b)).toAffine.Point := by
  have := elliptic hb
  have := elliptic (b:= -27*b) (mul_ne_zero (by norm_num) hb)
  let f := (hom b hb).toIntLinearMap
  have hf : (f.ker : Set (curve b).toAffine.Point).Finite := by
    apply ((finite_preimage_xRep0 (W:=(curve b).toAffine) 0).union (Set.finite_singleton 0)).subset
    intro P hP
    change phi b P=0 at hP
    cases P with
    | zero => exact Or.inr rfl
    | some x y P =>
      by_cases hx : x=0
      · exact Or.inl hx
      · rw [phi,dif_neg hx] at hP; cases hP
  have : Finite f.ker := hf.to_subtype
  have hker := OMACM8.cm8Rn1_finrank_int_of_finite f.ker
  have : Module.Finite ℤ (curve b).toAffine.Point := Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField
  have : Module.Finite ℤ (curve (-27*b)).toAffine.Point := Module.Finite.iff_addGroup_fg.mpr Affine.fg_point_of_numberField
  have hd := f.ker.finrank_quotient_add_finrank
  rw [hker,add_zero,f.quotKerEquivRange.finrank_eq] at hd
  rw [←hd]; exact Submodule.finrank_le _

theorem rank_eq (b : ℚ) (hb : b≠0) :
    Module.finrank ℤ (curve b).toAffine.Point=Module.finrank ℤ (curve (-27*b)).toAffine.Point := by
  have hc : -27*b≠0 := mul_ne_zero (by norm_num) hb
  have := elliptic (b:= -27*(-27*b)) (mul_ne_zero (by norm_num) hc)
  have e := scale (b:=b) (c:= -27*(-27*b)) (u:=3) (by norm_num) (by ring)
  exact le_antisymm (rank_le b hb) ((rank_le _ hc).trans_eq e.toIntLinearEquiv.finrank_eq.symm)

end
end BSDMordellThreeIsogeny

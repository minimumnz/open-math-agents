import BSDIncompleteTwist

/-! The unramified series of a rational curve and its twist by minus one
are the sum and difference of two residue-class series. -/
namespace BSDTwistResidueSeries
open ZMod
open BSDIncompleteTwist BSDShortCubicIntegers BSDRankZeroIsogenyClass WeierstrassCurve
noncomputable section

def coeff (A B : ℤ) (j n : ℕ) : ℂ :=
  if n.Coprime (2*delta A B).natAbs ∧ n%4=j then ((short A B).LFunction n:ℂ) else 0

def part (A B : ℤ) (j : ℕ) (s : ℂ) := LSeries (coeff A B j) s

def Interpolates (A B : ℤ) (j : ℕ) (U : ℂ → ℂ) :=
  Meromorphic U ∧ ∀ s : ℂ, 3/2<s.re → U s=part A B j s

private theorem summable (A B : ℤ) (j : ℕ) (s : ℂ) (hs : 3/2<s.re) :
    LSeriesSummable (coeff A B j) s := by
  let X := {n : ℕ | n.Coprime (2*delta A B).natAbs ∧ n%4=j}
  have h := (BSDResearch.LSeriesSummable_of_three_halves_lt_re (short A B) hs).indicator (s:=X)
  apply h.congr
  intro n
  by_cases good : n∈X
  · change n.Coprime (2*delta A B).natAbs ∧ n%4=j at good
    have hc : coeff A B j n=((short A B).LFunction n:ℂ) := if_pos good
    rw [Set.indicator_of_mem (show n∈X from good)]
    simp only [LSeries.term,Function.comp_apply,hc]
  · simp [Set.indicator_of_notMem good,LSeries.term,coeff,show ¬(n.Coprime (2*delta A B).natAbs ∧ n%4=j) from good]

private theorem expansions (A B : ℤ) (s : ℂ) (hs : 3/2<s.re) :
    series A B 1 s=part A B 1 s+part A B 3 s ∧
    series A B (-1) s=part A B 1 s-part A B 3 s := by
  have x := summable A B 1 s hs
  have y := summable A B 3 s hs
  unfold part; rw [←LSeries_add x y,←LSeries_sub x y]
  have lm : level A B (-1)=(2*delta A B).natAbs := by unfold level; rw [show 2*(-1:ℤ)*delta A B= -(2*delta A B) by ring,Int.natAbs_neg]
  have lp : level A B 1=(2*delta A B).natAbs := by simp [level]
  constructor <;> unfold series <;> congr 1 <;> funext n
  all_goals
    by_cases h : n.Coprime (2*delta A B).natAbs
    · have c : n.Coprime (2*(delta A B).natAbs) := by simpa [Int.natAbs_mul] using h
      have odd := (Nat.coprime_mul_iff_right.mp c).1.odd_of_right
      have cases : n%4=1 ∨ n%4=3 := by obtain ⟨r,hr⟩ := odd; omega
      rcases cases with r|r
      · simp only [lm,lp,jacobiSym.one_left,jacobiSym.at_neg_one odd,χ₄_nat_one_mod_four r,coeff,r,Pi.add_apply,Pi.sub_apply]; norm_num
      · simp only [lm,lp,jacobiSym.one_left,jacobiSym.at_neg_one odd,χ₄_nat_three_mod_four r,coeff,r,Pi.add_apply,Pi.sub_apply]; norm_num <;> split_ifs <;> rfl
    · simp [lm,lp,coeff,h]

variable (A B : ℤ) [(short A B).IsElliptic] [(short A (-B:ℤ)).IsElliptic]

theorem orders (r t : WithTop ℤ) :
    ((∃ L, HasseWeil.HasMeromorphicContinuation (short A B) L ∧ meromorphicOrderAt L 1=r) ∧
     (∃ L, HasseWeil.HasMeromorphicContinuation (short A (-B:ℤ)) L ∧ meromorphicOrderAt L 1=t)) ↔
    ∃ U V : ℂ → ℂ, Interpolates A B 1 U ∧ Interpolates A B 3 V ∧
      meromorphicOrderAt (U+V) 1=r ∧ meromorphicOrderAt (U-V) 1=t := by
  have pos : twist A B 1=short A B := by simp [twist]
  have neg : twist A B (-1)=short A (-B:ℤ) := by simp [twist]
  let : (twist A B 1).IsElliptic := pos ▸ inferInstanceAs (short A B).IsElliptic
  let : (twist A B (-1)).IsElliptic := neg ▸ inferInstanceAs (short A (-B:ℤ)).IsElliptic
  have ep := order_iff A B 1 (by decide) 1 (by norm_num) r
  have em := order_iff A B (-1) (by decide) 1 (by norm_num) t
  rw [pos] at ep; rw [neg] at em; rw [ep,em]
  constructor
  · rintro ⟨⟨P,hP,op⟩,M,hM,om⟩
    let U := (P+M)/(2:ℂ → ℂ)
    let V := (P-M)/(2:ℂ → ℂ)
    have mer (W : ℂ → ℂ) (h : Meromorphic W) : Meromorphic (W/(2:ℂ → ℂ)) :=
      fun z ↦ (h z).div (by exact (analyticAt_const (v:=(2:ℂ))).meromorphicAt)
    refine ⟨U,V,⟨mer _ (fun z ↦ (hP.1 z).add (hM.1 z)),?_⟩,
      ⟨mer _ (fun z ↦ (hP.1 z).sub (hM.1 z)),?_⟩,?_,?_⟩
    · intro s hs; change (P s+M s)/2=_
      rw [hP.2 s hs,hM.2 s hs,(expansions A B s hs).1,(expansions A B s hs).2]; ring
    · intro s hs; change (P s-M s)/2=_
      rw [hP.2 s hs,hM.2 s hs,(expansions A B s hs).1,(expansions A B s hs).2]; ring
    · rw [show U+V=P by funext z; change (P z+M z)/2+(P z-M z)/2=P z; ring]; exact op
    · rw [show U-V=M by funext z; change (P z+M z)/2-(P z-M z)/2=M z; ring]; exact om
  · rintro ⟨U,V,hU,hV,op,om⟩
    refine ⟨⟨U+V,⟨fun z ↦ (hU.1 z).add (hV.1 z),?_⟩,op⟩,⟨U-V,⟨fun z ↦ (hU.1 z).sub (hV.1 z),?_⟩,om⟩⟩
    · intro s hs; change U s+V s=_; rw [hU.2 s hs,hV.2 s hs,(expansions A B s hs).1]
    · intro s hs; change U s-V s=_; rw [hU.2 s hs,hV.2 s hs,(expansions A B s hs).2]

end
end BSDTwistResidueSeries

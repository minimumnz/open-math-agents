import BSDFermatCubicCoefficients
import BSDFermatTwistTheta
import BSDIteratedBirch
import Std.Data.TreeMap.Lemmas

/-! Compute a bounded interval of Fermat twist coefficients in one pass
through the primary Eisenstein lattice. -/
namespace BSDFermatCoefficientTable
open BSDMordellPrior.OMAJ0 BSDFermatTwistTheta

def entry (t : Std.TreeMap ℕ ℤ) (n : ℕ) := t.getD n 0
private def norm (p : ℤ × ℤ) := p.1^2-p.1*p.2+p.2^2
private def key (p : ℤ × ℤ) := (norm p).toNat
private def val (p : ℤ × ℤ) : ℤ := if p.1%3=1 ∧ p.2%3=0 then p.1 else 0
private def bump (t : Std.TreeMap ℕ ℤ) (p : ℤ × ℤ) :=
  if val p=0 then t else t.insert (key p) (entry t (key p)+val p)
private def fill (xs : List (ℤ × ℤ)) (t : Std.TreeMap ℕ ℤ) := xs.foldl bump t

private theorem filled (xs : List (ℤ × ℤ)) (t : Std.TreeMap ℕ ℤ) (n : ℕ) :
    entry (fill xs t) n=entry t n+((xs.filter (fun p ↦ key p==n)).map val).sum := by
  induction xs generalizing t with
  | nil => simp [fill]
  | cons p ps ih =>
    change entry (fill ps (bump t p)) n=_
    rw [ih]
    by_cases h : key p=n
    · by_cases v : val p=0 <;> simp [bump,entry,h,v,add_assoc]
    · by_cases v : val p=0 <;> simp [bump,entry,h,v,Std.TreeMap.getD_insert]

private def coords (b : ℕ) := (List.range (2*b+1)).map fun (i:ℕ) ↦ (i:ℤ)-b
private def slice (b : ℕ) (r : ℤ) := (coords b).filter (fun x ↦ x%3==r)
private def box (b : ℕ) := (slice b 1).product (slice b 0)

private theorem mem_coords (b : ℕ) (x : ℤ) : x∈coords b ↔ -(b:ℤ)≤x ∧ x≤b := by
  simp only [coords,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨hl,hu⟩; exact ⟨(x+b).toNat,by omega,by omega⟩

private theorem bound {n B : ℕ} (hn : 4*n < 3*(B+1)^2) (x y : ℤ)
    (he : x^2-x*y+y^2=n) : -(B:ℤ)≤x ∧ x≤B := by
  have h : 4*(n:ℤ)<3*((B:ℤ)+1)^2 := by exact_mod_cast hn
  have v : 3*x^2≤4*(n:ℤ) := by nlinarith [sq_nonneg (x-2*y)]
  constructor
  · by_contra! e; have le : (B:ℤ)+1≤ -x := by omega
    nlinarith [pow_le_pow_left₀ (by positivity : (0:ℤ)≤B+1) le 2]
  · by_contra! e; have le : (B:ℤ)+1≤x := by omega
    nlinarith [pow_le_pow_left₀ (by positivity : (0:ℤ)≤B+1) le 2]

def base (B : ℕ) := fill (box B) (∅ : Std.TreeMap ℕ ℤ)

theorem base_correct (B n : ℕ) (hb : 4*n<3*(B+1)^2) :
    entry (base B) n=(BSDMordellScaling.curve (16:ℚ)).LFunction n := by
  let xs := (box B).filter (fun p ↦ key p==n)
  have no : (coords B).Nodup := List.Nodup.map (by intro x y he; dsimp at he; omega) List.nodup_range
  have nd : xs.Nodup := ((no.filter _).product (no.filter _)).filter _
  let fiber := (leadE_fiber n).filter (fun w ↦ w.1%3=1 ∧ w.2%3=0)
  have eq : xs.toFinset=fiber := by
    ext ⟨x,y⟩
    simp only [xs,box,fiber,List.mem_toFinset,List.mem_filter,Finset.mem_filter,beq_iff_eq,leadE_mem_fiber]
    rw [show (x,y)∈(slice B 1).product (slice B 0) ↔ x∈slice B 1 ∧ y∈slice B 0 from List.mem_product]
    simp only [slice,List.mem_filter,beq_iff_eq]
    change (((x∈coords B ∧ x%3=1) ∧ (y∈coords B ∧ y%3=0)) ∧ (x^2-x*y+y^2).toNat=n) ↔ _
    have h0 : 0≤x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
    constructor
    · rintro ⟨⟨⟨_,hx⟩,_,hy⟩,h⟩; exact ⟨by omega,hx,hy⟩
    · rintro ⟨h,hx,hy⟩
      exact ⟨⟨⟨(mem_coords _ _).mpr (bound hb x y h),hx⟩,
        (mem_coords _ _).mpr (bound hb y x (by linarith)),hy⟩,by omega⟩
  have hs : (∑ p ∈ leadE_fiber n, val p) = ∑ p ∈ fiber, val p := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro w _
    by_cases h : w.1%3=1 ∧ w.2%3=0
    · simp only [val,if_pos h]
    · simp only [val,if_neg h]
  rw [BSDFermatCubicCoefficients.coeff]
  change _=∑ p ∈ leadE_fiber n, val p
  rw [hs,←eq,List.sum_toFinset _ nd,base,filled]
  simp only [entry,Std.TreeMap.getD_emptyc,zero_add]
  rfl

private def character (p n : ℕ) : ℤ :=
  if n%p=0 then 0 else if n^(p/2)%p=1 then 1 else -1

private theorem character_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    character p n=BSDIteratedBirch.weight p n := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (n:ZMod p)=0 ↔ n%p=0 := by rw [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  have he : (n:ZMod p)^(p/2)=1 ↔ n^(p/2)%p=1 := by
    rw [←Nat.cast_pow,←(ZMod.val_injective p).eq_iff,ZMod.val_natCast,ZMod.val_one]
  simp only [character,BSDIteratedBirch.weight,hz,he]

def twisted (p : ℕ) (T : Std.TreeMap ℕ ℤ) (n : ℕ) :=
  let value := entry T n
  if value=0 then 0 else character p n*value

theorem correct {p : ℕ} (hp : p.Prime) (B n : ℕ) (hb : 4*n<3*(B+1)^2) :
    twisted p (base B) n=c p n := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [twisted,base_correct B n hb,character_eq hp,BSDIteratedBirch.weight_eq,c,jacobiSym.legendreSym.to_jacobiSym]
  split_ifs with h
  · rw [h,mul_zero]
  · rfl

end BSDFermatCoefficientTable

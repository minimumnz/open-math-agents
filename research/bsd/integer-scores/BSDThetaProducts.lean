import BSDBinaryRepresentations

/-! Signed products of two binary theta series. -/
namespace BSDThetaProducts
open BSDBinaryTheta BSDBinaryRepresentations BSDHalfMomentFrequency
noncomputable section

def dilate (d : ℕ) (F : Form) : Form := ⟨d*F.a,d*F.b,d*F.c⟩

theorem reduced_dilate {d : ℕ} (hd : 0<d) {F : Form} (hF : Reduced F) : Reduced (dilate d F) := by
  obtain ⟨a,b,ba,ac⟩ := hF
  refine ⟨mul_pos (by exact_mod_cast hd) a,mul_nonneg (by positivity) b,?_,?_⟩ <;> dsimp [dilate] <;> gcongr

theorem series_dilate (N d : ℕ) (F : Form) (t : ℝ) :
    series N (dilate d F) t = series N F (d*t) := by
  apply tsum_congr; intro y; apply tsum_congr; intro x
  congr 1; unfold value dilate; push_cast; ring

def convolution (F G : Form) (n : ℕ) : ℤ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (rep F ij.1 : ℤ) * rep G ij.2

theorem product_expansion {N : ℕ} (hN : 0<N) {F G : Form} (hf : Reduced F) (hg : Reduced G)
    {t : ℝ} (ht : 0<t) :
    HasSum (fun n : ℕ ↦ (convolution F G n:ℝ)*Real.exp (-frequency N*n*t)) (series N F t*series N G t) := by
  have a := expansion F hf hN ht
  have b := expansion G hg hN ht
  let u := fun n : ℕ ↦ (rep F n:ℝ)*Real.exp (-frequency N*n*t)
  let v := fun n : ℕ ↦ (rep G n:ℝ)*Real.exp (-frequency N*n*t)
  have sm : Summable (fun p : ℕ × ℕ ↦ u p.1*v p.2) := a.summable.mul_of_nonneg b.summable (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h : HasSum (fun p : ℕ × ℕ ↦ u p.1*v p.2) (series N F t*series N G t) := a.mul b sm
  refine (h.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1+p.2)).congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun p : ℕ × ℕ ↦ p.1+p.2) ⁻¹' {n}) (fun p ↦ u p.1*v p.2),tsum_eq_sum (s:=Finset.HasAntidiagonal.antidiagonal n) (fun p hp ↦ ?_)]
  · unfold convolution; push_cast; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p hp
    have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Set.indicator_of_mem (by simpa [eq] : p ∈ (fun q : ℕ × ℕ ↦ q.1+q.2) ⁻¹' {n})]
    dsimp [u,v]; rw [←eq]; push_cast; rw [show -frequency N*((p.1:ℝ)+p.2)*t= -frequency N*p.1*t+-frequency N*p.2*t by ring,Real.exp_add]; ring
  · apply Set.indicator_of_notMem; simpa using hp

structure Block where
  f : Form
  g : Form
  r : ℕ
  s : ℕ

def Fits (N : ℕ) (B : Block) :=
  Reduced B.f ∧ Reduced B.g ∧ 0<B.r ∧ 0<B.s ∧
  (B.r:ℤ)^2*disc B.f=N ∧ (B.s:ℤ)^2*disc B.g=N

def block (N : ℕ) (B : Block) (t : ℝ) :=
  series N B.f t*series N B.g t -
  ((B.r*B.s:ℕ):ℝ)*series N (dilate (B.r^2) B.f) t*series N (dilate (B.s^2) B.g) t

def coeff (B : Block) (n : ℕ) := convolution B.f B.g n -
  (B.r*B.s:ℕ)*convolution (dilate (B.r^2) B.f) (dilate (B.s^2) B.g) n

theorem block_expansion {N : ℕ} (hN : 0<N) (B : Block) (fit : Fits N B) {t : ℝ} (ht : 0<t) :
    HasSum (fun n : ℕ ↦ (coeff B n:ℝ)*Real.exp (-frequency N*n*t)) (block N B t) := by
  obtain ⟨hf,hg,hr,hs,_,_⟩ := fit
  have h := (product_expansion hN hf hg ht).sub
    ((product_expansion hN (reduced_dilate (pow_pos hr 2) hf) (reduced_dilate (pow_pos hs 2) hg) ht).mul_left ((B.r*B.s:ℕ):ℝ))
  unfold block; rw [mul_assoc ((B.r*B.s:ℕ):ℝ)]
  apply h.congr_fun; intro n; unfold coeff; push_cast; ring

theorem block_transform {N : ℕ} (hN : 0<N) (B : Block) (fit : Fits N B) {t : ℝ} (ht : 0<t) :
    block N B (1/t)= -(t^2*block N B t) := by
  obtain ⟨hf,hg,hr,hs,df,dg⟩ := fit
  have aux (F : Form) (red : Reduced F) (r : ℕ) (pos : 0<r) (hd : (r:ℤ)^2*disc F=N) :
      series N F (1/t) = (r:ℝ)*t*series N F ((r:ℝ)^2*t) ∧
      series N F ((r:ℝ)^2*(1/t)) = t/r*series N F t := by
    have rpos : 0<(r:ℝ) := by exact_mod_cast pos
    have law := fun u (hu : 0<u) ↦ transform hN F red.1 rpos (by exact_mod_cast hd) hu
    refine ⟨law _ ht,?_⟩
    have e := law _ (div_pos ht (pow_pos rpos 2))
    rw [show 1/(t/(r:ℝ)^2)=(r:ℝ)^2*(1/t) by field_simp,
      show (r:ℝ)^2*(t/(r:ℝ)^2)=t by field_simp,
      show (r:ℝ)*(t/(r:ℝ)^2)=t/r by field_simp] at e
    exact e
  obtain ⟨a,b⟩ := aux B.f hf B.r hr df
  obtain ⟨c,d⟩ := aux B.g hg B.s hs dg
  unfold block; simp only [series_dilate,Nat.cast_pow,Nat.cast_mul]
  rw [a,b,c,d]; field_simp; ring

end
end BSDThetaProducts

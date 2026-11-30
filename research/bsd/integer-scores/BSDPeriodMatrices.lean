import Mathlib

/-! Matrices (a b; 2c d) of determinant one in the coordinate 4r on the level-32
cusps. The weighted transpose exchanges the two parabolic generators. -/
namespace BSDPeriodMatrices

@[ext] structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq, Inhabited

def unit : Mat := ⟨1,0,0,1⟩
def mul (m n : Mat) : Mat := ⟨m.a*n.a+2*m.b*n.c,m.a*n.b+m.b*n.d,
  m.c*n.a+m.d*n.c,2*m.c*n.b+m.d*n.d⟩
def adj (m : Mat) : Mat := ⟨m.a,m.c,m.b,m.d⟩
def det (m : Mat) := m.a*m.d-2*m.b*m.c

theorem assoc (m n h : Mat) : mul (mul m n) h=mul m (mul n h) := by
  ext <;> simp only [mul] <;> ring
@[simp] theorem mul_unit (m : Mat) : mul m unit=m := by cases m; simp [mul,unit]
@[simp] theorem unit_mul (m : Mat) : mul unit m=m := by cases m; simp [mul,unit]
@[simp] theorem adj_unit : adj unit=unit := rfl
@[simp] theorem adj_adj (m : Mat) : adj (adj m)=m := rfl
theorem adj_mul (m n : Mat) : adj (mul m n)=mul (adj n) (adj m) := by
  ext <;> simp only [mul,adj] <;> ring
theorem det_mul (m n : Mat) : det (mul m n)=det m*det n := by simp [det,mul]; ring
theorem det_adj (m : Mat) : det (adj m)=det m := by simp [det,adj]; ring

inductive Op | t | ti | u | ui | neg
deriving DecidableEq, Inhabited

def Op.mat : Op → Mat
  | .t => ⟨1,1,0,1⟩
  | .ti => ⟨1,-1,0,1⟩
  | .u => ⟨1,0,1,1⟩
  | .ui => ⟨1,0,-1,1⟩
  | .neg => ⟨-1,0,0,-1⟩

def Op.inv : Op → Op | .t => .ti | .ti => .t | .u => .ui | .ui => .u | .neg => .neg
def Op.transpose : Op → Op | .t => .u | .ti => .ui | .u => .t | .ui => .ti | .neg => .neg

@[simp] theorem Op.inv_left (g : Op) : mul g.inv.mat g.mat=unit := by cases g <;> decide
@[simp] theorem Op.inv_right (g : Op) : mul g.mat g.inv.mat=unit := by cases g <;> decide
@[simp] theorem Op.transpose_mat (g : Op) : g.transpose.mat=adj g.mat := by cases g <;> rfl
@[simp] theorem Op.det (g : Op) : det g.mat=1 := by cases g <;> decide

def matrix : List Op → Mat
  | [] => unit
  | g::w => mul g.mat (matrix w)

theorem matrix_append (v w : List Op) : matrix (v++w)=mul (matrix v) (matrix w) := by
  induction v with
  | nil => simp [matrix]
  | cons g v ih => simp [matrix,ih,assoc]

theorem matrix_adj (w : List Op) : matrix (w.reverse.map Op.transpose)=adj (matrix w) := by
  induction w with
  | nil => rfl
  | cons g w ih => simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,matrix_append,matrix,mul_unit,ih,Op.transpose_mat,adj_mul]

@[simp] theorem matrix_det (w : List Op) : det (matrix w)=1 := by
  induction w with
  | nil => decide
  | cons g w ih => simp [matrix,det_mul,ih]

private theorem translate (b : ℤ) : ∃ w, matrix w=⟨1,b,0,1⟩ := by
  induction b using Int.induction_on with
  | zero => exact ⟨[],rfl⟩
  | succ b ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨.t::w,by simp [matrix,hw,Op.mat,mul]⟩
  | pred b ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨.ti::w,by simp [matrix,hw,Op.mat,mul]; ring⟩

/-- Euclidean generation of the full group, including the two possible central signs. -/
theorem exists_word (m : Mat) (h : det m=1) : ∃ w, matrix w=m := by
  have reduce (g : Op) (hred : (mul g.mat m).a.natAbs + (mul g.mat m).c.natAbs < m.a.natAbs + m.c.natAbs) :
      ∃ w, matrix w=m := by
    obtain ⟨w,hw⟩ := exists_word (mul g.mat m) (by simp [det_mul,h])
    exact ⟨g.inv::w,by rw [matrix,hw,← assoc,g.inv_left,unit_mul]⟩
  obtain ⟨a,b,c,d⟩ := m
  change a*d-2*b*c=1 at h
  by_cases hc : c=0
  · subst c
    simp only [mul_zero,sub_zero] at h
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact translate b
    · obtain ⟨w,hw⟩ := translate (-b)
      exact ⟨.neg::w,by simp [matrix,hw,Op.mat,mul]⟩
  · have ha : a≠0 := by
      rintro rfl
      have he : (2:ℤ)∣1 := ⟨-(b*c),by linear_combination -h⟩
      omega
    by_cases ac : a*c≥0
    · by_cases k : c.natAbs≥a.natAbs
      · apply reduce .ui; simp [Op.mat,mul]
        rcases lt_or_gt_of_ne ha with l|l <;> rcases lt_or_gt_of_ne hc with r|r <;> first | omega | nlinarith
      · apply reduce .ti; simp [Op.mat,mul]
        rcases lt_or_gt_of_ne ha with l|l <;> rcases lt_or_gt_of_ne hc with r|r <;> first | omega | nlinarith
    · by_cases k : c.natAbs≥a.natAbs
      · apply reduce .u; simp [Op.mat,mul]
        rcases lt_or_gt_of_ne ha with l|l <;> rcases lt_or_gt_of_ne hc with r|r <;> first | omega | nlinarith
      · apply reduce .t; simp [Op.mat,mul]
        rcases lt_or_gt_of_ne ha with l|l <;> rcases lt_or_gt_of_ne hc with r|r <;> first | omega | nlinarith
termination_by m.a.natAbs+m.c.natAbs

/-- Reduction of a positive integral symmetric form of determinant one. -/
theorem factor_symmetric (a x n : ℤ) (ha : 0<a) (hn : 0<n) (h : a*n-2*x^2=1) :
    ∃ w, mul (matrix w) (adj (matrix w)) = ⟨a,x,x,n⟩ := by
  let m : Mat := ⟨a,x,x,n⟩
  have reduce (g : Op) (a' x' n' : ℤ)
      (H : mul (mul g.mat m) (adj g.mat)=⟨a',x',x',n'⟩)
      (ha' : 0<a') (hn' : 0<n') (less : a'+n'<a+n) :
      ∃ w, mul (matrix w) (adj (matrix w))=m := by
    have hdet := congrArg det H
    simp only [det_mul,det_adj,Op.det,one_mul,mul_one] at hdet
    change a*n-2*x*x=a'*n'-2*x'*x' at hdet
    obtain ⟨w,hw⟩ := factor_symmetric a' x' n' ha' hn' (by nlinarith only [hdet,h])
    refine ⟨g.inv::w,?_⟩
    rw [matrix,adj_mul,assoc,← assoc (matrix w),hw,← H]
    simp only [assoc]
    rw [← adj_mul,g.inv_left,adj_unit,mul_unit,← assoc,g.inv_left,unit_mul]
  by_cases hx : x=0
  · subst x; simp at h
    obtain ⟨rfl,rfl⟩ := (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h).resolve_right (by omega)
    exact ⟨[],rfl⟩
  have smaller : 2*x>a ∨ -2*x>a ∨ 2*x>n ∨ -2*x>n := by
    by_contra! hh
    have h1 : 1≤x^2 := by have := sq_pos_of_ne_zero hx; omega
    rcases lt_or_gt_of_ne hx with ht|ht
    · have H := mul_le_mul (show -2*x≤a by omega) (show -2*x≤n by omega) (show 0≤ -2*x by omega) ha.le
      nlinarith only [H,h,h1]
    · have H := mul_le_mul (show 2*x≤a by omega) (show 2*x≤n by omega) (show 0≤2*x by omega) ha.le
      nlinarith only [H,h,h1]
  rcases smaller with s|s|s|s
  · apply reduce .ui a (x-a) (n-4*x+2*a) _ ha _ (by omega)
    · ext <;> simp [m,Op.mat,mul,adj] <;> ring
    · by_contra! H
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha.le H,h,sq_nonneg (x-a)]
  · apply reduce .u a (x+a) (n+4*x+2*a) _ ha _ (by omega)
    · ext <;> simp [m,Op.mat,mul,adj] <;> ring
    · by_contra! H
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha.le H,h,sq_nonneg (x+a)]
  · apply reduce .ti (a-4*x+2*n) (x-n) n _ _ hn (by omega)
    · ext <;> simp [m,Op.mat,mul,adj] <;> ring
    · by_contra! H
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hn.le H,h,sq_nonneg (x-n)]
  · apply reduce .t (a+4*x+2*n) (x+n) n _ _ hn (by omega)
    · ext <;> simp [m,Op.mat,mul,adj] <;> ring
    · by_contra! H
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hn.le H,h,sq_nonneg (x+n)]
termination_by (a+n).toNat
decreasing_by omega

end BSDPeriodMatrices

import BSDLevel92Coordinate

/-! Finite coefficient certificates for arithmetic on integral power series. -/
namespace BSDSturmJets
open PowerSeries
open scoped PowerSeries
noncomputable section

def atIndex (a : Array ℤ) (n : ℕ) : ℤ := a[n]?.getD 0
def Agrees (b : ℕ) (f : ℤ⟦X⟧) (a : Array ℤ) := ∀ n ≤ b, coeff n f=atIndex a n
def euler (f : ℤ⟦X⟧) := X*derivative ℤ f

theorem euler_coeff (f : ℤ⟦X⟧) (n : ℕ) : coeff n (euler f)=n*coeff n f := by
  cases n with
  | zero => simp [euler]
  | succ k => rw [euler,coeff_succ_X_mul,coeff_derivative]; push_cast; ring

def convolution (a c : Array ℤ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), atIndex a j*atIndex c (n-j)

theorem mul {b : ℕ} {f g : ℤ⟦X⟧} {a c d : Array ℤ} (hf : Agrees b f a) (hg : Agrees b g c)
    (table : ∀ i : Fin (b+1), convolution a c i.val=atIndex d i.val) : Agrees b (f*g) d := by
  intro n hn; rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Eq.trans _ (table ⟨n,by omega⟩)
  apply Finset.sum_congr rfl; intro j hj
  have h := Finset.mem_range.mp hj; rw [hf j (by omega),hg (n-j) (by omega)]

theorem sub {b : ℕ} {f g : ℤ⟦X⟧} {a c d : Array ℤ} (hf : Agrees b f a) (hg : Agrees b g c)
    (table : ∀ i : Fin (b+1), atIndex a i.val-atIndex c i.val=atIndex d i.val) : Agrees b (f-g) d := by
  intro n hn; rw [map_sub,hf n hn,hg n hn]; exact table ⟨n,by omega⟩

theorem add {b : ℕ} {f g : ℤ⟦X⟧} {a c d : Array ℤ} (hf : Agrees b f a) (hg : Agrees b g c)
    (table : ∀ i : Fin (b+1), atIndex a i.val+atIndex c i.val=atIndex d i.val) : Agrees b (f+g) d := by
  intro n hn; rw [map_add,hf n hn,hg n hn]; exact table ⟨n,by omega⟩

theorem scale {b : ℕ} {f : ℤ⟦X⟧} {a d : Array ℤ} (hf : Agrees b f a) (c : ℤ)
    (table : ∀ i : Fin (b+1), c*atIndex a i.val=atIndex d i.val) : Agrees b (C c*f) d := by
  intro n hn; rw [coeff_C_mul,hf n hn]; exact table ⟨n,by omega⟩

theorem log_deriv {b : ℕ} {f : ℤ⟦X⟧} {a d : Array ℤ} (hf : Agrees b f a)
    (table : ∀ i : Fin (b+1), (i.val:ℤ)*atIndex a i.val=atIndex d i.val) : Agrees b (euler f) d := by
  intro n hn; rw [euler_coeff,hf n hn]; exact table ⟨n,by omega⟩

end
end BSDSturmJets

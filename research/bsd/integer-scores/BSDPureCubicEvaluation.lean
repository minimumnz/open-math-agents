import BSDPureCubicIdealParity

/-! Reduce integers of the pure cubic field at a prescribed root of two. -/
namespace BSDPureCubicEvaluation
open BSDPureCubicField BSDPureCubicIntegers

@[ext] structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq, Repr

def Coeff.atRoot {p : ℕ} (v : Coeff) (r : ZMod p) : ZMod p := v.a+v.b*r+v.c*r^2
noncomputable def Coeff.elem (v : Coeff) := element v.a v.b v.c

noncomputable section

private noncomputable def coord (z : R) : Coeff :=
  let h := coordinates z
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.choose⟩

private theorem coord_eq (z : R) : (coord z).elem=z :=
  (coordinates z).choose_spec.choose_spec.choose_spec.symm

private theorem coord_elem (a b c : ℤ) : coord (element a b c)=⟨a,b,c⟩ := by
  have h := unique (coord_eq (element a b c))
  exact Coeff.ext_iff.mpr h

noncomputable def reduction {p : ℕ} (r : ZMod p) (hr : r^3=2) : R →+* ZMod p where
  toFun z := (coord z).atRoot r
  map_zero' := by rw [show (0:R)=element 0 0 0 by simp [element],coord_elem]; simp [Coeff.atRoot]
  map_one' := by rw [show (1:R)=element 1 0 0 by simp [element],coord_elem]; simp [Coeff.atRoot]
  map_add' z w := by
    obtain ⟨a,b,c,rfl⟩ := coordinates z
    obtain ⟨x,y,t,rfl⟩ := coordinates w
    have add : element a b c+element x y t=element (a+x) (b+y) (c+t) := by unfold element; push_cast; ring
    rw [add,coord_elem,coord_elem,coord_elem]; dsimp [Coeff.atRoot]; push_cast; ring
  map_mul' z w := by
    obtain ⟨a,b,c,rfl⟩ := coordinates z
    obtain ⟨x,y,t,rfl⟩ := coordinates w
    rw [product,coord_elem,coord_elem,coord_elem]; dsimp [Coeff.atRoot]; push_cast
    linear_combination -(b*t+c*y+c*t*r)* (hr)

theorem reduce_elem {p : ℕ} {r : ZMod p} (hr : r^3=2) (v : Coeff) :
    reduction r hr v.elem=v.atRoot r := by change (coord _).atRoot r=_; rw [Coeff.elem,coord_elem]

theorem reduce_linear {p : ℕ} {r : ZMod p} (hr : r^3=2) (k s : ℤ) :
    reduction r hr (element k s 0)=(k:ZMod p)+s*r := by
  simpa [Coeff.elem,Coeff.atRoot] using reduce_elem hr (⟨k,s,0⟩ : Coeff)

theorem reduce_root {p : ℕ} {r : ZMod p} (hr : r^3=2) : reduction r hr root=r := by
  simpa [element] using reduce_linear hr 0 1

/-- A generator with absolute norm p cuts out exactly the kernel at its residue root. -/
theorem generator_dvd {p : ℕ} [hp : Fact p.Prime] {r : ZMod p} (hr : r^3=2) (v : Coeff)
    (norm : (normForm v.a v.b v.c).natAbs=p) (zero : v.atRoot r=0)
    {z : R} (hz : reduction r hr z=0) : v.elem ∣ z := by
  let I := Ideal.span {v.elem}
  have ni : I.absNorm=p := by rw [Ideal.absNorm_span_singleton,Coeff.elem,norm_int]; exact norm
  have prime : Prime I := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm (ni ▸ hp.out))
  have mx := (Ideal.isPrime_of_prime prime).isMaximal prime.ne_zero
  have eq := mx.eq_of_le (RingHom.ker_ne_top (reduction r hr))
    ((Ideal.span_singleton_le_iff_mem _).mpr (by change reduction r hr v.elem=0; rwa [reduce_elem]))
  exact Ideal.mem_span_singleton.mp (show z∈I from eq.symm ▸ (show z∈RingHom.ker (reduction r hr) from hz))

end
end BSDPureCubicEvaluation

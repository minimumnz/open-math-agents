"""Assemble the outer prefix up to overlap .45 and join it to the wider curvature proof."""
from fractions import Fraction as F
from pathlib import Path
import json

root = Path(__file__).resolve().parent
def q(x):
    return f'({x.numerator}/{x.denominator})'

nodes = []
prefix = []
used = 0
def visit(tree,l,u,i):
    global used
    if l >= F(45,100):
        return False
    name=f'prefix_{i}'
    if 'box' in tree:
        row=tree['box']
        proof=f'checkedBoxAt {row["a"]} {row["b"]} (by decide +kernel) (by decide +kernel) Box.leaf_{used:03d}'
        used+=1
    else:
        mid=(l+u)/2
        left=visit(tree['split']['left'],l,mid,i*2)
        right=visit(tree['split']['right'],mid,u,i*2+1)
        if not (left and right):
            return False
        prefix.pop()
        prefix.pop()
        proof=f'checkedSplit (m := {q(mid)}) (by decide +kernel) prefix_{2*i} prefix_{2*i+1}'
    nodes.append(f'private theorem {name} : CheckedRange {q(l)} {q(u)} :=\n  {proof}')
    prefix.append((name,l,u))
    return True

visit(json.loads((root/'partitions.json').read_text())['full'],F(1,1000),F(49,100),1)
assert used==100 and all(x[2]==y[1] for x,y in zip(prefix,prefix[1:]))
imports=['import WideGrid','import MeshAssembly','import NumericalRate']
imports += [f'import OuterGroup{i:03d}' for i in range(20)]
helper="""
private theorem range_outer {l u : ℚ} (h : CheckedRange l u) (pos : 0<l) (upper : u≤1/2)
    {γ b : ℝ} (hg : gammaLo≤γ) (hb : b∈Icc (l:ℝ) u) (x y : ℝ) : score γ b x y<cutoff := by
  obtain ⟨mesh,all⟩ := h
  obtain ⟨a,c,v,w,lo,ab,bc,hi,box⟩ := mesh.cover all hb
  exact (certified_box_bound ((show 0<(l:ℝ) by exact_mod_cast pos).trans_le lo) ab bc
    (hi.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr upper)) hg v w x y).trans_lt box

private theorem prefix_outer {γ b : ℝ} (hg : gammaLo≤γ) (hb : b∈Icc (0.001:ℝ) 0.45) (x y : ℝ) :
    score γ b x y<cutoff := by
"""
for i,(name,l,u) in enumerate(prefix):
    if i<len(prefix)-1:
        helper+=f'  by_cases cut{i} : b≤{q(u)}\n  · '
    else:
        helper+='  '
    helper+=f'apply range_outer {name} (by norm_num) (by norm_num) hg _ x y\n'
    indent='    ' if i<len(prefix)-1 else '  '
    helper+=indent+'constructor <;> push_cast <;> linarith [hb.1,hb.2]\n'

src=(root/'Assumption.lean').read_text()
start=src.index('  have floor :=',src.index('theorem variational_conclusion_of_mesh'))
body=src[start:src.index('theorem variational_conclusion (',start)]
a=body.index('  have outer (');b=body.index('  have middle',a)
body=body[:a]+body[b:]
body=body.replace('obtain ⟨v,hv,central,hessian⟩ := certified_central_optimum mem',
'''obtain ⟨v,hv,central⟩ := WideCentral.wide_optimum mem
  obtain ⟨v₀,hv₀,_,hessian⟩ := certified_central_optimum mem''')
body=body.replace('  · exact hessian','  · have matchV := first v₀ |>.mp hv₀\n    simpa [matchV] using hessian')
body=body.replace('0.49','0.45').replace('(outer _','(prefix_outer mem.1').replace('(outer (1-b)','(prefix_outer (b := 1-b) mem.1')
body=body.replace('exact central _ ⟨le_of_not_gt left,by linarith⟩','exact central _ ⟨le_of_not_gt left,by linarith⟩')
final='''theorem compact_assumption_1_5 :
    ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v := by
  obtain ⟨c,hc,unique,win⟩ := critical_window critical_low_numeric critical_high_numeric
  exact ⟨c,hc,unique,fun _ h => compact_variation (win h)⟩

theorem compact_numerical_rate : FriendlyGraph.numericalRate :=
  FriendlyGraph.numericalRate_of_variation compact_assumption_1_5

#print axioms compact_assumption_1_5
#print axioms compact_numerical_rate
end FriendlyGaussian'''
src='\n'.join(imports)+'\n\n/-! # A 100-leaf numerical certificate using central curvature on [.45,.55] -/\n\nnamespace FriendlyGaussian\nopen Real Set\n'
src+='\n\n'.join(nodes)+'\n'+helper+'\nprivate theorem compact_variation {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) : ∃ v, VariationalConclusion γ v := by\n'+body+final+'\n'
(root/'CompactAssumption.lean').write_text(src)
print('outer comparisons:',used,'contiguous checked ranges:',len(prefix))

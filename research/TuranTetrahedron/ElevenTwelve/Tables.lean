import Frame
import SixRoot

/-! Soundness of explicit relabelling tables and their connection to link covers. -/
namespace Tetrahedron
open Finset
abbrev Rows := List (Finset ℕ × List (ℕ × ℕ))
def tableValid (n : ℕ) (build : Finset ℕ → Family) (targets : List Family) (rows : Rows) :=
  ∀ r∈rows, (∀ q∈r.2, q.1<n ∧ q.2<n) ∧ relabel (swaps r.2) (build r.1) ∈ targets

theorem read_table {n build targets rows} (h : tableValid n build targets rows) {M}
    (hm : M∈(rows : Rows).map Prod.fst) : ∃ T∈targets, isCopy n (build M) T := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact ⟨_,(h r hr).2,_,swaps_fix _ _ (h r hr).1,rfl⟩

def rootBuild (M : Finset ℕ) : Family := ((range 6).powersetCard 3).filter (fun t => code t ∉ M)

theorem root_cover (F : Family) (h : Valid (range 6) F) (sz : F.card=14) :
    ∃ M∈SixRoot.outcomes, rootBuild M=F := by
  let P := (range 6).powersetCard 3
  let M := (P \ F).image code
  have sub : F ⊆ P := fun t ht => mem_powersetCard.mpr (h.1 t ht)
  have size : M.card=6 := by
    rw [card_image_of_injective _ code_inj,card_sdiff_of_subset sub,sz,show P.card=20 by decide]
  have data : ∀ c ∈ SixRoot.clauses, ∃ K ∈ (range 6).powersetCard 4,
      ∀ t ∈ K.powersetCard 3, code t ∈ c := by decide +kernel
  apply Exists.intro M
  constructor
  · apply SixRoot.enumerate _ size
    intro c hc
    obtain ⟨K,hK,faces⟩ := data c hc
    obtain ⟨hs,ks⟩ := mem_powersetCard.mp hK
    obtain ⟨t,ht,out⟩ := not_subset.mp (h.2 K hs ks)
    have tp : t ∈ P := mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans hs,(mem_powersetCard.mp ht).2⟩
    exact ⟨_,mem_image_of_mem _ (mem_sdiff.mpr ⟨tp,out⟩),faces _ ht⟩
  · ext t
    change (t ∈ P.filter (fun p => code p ∉ M)) ↔ t ∈ F
    simp [M,code_inj.eq_iff]; exact ⟨fun z => z.2 z.1, fun ht => ⟨sub ht,fun _ => ht⟩⟩

theorem extension_table {n count budget oldCount : ℕ} {B F : Family}
    (h : Valid (range (n+1)) F) (size : F.card=count) (base : deleteAt F n=B)
    (bsize : B.card=oldCount) (ar : oldCount+n.choose 2=budget+count)
    {cs : List CoverProof.Clause} {good : List (Finset ℕ)}
    (checked : ∀ M : Finset ℕ, M.card=budget → CoverProof.Hits M cs → M∈good)
    (face : ∀ c∈cs, ∃ t∈B, ∀ p∈t.powersetCard 2, code p∈c)
    {targets : List Family} {rows : Rows} (eq : good=rows.map Prod.fst)
    (renames : tableValid (n+1) (addLink n B) targets rows) :
    ∃ T∈targets, isCopy (n+1) F T := by
  have z := link_size h
  rw [size,base,bsize,ar] at z
  obtain ⟨T,hT,equiv⟩ := read_table renames (eq ▸ checked (linkMask n F) (by omega) (link_hits h _ (base ▸ face)))
  have part := link_partition h
  rw [base] at part
  exact ⟨T,hT,part ▸ equiv⟩
end Tetrahedron

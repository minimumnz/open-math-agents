import BSDFermatRankOneCertificate

/-! Eighteen certified rank-one models in nine rational three-isogeny pairs. -/
namespace BSDFermatLocalExamples
open BSDFermatRankOneCertificate BSDMordellCompanions

def certificates : List Certificate := [
  ⟨-23,false,2392/9,116380/27,7,5,64,8⟩,
  ⟨29,false,-116/9,16820/27,7,5,80,16⟩,
  ⟨-35,false,585,14125,13,11,96,16⟩,
  ⟨41,false,41/4,8405/8,7,5,128,48⟩,
  ⟨-47,false,2961/25,2209/125,7,11,176,32⟩,
  ⟨53,false,-3604/49,483148/343,7,5,160,48⟩,
  ⟨65,false,185,3275,7,11,224,24⟩,
  ⟨77,false,3124/9,189244/27,13,5,304,48⟩,
  ⟨-95,true,3540,211500,7,11,336,48⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem verified : ∀ v∈certificates, arithmetic v=true ∧ analytic v=true := by decide +kernel

theorem rank_one_models {D : ℤ} (h : D∈[(-23:ℤ),29,-35,41,-47,53,65,77,-95]) :
    AtRank (16*(D:ℚ)^3) 1 ∧ AtRank (-432*(D:ℚ)^3) 1 := by
  have mem : D∈certificates.map Certificate.D := h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ar,an⟩ := verified v hv
  have e : (base v:ℚ)=16*(v.D:ℚ)^3 := by simp [base]
  have e' : -27*(base v:ℚ)= -432*(v.D:ℚ)^3 := by rw [e]; ring
  rw [←e,←e']
  exact sound v ar an

end BSDFermatLocalExamples

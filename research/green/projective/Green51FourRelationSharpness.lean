import Green51FourRelationAvoidance
import Green51SubdivisionExamples

/-! # Sharp projective width on an infinite sequence of odd girths -/

namespace Green51FourCuts
open Finset Green51GirthFrame Green53ParityThreshold Green51ProjectiveWords

theorem width_sharp (s:ℕ) :
    let g := 3*(2*s+1)
    ∃ D C:Finset (Fin (14*s+3) → F),D.card=Green51Nullity.rank D+4 ∧
      ShortestOddCircuit D C ∧ C.card=g ∧
      ∀ k,MapsTo (fun d:D => (d:(Fin (14*s+3) → F))) k ↔ 2*k+1+2*((g/3+2)/3)≤g := by
  classical
  obtain ⟨v,total,count,⟨C,short,len⟩,maps⟩ := Green51OddSubdivision.ordinary_examples s
  let D := univ.map v
  change ∃ D C:Finset (Fin (14*s+3) → F),_
  have eq : (D:Set (Fin (14*s+3) → F))=Set.range v := by ext a;simp [D]
  have dim : Green51Nullity.rank D=14*s+3 := by
    rw [Green51Nullity.rank,eq,total,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have budget : D.card=Green51Nullity.rank D+4 := by
    rw [dim,show D=univ.map v from rfl,card_map,card_univ,count];omega
  have iff (k:ℕ) : MapsTo (fun d:D => (d:(Fin (14*s+3) → F))) k ↔ MapsTo v k := by
    constructor
    · rintro ⟨f,p⟩
      exact ⟨f,fun x j => p x ⟨v j,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩⟩
    · rintro ⟨f,p⟩
      refine ⟨f,fun x d => ?_⟩
      obtain ⟨j,_,eq⟩ := mem_map.mp d.property
      simpa [←eq] using p x j
  refine ⟨D,C,budget,short,len,fun k => (iff k).trans ((maps k).trans ?_)⟩
  omega
end Green51FourCuts

#print axioms Green51FourCuts.width_sharp

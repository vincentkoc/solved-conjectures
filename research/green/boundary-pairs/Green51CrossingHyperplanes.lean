import Green51SingleDeletion
import Green51AllHyperplaneCounts

/-! # Detecting a hyperplane from a single missing point -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Finset Green51HyperplaneForms
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

theorem crossing_size {l m : V →ₗ[F] F} (pl : l≠0) (pm : m≠0) (diff : l≠m) :
    4*(plane m \ plane l).card=Fintype.card V := by
  classical
  let f := l.prod m
  obtain ⟨x,lx,mx⟩ := separates pl diff
  obtain ⟨y,my,ly⟩ := separates pm diff.symm
  have surj : Function.Surjective f := by
    rintro ⟨a,b⟩
    refine ⟨a • x+b • y, Prod.ext ?_ ?_⟩
    · change l (a • x+b • y)=a
      simp [map_add,map_smul,lx,ly]
    · change m (a • x+b • y)=b
      simp [map_add,map_smul,mx,my]
  let fiber := fun t : F × F => {z : V // f z=t}
  have sizes (t : F × F) : Fintype.card (fiber t)=Fintype.card (fiber 0) := by
    obtain ⟨b,hb⟩ := surj t
    let e : fiber 0 ≃ fiber t := (Equiv.addRight b).subtypeEquiv (fun z => by simp [map_add,hb])
    exact Fintype.card_congr e.symm
  have model : ↥(plane m \ plane l) ≃ fiber (1,0) := by
    apply Equiv.subtypeEquivRight
    intro z
    simp only [mem_sdiff,mem_plane]
    change m z=0 ∧ ¬l z=0 ↔ (l z,m z)=(1,0)
    rcases bit (l z) with a|a <;> simp [a]
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at total
  change (∑ t, Fintype.card (fiber t)) = Fintype.card V at total
  simp_rw [sizes] at total
  have fixed : (plane m \ plane l).card=Fintype.card (fiber 0) := by
    rw [←Fintype.card_coe,sizes (1,0) |>.symm]
    exact Fintype.card_congr model
  rw [fixed]
  simpa [show Fintype.card (F×F)=4 by decide] using total

theorem almost_contains_only {l m : V →ₗ[F] F} (pl : l≠0) (pm : m≠0) (diff : l≠m)
    (T : Finset V) (thin : 4*((off l T).card+1)<Fintype.card V) :
    1 < (plane m \ T).card := by
  classical
  have sub : plane m \ plane l ⊆ (off l T) ∪ (plane m \ T) := by
    intro z hz
    obtain ⟨hm,hl⟩ := mem_sdiff.mp hz
    by_cases hT : z∈T
    · exact mem_union_left _ ((mem_off ..).2 ⟨hT,(bit _).resolve_left (fun h => hl ((mem_plane ..).2 h))⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hm,hT⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  have size := crossing_size pl pm diff
  omega

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.crossing_size
#print axioms Green51BoundaryPairs.almost_contains_only

import CunninghamBranchingPresieve
import CunninghamBranchingDescendants

/-! The two monochromatic paths are admissible, and re-rooting on either
preserves exactly its remaining monochromatic descendants. -/
namespace CunninghamChain.Branching
open Finset

def candidates (first : Bool) (k : ℕ) := (range k).image (spine first)

theorem candidate_data (first : Bool) (k : ℕ) : (candidates first k).card=k ∧
    candidates first k⊆tree k ∧ Admissible (candidates first k) := by
  have inj : Function.Injective (spine first) := fun _ _ h => congrArg Prod.fst h
  refine ⟨(card_image_of_injective _ inj).trans (card_range k),?_,?_⟩
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact mem_tree.mpr ⟨(mem_range.mp hj).le,spine_valid _ _⟩
  · intro p pr
    cases first
    · refine ⟨0,?_⟩
      intro u hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      simpa [value,spine,shift,slope] using pr.not_dvd_one
    · refine ⟨p-2,?_⟩
      intro u hu dv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      have pos : 0<(2:ℕ)^j := by positivity
      have id : value (p-2) (spine true j)+1=2^j*p := by
        simp only [value,slope,shift,spine,if_true]
        have ep : p-2+2=p := Nat.sub_add_cancel pr.two_le
        have ej : 2^j-1+1=2^j := by omega
        nlinarith [congrArg (fun z : ℕ => 2^j*z) ep]
      have sum : p∣value (p-2) (spine true j)+1 := id ▸ dvd_mul_left _ _
      exact pr.not_dvd_one ((Nat.dvd_add_iff_right dv).mpr sum)

theorem spinal_coordinates (first : Bool) (U : Finset Node) (ne : U.Nonempty)
    (onPath : ∀ u∈U,u=spine first u.1) :
    ∃ d : ℕ,∃ K : Finset ℕ, spine first d∈U ∧ K.card=U.card ∧ 0∈K ∧
      ∀ v : Node,append (spine first d) v∈U ↔ v=spine first v.1 ∧ v.1∈K := by
  classical
  let I := U.image Prod.fst
  let d := I.min' (ne.image Prod.fst)
  have dm : d∈I := min'_mem ..
  have low {u : Node} (hu : u∈U) : d≤u.1 := min'_le _ _ (mem_image_of_mem _ hu)
  obtain ⟨t,ht,td⟩ := mem_image.mp dm
  have root : spine first d∈U := by rw [←td,←onPath t ht];exact ht
  let coord := fun u : Node => u.1-d
  let K := U.image coord
  have inj : Set.InjOn coord (U : Set Node) := by
    intro u hu v hv eq
    have l := low hu
    have r := low hv
    change u.1-d=v.1-d at eq
    have same : u.1=v.1 := by omega
    exact (onPath u hu).trans ((congrArg (spine first) same).trans (onPath v hv).symm)
  refine ⟨d,K,root,card_image_of_injOn inj,?_,?_⟩
  · exact mem_image.mpr ⟨t,ht,by change t.1-d=0;omega⟩
  · intro v
    constructor
    · intro hit
      have eq := onPath _ hit
      refine ⟨(append_spine_iff first d v).mp eq,mem_image.mpr ⟨_,hit,?_⟩⟩
      change d+v.1-d=v.1
      omega
    · rintro ⟨sp,dep⟩
      obtain ⟨u,hu,level⟩ := mem_image.mp dep
      change u.1-d=v.1 at level
      have l := low hu
      have h : d+v.1=u.1 := by omega
      rw [(append_spine_iff first d v).mpr sp,h,←onPath u hu]
      exact hu

#print axioms candidate_data
#print axioms spinal_coordinates
end CunninghamChain.Branching

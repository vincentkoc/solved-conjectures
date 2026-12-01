import Green51LowRankPolynomialGraphSumsets

/-! # arbitrary common additive shears preserve all omission counts -/

open scoped Pointwise

open Finset Green51CubicOmissions Green51FibreBalance Green51TwistedGraphs
open scoped Classical

namespace Green51CompressedCubicRows

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem common_shear_mem (f : I → K → K) (H : K →+ K) (h y : K) :
    (h,y+H h) ∈ missed (fun i x => f i x+H x) ↔ (h,y) ∈ missed f := by
  have eq i x : (f i x+H x)+(f i (x+h)+H (x+h))=f i x+f i (x+h)+H h := by
    rw [map_add,show (f i x+H x)+(f i (x+h)+(H x+H h)) =
      f i x+f i (x+h)+H h+(H x+H x) by abel,CharTwo.add_self_eq_zero,add_zero]
  rw [mem_missed,mem_missed]
  simp only [eq,add_left_inj]

theorem common_shear_card [DecidableEq K] (f : I → K → K) (H : K →+ K) :
    (graphMisses (fun i x => f i x+H x)).card=(graphMisses f).card := by
  classical
  let T (p : K×K) : K×K := (p.1,p.2+H p.1)
  have inv : Function.Involutive T := by
    rintro ⟨h,y⟩
    change (h,y+H h+H h)=(h,y)
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have changeMem (p : K×K) : T p ∈ missed (fun i x => f i x+H x) ↔ p ∈ missed f :=
    common_shear_mem f H p.1 p.2
  have image : missed (fun i x => f i x+H x)=(missed f).image T := by
    ext p
    constructor
    · intro hp
      exact mem_image.mpr ⟨T p,(changeMem (T p)).mp (by rwa [inv p]),inv p⟩
    · intro hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
      exact (changeMem v).mpr hv
  rw [actual_graph_count,actual_graph_count,image,card_image_of_injective _ inv.injective]

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.common_shear_mem
#print axioms Green51CompressedCubicRows.common_shear_card

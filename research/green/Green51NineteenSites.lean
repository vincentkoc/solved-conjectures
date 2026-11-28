import Green51CompletionModels
import Green51RelationPermutations

/-! # Systematic coordinates for the nineteen-point affine relation spaces -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51TenDimensions
open Green51SystematicChecks
open Green51FrameRows Green51FrameMaps Green51FrameGrowth Green51CompletionModels
open Green51PairedTypes (directions)
open scoped Pointwise
set_option autoImplicit false
namespace Green51NineteenRelations
local notation "F" => ZMod 2

def site (k : Fin 23) (i : Fin 19) := point 12 ((labels (extra k)).getD i.val 0)
def generator (k : Fin 23) (i : Fin 6) : Cube 19 :=
  let x := (extra k).getD i.val 0
  point 19 (2^(13+i.val) + 2*x + (1+Green51SystematicChecks.bitCount x 12)%2)

private theorem data (k : Fin 23) : (labels (extra k)).length=19 ∧
    (∀ i : Fin 19,(labels (extra k)).getD i.val 0<4096) ∧
    Function.Injective (fun i : Fin 19 => (labels (extra k)).getD i.val 0) := by
  fin_cases k <;> decide +kernel

theorem site_injective (k : Fin 23) : Function.Injective (site k) := by
  intro i j h
  exact (data k).2.2 (Green51TwentyCodeModels.decode_injective (n:=12) ((data k).2.1 i) ((data k).2.1 j) h)

theorem site_image (k : Fin 23) : univ.image (site k)=model k := by
  let l := labels (extra k)
  have len : l.length=19 := (data k).1
  ext x
  change x∈univ.image (site k) ↔ x∈(l.map (point 12)).toFinset
  simp only [mem_image,mem_univ,true_and,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val<l.length := by omega
    exact ⟨_,List.getElem_mem hi,by simp [site,l,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa [l] using hi)]⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    refine ⟨⟨j,by omega⟩,?_⟩
    change point 12 (l.getD j 0)=point 12 l[j]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]

theorem contains (k : Fin 23) (j : Fin 13) : ∃ i,site k i=vertex j := by
  have h := spanning (extra k) (mem_image_of_mem vertex (mem_univ j))
  change vertex j∈model k at h
  rw [←site_image] at h
  simpa using h

private theorem full_directions (A : Finset (Cube 12)) (mem : ∀ j : Fin 13,vertex j∈A) :
    directions A=⊤ := by
  apply top_unique
  rw [←(Pi.basisFun F (Fin 12)).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  have ax : Pi.single i (1:F)∈A := mem i.succ
  have oz : (0:Cube 12)∈A := mem 0
  exact Submodule.subset_span (show Pi.single i (1:F)∈A+A from by
    simpa only [add_zero] using add_mem_add ax oz)

theorem dimension (k : Fin 23) : Module.finrank F (augmented (site k)).ker=6 := by
  let A := univ.image (site k)
  have mem (j : Fin 13) : vertex j∈A := by
    obtain ⟨i,h⟩ := contains k j
    exact h ▸ mem_image_of_mem (site k) (mem_univ i)
  have top := full_directions A mem
  have hr := Green51SixteenOrbits.augmented_rank (0:Fin 19) (site k)
  change Module.finrank F (augmented (site k)).range=1+Module.finrank F (directions A) at hr
  rw [top,finrank_top] at hr
  have hk := (augmented (site k)).finrank_range_add_finrank_ker
  rw [show Module.finrank F (Cube 12)=12 by simp [Cube]] at hr
  rw [show Module.finrank F (Cube 19)=19 by simp [Cube],hr] at hk
  omega

end Green51NineteenRelations
#print axioms Green51NineteenRelations.site_image
#print axioms Green51NineteenRelations.site_injective
#print axioms Green51NineteenRelations.dimension

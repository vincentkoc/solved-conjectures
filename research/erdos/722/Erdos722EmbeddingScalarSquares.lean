import Erdos722ThreeCommonDirections

/-! An arbitrary bijection of the scalar alphabets transports every
row, column and the diagonal. Extending the coordinate map by infinity
gives pencil embeddings into all larger binary spaces over four scalars. -/
namespace Erdos722.OffPencil
open Finset OnePoint TransversalGrids SublinePencils SublineEmbeddings
open scoped Classical

theorem path_reindex {S T K L : Type*} [Fintype S] [Fintype T]
    (e : S ≃ T) (u : OnePoint K ↪ OnePoint L) (h : S → K) (k : T → L)
    (hi : u ∞=∞) (hf : ∀ s : S,u (↑(h s))=↑(k (e s))) :
    (pathBlock h).map u=pathBlock k := by
  classical
  rw [pathBlock,pathBlock,map_insert,hi]
  congr 1
  ext p
  simp only [mem_map,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨e s,(hf s).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨↑(h (e.symm t)),⟨e.symm t,rfl⟩,by rw [hf,e.apply_symm_apply]⟩

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

omit [DecidableEq K] [Fintype K] in
theorem grid_injection (e : E ≃ F) (o v w : K) (O V W : L)
    (ba : Function.Bijective (point E o v w)) (bb : Function.Injective (point F O V W)) :
    ∃ u : OnePoint K ↪ OnePoint L,u ∞=∞ ∧ gridPass E F o v w u := by
  let P := Equiv.ofBijective _ ba
  let f := (P.symm.trans (e.prodCongr e)).toEmbedding.trans ⟨point F O V W,bb⟩
  let u : OnePoint K ↪ OnePoint L := f.optionMap
  have chart (i j : E) : u (↑(point E o v w (i,j)))=↑(point F O V W (e i,e j)) := by
    change (↑(point F O V W ((e.prodCongr e) (P.symm (P (i,j))))) : OnePoint L)=_
    rw [P.symm_apply_apply]
    rfl
  let g (i j : E) := point E o v w (i,j)
  let G (i j : F) := point F O V W (i,j)
  have inD (B : Finset (OnePoint L)) (hB : B∈gridBlocks G) := (pencil_grid_subset F O V W bb B hB).1
  refine ⟨u,rfl,?_⟩
  intro B hb
  rcases (grid_membership g).mp hb with rfl|⟨j,rfl⟩|⟨i,rfl⟩
  · rw [show (diagonalBlock g).map u=diagonalBlock G from path_reindex e u _ _ rfl (fun i ↦ chart i i)]
    exact inD _ ((grid_membership G).mpr (Or.inl rfl))
  · rw [show (rowBlock g j).map u=rowBlock G (e j) from path_reindex e u _ _ rfl (fun i ↦ chart i j)]
    exact inD _ ((grid_membership G).mpr (Or.inr (Or.inl ⟨_,rfl⟩)))
  · rw [show (colBlock g i).map u=colBlock G (e i) from path_reindex e u _ _ rfl (chart i)]
    exact inD _ ((grid_membership G).mpr (Or.inr (Or.inr ⟨_,rfl⟩)))

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.path_reindex
#print axioms Erdos722.OffPencil.grid_injection

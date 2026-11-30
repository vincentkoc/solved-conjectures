import Erdos722SteinerPoissonComparison

/-! Transport of the literal overlap histogram and of point loads along a bijection. -/
namespace Erdos722.SparseTarget
open Finset Equiv GlobalOverlap PoissonOverlap
open scoped Classical
noncomputable section
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem conjugate_block (e : X ≃ Y) (g : Perm X) (A : Finset X) :
    (A.map e.toEmbedding).map (e.permCongr g).toEmbedding = (A.map g.toEmbedding).map e.toEmbedding := by
  rw [map_map,map_map]
  congr 1
  ext x
  simp

theorem common_transport (e : X ≃ Y) (D T : Finset (Finset X)) (g : Perm X) :
    common (D.map e.finsetCongr.toEmbedding) (T.map e.finsetCongr.toEmbedding) (e.permCongr g)=common D T g := by
  have row : (D.map e.finsetCongr.toEmbedding).image (map (e.permCongr g).toEmbedding) =
      (D.image (map g.toEmbedding)).map e.finsetCongr.toEmbedding := by
    simp only [map_eq_image,image_image]
    exact image_congr fun A _ => conjugate_block e g A
  rw [common,common,row,←map_inter,card_map]

theorem histogram_transport [Fintype X] [Fintype Y] (e : X ≃ Y) (D T : Finset (Finset X)) (j : ℕ) :
    histogram (common (D.map e.finsetCongr.toEmbedding) (T.map e.finsetCongr.toEmbedding)) j =
      histogram (common D T) j := by
  symm
  exact Fintype.sum_equiv e.permCongr _ _ fun g => by simp only [common_transport]

theorem point_load_transport (e : X ≃ Y) (T : Finset (Finset X)) (x : X) :
    pointLoad (T.map e.finsetCongr.toEmbedding) (e x)=pointLoad T x := by
  have eq : (T.map e.finsetCongr.toEmbedding).filter (fun A => e x∈A) = (T.filter fun A => x∈A).map e.finsetCongr.toEmbedding := by
    rw [filter_map]
    congr 1
    ext A
    simp
  rw [pointLoad,eq,card_map,pointLoad]

#print axioms conjugate_block
#print axioms common_transport
#print axioms histogram_transport
#print axioms point_load_transport
end
end Erdos722.SparseTarget

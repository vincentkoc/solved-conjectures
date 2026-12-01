import Green51LineProjectionPairs
import Green51MaskedSeedPruning

/-! # A change of coordinates for each family of parallel lines -/

open scoped Pointwise

open Finset Green51LineProjection Green51MaskLift
open scoped Classical Pointwise

namespace Green51SharedLines

variable {H K : Type*} [AddCommGroup H] [DecidableEq H] [Field K] [DecidableEq K]

def shear (s : K) : H × (K × K) ≃+ (H × K) × K where
  toFun z := (project s z,z.2.1)
  invFun z := (z.1.1,(z.2,z.1.2+s*z.2))
  left_inv := by rintro ⟨h,x,y⟩; simp [project]
  right_inv := by rintro ⟨⟨h,y⟩,x⟩; simp [project]
  map_add' := by
    rintro ⟨h,x,y⟩ ⟨i,a,b⟩
    change ((h+i,(y+b)-s*(x+a)),x+a)=((h+i,(y-s*x)+(b-s*a)),x+a)
    rw [mul_add]; abel

theorem shear_graph (s x : K) (b : H × (K × K)) :
    ((shear s) (graph s x + b)).1=project s b := by
  rw [map_add]
  change (0+b.1,(s*x-s*x)+(b.2.2-s*b.2.1))=_
  simp [project]

theorem zero_fibre {s : K} {D : Finset (H × (K × K))}
    (safe : ∀ x : K,(0,(x,s*x)) ∉ D) :
    ∀ d ∈ D.map (shear s).toEquiv.toEmbedding,d.1≠0 := by
  intro d hd
  obtain ⟨⟨h,x,y⟩,mem,rfl⟩ := mem_map.mp hd
  intro hit
  change (h,y-s*x)=(0,0) at hit
  have hz : h=0 := congrArg Prod.fst hit
  have yz : y=s*x := sub_eq_zero.mp (congrArg Prod.snd hit)
  exact safe x (by simpa [hz,yz] using mem)

theorem shear_fibres (s : K) (D : Finset (H × (K × K))) (j : H × K) :
    ((D.map (shear s).toEquiv.toEmbedding).filter fun d => d.1=j).card =
      (D.filter fun z => project s z=j).card := by
  suffices eq : (D.map (shear s).toEquiv.toEmbedding).filter (fun d => d.1=j) =
      (D.filter fun z => project s z=j).map (shear s).toEquiv.toEmbedding by
    rw [eq,card_map]
  ext d
  constructor
  · intro hd
    obtain ⟨hm,eq⟩ := mem_filter.mp hd
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hm
    exact mem_map.mpr ⟨z,mem_filter.mpr ⟨hz,eq⟩,rfl⟩
  · intro hd
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hd
    exact mem_filter.mpr ⟨mem_map.mpr ⟨z,(mem_filter.mp hz).1,rfl⟩,(mem_filter.mp hz).2⟩

end Green51SharedLines

#print axioms Green51SharedLines.shear_graph
#print axioms Green51SharedLines.zero_fibre
#print axioms Green51SharedLines.shear_fibres

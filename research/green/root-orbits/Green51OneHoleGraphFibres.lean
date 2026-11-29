import Green51PuncturedFibreSums

/-! # Completing a punctured binary fibre by the graph of a map with surjective derivatives -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51FibreGraphs
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def graphRow (f : W → V) := pack fun w => {f w}
def originRow (W : Type*) [AddCommGroup W] [Fintype W] [DecidableEq W] (C : Finset V) := ({0}:Finset W)×ˢC

theorem graph_card (f : W → V) : (graphRow f).card=Fintype.card W := by simp [graphRow,pack_card]

theorem origin_card (C : Finset V) : (originRow W C).card=C.card := by simp [originRow]

theorem graph_square (f : W → V) (good : Complete f) (w : W) (v : V) :
    (w,v)∈graphRow f+graphRow f ↔ w≠0 ∨ v=0 := by
  have eq : shifted f (fun _ => ({0}:Finset V))=fun w => {f w} := by funext w; simp [shifted]
  have h := lift_exact good (fun _ => ({0}:Finset V)) (fun _ => mem_singleton_self _) w v
  simpa only [eq,singleton_add_singleton,add_zero,mem_singleton,exists_const,graphRow] using h

theorem origin_square (C : Finset V) (w : W) (v : V) :
    (w,v)∈originRow W C+originRow W C ↔ w=0 ∧ v∈C+C := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,h₁,⟨c,d⟩,h₂,eq⟩ := mem_add.mp h
    obtain ⟨za,hb⟩ := mem_product.mp h₁
    obtain ⟨zc,hd⟩ := mem_product.mp h₂
    obtain rfl := mem_singleton.mp za
    obtain rfl := mem_singleton.mp zc
    exact ⟨by simpa using (congrArg Prod.fst eq).symm,mem_add.mpr ⟨b,hb,d,hd,congrArg Prod.snd eq⟩⟩
  · rintro ⟨rfl,h⟩
    obtain ⟨b,hb,d,hd,rfl⟩ := mem_add.mp h
    exact mem_add.mpr ⟨(0,b),mem_product.mpr ⟨mem_singleton_self _,hb⟩,
      (0,d),mem_product.mpr ⟨mem_singleton_self _,hd⟩,Prod.ext (zero_add _) rfl⟩

theorem graph_sum (f : W → V) (C : Finset V) :
    originRow W C + graphRow f=pack (shifted f (fun _ => C)) := by
  ext ⟨w,v⟩
  rw [pack_mem]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,h₁,⟨c,d⟩,h₂,eq⟩ := mem_add.mp h
    obtain ⟨za,hb⟩ := mem_product.mp h₁
    obtain rfl := mem_singleton.mp za
    have dc : d=f c := by simpa only [graphRow,pack_mem,mem_singleton] using h₂
    have cw : c=w := by simpa using congrArg Prod.fst eq
    subst c
    exact mem_image.mpr ⟨b,hb,by simpa [dc,add_comm] using congrArg Prod.snd eq⟩
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact mem_add.mpr ⟨(0,b),mem_product.mpr ⟨mem_singleton_self _,hb⟩,
      (w,f w),by simp [graphRow,pack_mem],Prod.ext (zero_add _) (add_comm _ _)⟩

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.graphRow
#print axioms Green51OneHoleRoots.originRow
#print axioms Green51OneHoleRoots.graph_card
#print axioms Green51OneHoleRoots.origin_card
#print axioms Green51OneHoleRoots.graph_square
#print axioms Green51OneHoleRoots.origin_square
#print axioms Green51OneHoleRoots.graph_sum

import Green51RelabelledCellLaw

/-! # Relabelling the unused points of a finite partition -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical
namespace Green51BalancedOmissions
variable {X : Type*} [DecidableEq X]

def residual_shuffle (R : Finset X) (h : Equiv.Perm R) : Equiv.Perm X :=
  Equiv.Perm.extendDomain (p:=fun x => x∈R) h.symm (Equiv.refl R)

theorem shuffle_fixed (R : Finset X) (h : Equiv.Perm R) (B : Finset X)
    (sep : Disjoint B R) : B.map (residual_shuffle R h).toEmbedding=B := by
  classical
  have fix (b : X) (hb : b∈B) : residual_shuffle R h b=b :=
    Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun hr => Finset.disjoint_left.mp sep hb hr)
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
    simpa only [Equiv.coe_toEmbedding,fix b hb] using hb
  · intro hx
    exact mem_map.mpr ⟨x,hx,fix x hx⟩

theorem shuffle_image (R C : Finset X) (sub : C⊆R) (h : Equiv.Perm R) :
    C.map (residual_shuffle R h).toEmbedding = relabel_cell R h (C.subtype (·∈R)) := by
  classical
  let e : R ↪ X := Function.Embedding.subtype _
  have eq' : (C.subtype (·∈R)).map e=C := subtype_map_of_mem fun x hx => sub hx
  nth_rw 1 [←eq']
  unfold relabel_cell
  rw [map_map,map_map]
  congr 1
  apply DFunLike.ext
  intro x
  change residual_shuffle R h x.val=(h.symm x).val
  exact Equiv.Perm.extendDomain_apply_image (p:=fun x => x∈R) h.symm (Equiv.refl R) x

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.residual_shuffle
#print axioms Green51BalancedOmissions.shuffle_fixed
#print axioms Green51BalancedOmissions.shuffle_image

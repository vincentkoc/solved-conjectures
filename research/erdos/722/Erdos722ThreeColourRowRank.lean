import Erdos722PureDirectionSpaces

/-! # Rank of the simultaneous system of three colour equations -/
namespace Erdos722.ThreeColourRows

variable {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]

def restrictedRows (U V T : Submodule (ZMod 2) X) : (U × (V × T)) →ₗ[ZMod 2] X×X where
  toFun q := ((q.1:X)+q.2.2,(q.2.1:X)+q.2.2)
  map_add' _ _ := by apply Prod.ext <;> dsimp <;> abel
  map_smul' _ _ := by apply Prod.ext <;> dsimp <;> simp [smul_add]

theorem restricted_range (U V T : Submodule (ZMod 2) X) : (restrictedRows U V T).range=rows U V T := by
  ext ⟨x,y⟩
  rw [mem_rows]
  constructor
  · rintro ⟨⟨u,v,t⟩,eq⟩
    exact ⟨u,u.prop,v,v.prop,t,t.prop,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro ⟨u,hu,v,hv,t,ht,rfl,rfl⟩
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩,⟨t,ht⟩),rfl⟩

private theorem twice (x : X) : x+x=0 := by
  rw [←two_smul (ZMod 2),show (2:ZMod 2)=0 by decide,zero_smul]

def kernelDiagonal (U V T : Submodule (ZMod 2) X) :
    ↥(U ⊓ V ⊓ T) →ₗ[ZMod 2] (restrictedRows U V T).ker where
  toFun z := ⟨(⟨z.val,z.prop.1.1⟩,⟨z.val,z.prop.1.2⟩,⟨z.val,z.prop.2⟩),Prod.ext (twice z.val) (twice z.val)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernelDiagonal_bijective (U V T : Submodule (ZMod 2) X) :
    Function.Bijective (kernelDiagonal U V T) := by
  constructor
  · intro a b eq
    exact Subtype.ext (congrArg (fun z : (restrictedRows U V T).ker => (z.val.1:X)) eq)
  · rintro ⟨⟨u,v,t⟩,eq⟩
    have cancel (a : X) (z : a+t=0) : a=(t:X) := by
      calc a = a+((t:X)+t) := by rw [twice,add_zero]
           _ = _ := by rw [←add_assoc,z,zero_add]
    have a : (u:X)=(t:X) := cancel _ (congrArg Prod.fst eq)
    have b : (v:X)=(t:X) := cancel _ (congrArg Prod.snd eq)
    refine ⟨⟨t,⟨⟨a ▸ u.prop,b ▸ v.prop⟩,t.prop⟩⟩,?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext a.symm) (Prod.ext (Subtype.ext b.symm) rfl)

theorem rows_rank [FiniteDimensional (ZMod 2) X] (U V T : Submodule (ZMod 2) X) :
    Module.finrank (ZMod 2) (rows U V T)+Module.finrank (ZMod 2) ↥(U⊓V⊓T)=
      Module.finrank (ZMod 2) U+Module.finrank (ZMod 2) V+Module.finrank (ZMod 2) T := by
  let e := LinearEquiv.ofBijective (kernelDiagonal U V T) (kernelDiagonal_bijective U V T)
  rw [←restricted_range,e.finrank_eq,(restrictedRows U V T).finrank_range_add_finrank_ker]
  simp only [Module.finrank_prod,Nat.add_assoc]

#print axioms restricted_range
#print axioms kernelDiagonal_bijective
#print axioms rows_rank
end Erdos722.ThreeColourRows

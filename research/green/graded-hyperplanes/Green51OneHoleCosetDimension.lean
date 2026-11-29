import Green51SingleHoleAffineSumsets
import Green51AffineHyperplaneFibres
import Green51LocalFlats

/-! # The exact maximum affine dimension in a single-deletion sumset -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Green51HyperplaneForms Green51HyperplaneRoots Green51FibreGraphs Green51LocalFlats Finset Module
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] [Module.Finite F V]

theorem one_hole_dimension (d : ℕ) (dim : finrank F V=d+2) (large : 2<Fintype.card V)
    (B : Finset V) (u : V) (hu : u≠0) (only : B+B=univ.erase u) :
    maxCosetDim F (F×V) (modified B : Set (F×V)) = d+1 := by
  have ambient : finrank F (F×V)=d+3 := by rw [Module.finrank_prod,Module.finrank_self,dim]; omega
  apply le_antisymm
  · by_contra! more
    obtain ⟨W,p,hr,sub⟩ := (le_iff_coset (d:=d+2) (by omega) _).mp (by omega :
        d+2 ≤ maxCosetDim F (F×V) (modified B : Set (F×V)))
    obtain ⟨l,hl,h⟩ := coset_is_fibre W (by rw [hr,ambient]) p
    obtain ⟨z,eq,missing⟩ := affine_hole large B u hu only l hl (l p)
    exact missing (sub ((h z).mp eq))
  · obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one F hu
    have surj : Function.Surjective f := fun t => ⟨t • u,by simp [map_smul,hf]⟩
    have rank := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self,dim] at rank
    let j := (LinearMap.inr F F V).comp f.ker.subtype
    have inj : Function.Injective j := by
      intro x y eq
      exact Subtype.ext (congrArg Prod.snd eq)
    apply (le_iff_coset (d:=d+1) (by omega) _).mpr
    refine ⟨j.range,(0:F×V),?_,?_⟩
    · rw [j.finrank_range_of_inj inj]; omega
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      have fx : f x=0 := x.property
      have neq : x.val ≠ u := fun eq => zero_ne_one (fx.symm.trans (eq ▸ hf))
      change (0 : F×V)+ (0,x.val) ∈ modified B
      rw [zero_add, show modified B=slab (insert 0 (B+B)) B from split_square B]
      simp [slab,pack_mem,only,neq]

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.one_hole_dimension

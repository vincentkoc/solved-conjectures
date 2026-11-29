import Green51AffineFibreObstruction
import Green51PairedExceptionCounts

/-! # Deleting a sole missing direction leaves no affine hyperplane -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Green51HyperplaneForms Green51HyperplaneRoots Green51FibreGraphs Finset
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

theorem affine_hole (large : 2<Fintype.card V) (B : Finset V) (u : V) (hu : u≠0)
    (only : B+B=univ.erase u) (l : (F×V) →ₗ[F] F) (hl : l≠0) (s : F) :
    ∃ z : F×V, l z=s ∧ z∉modified B := by
  by_contra! all
  rw [show modified B=slab (insert 0 (B+B)) B from split_square B] at all
  let g := l.comp (LinearMap.inr F F V)
  let t := l (1,0)
  have on (x : V) : l (0,x) = g x := rfl
  have offv (x : V) : l (1,x)=t+g x := by
    change l (1,x)=l (1,0)+l (0,x)
    rw [←map_add]
    simp
  have offB (x : V) (hx : l (1,x)=s) : x∈B := by
    simpa [slab,pack_mem] using all (1,x) hx
  by_cases zero : g=0
  · have vanish (x : V) : g x=0 := by rw [zero]; rfl
    rcases bit s with rfl|rfl
    · have h := all (0,u) ((on u).trans (vanish u))
      simpa [only,slab,pack_mem,hu] using h
    · have ht : t=1 := (bit _).resolve_left (fun h => hl (LinearMap.ext fun ⟨a,x⟩ => by
        rcases bit a with rfl|rfl <;> simp [on,offv,vanish,h]))
      have pos (x : V) : x∈B := offB x (by rw [offv,ht,vanish,add_zero])
      have mem : u∈B+B := mem_add.mpr ⟨0,pos _,u,pos _,zero_add _⟩
      simpa [only] using mem
  · apply no_complete_fibre large B u only g zero (t+s)
    intro x hx
    exact offB x (by rw [offv,hx,←add_assoc,ZModModule.add_self,zero_add])

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.affine_hole

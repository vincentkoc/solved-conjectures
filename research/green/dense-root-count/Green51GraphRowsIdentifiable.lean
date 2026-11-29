import Green51GraphAlternativeRoots
import Green51TranslatedRootRows

/-! # Recovering a row labelling from the sumset of a punctured fibre and its graph -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Green51BoundaryPairs Green51FibreGraphs Finset
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem translate_no_period {C : Finset V} {u : V} (hole : C+C=univ.erase u) :
    Function.Injective (fun x : V => {x}+C) := by
  intro x y eq
  have squares := congrArg (fun S => S+C) eq
  change ({x}+C)+C=({y}+C)+C at squares
  rw [add_assoc,add_assoc,hole] at squares
  have missing : x+u∉({x}:Finset V)+univ.erase u := by
    rw [add_single_mem,←add_assoc,ZModModule.add_self,zero_add]
    exact notMem_erase _ _
  rw [squares,add_single_mem] at missing
  have identity : y+(x+u)=u := not_not.mp (fun ne => missing (mem_erase.mpr ⟨ne,mem_univ _⟩))
  rw [←add_assoc] at identity
  have zero : y+x=0 := add_right_cancel (identity.trans (zero_add u).symm)
  exact (add_right_cancel (zero.trans (ZModModule.add_self x).symm)).symm

theorem identifiable {C : Finset V} {u : V} (hole : C+C=univ.erase u) :
    Function.Injective (fun f : W → V => originRow W C+graphRow f) := by
  intro f g eq
  change originRow W C+graphRow f=originRow W C+graphRow g at eq
  rw [graph_sum,graph_sum] at eq
  funext w
  apply translate_no_period hole
  ext y
  have h : (w,y)∈pack (shifted f fun _ => C) ↔ (w,y)∈pack (shifted g fun _ => C) := by rw [eq]
  rw [pack_mem,pack_mem] at h
  have row (a : W→V) : shifted a (fun _ => C) w={a w}+C := by
    ext z
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact add_mem_add (mem_singleton_self _) hv
    · intro hz
      obtain ⟨t,ht,v,hv,rfl⟩ := mem_add.mp hz
      obtain rfl := mem_singleton.mp ht
      exact mem_image.mpr ⟨v,hv,rfl⟩
  simpa only [row] using h

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.translate_no_period
#print axioms Green51ExceptionalRoots.identifiable

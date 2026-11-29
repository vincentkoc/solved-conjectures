import Green51FourRelationGap

/-! # Ten directions from the complete graph on five vertices -/

namespace Green51CompleteFive
open Finset Green53ParityThreshold Green51CriticalColours Green51Nullity
open scoped Classical Pointwise
abbrev V := Fin 4 → F
def vertices : Finset V := insert 0 (univ.image (fun i:Fin 4 => Pi.single i 1))
def edges : Finset V := (vertices+vertices).erase 0

theorem counts : vertices.card=5 ∧ edges.card=10 := by decide +kernel

theorem low_rank : rank edges=4 := by
  let U := Submodule.span F (edges:Set V)
  have all (i:Fin 4) : Pi.single i (1:F)∈edges := by revert i;decide +kernel
  have top : U=⊤ := by
    apply top_unique
    intro v _
    have eq : v=∑ i:Fin 4,v i • Pi.single i (1:F) := by
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
    rw [eq]
    exact U.sum_mem (fun i _ => U.smul_mem _ (Submodule.subset_span (all i)))
  change Module.finrank F U=4
  rw [top,finrank_top]
  simp

theorem no_colour : ¬Colourable edges := by
  rintro ⟨l,h⟩
  have inj : Set.InjOn l (vertices:Set V) := by
    intro x hx y hy eq
    by_contra ne
    have e : x+y∈edges := mem_erase.mpr ⟨fun z => ne (add_right_cancel (z.trans (ZModModule.add_self y).symm)),add_mem_add hx hy⟩
    exact h _ e (by rw [map_add,eq,ZModModule.add_self])
  have le := card_le_univ (vertices.image l)
  rw [card_image_of_injOn inj,counts.1] at le
  have n : Fintype.card Pair=4 := by decide
  omega

theorem missing_triplet : ∀ x∈edges,∀ y∈edges,∀ z∈edges,
    ¬(x+y∈edges ∧ x+z∈edges ∧ y+z∈edges ∧ x+y+z∈edges) := by decide +kernel

theorem no_fano : ¬HasFano edges := by
  rintro ⟨U,dim,all⟩
  let T := Fin 3 → F
  have td : Module.finrank F T=3 := by simp [T]
  let l := LinearEquiv.ofFinrankEq T U (td.trans dim.symm)
  let j : T →ₗ[F] V := U.subtype.comp l.toLinearMap
  have ji : Function.Injective j := Subtype.val_injective.comp l.injective
  have good (w:T) (nz:w≠0) : j w∈edges :=
    all _ (l w).property (fun e => nz (ji (e.trans j.map_zero.symm)))
  let a:T := Pi.single 0 1
  let b:T := Pi.single 1 1
  let c:T := Pi.single 2 1
  have pos : a≠0 ∧ b≠0 ∧ c≠0 ∧ a+b≠0 ∧ a+c≠0 ∧ b+c≠0 ∧ a+b+c≠0 := by
    dsimp [a,b,c,T];decide +kernel
  obtain ⟨pa,pb,pc,pab,pac,pbc,pabc⟩ := pos
  exact missing_triplet _ (good a pa) _ (good b pb) _ (good c pc) ⟨by simpa using good _ pab,
    by simpa using good _ pac,by simpa using good _ pbc,by simpa using good _ pabc⟩
end Green51CompleteFive

#print axioms Green51CompleteFive.V
#print axioms Green51CompleteFive.vertices
#print axioms Green51CompleteFive.edges
#print axioms Green51CompleteFive.counts
#print axioms Green51CompleteFive.low_rank
#print axioms Green51CompleteFive.no_colour
#print axioms Green51CompleteFive.missing_triplet
#print axioms Green51CompleteFive.no_fano

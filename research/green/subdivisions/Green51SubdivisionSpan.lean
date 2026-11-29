import Green51BinarySubdivision

/-! # Distinct generators and the span of a series extension -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold
open scoped Classical
variable {J U : Type*} [Fintype J] [DecidableEq J] [AddCommGroup U] [Module F U]

theorem direction_injective (v : J → U) (inj : Function.Injective v) (nz : ∀ j,v j ≠ 0) (m:ℕ) :
    Function.Injective (direction v m) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ h
  have eq := congrArg Prod.fst h
  cases a with
  | none =>
    cases b with
    | none =>
      have jk : v j=v k := by simpa [direction] using eq
      rw [inj jk]
    | some i => exact (nz j (by simpa [direction] using eq)).elim
  | some i =>
    cases b with
    | none => exact (nz k (by simpa [direction] using eq.symm)).elim
    | some l =>
      have val := congrArg (fun z:Group U J m => z.2 j i) h
      by_contra diff
      have diff' : (k,some l) ≠ ((j,some i):Slot J m) := Ne.symm diff
      simp only [direction,Prod.mk.injEq,Option.some_ne_none,false_and,and_false,ite_false,zero_add,if_pos rfl] at val
      have diff2 : ¬(k=j ∧ l=i) := by rintro ⟨rfl,rfl⟩;exact diff' rfl
      simp_all

theorem private_sum (v:J → U) (m:ℕ) (y:J → Fin m → F) :
    (∑ j : J, ∑ i : Fin m, y j i • direction v m (j,some i))=(0,y) := by
  apply Prod.ext
  · simp [Prod.fst_sum,direction]
  · funext j i
    simp only [Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,direction]
    simp [mul_ite,Finset.sum_ite_eq',ite_and]

theorem spans (v : J → U) (all : ∀ x : U,x=0 ∨ ∃ j,v j=x) (m:ℕ) :
    Submodule.span F (Set.range (direction v m))=⊤ := by
  classical
  let W := Submodule.span F (Set.range (direction v m))
  have mem (q:Slot J m) : direction v m q∈W := Submodule.subset_span ⟨q,rfl⟩
  refine top_le_iff.mp ?_
  rintro ⟨x,y⟩ _
  have a : (x,0)∈W := by
    obtain rfl|⟨j,rfl⟩ := all x
    · exact W.zero_mem
    · have eq := block_sum v m {j}
      simp only [sum_singleton] at eq
      exact eq ▸ W.sum_mem (fun q _ => mem q)
  have b : (0,y)∈W := private_sum v m y ▸ W.sum_mem (fun j _ => W.sum_mem (fun i _ => W.smul_mem _ (mem (j,some i))))
  simpa using W.add_mem a b
end Green51OddSubdivision

#print axioms Green51OddSubdivision.direction_injective
#print axioms Green51OddSubdivision.private_sum
#print axioms Green51OddSubdivision.spans

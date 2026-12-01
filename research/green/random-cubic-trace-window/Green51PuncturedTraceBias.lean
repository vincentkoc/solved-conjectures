import Green51TracePairOrthogonality

/-! # character sums over one nonzero and one unrestricted coefficient -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical

namespace Green51RandomCubicWindow

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem unit_sum (a : K) :
    (∑ x : Kˣ,additive (a*(x:K))) = (if a=0 then (Fintype.card K : ℤ) else 0)-1 := by
  classical
  have eq : (∑ x : Kˣ,additive (a*(x:K))) =
      ∑ x ∈ (univ : Finset K).erase 0,additive (a*x) := by
    refine sum_bij' (s := (univ : Finset Kˣ)) (t := (univ : Finset K).erase 0) (fun (x : Kˣ) _ => (x : K)) (fun x hx => Units.mk0 x (mem_erase.mp hx).1) ?_ ?_ ?_ ?_ ?_
    · intro x hx;exact mem_erase.mpr ⟨x.ne_zero,mem_univ _⟩
    · intro x hx;exact mem_univ _
    · intro x hx;exact Units.ext rfl
    · intro x hx;rfl
    · intro x hx;rfl
  have h := sum_erase_add (univ : Finset K) (fun x => additive (a*x)) (mem_univ (0:K))
  rw [orthogonal] at h
  have value : additive (a*0)=1 := by simp [additive,Green51FibreBalance.sign_zero]
  rw [value] at h
  omega

noncomputable def charSum (s t : K) : ℤ :=
  ∑ α : Kˣ,∑ β : K,additive (s*β+t*(α:K))

theorem bias (s t : K) : charSum s t =
    (if s=0 then (Fintype.card K : ℤ) else 0)*
      ((if t=0 then (Fintype.card K : ℤ) else 0)-1) := by
  classical
  simp only [charSum,additive_sum,←Finset.sum_mul,orthogonal,←Finset.mul_sum,unit_sum]

theorem bias_nonpos {s t : K} (nz : s≠0 ∨ t≠0) : charSum s t ≤ 0 := by
  rw [bias]
  rcases nz with hs | ht
  · simp [hs]
  · by_cases hs : s=0 <;> simp [hs,ht]

end Green51RandomCubicWindow

#print axioms Green51RandomCubicWindow.unit_sum
#print axioms Green51RandomCubicWindow.bias
#print axioms Green51RandomCubicWindow.bias_nonpos

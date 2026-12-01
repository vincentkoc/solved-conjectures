import Green51PowerOrbitRowMultiplicity

/-! # actual omitted displacements and the common-leading coefficient construction -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical

namespace Green51PowerOrbitOptima

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K] [Fintype I]

noncomputable def missing (u b z : I → K) (e : ℕ) : ℕ :=
  (kept (membershipWord (fun i => polynomial (u i) (b i) (z i) e)) 0).card

theorem counted_odd {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (u b z : I → K)
    (nu : ∀ i,u i≠0) (e : ℕ) :
    missing u b z (e+2)=(rows (·^degree e) (cancellationSpace (reciprocalMap u b) (rightMap u 0 0))).card*
      2^Module.finrank F (rightMap u 0 0).ker := by
  have parity : parityVector K I=0 := by
    funext i
    change Algebra.trace F K 1+1=0
    rw [Green51CubicOmissions.odd_trace dim odd,CharTwo.add_self_eq_zero]
  rw [missing,physical_count u b z nu e,parity,sub_zero,orbit_count]

theorem anchor_nullity {m : ℕ} (dim : Module.finrank F K=m) :
    Module.finrank F (rightMap (fun _ : Option I => (1:K)) 0 0).ker = m-1 := by
  let T := Algebra.trace F K
  have ker : (rightMap (fun _ : Option I => (1:K)) 0 0).ker=T.ker := by
    ext x
    constructor
    · intro hx
      have eq := congrFun (show rightMap (fun _ : Option I => (1:K)) 0 0 x=0 from hx) none
      rw [vertical_value] at eq
      exact eq
    · intro hx
      change rightMap (fun _ : Option I => (1:K)) 0 0 x=0
      funext i;rw [vertical_value];exact hx
  have full : T.range=⊤ := LinearMap.range_eq_top.mpr (Algebra.trace_surjective F K)
  have rank := T.finrank_range_add_finrank_ker
  rw [full,finrank_top,Module.finrank_self,dim] at rank
  rw [ker]
  omega

theorem exact_anchor {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (C : K →ₗ[F] (I → F)) (e : ℕ) :
    missing (fun _ => 1) (anchored C) 0 (e+2)=(rows (·^degree e) C.ker).card*2^(m-1) := by
  rw [counted_odd dim odd _ _ _ (fun _ => one_ne_zero) e,every_kernel,anchor_nullity dim]

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.counted_odd
#print axioms Green51PowerOrbitOptima.anchor_nullity
#print axioms Green51PowerOrbitOptima.exact_anchor

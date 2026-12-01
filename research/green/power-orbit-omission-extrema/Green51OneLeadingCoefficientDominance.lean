import Green51WeightedOrbitRankThinning
import Green51OddCubicOmissionWeights

/-! # removing extra leading coefficients improves every positive omission minimum -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51PowerOrbitOptima

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K] [Fintype I]

theorem dominate {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) [Nonempty I]
    (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) :
    ∃ V : Submodule F K,Module.finrank F (K ⧸ V) ≤ Fintype.card I-1 ∧
      (rows (·^degree e) V).card*2^(m-1) ≤ missing u b z (e+2) ∧
      (1 < Module.finrank F (rightMap u 0 0).range → 0 < missing u b z (e+2) →
       (rows (·^degree e) V).card*2^(m-1) < missing u b z (e+2)) := by
  classical
  let A := reciprocalMap u b
  let B := rightMap u 0 0
  let U := cancellationSpace A B
  let r := Module.finrank F B.range
  let t := r-1
  let P : K → K := (·^degree e)
  obtain ⟨i⟩ := ‹Nonempty I›
  have pr : 0 < r := nonzero_vertical u i (nu i)
  have dims := dimension_budget A B
  change Module.finrank F K+r ≤ Module.finrank F U+_ at dims
  rw [show Module.finrank F (I → F)=Fintype.card I by simp] at dims
  have qU := U.finrank_quotient_add_finrank
  have rk := B.finrank_range_add_finrank_ker
  change r+Module.finrank F B.ker=Module.finrank F K at rk
  obtain ⟨V,qV,weak,strong⟩ := thin_budget P (fun h nh => pow_ne_zero _ nh) t U
  have exp : m-1=t+Module.finrank F B.ker := by dsimp [t];omega
  have mult : (rows P V).card*2^(m-1)=(2^t*(rows P V).card)*2^Module.finrank F B.ker := by rw [exp,pow_add];ring
  have count : missing u b z (e+2)=(rows P U).card*2^Module.finrank F B.ker :=
    counted_odd dim odd u b z nu e
  rw [count]
  refine ⟨V,by dsimp [t] at qV;omega,?_,?_⟩
  · change (rows P V).card*2^(m-1) ≤ _
    rw [mult];exact Nat.mul_le_mul_right _ weak
  · intro big positive
    have nonempty : (rows P U).Nonempty := by
      apply card_pos.mp
      by_contra! z
      have eq : (rows P U).card=0 := by omega
      simp [eq] at positive
    have lt := strong (by change 0 < r-1;change 1 < r at big;omega) nonempty
    change (rows P V).card*2^(m-1) < _
    rw [mult]
    exact Nat.mul_lt_mul_of_pos_right lt (by positivity)

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.dominate

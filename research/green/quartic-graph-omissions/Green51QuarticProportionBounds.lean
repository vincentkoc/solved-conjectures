import Green51QuarticOmissionFraction

/-! # Bounds on the least possible omitted proportion -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem proportion_lower {m k : ℕ} (dim : Module.finrank F K=m) (odd : Odd m)
    (P : Fin k → K[X]) (deg : ∀ i,(P i).natDegree ≤ 4) :
    (1:ℝ)/2^k-(k:ℝ)/2^m-4/2^(m/4) ≤
      ((missed (fun i x => (P i).eval x)).card : ℝ)/((2^m-1)*2^m) := by
  have pos : 0 < m := by obtain ⟨j,e⟩ := odd;omega
  exact relative_error pos (elementary_budget dim odd P deg)

theorem attained_upper {m k : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (room : k ≤ m) :
    ∃ P : Fin (k+1) → K[X],(∀ i,(P i).natDegree ≤ 4) ∧
      (2:ℕ)^(k+1)*(missed (fun i x => (P i).eval x)).card ≤ (2^m-1)*2^m := by
  obtain ⟨P,deg,val,_⟩ := polynomial_minimum dim odd room
  refine ⟨P,fun i => (deg i).trans (by decide),?_⟩
  rw [val]
  have pos : 0 < m := by obtain ⟨j,e⟩ := odd;omega
  have adjust : (2^(m-k)-1)*(2:ℕ)^k=2^m-2^k := by
    rw [Nat.sub_mul,one_mul,←pow_add,Nat.sub_add_cancel room]
  have original : (2:ℕ)^(m-1)*2=2^m := by rw [←pow_succ];congr 1;omega
  have basic : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
  calc 2^(k+1)*((2^(m-k)-1)*2^(m-1)) = ((2^(m-k)-1)*2^k)*(2^(m-1)*2) := by rw [pow_succ];ring
       _ = (2^m-2^k)*2^m := by rw [adjust,original]
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left basic _)

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.proportion_lower
#print axioms Green51QuarticGraphs.attained_upper

import Green51FrobeniusMissedVectors
import Green51OddPolynomialCoverSpectrum

/-! # Cubic witnesses attaining the upper bound at every Frobenius depth -/

open scoped Pointwise

open Polynomial Green51FibreBalance Green51CubicOmissions Green51TwistedGraphs
open scoped Classical

namespace Green51ReducedTrace

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem cubic_instance {I : Type*} (r : ℕ) (u a b z : I → K) (i : I) (x : K) :
    graphs r u a b 0 z i x = cubic (u i) (b i) (a i) (z i) x := by
  simp [graphs,shear,part,octicPart,cubic]
  ring

theorem attained (r : ℕ) {m k : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (room : k ≤ m) :
    ∃ u a b : Fin (k+1) → K, ∃ c : ℕ → Fin (k+1) → K, ∃ z : Fin (k+1) → K,
      (2:ℕ)^(k+1)*(missed (graphs r u a b c z)).card ≤ (2^m-1)*2^m := by
  obtain ⟨P,deg,val,_⟩ := polynomial_minimum dim odd room
  let w (j : ℕ) (i : Fin (k+1)) := (P i).coeff j
  refine ⟨w 3,w 1,w 2,0,w 0,?_⟩
  have eq : graphs r (w 3) (w 1) (w 2) 0 (w 0)=(fun i x => (P i).eval x) := by
    funext i x
    rw [cubic_instance,Green51CubicOmissions.polynomial_eval _ (deg i)]
  rw [eq,val]
  have pos : 0 < m := by obtain ⟨j,e⟩ := odd;omega
  have adjust : (2^(m-k)-1)*(2:ℕ)^k=2^m-2^k := by
    rw [Nat.sub_mul,one_mul,←pow_add,Nat.sub_add_cancel room]
  have initial : (2:ℕ)^(m-1)*2=2^m := by rw [←pow_succ];congr 1;omega
  have basic : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
  calc 2^(k+1)*((2^(m-k)-1)*2^(m-1)) = ((2^(m-k)-1)*2^k)*(2^(m-1)*2) := by rw [pow_succ];ring
       _ = (2^m-2^k)*2^m := by rw [adjust,initial]
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left basic _)

end Green51ReducedTrace

#print axioms Green51ReducedTrace.cubic_instance
#print axioms Green51ReducedTrace.attained

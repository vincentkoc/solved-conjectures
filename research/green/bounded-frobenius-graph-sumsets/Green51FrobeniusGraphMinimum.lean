import Green51FrobeniusGraphAttainment

/-! # Least omission counts for a fixed number of graphs and Frobenius terms -/

open scoped Pointwise

open Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51ReducedTrace

variable (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def counts (d k : ℕ) : Set ℕ := {n | ∃ u a b : Fin k → K, ∃ c : ℕ → Fin k → K, ∃ z : Fin k → K,
  (missed (graphs d u a b c z)).card = n}

noncomputable def minimum (d k : ℕ) : ℕ := sInf (counts K d k)

theorem minimum_attained (d k : ℕ) : ∃ u a b : Fin k → K, ∃ c : ℕ → Fin k → K, ∃ z : Fin k → K,
    (missed (graphs d u a b c z)).card = minimum K d k := by
  apply Nat.sInf_mem (s := counts K d k)
  exact ⟨_,0,0,0,0,0,rfl⟩

theorem minimum_le (d : ℕ) {k : ℕ} (u a b : Fin k → K) (c : ℕ → Fin k → K) (z : Fin k → K) :
    minimum K d k ≤ (missed (graphs d u a b c z)).card := by
  apply Nat.sInf_le (s := counts K d k)
  exact ⟨u,a,b,c,z,rfl⟩

theorem minimum_upper (d : ℕ) {r m : ℕ} (dim : Module.finrank F K = m) (odd : Odd m) (room : r ≤ m) :
    (2:ℕ)^(r+1) * minimum K d (r+1) ≤ (2^m-1)*2^m := by
  obtain ⟨u,a,b,c,z,cap⟩ := attained d dim odd room
  exact (Nat.mul_le_mul_left _ (minimum_le K d u a b c z)).trans cap

end Green51ReducedTrace

#print axioms Green51ReducedTrace.minimum_attained
#print axioms Green51ReducedTrace.minimum_le
#print axioms Green51ReducedTrace.minimum_upper

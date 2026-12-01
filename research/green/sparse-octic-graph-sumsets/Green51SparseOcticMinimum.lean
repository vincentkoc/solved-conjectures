import Green51OcticAttainedBound

/-! # The minimum number of missed directions for sparse octic graphs -/

open scoped Pointwise

open Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51TwistedGraphs

variable (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def counts (k : ℕ) : Set ℕ := {n | ∃ u a b d e z : Fin k → K,
  (missed (family u a b d e z)).card = n}

noncomputable def minimum (k : ℕ) : ℕ := sInf (counts K k)

theorem minimum_attained (k : ℕ) : ∃ u a b d e z : Fin k → K,
    (missed (family u a b d e z)).card = minimum K k := by
  apply Nat.sInf_mem (s := counts K k)
  exact ⟨_,0,0,0,0,0,0,rfl⟩

theorem minimum_le {k : ℕ} (u a b d e z : Fin k → K) :
    minimum K k ≤ (missed (family u a b d e z)).card := by
  apply Nat.sInf_le (s := counts K k)
  exact ⟨u,a,b,d,e,z,rfl⟩

theorem minimum_upper {r m : ℕ} (dim : Module.finrank F K = m) (odd : Odd m) (room : r ≤ m) :
    (2:ℕ)^(r+1) * minimum K (r+1) ≤ (2^m-1)*2^m := by
  obtain ⟨u,a,b,d,e,z,cap⟩ := octic_attained dim odd room
  exact (Nat.mul_le_mul_left _ (minimum_le K u a b d e z)).trans cap

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.minimum_attained
#print axioms Green51TwistedGraphs.minimum_le
#print axioms Green51TwistedGraphs.minimum_upper

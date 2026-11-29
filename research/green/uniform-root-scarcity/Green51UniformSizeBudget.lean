import Green51UniformRootCounts

/-! # A subexponential factor depending only on the outside size -/

open scoped Pointwise

namespace Green51RootScarcity
open Green51OneHoleRoots Green51BoundaryPairs Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem ambient_bound {k : ℕ} (pos : 0< k) (large : 1< Fintype.card V) {B : Finset V}
    (one : B∈uniqueRows V k) : Fintype.card V≤ k^2+1 := by
  obtain ⟨sz,u,_,hole⟩ := unique_rows_data pos large B one
  have b := card_add_le (s:=B) (t:=B)
  rw [hole,card_erase_of_mem (mem_univ u),card_univ,sz] at b
  rw [sq]
  omega

def overhead (k : ℕ) := (k+1)^(2*k.sqrt+8)

theorem size_budget {m k : ℕ} (ord : Fintype.card V=8*m) (pos : 0< k) (valid : k≤4*m) :
    (irregularRows V k).card≤ overhead k*((4*m).choose k*2^(3*k/4)) := by
  by_cases ne : (irregularRows V k).Nonempty
  · obtain ⟨B,hB⟩ := ne
    have card := ambient_bound pos (by omega) (mem_filter.mp hB).1
    have small : 8*m≤(k+1)^2 := by rw [ord] at card; nlinarith
    have sq := Nat.sqrt_le_self k
    have bound : (k.sqrt+1)*(8*m)^(k.sqrt+3)*(k+1)≤ overhead k := calc
      _ ≤ (k+1)*((k+1)^2)^(k.sqrt+3)*(k+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left small _))
      _ = overhead k := by
        unfold overhead
        rw [←pow_mul,show 2*k.sqrt+8=2*(k.sqrt+3)+1+1 by omega,pow_succ,pow_succ]
        ring
    exact (uniform_bound ord pos valid).trans (Nat.mul_le_mul_right _ bound)
  · simp [not_nonempty_iff_eq_empty.mp ne]

end Green51RootScarcity

#print axioms Green51RootScarcity.ambient_bound
#print axioms Green51RootScarcity.overhead
#print axioms Green51RootScarcity.size_budget

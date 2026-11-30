import Green86LacunaryDilations

/-! A bound on the number of frequencies in each multiplicative annulus
controls the harmonic row sums, allowing arbitrarily small individual gaps. -/

namespace Green86DyadicFrequencyDensity

open Finset Green86OccupancyProduct Green86LacunaryDilations

def band (A : Finset ℕ) (u v : ℕ) := A.filter fun j => u ≤ j ∧ j < v

def Thin (A : Finset ℕ) (m : ℕ) : Prop :=
  ∀ u : ℕ, 0 < u → (band A u (2*u)).card ≤ m

theorem truncated {A : Finset ℕ} {m : ℕ} (thin : Thin A m) (t i : ℕ) (hi : 0 < i) :
    ∑ j ∈ band A i (2^t*i), (i:ℝ)/j ≤ 2*m := by
  induction t generalizing i with
  | zero =>
    have empty : band A i (2^0*i)=∅ := by ext j; simp [band]
    rw [empty,sum_empty]; positivity
  | succ t ih =>
    let U := band A i (2*i)
    let V := band A (2*i) (2^t*(2*i))
    have one : 1≤2^t := Nat.one_le_pow t 2 (by decide)
    have endpt : 2*i ≤ 2^t*(2*i) := by simpa using Nat.mul_le_mul_right (2*i) one
    have eq : band A i (2^(t+1)*i)=U ∪ V := by
      ext j
      simp only [U,V,band,mem_union,mem_filter,pow_succ,mul_assoc]
      constructor
      · rintro ⟨hj,lo,hi'⟩
        by_cases h : j < 2*i
        · exact Or.inl ⟨hj,lo,h⟩
        · exact Or.inr ⟨hj,by omega,hi'⟩
      · rintro (⟨hj,lo,up⟩|⟨hj,lo,up⟩)
        · exact ⟨hj,lo,up.trans_le endpt⟩
        · exact ⟨hj,by omega,up⟩
    have dis : Disjoint U V := by
      apply disjoint_left.mpr
      intro j h1 h2
      exact (not_lt_of_ge (mem_filter.mp h2).2.1) (mem_filter.mp h1).2.2
    have small : (∑ j ∈ U, (i:ℝ)/j) ≤ m := by
      calc
        _ ≤ ∑ _ ∈ U, (1:ℝ) := by
          apply sum_le_sum
          intro j hj
          have hle := (mem_filter.mp hj).2.1
          exact (div_le_one (by exact_mod_cast (lt_of_lt_of_le hi hle))).mpr (by exact_mod_cast hle)
        _ ≤ _ := by simpa using (show (U.card:ℝ) ≤ m by exact_mod_cast thin i hi)
    have large := ih (2*i) (by omega)
    have id : (∑ j ∈ V, ((2*i:ℕ):ℝ)/j) = 2*∑ j ∈ V, (i:ℝ)/j := by
      rw [mul_sum]
      apply sum_congr rfl; intro j _; push_cast; ring
    change (∑ j ∈ V, ((2*i:ℕ):ℝ)/j) ≤ 2*m at large
    rw [id] at large
    rw [eq,sum_union dis]
    linarith

theorem row_bound {A : Finset ℕ} {m : ℕ} (thin : Thin A m) (i : ℕ) (hi : 0 < i) :
    ∑ j ∈ later A i, (i:ℝ)/j ≤ 2*m := by
  let t := A.sup id + 1
  have inc : later A i ⊆ band A i (2^t*i) := by
    intro j hj
    obtain ⟨hA,hij⟩ := mem_filter.mp hj
    have hsup : j ≤ A.sup id := le_sup (f := id) hA
    have power (s : ℕ) : s < 2^(s+1) := by
      induction s with
      | zero => decide
      | succ s ih => rw [pow_succ]; omega
    have huge : A.sup id < 2^t := power _
    have more : 2^t ≤ 2^t*i := by simpa using Nat.mul_le_mul_left (2^t) hi
    exact mem_filter.mpr ⟨hA,hij.le,hsup.trans_lt (huge.trans_le more)⟩
  exact (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)).trans (truncated thin t i hi)

theorem overlap_of_thin {A : Finset ℕ} {m : ℕ} (thin : Thin A m) (hp : ∀ i∈A, 0 < i) :
    overlap A (1+4*m) := by
  intro i hi
  have r := row_bound thin i (hp i hi)
  push_cast
  linarith

end Green86DyadicFrequencyDensity

#print axioms Green86DyadicFrequencyDensity.band
#print axioms Green86DyadicFrequencyDensity.Thin
#print axioms Green86DyadicFrequencyDensity.truncated
#print axioms Green86DyadicFrequencyDensity.row_bound
#print axioms Green86DyadicFrequencyDensity.overlap_of_thin

import Green51SparseSliceExponentialBound
import Green51UniqueDirectionSlice
import Green51BinomialSizeLaw

/-! # An exponentially small overlap correction to the first incidence count -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51DirectionProfiles Green51ProfileLaws Green51BoundaryPairs Finset Real
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def incidence (q k : ℕ) : ℕ := (8*q-1)*base (2*q) k

theorem finite_slice (q k : ℕ) (order : Fintype.card V=8*q) (pos : 0<k) :
    (selected V {k}).card ≤ incidence q k ∧
    incidence q k ≤ (selected V {k}).card + (8*q-1).choose 2 * (squareP^(2*q)).coeff k ∧
    incidence q k ≤ (uniqueRows V k).card + 2*((8*q-1).choose 2 * (squareP^(2*q)).coeff k) := by
  have h := (histogram q order {k}).1
  rw [←selected_card] at h
  have lo := (graded_exception_count q k order).1
  have u := unique_incidence q k order
  have ne : k≠0 := by omega
  have eq : incidence q k=(8*q-1)*(4*q).choose k * 2^k := by
    simp [incidence,base,←mul_assoc,show 2*(2*q)=4*q by omega]
  rw [eq]
  simpa [Green51ProfileLaws.weight,ne,Ne.symm ne,←mul_assoc] using And.intro h (And.intro lo u)

theorem deficit_cost (q k : ℕ) (order : Fintype.card V=8*q) (pos : 0<k) (bound : k≤4*q)
    {a : ℝ} (a₀ : 0<a) (a₁ : a<1) :
    (1-a)*((incidence q k:ℝ)-(selected V {k}).card) ≤
      ((8*q-1).choose 2:ℝ)*(base (2*q) k:ℝ)*Real.exp (-(a^2*(k:ℝ)^2/(16*q))) := by
  let n := (8*q-1).choose 2
  let c := (squareP^(2*q)).coeff k
  have qpos : 0<Fintype.card V := Fintype.card_pos
  have cap : k≤2*(2*q) := by omega
  have bpos : 0<(base (2*q) k:ℝ) := by exact_mod_cast base_pos (2*q) k cap
  have ex := exponential_bound (2*q) k (by omega) pos cap a₀ a₁
  change (1-a)*((c:ℝ)/base (2*q) k) ≤ _ at ex
  rw [←mul_div_assoc,div_le_iff₀ bpos] at ex
  push_cast at ex
  rw [show (8:ℝ)*(2*q)=16*q by ring] at ex
  have sub : (incidence q k:ℝ)-(selected V {k}).card ≤ (n:ℝ)*c := by
    have h : (incidence q k:ℝ) ≤ (selected V {k}).card + (n:ℝ)*c := by
      exact_mod_cast (finite_slice q k order pos).2.1
    linarith
  calc
    _ ≤ (1-a)*((n:ℝ)*c) := mul_le_mul_of_nonneg_left sub (by linarith)
    _ = n*((1-a)*(c:ℝ)) := by ring
    _ ≤ n*(Real.exp (-(a^2*(k:ℝ)^2/(16*q)))*base (2*q) k) :=
      mul_le_mul_of_nonneg_left ex (Nat.cast_nonneg _)
    _ = _ := by dsimp [n]; ring

end Green51SliceThreshold

#print axioms Green51SliceThreshold.incidence
#print axioms Green51SliceThreshold.finite_slice
#print axioms Green51SliceThreshold.deficit_cost

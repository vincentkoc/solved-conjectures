import Green58PrimeSumMatching
import HosoyaCoincidencePrimeWeights

/-! Residue histograms of the original sets and the reflected second summand. -/

namespace Green58ReflectedResidueProfiles
open Finset Green58PrimeSumMatching Arxiv.«2211.10788».HosoyaLargerSieve
open scoped Classical
noncomputable section

def cell {R : Type*} (f : ℕ → R) (A : Finset ℕ) (r : R) : ℝ :=
  ∑ a ∈ A, if f a=r then 1 else 0

theorem integrate {R : Type*} [Fintype R] (f : ℕ → R) (A : Finset ℕ) (g : R → ℝ) :
    ∑ r, cell f A r*g r = ∑ a ∈ A, g (f a) := by
  simp only [cell, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul]

theorem total {R : Type*} [Fintype R] (f : ℕ → R) (A : Finset ℕ) :
    ∑ r, cell f A r = A.card := by simpa using integrate f A (fun _ => 1)

theorem product_sum {R : Type*} [Fintype R] (f g : ℕ → R) (A B : Finset ℕ) :
    ∑ r, cell f A r*cell g B r =
      ∑ a ∈ A, ∑ b ∈ B, if g b=f a then (1:ℝ) else 0 := by
  simpa only [cell] using integrate f A (cell g B)

theorem same_side {p : ℕ} [NeZero p] (S : Finset ℕ) (f : ℕ → ZMod p)
    (hf : ∀ a b, f b=f a ↔ a ≡ b [MOD p]) :
    ∑ r, (cell f S r)^2 = ∑ a ∈ S, ∑ b ∈ S, matched p a b := by
  simp only [pow_two, product_sum, matched, hf]

theorem residue_cast (p a b : ℕ) : ((b:ZMod p)=a) ↔ a ≡ b [MOD p] := by
  rw [eq_comm, ZMod.natCast_eq_natCast_iff]

theorem reflected_cast (p a b : ℕ) : (-(b:ZMod p)=a) ↔ p ∣ a+b := by
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

theorem opposite_sides {p : ℕ} [NeZero p] (A B : Finset ℕ) :
    ∑ r, cell (fun a : ℕ => (a:ZMod p)) A r*cell (fun b : ℕ => -(b:ZMod p)) B r =
      matchCount A B p := by
  rw [product_sum]
  simp only [reflected_cast, matchCount, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  split <;> simp_all

#print axioms Green58ReflectedResidueProfiles.cell
#print axioms Green58ReflectedResidueProfiles.integrate
#print axioms Green58ReflectedResidueProfiles.total
#print axioms Green58ReflectedResidueProfiles.product_sum
#print axioms Green58ReflectedResidueProfiles.same_side
#print axioms Green58ReflectedResidueProfiles.residue_cast
#print axioms Green58ReflectedResidueProfiles.reflected_cast
#print axioms Green58ReflectedResidueProfiles.opposite_sides

end
end Green58ReflectedResidueProfiles

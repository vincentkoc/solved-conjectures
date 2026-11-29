import Green33OmittedClassOptimum
import Green33FiniteProfileFeasibility

/-! Turn row bounds on weighted labels into finite estimates for ordinary bases
whose image lies in a prescribed subset of a cyclic quotient. -/
namespace Green33SupportProfile
open Finset Green33ForcedCycles Green33CycleProfiles Green33ForcedLift
open scoped Classical Pointwise
variable {M : ℕ+} {I : Type*} [Fintype I]

def projectWeight (label : I→ZMod M) (w : I→ℝ) (z : ZMod M) := ∑ i,if label i=z then w i else 0

theorem integrate_weights (label : I→ZMod M) (w : I→ℝ) (g : ZMod M→ℝ) :
    ∑ z,projectWeight label w z*g z=∑ i,w i*g (label i) := by
  simp only [projectWeight,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem project_mass (label : I→ZMod M) (w : I→ℝ) :
    ∑ z,projectWeight label w z=∑ i,w i := by simpa using integrate_weights label w (fun _=>1)

theorem project_row (label : I→ZMod M) (w : I→ℝ) (z : ZMod M) :
    row (projectWeight label w) z=∑ p∈sumRows label z,w p.1*w p.2 := by
  rw [row,integrate_weights]
  simp only [projectWeight,mul_sum,mul_ite,mul_zero,sumRows,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have eq : label j=z-label i ↔ label i+label j=z := by rw [eq_sub_iff_add_eq,add_comm]
  simp only [eq]

theorem quotient_profile_bound (S : Finset (ZMod M)) (w : S→ℝ)
    (fit : Feasible (sumRows (fun i:S=>(i:ZMod M))) w) :
    (S.card:ℝ)*((M:ℝ)-1)*2 ≤ ((S.card:ℝ)-1)*(∑ i,w i)^2 := by
  let ℓ (i:S) : ZMod M := i
  have outside (x:ZMod M) (no:x∉S) : projectWeight ℓ w x=0 := by
    have ne (i:S) : ℓ i≠x := fun eq=>no (eq ▸ i.property)
    simp [projectWeight,ne]
  have good (z:ZMod M) : 2≤row (projectWeight ℓ w) z := by rw [project_row];exact fit.2 z
  simpa only [ZMod.card,project_mass] using support_floor S (projectWeight ℓ w) 2 outside good

variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem supported_basis_size (π : G→+ZMod M) (A : Finset G) (full : A+A=univ)
    (S : Finset (ZMod M)) (two : 1<S.card) (support : ∀ a∈A,π a∈S)
    (n : ℕ) (pos : 0<n) (fibers : ∀ z,n ≤ (part π univ z).card) :
    Real.sqrt (2*S.card*((M:ℝ)-1)/(S.card-1:ℝ))*Real.sqrt n ≤ (A.card:ℝ)+S.card/2 := by
  let ℓ (i:S) : ZMod M := i
  have denom : 0<(S.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast two)
  have bound (w:S→ℝ) (fit : Feasible (sumRows ℓ) w) :
      Real.sqrt (2*S.card*((M:ℝ)-1)/(S.card-1:ℝ)) ≤ ∑ i,w i := by
    apply (Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun i _=>fit.1 i),?_⟩)
    apply (div_le_iff₀ denom).mpr
    linarith only [quotient_profile_bound S w fit]
  simpa only [Fintype.card_coe] using profile_lower π A full ℓ Subtype.val_injective
    (fun a ha=>⟨⟨π a,support a ha⟩,rfl⟩) n pos fibers _ bound

#print axioms integrate_weights
#print axioms project_mass
#print axioms project_row
#print axioms quotient_profile_bound
#print axioms supported_basis_size
end Green33SupportProfile

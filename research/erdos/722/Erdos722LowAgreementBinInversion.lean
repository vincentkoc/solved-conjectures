import Mathlib.Tactic

/-! The first three binomial moments reconstruct the three missing
small bins from a known high agreement histogram. -/
namespace Erdos722.CircleAgreementSets
open Finset
open scoped Classical
variable {V : Type*}

noncomputable def binSize (D : Finset V) (f : V → ℕ) (j : ℕ) := (D.filter (fun v ↦ f v=j)).card

theorem bins_moment (D : Finset V) (f : V → ℕ) (n k : ℕ) (bound : ∀ v∈D,f v≤n) :
    (∑ v∈D,(f v).choose k)=(∑ j∈range 3,binSize D f j * j.choose k)+
      ∑ j∈range n,binSize D f (3+j)*(3+j).choose k := by
  classical
  rw [←sum_range_add]
  have maps (v : V) (hv : v∈D) : f v∈range (3+n) := mem_range.mpr (by have := bound v hv;omega)
  refine (sum_fiberwise_of_maps_to maps (fun v ↦ (f v).choose k)).symm.trans (sum_congr rfl fun j _ ↦ ?_)
  rw [sum_congr rfl (fun v hv ↦ congrArg (fun i : ℕ ↦ i.choose k) (mem_filter.mp hv).2),sum_const,nsmul_eq_mul,Nat.cast_id]
  rfl

theorem recover_small_bins (D : Finset V) (f : V → ℕ) (n : ℕ) (bound : ∀ v∈D,f v≤n)
    (M H : ℕ → ℕ) (moments : ∀ k≤2,(∑ v∈D,(f v).choose k)=M k)
    (high : ∀ j,binSize D f (3+j)=H (3+j)) :
    let T := fun k ↦ ∑ j∈range n,H (3+j)*(3+j).choose k
    let b₂ := M 2-T 2
    let b₁ := M 1-(2*b₂+T 1)
    binSize D f 2=b₂ ∧ binSize D f 1=b₁ ∧ binSize D f 0=M 0-(b₁+b₂+T 0) := by
  let T := fun k ↦ ∑ j∈range n,H (3+j)*(3+j).choose k
  have eq (k : ℕ) (small : k≤2) : M k=(∑ j∈range 3,binSize D f j*j.choose k)+T k := by
    rw [←moments k small,bins_moment D f n k bound]
    simp only [T,high]
  have e₂ := eq 2 (by decide)
  have e₁ := eq 1 (by decide)
  have e₀ := eq 0 (by decide)
  norm_num [Finset.sum_range_succ,Nat.choose] at e₂ e₁ e₀
  change binSize D f 2=M 2-T 2 ∧ binSize D f 1=M 1-(2*(M 2-T 2)+T 1) ∧
    binSize D f 0=M 0-(M 1-(2*(M 2-T 2)+T 1)+(M 2-T 2)+T 0)
  omega

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.binSize
#print axioms Erdos722.CircleAgreementSets.bins_moment
#print axioms Erdos722.CircleAgreementSets.recover_small_bins

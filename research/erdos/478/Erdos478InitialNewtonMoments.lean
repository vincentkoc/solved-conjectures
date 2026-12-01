import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic

/-! Newton identities turn an initial segment of collision-free subset
counts into the corresponding initial segment of power moments. -/
namespace Erdos478.ProfileRecovery
open Finset
open scoped BigOperators

def elementary {α : Type*} (S : Finset α) (v : α → ℝ) (k : ℕ) : ℝ :=
  ∑ B∈S.powersetCard k,∏ j∈B,v j

theorem attached_elementary {α : Type*} (S : Finset α) (v : α → ℝ) (k : ℕ) :
    MvPolynomial.aeval (fun j : ↥S ↦ v j) (MvPolynomial.esymm (↥S) ℝ k)=elementary S v k := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,Finset.esymm_map_val]
  let e : ↥S ↪ α := Function.Embedding.subtype _
  have eq : (univ : Finset (↥S)).map e=S := attach_map_val
  refine Eq.trans (b:=elementary ((univ : Finset (↥S)).map e) v k) ?_ (congrArg (fun B ↦ elementary B v k) eq)
  simp [elementary,powersetCard_map,e]

theorem moment_recurrence {α : Type*} (S : Finset α) (v : α → ℝ) (k : ℕ) (hk : 0<k) :
    (∑ j∈S,(v j)^k)=(-1:ℝ)^(k+1)*k*elementary S v k-
      ∑ a ∈ (antidiagonal k).filter (fun a ↦ a.1∈Set.Ioo 0 k),(-1:ℝ)^a.1*elementary S v a.1*(∑ j∈S,(v j)^a.2) := by
  have h := congrArg (MvPolynomial.aeval (fun j : ↥S ↦ v j)) (MvPolynomial.psum_eq_mul_esymm_sub_sum (↥S) ℝ k hk)
  have ps (i : ℕ) : MvPolynomial.aeval (fun j : ↥S ↦ v j) (MvPolynomial.psum (↥S) ℝ i)=∑ j∈S,(v j)^i := by
    simp only [MvPolynomial.psum,map_sum,map_pow,MvPolynomial.aeval_X]
    exact sum_attach S (fun j ↦ (v j)^i)
  simpa only [ps,map_sub,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast,attached_elementary] using h

theorem matching_power_moments {α β : Type*} (S : Finset α) (T : Finset β) (v : α → ℝ) (w : β → ℝ)
    {r : ℕ} (matchE : ∀ k,k≤r → elementary S v k=elementary T w k) :
    ∀ k,0<k → k≤r → (∑ j∈S,(v j)^k)=∑ j∈T,(w j)^k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro pos le
    rw [moment_recurrence S v k pos,moment_recurrence T w k pos,matchE k le]
    congr 1
    apply sum_congr rfl
    intro a ha
    obtain ⟨inA,lo,hi⟩ := mem_filter.mp ha
    have total := mem_antidiagonal.mp inA
    rw [matchE _ (by omega),ih _ (by omega) (by omega) (by omega)]

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.elementary
#print axioms Erdos478.ProfileRecovery.attached_elementary
#print axioms Erdos478.ProfileRecovery.moment_recurrence
#print axioms Erdos478.ProfileRecovery.matching_power_moments

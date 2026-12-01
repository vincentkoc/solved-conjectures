import Erdos478IntegralProfileSeparator
import Erdos478ExceptionalFiberEnergies
import Erdos478InitialNewtonMoments

/-! The short scalar profile determines every positive multiplicity
under explicit total-mass and ordered-pair budgets. -/
namespace Erdos478.ProfileRecovery
open Finset Polynomial
open scoped Classical

theorem frequency_vanishes {γ : Type*} (A : Finset γ) (u : γ → ℕ) {j : ℕ} (absent : j∉A.image u) :
    frequency A u j=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x mem
  obtain ⟨hx,hj⟩ := mem_filter.mp mem
  exact absent (mem_image.mpr ⟨x,hx,hj⟩)

theorem positive_histogram_unique {α β : Type*} (S : Finset α) (m : α → ℕ) (T : Finset β) (n : β → ℕ)
    (s b L : ℕ) (pos : 0<s)
    (size : (∑ x∈S,m x)+(∑ x∈T,n x)<2^b) (energy : profileEnergy S m+profileEnergy T n≤L*s^4)
    (matchE : ∀ k,k≤L+2*s*b+1 → elementary S (fun x ↦ (m x:ℝ)) k=elementary T (fun x ↦ (n x:ℝ)) k) :
    ∀ j,0<j → frequency S m j=frequency T n j := by
  let D := S.image m∪T.image n
  let w := massDifference S m T n
  let r := L+2*s*b+1
  have sc (x) (hx : x∈S) : m x∈D := mem_union_left _ (mem_image_of_mem _ hx)
  have tc (x) (hx : x∈T) : n x∈D := mem_union_right _ (mem_image_of_mem _ hx)
  have vary := variation_bound S m T n D sc tc
  have budget : ∑ j∈D,|(w j:ℝ)| < 2^b := lt_of_le_of_lt vary (by exact_mod_cast size)
  have moments := matching_power_moments S T (fun x ↦ (m x:ℝ)) (fun x ↦ (n x:ℝ)) matchE
  have mon (k : ℕ) (hk : k<r) : (∑ j∈D,(w j:ℝ)*(j:ℝ)^k)=0 := by
    rw [monomial_difference S m T n D sc tc,moments (k+1) (by omega) hk,sub_self]
  have van (j : ℕ) (hj : j∈D) : w j=0 := by
    by_contra nz
    let diff := D.filter (fun i ↦ w i≠0)
    have nonempty : diff.Nonempty := ⟨j,mem_filter.mpr ⟨hj,nz⟩⟩
    let a := diff.min' nonempty
    obtain ⟨hit,nonzero⟩ := mem_filter.mp (min'_mem diff nonempty)
    have first (i : ℕ) (mem : i∈D) (lt : i<a) : w i=0 := by
      by_contra bad
      exact (not_le.mpr lt) (min'_le diff i (mem_filter.mpr ⟨mem,bad⟩))
    have heavy := (large_atom_budget S m T n a s).trans energy
    let H := D.filter (fun j ↦ a+s^2<j)
    have hc : H.card≤L := Nat.le_of_mul_le_mul_right heavy (by positivity)
    obtain ⟨P,deg,one,small⟩ := isolate_first D a s b pos
    have deg' : P.natDegree<r := by change P.natDegree≤H.card+2*s*b at deg;dsimp [r];omega
    exact (integral_atom_detected D w hit first nonzero P one small budget) (polynomial_moment_test D w mon P deg')
  intro j positive
  by_cases hit : j∈D
  · have zero := van j hit
    change (j:ℤ)*((frequency S m j:ℤ)-frequency T n j)=0 at zero
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (by exact_mod_cast positive.ne'))
    exact_mod_cast eq
  · exact (frequency_vanishes S m (fun h ↦ hit (mem_union_left _ h))).trans
      (frequency_vanishes T n (fun h ↦ hit (mem_union_right _ h))).symm

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.frequency_vanishes
#print axioms Erdos478.ProfileRecovery.positive_histogram_unique

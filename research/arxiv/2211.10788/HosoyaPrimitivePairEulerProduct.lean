import HosoyaPrimitivePairPrimeScores
import HosoyaOddInfiniteProduct

/-! Convergence of the local product for two generators of the same Hosoya torus. -/
namespace Arxiv.«2211.10788».SimultaneousPrimitive
open Finset Filter Topology OddHosoyaAction
open scoped Classical
noncomputable section

def partialProduct (m : ℕ) : ℝ := (3871/15457:ℝ)*∏ q∈primeBank m,(1-loss q.val)
def primitiveDensity : ℝ := (3871/15457:ℝ)*∏' q : OddPrime,(1-loss q.val.val)

theorem loss_bounds {x : ℕ} (h : 2≤x) : 0≤loss x ∧ loss x≤1 := by
  have two : (2:ℝ)≤x := by exact_mod_cast h
  have raw : (x:ℝ)^2*(x-1)≥(x:ℝ)^2 := by nlinarith [mul_nonneg (sq_nonneg (x:ℝ)) (sub_nonneg.mpr two)]
  have den : 0<(x:ℝ)^2*(x-1) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  unfold loss
  exact ⟨div_nonneg (by linarith) den.le,(div_le_one den).mpr (by nlinarith [sq_nonneg ((x:ℝ)-1)])⟩

theorem local_product :
    HasProd (fun q : OddPrime => 1-loss q.val.val) (∏' q : OddPrime,(1-loss q.val.val)) := by
  let f := fun s : Finset OddPrime => ∏ q∈s,(1-loss q.val.val)
  have bounds (q : OddPrime) := loss_bounds q.val.property.two_le
  have anti : Antitone f := fun s t sub => prod_le_prod_of_subset_of_le_one sub
    (fun q _ => sub_nonneg.mpr (bounds q).2) (fun q _ _ => sub_le_self _ (bounds q).1)
  have bh : BddBelow (Set.range f) := ⟨0,fun _ ⟨s,h⟩ => h ▸ prod_nonneg (fun q _ => sub_nonneg.mpr (bounds q).2)⟩
  have lim : HasProd (fun q : OddPrime => 1-loss q.val.val) (⨅ s,f s) := tendsto_atTop_ciInf anti bh
  rw [lim.tprod_eq];exact lim

def sectionAt (m : ℕ) : Finset OddPrime := (primeBank m).subtype (fun q => Odd q.val)
theorem section_mem {m : ℕ} (q : OddPrime) : q∈sectionAt m ↔ q.val.val ≤ m := by
  change q∈(primeBank m).subtype _ ↔ _
  rw [mem_subtype,mem_prime_bank];simp [q.property]

theorem partial_converges : Tendsto partialProduct atTop (𝓝 primitiveDensity) := by
  have grow : Tendsto sectionAt atTop atTop := tendsto_atTop_finset_of_monotone
    (fun _ _ le q h => (section_mem q).mpr (((section_mem q).mp h).trans le))
    (fun q => ⟨q.val.val,(section_mem q).mpr le_rfl⟩)
  have lim := (local_product.comp grow).const_mul (3871/15457:ℝ)
  apply lim.congr
  intro m
  unfold partialProduct
  congr 1
  exact prod_subtype_of_mem (fun q : Nat.Primes => 1-loss q.val) (fun q h => (mem_prime_bank.mp h).2)

#print axioms local_product
#print axioms partial_converges
end
end Arxiv.«2211.10788».SimultaneousPrimitive

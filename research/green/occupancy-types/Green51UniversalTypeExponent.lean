import Green51TypeSubexponentialCosts
import Green51LocalPoissonEntropy

/-! # Uniform Poisson entropy cost for every prescribed summand -/

open scoped Pointwise

open Finset Real Filter
namespace Green51OccupancyTypes
open scoped Classical Topology

theorem mass_on_range {a : ℕ} (S : Finset ℕ) (μ : ℕ → ℝ) (off : ∀ j∉S,μ j=0)
    (total : ∑ j∈S,μ j=1) (big : S.sup id≤a) : ∑ j∈range (a+1),μ j=1 := by
  rw [←total]
  symm;apply sum_subset (fun j hj => mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) hj).trans big)))
  exact fun j _ miss => off j miss

theorem universal_poisson_upper (S : Finset ℕ) (μ : ℕ → ℝ) (nn : ∀ j,0≤μ j) (off : ∀ j∉S,μ j=0)
    (total : ∑ j∈S,μ j=1) {ε : ℝ} (ep : 0<ε) :
    ∃ N : ℕ,∀ {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G] (A : Finset G) (b : ℕ),
      N≤A.card → N≤b → Fintype.card G=b*A.card →
      type_fraction A b μ≤exp (b*(-poisson_cost S μ+ε)) := by
  have half : 0<ε/2 := half_pos ep
  have close := (finite_entropy_limit S μ off).eventually_const_lt (sub_lt_self _ half)
  obtain ⟨n,hn⟩ := eventually_atTop.mp close
  obtain ⟨k,hk⟩ := eventually_atTop.mp (upper_cost half)
  refine ⟨max 2 (max (S.sup id) (max n k)),?_⟩
  intro G _ _ _ A b ab bb order
  have big : S.sup id≤A.card := by omega
  have bound := uniform_entropy A (by omega) (by omega : 0<b) order μ nn (mass_on_range S μ off total big)
  have fac := hk b (by omega)
  have lower := hn A.card (by omega)
  have br : 0≤(b:ℝ) := by positivity
  have root : 0< sqrt π := by positivity
  apply le_of_mul_le_mul_left _ root
  apply bound.trans
  apply (mul_le_mul_of_nonneg_right fac (exp_pos _).le).trans
  rw [mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ root.le
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg br (sub_nonneg.mpr lower.le)]

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.mass_on_range
#print axioms Green51OccupancyTypes.universal_poisson_upper

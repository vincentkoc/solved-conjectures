import Erdos722InvolutionMeanApproximation

/-! At the even critical size, the number of blocks fixed by involutions has a uniform Poisson law. -/
namespace Erdos722.RegularPoisson
open Finset Filter Topology SparseTarget HigherRegularPacking PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def expectedRate (D : Finset (Finset G)) (r : ℕ) : ℝ :=
  coverage D r (2*r+2)*involutionDensity G*evenBoundary r

def lawEnvelope (v r : ℕ) : ℝ :=
  2*((2*((sparseConstant r (2*r+2) (2*r+2):ℝ)/v)+meanEnvelope v r)/(1-evenBoundary r))

theorem lawEnvelope_vanish {r : ℕ} (rank : 2≤r) :
    Tendsto (fun v => lawEnvelope v r) atTop (𝓝 0) := by
  have d := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (sparseConstant r (2*r+2) (2*r+2):ℝ)
  have e := (d.const_mul 2).add (meanEnvelope_vanish rank)
  simpa [lawEnvelope] using (e.div_const (1-evenBoundary r)).const_mul 2

theorem expectedRate_bounds {r : ℕ} {D : Finset (Finset G)} (uniform : ∀ A∈D,A.card=2*r+2)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (fits : r≤Fintype.card G) :
    0≤expectedRate D r ∧ expectedRate D r≤evenBoundary r := by
  have nn : 0 ≤ involutionDensity G := by unfold involutionDensity;positivity
  have w := mul_le_one₀ (coverage_le_one uniform thin fits) nn involutionDensity_le_one
  have bp : 0≤evenBoundary r := by unfold evenBoundary;positivity
  exact ⟨by dsimp [expectedRate,coverage];positivity,mul_le_of_le_one_left bp w⟩

theorem involution_law_bound {r : ℕ} (rank : 2≤r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r+2) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (large : 4*(2*r+2)≤Fintype.card G) (close : meanEnvelope (Fintype.card G) r<1-evenBoundary r) :
    (∑' j,|blockAtom D (involutionBlocks G (2*r+2)) j-poissonAtom (expectedRate D r) j|)
      ≤ lawEnvelope (Fintype.card G) r := by
  let v := Fintype.card G
  let k := 2*r+2
  let T := involutionBlocks G k
  have fits : k≤v := by dsimp [k,v];omega
  have caps (x : G) : T.card≤v^(r+2) ∧ pointLoad T x≤k*v^(r+1) := by
    simpa only [T,v,k,show 2*(r+1)=2*r+2 by ring] using involution_power_caps (r+1) x
  have cap : T.card ≤ k*v^(k-r) := by
    rw [show k-r=r+2 by dsimp [k];omega]
    exact (caps 1).1.trans (Nat.le_mul_of_pos_left _ (by dsimp [k];omega))
  have deg (x : G) : pointLoad T x≤k*v^(k-r-1) := by
    rw [show k-r-1=r+1 by dsimp [k];omega];exact (caps x).2
  have lim := expectedRate_bounds uniform thin (by dsimp [k,v] at fits;omega)
  have err : |blockMean k D T-expectedRate D r|≤meanEnvelope v r := mean_approximation D uniform thin fits
  have small : blockMean k D T≤1 := by
    have hi := (le_abs_self _).trans err
    dsimp only [v] at hi
    linarith only [hi,lim.2,close]
  have out := sparse_label_comparison uniform thin (fun B hB => involutionBlocks_uniform (G:=G) hB)
    (by omega : 1≤r) (by dsimp [k];omega : r<k) large cap deg small lim.1 lim.2 (even_boundary_lt_one rank)
  exact out.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add le_rfl err)
    (sub_pos.mpr (even_boundary_lt_one rank)).le) (by norm_num))

theorem uniform_involution_law {r : ℕ} (rank : 2≤r) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
      ∀ D : Finset (Finset G),(∀ A∈D,A.card=2*r+2) → (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) →
        (∑' j,|blockAtom D (involutionBlocks G (2*r+2)) j-poissonAtom (expectedRate D r) j|)<ε := by
  filter_upwards [eventually_ge_atTop (4*(2*r+2)),
    (meanEnvelope_vanish rank).eventually_lt_const (sub_pos.mpr (even_boundary_lt_one rank)),
    (lawEnvelope_vanish rank).eventually_lt_const ep] with v large close error
  intro G _ _ eq D uniform thin
  subst v
  exact (involution_law_bound rank D uniform thin large close).trans_lt error

#print axioms lawEnvelope_vanish
#print axioms expectedRate_bounds
#print axioms involution_law_bound
#print axioms uniform_involution_law
end
end Erdos722.RegularPoisson

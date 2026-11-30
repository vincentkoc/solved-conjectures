import Erdos722UniformInvolutionPoisson
import Erdos722VanishingRegularResidual

/-! Uniform limiting probability that all translates of a prescribed partial design have disjoint blocks. -/
namespace Erdos722.RegularPoisson
open Finset Equiv SparseTarget PoissonOverlap HigherRegularPacking Filter Topology ProbabilityTheory
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def packingFraction (D : Finset (Finset G)) : ℝ := ((successfulLabels D).card:ℝ)/(Fintype.card G).factorial

omit [Group G] in
theorem zero_atom_error (D T : Finset (Finset G)) {rate : ℝ} (nn : 0≤rate) :
    |blockAtom D T 0-Real.exp (-rate)| ≤ ∑' j,|blockAtom D T j-poissonAtom rate j| := by
  let e := Fintype.equivFin G
  have pm : HasSum (blockAtom D T) 1 := by
    have h := relabellingAtom_hasSum (D.map e.finsetCongr.toEmbedding) (T.map e.finsetCongr.toEmbedding)
    have eq : relabellingAtom (D.map e.finsetCongr.toEmbedding) (T.map e.finsetCongr.toEmbedding) = blockAtom D T := by
      funext j
      simp only [relabellingAtom,blockAtom,histogram_transport,Fintype.card_perm,Fintype.card_fin]
    rwa [eq] at h
  have qm : HasSum (poissonAtom rate) 1 := hasSum_one_poissonMeasure ⟨rate,nn⟩
  have sm : Summable (fun j => |blockAtom D T j-poissonAtom rate j|) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (pm.summable.sub qm.summable).norm
  simpa [poissonAtom] using sm.le_tsum 0 (fun j _ => abs_nonneg _)

theorem packing_probability_error {r : ℕ} (rank : 2≤r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r+2) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (large : 4*(2*r+2)≤Fintype.card G) (close : meanEnvelope (Fintype.card G) r<1-evenBoundary r) :
    |packingFraction D-Real.exp (-expectedRate D r)| ≤
      residualEnvelope (Fintype.card G) r (2*r+2)+lawEnvelope (Fintype.card G) r := by
  let v := Fintype.card G
  let k := 2*r+2
  let T := involutionBlocks G k
  let Z : ℝ := (zeroLabels D T).card
  let S : ℝ := (successfulLabels D).card
  let R : ℝ := (residualLabels D).card
  let F : ℝ := v.factorial
  have cp := successful_zero_counts uniform
  have lo : S≤Z := by dsimp only [S,Z,T,k];exact_mod_cast cp.1
  have hi : Z≤S+R := by dsimp only [S,Z,R,T,k];exact_mod_cast cp.2
  have zerr : |packingFraction D-blockAtom D T 0|≤residualEnvelope v r k := by
    rw [←zero_labels_atom]
    change |S/F-Z/F|≤_
    rw [←sub_div,abs_div,abs_of_nonpos (sub_nonpos.mpr lo),abs_of_nonneg (by positivity : 0≤F)]
    exact (div_le_div_of_nonneg_right (by linarith only [hi] : -(S-Z)≤R) (Nat.cast_nonneg _)).trans
      (residual_fraction D uniform thin (by omega) (by omega) (by omega))
  calc
    _ ≤ |packingFraction D-blockAtom D T 0|+|blockAtom D T 0-Real.exp (-expectedRate D r)| := abs_sub_le ..
    _ ≤ _ := add_le_add zerr ((zero_atom_error D T (expectedRate_bounds uniform thin (by omega)).1).trans
      (involution_law_bound rank D uniform thin large close))

theorem uniform_regular_success {r : ℕ} (rank : 2≤r) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
      ∀ D : Finset (Finset G),(∀ A∈D,A.card=2*r+2) → (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) →
        |packingFraction D-Real.exp (-expectedRate D r)|<ε := by
  have err : Tendsto (fun v => residualEnvelope v r (2*r+2)+lawEnvelope v r) atTop (𝓝 0) := by
    simpa using (residual_vanish rank).add (lawEnvelope_vanish rank)
  filter_upwards [eventually_ge_atTop (4*(2*r+2)),
    (meanEnvelope_vanish rank).eventually_lt_const (sub_pos.mpr (even_boundary_lt_one rank)),
    err.eventually_lt_const ep] with v large close error
  intro G _ _ eq D uniform thin
  subst v
  exact (packing_probability_error rank D uniform thin large close).trans_lt error

#print axioms zero_atom_error
#print axioms packing_probability_error
#print axioms uniform_regular_success
end
end Erdos722.RegularPoisson

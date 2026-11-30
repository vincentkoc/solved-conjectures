import Erdos722InvolutionForcingResidual
import Erdos722InvolutionResidualMixture
import Erdos722InvolutionMarkShapes

/-! A uniform L¹ Poisson approximation for the combined number of invariant
blocks and disjoint exchanged pairs under one prescribed involution. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson RegularPacking PoissonOverlap RegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def mixedAtom (D : Finset (Finset G)) (s : G) (k j : ℕ) :=
  markedAtom (mixedSources D) (mixedTargets s k) j

theorem mixed_recurrence {r : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) {s : G}
    (ord : orderOf s=2) (large : 8*(2*r)≤Fintype.card G) (J : Finset ℕ) :
    let k := 2*r
    let μ := singleMean D s k+pairMean D s k
    (∑ j∈J,|PoissonOverlap.residual μ (mixedAtom D s k) j|)≤2*μ*((switchBudget k:ℝ)/Fintype.card G) := by
  let k := 2*r
  let μ := singleMean D s k
  let ν := pairMean D s k
  let W := markedCount (markBlocks D) (markBlocks (fixedBlocks s k))
  let Z := markedCount (orientedSources D) (shiftTargets s k)
  let N := markedCount (mixedSources D) (mixedTargets s k)
  let cost := (switchBudget k:ℝ)/Fintype.card G
  let F := (Fintype.card (Perm G):ℝ)
  have fp : 0<F := Nat.cast_pos.mpr Fintype.card_pos
  have rep : N=fun g => W g+Z g := funext (count_decomposes (by dsimp [k];omega : 0<k) uniform s)
  have one := single_shape_residual rank D uniform thin ord large (b:=0) (by omega) (markBlocks D)
    (markBlocks (fixedBlocks s k)) subset_union_left (single_orbit uniform) subset_union_left
    (single_orbit (fun B hB => (mem_prescribed_fixed.mp hB).1)) (fun U => by simpa only [Nat.add_zero] using single_target_contacts s U k) J
  have two := single_shape_residual rank D uniform thin ord large (le_refl k) (orientedSources D)
    (shiftTargets s k) subset_union_right (oriented_orbit uniform) subset_union_right (shift_orbit s k)
    (fun U => by simpa only [k,←two_mul] using fixed_shift_contacts s U k) J
  change ∑ j∈J,|weightedHit W N (j+1)-markedMean (markBlocks D) (markBlocks (fixedBlocks s k)) k 0 0*histogram N j|≤F*(2*markedMean (markBlocks D) (markBlocks (fixedBlocks s k)) k 0 0*cost) at one
  rw [singles_mean] at one
  change ∑ j∈J,|weightedHit Z N (j+1)-ν*histogram N j|≤F*(2*ν*cost) at two
  rw [rep] at one two
  have together := mixed_residual_bound W Z μ ν _ _ J one two
  rw [←rep] at together
  have eq (j : ℕ) : |PoissonOverlap.residual (μ+ν) (mixedAtom D s k) j|=
      |((j:ℝ)+1)*histogram N (j+1)-(μ+ν)*histogram N j|/F := by
    rw [←abs_of_pos fp,←abs_div]
    congr 1
    change ((j:ℝ)+1)*(histogram N (j+1)/F)-(μ+ν)*(histogram N j/F)=_
    ring
  change (∑ j∈J,|PoissonOverlap.residual (μ+ν) (mixedAtom D s k) j|)≤2*(μ+ν)*cost
  simp_rw [eq]
  rw [←sum_div,div_le_iff₀ fp]
  exact together.trans_eq (by ring)

theorem boundary_poisson_error {r : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) {s : G}
    (ord : orderOf s=2) (large : 8*(2*r)≤Fintype.card G) {rate : ℝ} (nn : 0≤rate) (small : rate<1) :
    let k := 2*r
    let μ := singleMean D s k+pairMean D s k
    (∑' j,|mixedAtom D s k j-poissonAtom rate j|)≤
      2*((2*μ*((switchBudget k:ℝ)/Fintype.card G)+|μ-rate|)/(1-rate)) := by
  let k := 2*r
  let P := mixedSources D
  let T := mixedTargets s k
  let J := range (P.card+1)
  let q := mixedAtom D s k
  let μ := singleMean D s k+pairMean D s k
  have zero (j : ℕ) (hj : j∉J) : q j=0 :=
    marked_atom_support P T (by simpa [J,Nat.lt_succ_iff] using hj)
  have mass : HasSum q 1 := by
    rw [←marked_atom_mass P T]
    exact hasSum_sum_of_ne_finset_zero zero
  have pos (j : ℕ) : 0≤q j := by dsimp [q,mixedAtom,markedAtom,histogram];positivity
  have off (j : ℕ) (hj : j∉J) : |PoissonOverlap.residual rate q j|=0 := by
    have above : P.card<j := by simpa [J,Nat.lt_succ_iff] using hj
    change |((j:ℝ)+1)*markedAtom P T (j+1)-rate*markedAtom P T j|=0
    rw [marked_atom_support P T above,marked_atom_support P T (j:=j+1) (by omega)];simp
  have support : HasSum (fun j => |PoissonOverlap.residual rate q j|) (∑ j∈J,|PoissonOverlap.residual rate q j|) :=
    hasSum_sum_of_ne_finset_zero off
  have step (j : ℕ) : |PoissonOverlap.residual rate q j|≤|PoissonOverlap.residual μ q j|+|μ-rate| * q j := by
    have h : PoissonOverlap.residual rate q j=PoissonOverlap.residual μ q j+(μ-rate)*q j := by dsimp [PoissonOverlap.residual];ring
    rw [h]
    simpa only [abs_mul,abs_of_nonneg (pos j)] using abs_add_le (PoissonOverlap.residual μ q j) ((μ-rate)*q j)
  have total := sum_le_sum (s:=J) (fun j _ => step j)
  rw [sum_add_distrib,←mul_sum,show (∑ j∈J,q j)=1 from marked_atom_mass P T,mul_one] at total
  apply (poisson_l1_bound nn small mass pos support.summable).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0≤(2:ℝ))
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr small).le
  rw [support.tsum_eq]
  exact total.trans (add_le_add_left (mixed_recurrence rank D uniform thin ord large J) _)

#print axioms mixedAtom
#print axioms mixed_recurrence
#print axioms boundary_poisson_error
end
end Erdos722.PrescribedInvolution

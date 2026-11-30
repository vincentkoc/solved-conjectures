import Erdos722FixedMatchingMeanEnvelope
import Erdos722OddPairMeanApproximation

/-! For a prescribed involution, the invariant and exchanged contributions
have one linear and one quadratic term in the coverage of rank subsets. -/
namespace Erdos722.PrescribedInvolution
open Finset Filter Topology HigherRegularPacking DenseRegularCollisions OddRegularPoisson
  RegularPacking RegularPoisson SparseTarget
open scoped Classical
noncomputable section

def boundaryMean (r : ℕ) (α : ℝ) : ℝ := α/(2:ℝ)^r+α^2/(2*((2*r).choose r:ℝ))

def meanError (v r : ℕ) : ℝ := |selfEnvelope v r (2*r)-1/(2:ℝ)^r|+
  (pairRemainder v r (2*r)+|principalScale v r (2*r)-1/(2*((2*r).choose r:ℝ))|)

theorem mean_error_vanish {r : ℕ} (rank : 0<r) : Tendsto (fun v => meanError v r) atTop (𝓝 0) := by
  have a := ((singleton_scale_limit r).sub (tendsto_const_nhds (x:=1/(2:ℝ)^r))).abs
  have b := ((pair_scale_limit r).sub (tendsto_const_nhds (x:=1/(2*((2*r).choose r:ℝ))))).abs
  simpa only [meanError,sub_self,abs_zero,add_zero] using a.add ((pair_remainder_vanish rank).add b)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def singleMean (D : Finset (Finset G)) (s : G) (k : ℕ) := blockMean k D (fixedBlocks s k)
def pairMean (D : Finset (Finset G)) (s : G) (k : ℕ) :=
  markedMean (orientedSources D) (shiftTargets s k) k k 0

theorem boundary_mean_bound (D : Finset (Finset G)) {r : ℕ} (rank : 0<r)
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) {s : G}
    (ord : orderOf s=2) (room : 2*(2*r)≤Fintype.card G) :
    |(singleMean D s (2*r)+pairMean D s (2*r))-boundaryMean r (coverage D r (2*r))|≤
      meanError (Fintype.card G) r := by
  let v := Fintype.card G
  let k := 2*r
  let w := coverage D r k
  have rk : r≤k := by dsimp [k];omega
  have room' : 2*k≤v := room
  have dc : D.card≤v^r := (Nat.le_mul_of_pos_right _ (Nat.choose_pos rk)).trans
    ((partial_block_count D uniform thin).trans (Nat.choose_le_pow ..))
  have wn : 0≤w := by dsimp [w,coverage];positivity
  have wc : w≤1 := by
    apply (div_le_one (by exact_mod_cast Nat.choose_pos (by omega : r≤v))).mpr
    exact_mod_cast partial_block_count D uniform thin
  have wc2 : w^2≤1 := by nlinarith [mul_nonneg wn (sub_nonneg.mpr wc)]
  have single := singleton_mean_factor D ord r (by omega)
  have sc := oriented_source_census rank rk D uniform thin
  have ne : s≠1 := fun e => by simp [e] at ord
  have tc := shift_target_census ne (k:=k) (by dsimp [k];omega)
  have err := prescribed_pair_deficit rank room' dc sc.1 sc.2 tc.1 tc.2
  let f := (D.card:ℝ)^2/(2*((v-k).choose k:ℝ))
  have gap : |pairMean D s k-f|≤pairRemainder v r k := by
    rw [abs_sub_comm]
    simpa only [pairMean,markedMean,pairOrbitCount,Nat.choose_zero_right,one_mul,Nat.sub_zero,Nat.cast_mul] using err
  have fac : f=w^2*principalScale v r k := by
    have pos : (v:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α:=G)).ne'
    have h := raw_mean_factor D rk room'
    change (D.card:ℝ)^2*(v:ℝ)/(2*((v-k).choose k:ℝ))=w^2*((v:ℝ)*pairEnvelope v r k 0/2) at h
    have de : denseDegree r k=1 := by dsimp [denseDegree,k];omega
    dsimp only [f,principalScale]
    rw [de,pow_one,mul_div_cancel_left₀ _ pos]
    apply mul_left_cancel₀ pos
    linear_combination h
  have sGap : |singleMean D s k-w/(2:ℝ)^r|≤|selfEnvelope v r k-1/(2:ℝ)^r| := by
    change |blockMean k D (fixedBlocks s k)-_|≤_
    rw [single,div_eq_mul_inv,←one_div,←mul_sub,abs_mul,abs_of_nonneg wn]
    exact mul_le_of_le_one_left (abs_nonneg _) wc
  have pGap : |pairMean D s k-w^2/(2*((2*r).choose r:ℝ))|≤
      pairRemainder v r k+|principalScale v r k-1/(2*((2*r).choose r:ℝ))| := by
    refine (abs_sub_le _ f _).trans (add_le_add gap ?_)
    rw [fac,div_eq_mul_inv,←one_div,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg w)]
    exact mul_le_of_le_one_left (abs_nonneg _) wc2
  change |singleMean D s k+pairMean D s k-(w/(2:ℝ)^r+w^2/(2*((2*r).choose r:ℝ)))|≤_
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add sGap pGap)

#print axioms boundaryMean
#print axioms meanError
#print axioms mean_error_vanish
#print axioms singleMean
#print axioms pairMean
#print axioms boundary_mean_bound
end
end Erdos722.PrescribedInvolution

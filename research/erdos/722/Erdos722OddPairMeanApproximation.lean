import Erdos722OddTargetCensus
import Erdos722OrientedSourceCensus
import Erdos722OddMeanErrorAlgebra
import Erdos722MarkedPermutationLaw

/-! The limiting mean of the disjoint pair count is quadratic in the covered fraction of ranks.
It is uniform over the isomorphism type of the regular group. -/
namespace Erdos722.OddRegularPoisson
open Finset Filter Topology HigherRegularPacking RegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def oddRate (D : Finset (Finset G)) (r : ℕ) := coverage D r (2*r+1)^2*(oddBoundary r/2)

def oddMeanEnvelope (v r : ℕ) :=
  oddCensusError v r (2*r+1)+|(v:ℝ)*pairEnvelope v r (2*r+1) 0-oddBoundary r|

theorem odd_mean_envelope_vanish {r : ℕ} (rank : 2≤r) : Tendsto (fun v => oddMeanEnvelope v r) atTop (𝓝 0) := by
  have err := ((odd_boundary_limit r).sub (tendsto_const_nhds (x:=oddBoundary r))).abs
  simpa only [oddMeanEnvelope,sub_self,abs_zero,add_zero] using (odd_census_error_vanish rank).add err

theorem raw_mean_factor (D : Finset (Finset G)) {r k : ℕ} (rk : r≤k) (room : 2*k≤Fintype.card G) :
    (D.card:ℝ)^2*(Fintype.card G)/(2*((Fintype.card G-k).choose k:ℝ))=
      (coverage D r k)^2*((Fintype.card G:ℝ)*pairEnvelope (Fintype.card G) r k 0/2) := by
  let v := Fintype.card G
  have vr : (v.choose r:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : r≤v)).ne'
  have kr : (k.choose r:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos rk).ne'
  have vk : (v.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : k≤v)).ne'
  have bk : ((v-k).choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : k≤v-k)).ne'
  change (D.card:ℝ)^2*v/(2*((v-k).choose k:ℝ))=(coverage D r k)^2*((v:ℝ)*pairEnvelope v r k 0/2)
  simp only [coverage,pairEnvelope,overlapNumerator,Nat.sub_zero]
  simp only [ite_true]
  dsimp only [v] at *
  field_simp

theorem odd_mean_approximation {r : ℕ} (rank : 2≤r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r+1) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (room : 2*(2*r+1)≤Fintype.card G) :
    |markedMean (orientedSources D) (regularPairTargets G (2*r+1)) (2*r+1) (2*r+1) 0-oddRate D r|≤
      oddMeanEnvelope (Fintype.card G) r := by
  let v := Fintype.card G
  let k := 2*r+1
  let P := orientedSources D
  let T := regularPairTargets G k
  let f := (D.card:ℝ)^2*v/(2*((v-k).choose k:ℝ))
  let w := coverage D r k
  have rk : r≤k := by dsimp [k];omega
  have dc : D.card≤v^r := (Nat.le_mul_of_pos_right _ (Nat.choose_pos rk)).trans
    ((partial_block_count D uniform thin).trans (Nat.choose_le_pow ..))
  have sc := oriented_source_census (by omega : 0<r) rk D uniform thin
  have tc := regular_target_census (G:=G) (k:=k) (by dsimp [k];omega) room
  have err := pair_mean_census_error (by omega : 0<r) room dc sc.1 sc.2 tc.1 tc.2
  have gap : |markedMean P T k k 0-f|≤oddCensusError v r k := by
    rw [abs_sub_comm]
    simpa only [markedMean,pairOrbitCount,Nat.choose_zero_right,one_mul,Nat.sub_zero,Nat.cast_mul] using err
  have fac : f=w^2*((v:ℝ)*pairEnvelope v r k 0/2) := raw_mean_factor D rk room
  have wn : 0≤w := by dsimp [w,coverage];positivity
  have wc : w≤1 := coverage_le_one uniform thin (by dsimp [v,k] at *;omega)
  have co : w^2/2≤1 := by nlinarith [mul_nonneg wn (sub_nonneg.mpr wc)]
  change |markedMean P T k k 0-w^2*(oddBoundary r/2)|≤_
  calc
    _≤|markedMean P T k k 0-f|+|f-w^2*(oddBoundary r/2)| := abs_sub_le ..
    _≤oddCensusError v r k+|(v:ℝ)*pairEnvelope v r k 0-oddBoundary r| := by
      apply add_le_add gap
      rw [fac,show w^2*((v:ℝ)*pairEnvelope v r k 0/2)-w^2*(oddBoundary r/2)=
        (w^2/2)*((v:ℝ)*pairEnvelope v r k 0-oddBoundary r) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤w^2/2)]
      exact mul_le_of_le_one_left (abs_nonneg _) co
    _=_ := rfl

omit [Group G] in
theorem odd_rate_range {r : ℕ} (rank : 2≤r) (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=2*r+1)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (room : r≤Fintype.card G) :
    0≤oddRate D r ∧ oddRate D r≤1/2 := by
  have c := coverage_le_one uniform thin room
  have z : 0≤coverage D r (2*r+1) := by unfold coverage;positivity
  have oc : 0≤oddBoundary r := by unfold oddBoundary;positivity
  have one := odd_boundary_lt_one rank
  dsimp only [oddRate]
  constructor
  · positivity
  · have h := mul_nonneg (sq_nonneg (coverage D r (2*r+1))) (sub_nonneg.mpr one.le)
    nlinarith only [h,mul_nonneg z (sub_nonneg.mpr c)]

#print axioms oddRate
#print axioms oddMeanEnvelope
#print axioms odd_mean_envelope_vanish
#print axioms raw_mean_factor
#print axioms odd_mean_approximation
#print axioms odd_rate_range
end
end Erdos722.OddRegularPoisson

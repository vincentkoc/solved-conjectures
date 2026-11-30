import Erdos722PrescribedShiftOverlapCensus
import Erdos722DensePairMeanLimits
import Erdos722MarkedPoissonComparison

/-! A positive intersection absorbs whole involution orbits. Its contribution
to the expected number of exchanged blocks vanishes at block size twice the rank. -/
namespace Erdos722.PrescribedInvolution
open Finset Filter Topology HigherRegularPacking OddRegularPoisson DenseRegularCollisions
open scoped Classical
noncomputable section

def intersectingRate (v r k i : ℕ) : ℝ :=
  (v:ℝ)^(r+(r-i)+(i/2+(k-i)))/((v.choose k:ℝ)*(v-k).choose (k-i))

theorem intersecting_rate_vanish {r i : ℕ} (pos : 0 < i) (ir : i≤r) :
    Tendsto (fun v => intersectingRate v r (2*r) i) atTop (𝓝 0) := by
  let k := 2*r
  have lim := ((power_monomial (r+(r-i)+(i/2+(k-i)))).div
    ((HasPowerLimit.choose 0 k).mul (HasPowerLimit.choose k (k-i))) (by positivity)).vanish (by dsimp [k];omega)
  simpa only [intersectingRate,Nat.sub_zero] using lim

theorem overlap_mean_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset (Finset G)) {r k i : ℕ} (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (ir : i≤r) (rk : r≤k)
    {s : G} (ord : orderOf s=2) (room : 2*k≤Fintype.card G) :
    ((rankPairs D i).card:ℝ)*(overlapTargets s k i).card/pairOrbitCount (Fintype.card G) k k i≤
      intersectingRate (Fintype.card G) r k i := by
  let v := Fintype.card G
  have dp : D.card≤v^r := (Nat.le_mul_of_pos_right _ (Nat.choose_pos rk)).trans
    ((partial_block_count D uniform thin).trans (Nat.choose_le_pow ..))
  have sub : r-i≤k-i := Nat.sub_le_sub_right rk i
  have pairs := (Nat.le_mul_of_pos_right _ (Nat.choose_pos sub)).trans (rank_pair_count D uniform thin ir)
  have edge : (rankPairs D i).card≤v^r*(k.choose i*v^(r-i)) := pairs.trans (Nat.mul_le_mul dp
    (Nat.mul_le_mul_left _ ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))))
  have bound := Nat.mul_le_mul edge (overlap_target_bound ord k i)
  have natBound : (rankPairs D i).card*(overlapTargets s k i).card≤k.choose i*v^(r+(r-i)+(i/2+(k-i))) := by
    refine bound.trans_eq ?_
    simp only [pow_add,v]; ac_rfl
  have realBound : ((rankPairs D i).card:ℝ)*(overlapTargets s k i).card≤(k.choose i:ℝ)*(v:ℝ)^(r+(r-i)+(i/2+(k-i))) := by exact_mod_cast natBound
  have a : 0<(v.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by dsimp [v];omega : k≤v)
  have b : 0<((v-k).choose (k-i):ℝ) := by exact_mod_cast Nat.choose_pos (by dsimp [v];omega : k-i≤v-k)
  have c : 0<(k.choose i:ℝ) := by exact_mod_cast Nat.choose_pos (ir.trans rk)
  change ((rankPairs D i).card:ℝ)*(overlapTargets s k i).card/(pairOrbitCount v k k i:ℝ)≤ intersectingRate v r k i
  simp only [pairOrbitCount,Nat.cast_mul,intersectingRate]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_right realBound (mul_pos a b).le

#print axioms intersectingRate
#print axioms intersecting_rate_vanish
#print axioms overlap_mean_bound
end
end Erdos722.PrescribedInvolution

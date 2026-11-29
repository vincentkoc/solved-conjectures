import Erdos478EvenGapBlockConcentration
import Erdos478WorstSurvivingHalf
import Erdos478ExactEndpointCorrection

/-! Every finite family of sampled gaps supplies actual disjoint collisions
in each open half after the short-set deletions on separated primes. -/
namespace Erdos478.EvenGapBlocks
open Finset Filter Topology RootMoments RobustHalves HalfDeficitDensity SplittingDensity PrimeSpacing
noncomputable section

private theorem disjoint_blocks {i j : ℕ} (ij : i≠j) : Disjoint (block i) (block j) := by
  apply disjoint_left.mpr
  intro r hr hs
  rcases lt_or_gt_of_ne ij with lt|gt
  · exact (lt_irrefl _) (member_separated lt hr hs).1
  · exact (lt_irrefl _) (member_separated gt hs hr).1

private def index : Nat.Primes ↪ ℕ where
  toFun r := r.val-1
  inj' := by
    intro r s eq
    apply Subtype.ext
    have := r.prop.pos
    have := s.prop.pos
    dsimp at eq
    omega

private theorem obs_le_starts (r : Nat.Primes) {p : ℕ} (pr : p.Prime) (big : cutoff (2*r.val)<p) :
    obs r p ≤ 2*((((starts (2*r.val) p).card/2:ℕ)):ℝ) := by
  let : Fact p.Prime := ⟨pr⟩
  have pos := r.prop.pos
  let k := 2*r.val
  have fac : k.factorial<p := (le_max_left ..).trans_lt big
  have not_boundary : ¬(k<p ∧ k.factorial%p=1) := by
    intro h
    have h' := h.2
    rw [Nat.mod_eq_of_lt fac] at h'
    exact (Nat.one_lt_factorial.mpr (show 2≤k by dsimp [k];omega)).ne' h'
  have eq : (starts k p).card = FrobeniusCounts.primeRoots (gapPoly k) p := by
    rw [starts_count (by dsimp [k];omega),LocalWitness.endpoint_correction,if_neg not_boundary,add_zero]
  dsimp [k] at eq
  obtain ⟨q,hq⟩ := start_count_even pos big
  have count : RootMoments.roots (gapPoly (2*r.val)) p = ((q+q:ℕ):ℝ) := by
    change ((FrobeniusCounts.primeRoots _ p:ℕ):ℝ)=_
    rw [←eq,hq]
  unfold obs
  split_ifs
  · positivity
  · calc
      _ ≤ RootMoments.roots (gapPoly (2*r.val)) p :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) (weight_bounds r).2
      _ = _ := by rw [count,hq,show (q+q)/2=q by omega,Nat.cast_add]; ring

theorem dominated_by_halves (n : ℕ) : ∃ K, ∀ᶠ p : ℕ in atTop, p.Prime →
    totalSample n p ≤ 2*(halfMass K p:ℝ) := by
  classical
  let S := (range n).biUnion block
  let K := S.sup Subtype.val
  refine ⟨K,?_⟩
  filter_upwards [eventually_gt_atTop (S.sup (fun r => cutoff (2*r.val)))] with p big pr
  let v (j : ℕ) := (starts (2*(j+1)) p).card/2
  have rep : totalSample n p = ∑ r∈S,obs r p := by
    simp only [totalSample,sample,Finset.sum_apply]
    exact (sum_biUnion (fun _ _ _ _ ne => disjoint_blocks ne)).symm
  have step (r : Nat.Primes) (hr : r∈S) : obs r p ≤ 2*(v (index r):ℝ) := by
    have id : index r+1=r.val := by change r.val-1+1=r.val; have := r.prop.pos;omega
    simpa only [v,id] using obs_le_starts r pr ((le_sup (f:=fun t => cutoff (2*t.val)) hr).trans_lt big)
  have sub : S.map index ⊆ range K := by
    intro j hj
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hj
    have top : r.val≤K := le_sup hr
    apply mem_range.mpr
    change r.val-1<K
    have := r.prop.pos
    omega
  have bound : (∑ r∈S, v (index r)) ≤ halfMass K p := by
    change _ ≤ ∑ j : Fin K,v j.val
    rw [Fin.sum_univ_eq_sum_range,←sum_map]
    exact sum_le_sum_of_subset sub
  rw [rep]
  calc
    _ ≤ _ := sum_le_sum step
    _ = 2*((∑ r∈S,v (index r):ℕ):ℝ) := by rw [Nat.cast_sum,mul_sum]
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left 2 bound

theorem sampled_worst (n b : ℕ) {a c : ℝ} (lt : a<c) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Separated a p → totalSample n p ≤ 2*((worstDeficit c b p+b:ℕ):ℝ) := by
  obtain ⟨K,hK⟩ := dominated_by_halves n
  filter_upwards [hK,separated_worst_bound K b lt] with p first second prime sep
  exact (first prime).trans (by exact_mod_cast Nat.mul_le_mul_left 2 (second prime sep))

#print axioms dominated_by_halves
#print axioms sampled_worst
end
end Erdos478.EvenGapBlocks

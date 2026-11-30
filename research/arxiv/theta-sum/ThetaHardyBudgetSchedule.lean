import ThetaNaturalPrimeMeans

/-! A deterministic schedule realizes a vanishing iterated prime mean with a single cutoff at each prime. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBudgetSchedule
open ThetaNaturalPrimeMeans (primeMean prime_mean_of_convergence)

def step (N : ℕ → ℕ) (p : ℕ) := Nat.findGreatest (fun j => j=0 ∨ N j≤p) p

lemma grows (N : ℕ → ℕ) : Tendsto (step N) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (max j (N j))] with p hp
  exact Nat.le_findGreatest ((le_max_left ..).trans hp) (Or.inr ((le_max_right ..).trans hp))

lemma reached (N : ℕ → ℕ) {p : ℕ} (pos : 0< step N p) : N (step N p)≤p := by
  have s : step N p=0 ∨ N (step N p)≤p :=
    Nat.findGreatest_spec (P:=fun j => j=0 ∨ N j≤p) (Nat.zero_le p) (Or.inl rfl : 0=0 ∨ N 0≤p)
  exact s.resolve_left pos.ne'

def weight (j : ℕ) := (1/(2:ℝ))^j

lemma weights (J X : ℕ) : (∑ j∈Ico J (X+1),weight j)≤weight J*2 := by
  rw [sum_Ico_eq_sum_range]
  unfold weight
  simp only [pow_add]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)

theorem diagonal (f : ℕ → ℕ → ℝ) (pos : ∀ j p,0≤f j p) (N : ℕ → ℕ)
    (bound : ∀ j X,N j≤X → primeMean (f j) X≤weight j) :
    Tendsto (primeMean (fun p => f (step N p) p)) atTop (𝓝 0) := by
  classical
  have decay : Tendsto weight atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨J,j,small⟩ := ((eventually_gt_atTop 0).and (decay.eventually_lt_const (show 0<ε/4 by positivity))).exists
  let early (p : ℕ) := if step N p<J then f (step N p) p else 0
  have vanish : Tendsto (primeMean early) atTop (𝓝 0) := by
    apply prime_mean_of_convergence
    intro t tp
    filter_upwards [(grows N).eventually_ge_atTop J] with p hp _
    simpa only [early,if_neg (not_lt.mpr hp),sub_zero,abs_zero] using tp
  filter_upwards [vanish.eventually_lt_const (half_pos he)] with X e
  let S := (Ico J (X+1)).filter (fun k => N k≤X)
  have point (p : ℕ) (m : p∈Nat.primesLE X) : f (step N p) p≤early p+∑ k∈S,f k p := by
    by_cases h : step N p<J
    · simp only [early,if_pos h,le_add_iff_nonneg_right]
      exact sum_nonneg (fun _ _ => pos _ _)
    · have le := (Nat.mem_primesLE.mp m).1
      have max : step N p≤p := Nat.findGreatest_le _
      have mem : step N p∈S := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt h,by omega⟩,(reached N (by omega)).trans le⟩
      simp only [early,if_neg h,zero_add]
      exact single_le_sum (fun k _ => pos k p) mem
  have m := div_le_div_of_nonneg_right (sum_le_sum point) (Nat.cast_nonneg (α:=ℝ) X.primeCounting)
  rw [sum_add_distrib,sum_comm (s:=Nat.primesLE X) (t:=S),add_div] at m
  rw [show (∑ k∈S,∑ p∈Nat.primesLE X,f k p)/(X.primeCounting:ℝ)=∑ k∈S,primeMean (f k) X by
    rw [sum_div];rfl] at m
  change primeMean (fun p => f (step N p) p) X≤primeMean early X+∑ k∈S,primeMean (f k) X at m
  have sum := sum_le_sum (s:=S) (fun k hk => bound k X (mem_filter.mp hk).2)
  have tail := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => N k≤X) (Ico J (X+1)))
    (fun k _ _ => (by unfold weight;positivity : 0≤weight k))).trans (weights J X)
  have nonneg : 0≤primeMean (fun p => f (step N p) p) X := div_nonneg (sum_nonneg (fun _ _ => pos _ _)) (Nat.cast_nonneg _)
  change (∑ i∈S,weight i)≤weight J*2 at tail
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nonneg]
  linarith only [m,sum,tail,e,small]

end Arxiv.«2501.03234».ThetaHardyBudgetSchedule
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetSchedule.diagonal

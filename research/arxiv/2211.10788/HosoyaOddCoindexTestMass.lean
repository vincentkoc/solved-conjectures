import HosoyaRankResidueCapacity
import HosoyaCoindexSourceTests

/-! Odd coindex divisors have enough total logarithmic prime weight to force an unbounded mean. -/
namespace Arxiv.«2211.10788».HosoyaLargerSieve
open Finset Filter Real DicksonModels HosoyaGlobalRank HosoyaCoindexFibres OddHosoyaAction
open Erdos478 Erdos478.RootMoments Erdos478.FrobeniusCounts
open scoped Topology Classical
noncomputable section

def used (n p : ℕ) : ℝ := if coindexEvent n false p then n.totient else 0

theorem odd_test_mean {n : ℕ} (odd : Odd n) :
    Tendsto (fun Q => mean Q (used n)) atTop (𝓝 (1/(n:ℝ))) := by
  let : NeZero n := ⟨odd.pos.ne'⟩
  let A := mertensAverage
  have modelMean := root_count_mean A odd (statistic n false)
  rw [affine_probability] at modelMean
  simp only [Bool.false_eq_true,if_false] at modelMean
  let hit := fun p => if coindexEvent n false p then (1:ℝ) else 0
  have primeMean : Tendsto (fun Q => A.avg Q hit) atTop (𝓝 (1/((n:ℝ)*n.totient))) := by
    apply CollisionLaw.mean_of_change A (b:=fun p => statistic n false (fun b => primeRoots (model ℤ n b) p)) 11 _ modelMean
    intro p big pr
    let : Fact p.Prime := ⟨pr⟩
    exact event_weight (by omega) odd.pos false
  have point : used n=(n.totient:ℝ) • hit := by
    funext p
    simp [used,hit,Pi.smul_apply,mul_ite]
  have phi : (n.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr odd.pos).ne'
  have h := primeMean.const_mul (n.totient:ℝ)
  have eq : (n.totient:ℝ)*(1/((n:ℝ)*n.totient))=1/(n:ℝ) := by field_simp
  rw [eq] at h
  simpa only [A,mertensAverage,point,map_smul,smul_eq_mul] using h

def oddLevel (i : ℕ) := 2*i+1

theorem partial_le_index {p : ℕ} (pr : p.Prime) (K : ℕ) :
    (∑ i∈range K,used (oddLevel i) p) ≤ indexWeight p := by
  by_cases big : 11<p
  · let : Fact p.Prime := ⟨pr⟩
    let I := DicksonDivisors.coindex p
    have pos : 0<I := coindex_positive big
    let D := (range K).filter fun i => oddLevel i∣I
    have equiv (n : ℕ) : coindexEvent n false p ↔ n∣I := by
      simp [coindexEvent,big,←coindex_factor_iff big,I]
    have eq : (∑ i∈range K,used (oddLevel i) p)=(∑ i∈D,(oddLevel i).totient:ℕ) := by
      simp [used,equiv,D,sum_filter,Nat.cast_sum]
    rw [eq]
    simp only [indexWeight,dif_pos (show p.Prime ∧ 11<p from ⟨pr,big⟩)]
    apply Nat.cast_le.mpr
    change (∑ i∈D,(oddLevel i).totient)≤I
    rw [←Nat.sum_totient I]
    have inj : Set.InjOn oddLevel (D:Set ℕ) := by intro a _ b _ eq;unfold oddLevel at eq;omega
    rw [←sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,pos.ne'⟩) (fun _ _ _ => Nat.zero_le _)
  · simp [used,coindexEvent,indexWeight,big]

theorem partial_mean (K : ℕ) :
    Tendsto (fun Q => mean Q (∑ i∈range K,used (oddLevel i))) atTop
      (𝓝 (∑ i∈range K,1/(oddLevel i:ℝ))) := by
  simp only [map_sum]
  exact tendsto_finsetSum _ fun i _ => odd_test_mean (show Odd (oddLevel i) from ⟨i,rfl⟩)

theorem index_mean_diverges :
    Tendsto (fun Q => mean Q (fun p => (indexWeight p:ℝ))) atTop atTop := by
  have sums : Tendsto (fun K => ∑ i∈range K,1/(oddLevel i:ℝ)) atTop atTop := by
    have lower := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num : (0:ℝ)<1/2)
    apply tendsto_atTop_mono _ lower
    intro K
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simp only [oddLevel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    linarith
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨K,large⟩ := (sums.eventually_gt_atTop B).exists
  filter_upwards [(partial_mean K).eventually (eventually_gt_nhds large)] with Q hQ
  exact hQ.le.trans (mean_mono Q fun p hp => by simpa only [Finset.sum_apply] using partial_le_index hp K)

#print axioms odd_test_mean
#print axioms index_mean_diverges
end
end Arxiv.«2211.10788».HosoyaLargerSieve

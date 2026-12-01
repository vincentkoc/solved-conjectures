import HosoyaNormDyadicLosses

/-! Summing the two disjoint dyadic losses gives a rational matrix
for the four signs on the odd ramified slopes. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Finset Filter Topology
open scoped Classical
noncomputable section

theorem conditional_add (N : ℕ) (a b : Bool) (v w : Motion (2^N) → ℝ) :
    conditionalMean N a b (v+w)=conditionalMean N a b v+conditionalMean N a b w := by
  have eq : (fun M => gate a b M*(v+w) M)=(fun M => gate a b M*v M)+(fun M => gate a b M*w M) := by
    funext M;exact mul_add _ _ _
  unfold conditionalMean;rw [eq,map_add,mul_add]

theorem conditional_sum (N : ℕ) (a b : Bool) (s : Finset ℕ) (v : ℕ → Motion (2^N) → ℝ) :
    conditionalMean N a b (∑ j∈s,v j)=∑ j∈s,conditionalMean N a b (v j) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [sum_empty,conditionalMean,Pi.zero_apply,mul_zero]
      change 4 * Erdos478.FrobeniusCounts.uniform (Motion (2^N)) (0 : Motion (2^N) → ℝ) = 0
      rw [map_zero,mul_zero]
  | insert j s no ih => simp only [sum_insert no,conditional_add,ih]

theorem conditional_half (N : ℕ) (a b : Bool) (w : Motion (2^N) → ℝ) :
    conditionalMean N a b ((1/2:ℝ) • w)=conditionalMean N a b w/2 := by
  have eq : (fun M => gate a b M*((1/2:ℝ) • w) M)=(1/2:ℝ) • (fun M => gate a b M*w M) := by
    funext M;simp only [Pi.smul_apply,smul_eq_mul];ring
  unfold conditionalMean;rw [eq,map_smul,smul_eq_mul];ring

def dyadicKeep {n : ℕ} (R : ℕ) : Motion n → ℝ :=
  1-(∑ j∈range R,firstLoss j)-(1/2:ℝ) • (∑ j∈range R,halfEvent j)

theorem dyadic_mean {N R : ℕ} (big : 2≤N) (depth : R+1≤N) (a b : Bool) :
    conditionalMean N a b (dyadicKeep R)=1-(∑ j∈range R,firstCost a b j)-∑ j∈range R,halfCost a b j := by
  simp only [dyadicKeep,conditional_sub,conditional_one big,conditional_sum,conditional_half,sum_div]
  have f (j : ℕ) (inr : j∈range R) := first_mean (N:=N) big (by have := mem_range.mp inr;omega : j+1≤N) a b
  have h (j : ℕ) (inr : j∈range R) := half_mean (N:=N) (by have := mem_range.mp inr;omega : j+2≤N) a b
  rw [sum_congr rfl f,sum_congr rfl h]

def geometric (k R : ℕ) : ℝ := ∑ j∈range R,(zMass (j+1))^k

theorem geometric_limit {k : ℕ} (pos : 0<k) :
    Tendsto (geometric k) atTop (𝓝 (1/((2:ℝ)^k-1))) := by
  let v : ℝ := 1/2^k
  have gt : 1<(2:ℝ)^k := one_lt_pow₀ (by norm_num) pos.ne'
  have non : 0≤v := by dsimp [v];positivity
  have small : v<1 := by dsimp [v];apply (div_lt_iff₀ (by positivity : 0<(2:ℝ)^k)).mpr;simpa using gt
  have eq (j : ℕ) : (zMass (j+1))^k=v*v^j := by
    unfold zMass v
    rw [div_pow,div_pow,one_pow,one_pow,←pow_mul,←pow_mul,show (j+1)*k=k+k*j by ring,pow_add]
    ring
  have sum : geometric k=fun R => v*∑ j∈range R,v^j := by funext R;simp only [geometric,eq,mul_sum]
  rw [sum]
  have l := (hasSum_geometric_of_lt_one non small).tendsto_sum_nat.const_mul v
  have lim : v*(1-v)⁻¹=1/((2:ℝ)^k-1) := by
    have nz := ne_of_gt (sub_pos.mpr gt)
    dsimp [v]
    field_simp
  rwa [lim] at l

def matrix (a b : Bool) (x y : ℝ) : ℝ :=
  if a then (if b then 1-y-(x-y)/4 else 1/2) else (if b then 1/2-x/4 else 3/4)

theorem finite_matrix (a b : Bool) (R : ℕ) :
    conditionalMean (R+2) a b (dyadicKeep (R+1))=matrix a b (geometric 2 R) (geometric 3 R) := by
  rw [dyadic_mean (by omega) (by omega),sum_range_succ',sum_range_succ']
  have f (j : ℕ) := (positive_cost (by omega : 0<j+1) a b).1
  have h (j : ℕ) := (positive_cost (by omega : 0<j+1) a b).2
  rw [(zero_cost a b).1,(zero_cost a b).2]
  simp_rw [f,h]
  cases a <;> cases b <;> simp [matrix,geometric,sum_sub_distrib,←sum_div] <;> ring

theorem matrix_limit (a b : Bool) :
    Tendsto (fun R => conditionalMean (R+2) a b (dyadicKeep (R+1))) atTop
      (𝓝 (if a then (if b then 17/21 else 1/2) else (if b then 5/12 else 3/4))) := by
  simp_rw [finite_matrix]
  have x : Tendsto (geometric 2) atTop (𝓝 (1/3:ℝ)) := by convert geometric_limit (by decide : 0<2) using 2; norm_num
  have y : Tendsto (geometric 3) atTop (𝓝 (1/7:ℝ)) := by convert geometric_limit (by decide : 0<3) using 2; norm_num
  cases a <;> cases b <;> simp only [matrix,Bool.false_eq_true,if_false,if_true]
  · exact tendsto_const_nhds
  · convert (tendsto_const_nhds (x:=(1/2:ℝ))).sub (x.div_const 4) using 2; norm_num
  · exact tendsto_const_nhds
  · convert ((tendsto_const_nhds (x:=(1:ℝ))).sub y).sub ((x.sub y).div_const 4) using 2; norm_num

#print axioms dyadic_mean
#print axioms finite_matrix
#print axioms matrix_limit
end
end Arxiv.«2211.10788».NormEuler

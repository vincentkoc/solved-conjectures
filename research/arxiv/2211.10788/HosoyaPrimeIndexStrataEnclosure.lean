import HosoyaStrataConductorLimits
import HosoyaPrimitivePairLowerBounds

/-! A rational enclosure for the portion of prime-index support covered by the two disjoint strata. -/
namespace Arxiv.«2211.10788».PrimeIndexStrata
open Finset Filter Topology OddHosoyaAction OddHosoyaAction.QuadraticCRT AlmostPrimeSupport SimultaneousPrimitive
open scoped Classical
noncomputable section

def coveredDensity := stratumDensity none+stratumDensity (some true)
def partialCovered (m : ℕ) := (4829/12426:ℝ)*∏ q∈primeBank m,(1-2*fullMass q.val)
def localStep (k : ℕ) : ℝ := if k.Prime ∧ Odd k then 1-2*fullMass k else 1

theorem weight_comparison {k : ℕ} (large : 3 ≤ k) : stepWeight k≤localStep k ∧ localStep k≤1 := by
  unfold stepWeight localStep
  split_ifs with pr
  · have hk : (3:ℝ) ≤ k := by exact_mod_cast large
    have hk2 : 0<(k:ℝ)^2 := by positivity
    have cube : 1<(k:ℝ)^3 := by nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) (sq_nonneg ((k:ℝ)+1))]
    have eq : 2*fullMass k≤loss k := by
      unfold fullMass loss
      rw [←mul_div_assoc,div_le_div_iff₀ (by linarith) (mul_pos hk2 (by linarith))]
      nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) (sq_nonneg ((k:ℝ)+1))]
    exact ⟨sub_le_sub_left eq _,sub_le_self _ (by unfold fullMass;positivity)⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem covered_range (m : ℕ) : partialCovered m=(4829/12426:ℝ)*∏ k∈range (m+1),localStep k := by
  unfold partialCovered
  congr 1
  let f (x : ℕ) := if Odd x then 1-2*fullMass x else 1
  have filtered : (∏ q∈primeBank m,(1-2*fullMass q.val))=∏ q∈m.primesLE.subtype Nat.Prime,f q.val := by
    unfold primeBank
    exact prod_filter _ _
  rw [filtered,prod_subtype_eq_prod_filter f,Nat.primesLE_eq_filter_range]
  simp only [filter_filter,and_self]
  rw [prod_filter]
  apply prod_congr rfl
  intro k _
  by_cases prime : k.Prime <;> by_cases odd : Odd k <;> simp [f,localStep,prime,odd]

theorem covered_step (m : ℕ) : partialCovered (m+1)=partialCovered m*localStep (m+1) := by
  rw [covered_range,covered_range,prod_range_succ,mul_assoc]

theorem covered_nonneg (m : ℕ) : 0≤partialCovered m := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 4829/12426)
  apply prod_nonneg
  intro q h
  have od := (mem_prime_bank.mp h).2
  have large : 3 ≤ q.val := by have := q.property.two_le;obtain ⟨j,h⟩ := od;omega
  have lift := (weight_comparison large).1
  have kp : q.val.Prime ∧ Odd q.val := ⟨q.property,od⟩
  simp only [stepWeight,localStep,if_pos kp] at lift
  exact (sub_nonneg.mpr (loss_bounds q.property.two_le).2).trans lift

theorem covered_telescope {m : ℕ} (large : 61 ≤ m) :
    partialCovered 61*60/62*(((m:ℝ)+1)/(m-1)) ≤ partialCovered m := by
  induction m,large using Nat.le_induction with
  | base => norm_num; linarith
  | succ m hm ih =>
    have x : (61:ℝ) ≤ m := by exact_mod_cast hm
    have k : 3 ≤ m+1 := by omega
    have step := (step_bounds k).1.trans (weight_comparison k).1
    push_cast at step ⊢
    have pos : 0 ≤ (((m:ℝ)+1-2)*(m+1+1))/((m+1-1)*(m+1)) := by
      apply div_nonneg <;> apply mul_nonneg <;> linarith
    rw [covered_step m]
    have h := mul_le_mul ih step pos (covered_nonneg m)
    apply le_trans (le_of_eq ?_) h
    field_simp [show (m:ℝ)-1≠0 by linarith,show (m:ℝ)+1≠0 by linarith,show (m:ℝ)≠0 by linarith]; ring

theorem covered_upper {m : ℕ} (large : 61 ≤ m) : partialCovered m≤partialCovered 61 := by
  induction m,large using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [covered_step m]
    exact (mul_le_of_le_one_right (covered_nonneg _) (weight_comparison (by omega : 3 ≤ m+1)).2).trans ih

theorem covered_limit : Tendsto partialCovered atTop (𝓝 coveredDensity) := by
  apply ((mass_bank_limit none).add (mass_bank_limit (some true))).congr'
  filter_upwards [eventually_ge_atTop 11] with m hm
  have h5 : five∈primeBank m := mem_prime_bank.mpr ⟨show five.val ≤ m by change 5 ≤ m;omega,by decide⟩
  have h11 : eleven∈primeBank m := mem_prime_bank.mpr ⟨hm,by decide⟩
  rw [mass_full _ _ h5 h11,mass_full _ _ h5 h11]
  unfold partialCovered
  norm_num [scale];ring

theorem covered_enclosure : (6/25:ℝ)<coveredDensity ∧ coveredDensity<1/4 := by
  have initialBound : (6/25:ℝ)<partialCovered 61*60/62 ∧ partialCovered 61<1/4 := by
    rw [covered_range]
    norm_num [prod_range_succ,localStep,fullMass,Nat.odd_iff]
  refine ⟨initialBound.1.trans_le (ge_of_tendsto covered_limit ?_),lt_of_le_of_lt (le_of_tendsto covered_limit ?_) initialBound.2⟩
  · filter_upwards [eventually_ge_atTop 61] with m hm
    have x : (61:ℝ) ≤ m := by exact_mod_cast hm
    have ratio : 1 ≤ ((m:ℝ)+1)/(m-1) := (one_le_div (by linarith)).mpr (by linarith)
    exact (le_mul_of_one_le_right (by have := covered_nonneg 61; positivity : 0 ≤ partialCovered 61*60/62) ratio).trans (covered_telescope hm)
  · exact (eventually_ge_atTop 61).mono (fun _ h => covered_upper h)

#print axioms covered_enclosure
end
end Arxiv.«2211.10788».PrimeIndexStrata

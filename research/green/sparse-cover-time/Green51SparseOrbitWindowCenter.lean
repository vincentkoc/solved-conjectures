import Green51GeometricMaximumApproximation

/-! # Two-sided load bounds around the base-two logarithm of the cell count -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51PowerOrbitOptima Green51SparseOrbitCounts
open scoped Classical Topology

namespace Green51SparseCoverTime

def middle (M : ℕ) : ℕ := Nat.log 2 M

noncomputable def population (K : Type*) [Field K] [Fintype K] (m e : ℕ) : ℕ :=
  Fintype.card K*(orbit K (2^(e+m)-3)).card

theorem population_ge (K : Type*) [Field K] [Fintype K] (m e : ℕ) :
    Fintype.card K ≤ population K m e := by
  have one : (1:K) ∈ orbit K (2^(e+m)-3) :=
    mem_image.mpr ⟨(1:Kˣ),mem_univ _,by simp⟩
  exact Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨1,one⟩)

theorem population_load (K : Type*) [Field K] [Fintype K] (m e n : ℕ) :
    (population K m e:ℝ)*rate n=loadAt K m e n := by simp [population,loadAt]

theorem middle_load {M : ℕ} (positive : 0 < M) :
    1 ≤ (M:ℝ)*rate (middle M) ∧ (M:ℝ)*rate (middle M) < 2 := by
  have low := Nat.pow_log_le_self 2 positive.ne'
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  unfold middle rate
  rw [mul_one_div]
  have den : 0 < (2:ℝ)^(Nat.log 2 M) := by positivity
  constructor
  · apply (one_le_div den).mpr
    exact_mod_cast low
  · apply (div_lt_iff₀ den).mpr
    rw [pow_succ,Nat.mul_comm] at high
    exact_mod_cast high

theorem rate_add (a b : ℕ) : rate (a+b)=rate a*rate b := by
  simp only [rate,pow_add,one_div_mul_one_div]

theorem upper_load {M : ℕ} (positive : 0 < M) (b : ℕ) :
    (M:ℝ)*rate (middle M+b) ≤ 2*rate b := by
  rw [rate_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (middle_load positive).2.le (unit_rate b).1.le

theorem lower_load {M b : ℕ} (positive : 0 < M) (before : b ≤ middle M) :
    1/((M:ℝ)*rate (middle M-b)) ≤ rate b := by
  apply (div_le_iff₀ (mul_pos (by exact_mod_cast positive) (unit_rate _).1)).mpr
  rw [mul_left_comm,mul_comm (rate b),←rate_add,Nat.sub_add_cancel before]
  exact (middle_load positive).1

theorem population_grows {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    (m e : ℕ → ℕ) (grow : Tendsto m atTop atTop) (dim : ∀ i,Fintype.card (K i)=2^m i) :
    Tendsto (fun i => (population (K i) (m i) (e i):ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun i => (2:ℝ)^m i) (fun i => ?_) ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp grow)
  exact_mod_cast (dim i ▸ population_ge (K i) (m i) (e i) : 2^m i ≤ population (K i) (m i) (e i))

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.middle
#print axioms Green51SparseCoverTime.population
#print axioms Green51SparseCoverTime.population_ge
#print axioms Green51SparseCoverTime.population_load
#print axioms Green51SparseCoverTime.middle_load
#print axioms Green51SparseCoverTime.rate_add
#print axioms Green51SparseCoverTime.upper_load
#print axioms Green51SparseCoverTime.lower_load
#print axioms Green51SparseCoverTime.population_grows

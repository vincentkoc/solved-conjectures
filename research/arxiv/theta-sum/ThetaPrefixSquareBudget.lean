import ThetaNegativePrefixCount

/-! A large signed difference of prefixes costs cubic mass in the sum of squared prefixes. -/
namespace Arxiv.«2501.03234».ThetaPrefixSquareBudget
open Finset Real ThetaNegativePrefixCount
noncomputable section
open scoped Classical

def partialSum (g : ℕ → ℝ) (n : ℕ) := ∑ i∈range n,g i
def energy (g : ℕ → ℝ) (n : ℕ) := ∑ j∈range n,(partialSum g (j+1))^2

theorem fault_cost (g : ℕ → ℝ) {T : ℝ} (hT : 0≤T) (n : ℕ) :
    T^2*(faults g T n:ℝ) ≤ energy g n := by
  let B := (range n).filter (fun j => partialSum g (j+1) < -T)
  have h (j : ℕ) (hj : j∈B) : T^2 ≤ (partialSum g (j+1))^2 := by
    have h := (mem_filter.mp hj).2
    change partialSum g (j+1)< -T at h
    simpa only [neg_sq] using pow_le_pow_left₀ hT (by linarith : T ≤ -partialSum g (j+1)) 2
  have hc : faults g T n=B.card := by
    unfold faults B
    congr 1
  calc _ = ∑ _j∈B,T^2 := by rw [hc,sum_const,nsmul_eq_mul,mul_comm]
       _ ≤ ∑ j∈B,(partialSum g (j+1))^2 := sum_le_sum h
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)

theorem negative (g : ℕ → ℝ) {m n : ℕ} (hm : m≤n) (hg : ∀ i,-1≤g i)
    {T : ℝ} (hT : 0<T) (h : partialSum g m < -2*T) : T^3 < energy g n := by
  have hh := lower g hT.le hg m
  change -(T+(faults g T m:ℝ)) ≤ partialSum g m at hh
  have hc : T<(faults g T n:ℝ) := by linarith only [hh,h,show (faults g T m:ℝ)≤faults g T n by exact_mod_cast mono g T hm]
  nlinarith only [mul_lt_mul_of_pos_left hc (sq_pos_of_pos hT),fault_cost g hT.le n]

theorem difference (g : ℕ → ℝ) {a b n : ℕ} (ha : a≤n) (hb : b≤n) (hg : ∀ i,|g i|≤1)
    {T : ℝ} (hT : 0<T) (h : partialSum g b-partialSum g a < -T) :
    T^3/64 < energy g n := by
  have ht : 0<T/4 := by positivity
  by_cases hl : partialSum g b < -2*(T/4)
  · have hh := negative g hb (fun i => (abs_le.mp (hg i)).1) ht hl
    linarith only [hh]
  · let f := fun i => -g i
    have hneg (i : ℕ) : partialSum f i= -partialSum g i := by simp [f,partialSum,sum_neg_distrib]
    have he : energy f n = energy g n := by simp only [energy,hneg,neg_sq]
    have hf (i : ℕ) : -1 ≤ f i := by dsimp [f];linarith only [(abs_le.mp (hg i)).2]
    have hh := negative f ha hf ht (by rw [hneg];linarith)
    rw [he] at hh
    linarith only [hh]

#print axioms fault_cost
#print axioms difference
end
end Arxiv.«2501.03234».ThetaPrefixSquareBudget

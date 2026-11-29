import Erdos478CentralWindowLoss
import Erdos478LogarithmicEndDepth

/-! # A logarithmic prime budget for the joint midpoint and end windows -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section
open Real
def mass (p : ℕ) (z : Mark×Mark) : ℝ := ((determinant z.1 z.2).natAbs.factorization p : ℝ)/(radius z.1 z.2:ℝ)
def totalMass (p N : ℕ) := ∑ z∈pairs N,mass p z

theorem radius_positive (x y : Mark) : 0<radius x y := (depth_pos x).trans_le (le_max_left ..)
theorem radius_of_mem {z : Mark×Mark} {N : ℕ} (hz : z∈pairs N) : radius z.1 z.2≤N := by
  obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hz).1
  exact max_le (mem_pool.mp u) (mem_pool.mp v)

theorem mass_nonneg (p : ℕ) (z : Mark×Mark) : 0≤mass p z := by unfold mass;positivity

theorem relative_loss {p H N : ℕ} [prime : Fact p.Prime] (odd : p%2=1) (hh : 2≤H)
    (fit : H≤middle p) (hn : H≤N) : (loss p H:ℝ)/H≤totalMass p N := by
  have lower (z : Mark×Mark) (hz : z∈hits p H) : (1:ℝ)/H≤mass p z := by
    obtain ⟨pair,div⟩ := mem_filter.mp hz
    have pos := Int.natAbs_pos.mpr (mem_filter.mp pair).2
    have val : 1≤(determinant z.1 z.2).natAbs.factorization p :=
      (prime.out.pow_dvd_iff_le_factorization pos.ne').mp (by simpa using div)
    exact div_le_div₀ (by positivity) (by exact_mod_cast val) (by exact_mod_cast radius_positive z.1 z.2)
      (by exact_mod_cast radius_of_mem pair)
  have sub : hits p H⊆pairs N := by
    intro z hz
    obtain ⟨mem,ne⟩ := mem_filter.mp (mem_filter.mp hz).1
    obtain ⟨hx,hy⟩ := mem_product.mp mem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_pool.mpr ((mem_pool.mp hx).trans hn),mem_pool.mpr ((mem_pool.mp hy).trans hn)⟩,ne⟩
  have cost := (sum_le_sum lower).trans (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => mass_nonneg p z))
  calc (loss p H:ℝ)/H≤((hits p H).card:ℝ)/H := by gcongr;exact_mod_cast loss_le_hits odd hh fit
       _≤_ := by simpa only [totalMass,sum_const,nsmul_eq_mul,mul_one_div] using cost

private theorem pair_budget (Q : Finset ℕ) {z : Mark×Mark} {N : ℕ} (mem : z∈pairs N) :
    ∑ p∈Q,mass p z*log p≤9*EndWindows.logDepth N := by
  let r := radius z.1 z.2
  let D := (determinant z.1 z.2).natAbs
  have rp : (0:ℝ)<r := by exact_mod_cast radius_positive ..
  have dp : 0<D := Int.natAbs_pos.mpr (mem_filter.mp mem).2
  have height : (D:ℝ)≤(2*((r:ℝ)+1))^(9*r) := by exact_mod_cast determinant_bound (x:=z.1) (y:=z.2) (le_max_left ..) (le_max_right ..)
  have ub := (PrimeSpacing.valuation_log_le Q D).trans (log_le_log (Nat.cast_pos.mpr dp) height)
  rw [log_pow] at ub
  have mono := EndWindows.logDepth_mono (radius_of_mem mem)
  change log (2*((r:ℝ)+1))≤EndWindows.logDepth N at mono
  have e (p : ℕ) : mass p z*log p=((D.factorization p:ℝ)*log p)/r := by unfold mass;dsimp [D,r];ring
  simp_rw [e]
  rw [←sum_div,div_le_iff₀ rp]
  push_cast at ub
  nlinarith only [ub,mul_le_mul_of_nonneg_right mono rp.le]

theorem total_budget (Q : Finset ℕ) (N : ℕ) :
    ∑ p∈Q,totalMass p N*log p≤225*(N:ℝ)^2*EndWindows.logDepth N := by
  simp only [totalMass,sum_mul]
  rw [sum_comm]
  apply (sum_le_sum fun z hz => pair_budget Q hz).trans
  rw [sum_const,nsmul_eq_mul]
  have sz : (pairs N).card≤(5*N)^2 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_product,pow_two]
    exact Nat.mul_le_mul (pool_bound _) (pool_bound _)
  have real : ((pairs N).card:ℝ)≤(5*(N:ℝ))^2 := by exact_mod_cast sz
  nlinarith only [mul_le_mul_of_nonneg_right real (EndWindows.logDepth_pos N).le]

#print axioms relative_loss
#print axioms total_budget
end
end Erdos478.CentralWindows

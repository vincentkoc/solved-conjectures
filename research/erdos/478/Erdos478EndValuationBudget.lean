import Erdos478EndPairLoss
import Erdos478ValuationLogBudget

/-! # A prime-weighted budget for the worst joint end-window loss -/
namespace Erdos478.EndWindows
open Finset Real
open scoped Classical
noncomputable section

def mass (p : ℕ) (z : Label × Label) : ℝ :=
  ((det z.1 z.2).natAbs.factorization p : ℝ)/(radius z.1 z.2 : ℝ)

def totalMass (p N : ℕ) : ℝ := ∑ z∈pairs N, mass p z

theorem radius_pos (x y : Label) : 0<radius x y :=
  (show 0<depth x from Nat.succ_pos _).trans_le (le_max_left ..)

theorem mass_nonneg (p : ℕ) (z : Label × Label) : 0≤mass p z := by unfold mass;positivity

theorem radius_le {z : Label×Label} {N : ℕ} (hz : z∈pairs N) : radius z.1 z.2≤N := by
  obtain ⟨mem,_⟩ := mem_filter.mp hz
  exact max_le (mem_marks.mp (mem_product.mp mem).1) (mem_marks.mp (mem_product.mp mem).2)

theorem pairs_mono {H N : ℕ} (hn : H≤N) : pairs H ⊆ pairs N := by
  intro z hz
  obtain ⟨mem,ne⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp mem
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_marks.mpr ((mem_marks.mp hx).trans hn),
    mem_marks.mpr ((mem_marks.mp hy).trans hn)⟩,ne⟩

theorem hits_charge {p H N : ℕ} (prime : p.Prime) (hn : H≤N) :
    ((hits p H).card:ℝ)/H≤totalMass p N := by
  have each (z : Label×Label) (hz : z∈hits p H) : (1:ℝ)/H≤mass p z := by
    obtain ⟨pair,div⟩ := mem_filter.mp hz
    have ep := (mem_filter.mp pair).2
    have pos := Int.natAbs_pos.mpr (det_ne ep)
    have val : 1≤(det z.1 z.2).natAbs.factorization p :=
      (prime.pow_dvd_iff_le_factorization pos.ne').mp (by simpa using div)
    change (1:ℝ)/H≤((det z.1 z.2).natAbs.factorization p:ℝ)/(radius z.1 z.2:ℝ)
    have rl : (radius z.1 z.2 : ℝ)≤H := by exact_mod_cast radius_le pair
    exact div_le_div₀ (by positivity) (by exact_mod_cast val)
      (by exact_mod_cast radius_pos z.1 z.2) rl
  have sub : hits p H⊆pairs N := (filter_subset ..).trans (pairs_mono hn)
  have upper := sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => mass_nonneg p z)
  simpa only [totalMass,sum_const,nsmul_eq_mul,mul_one_div] using (sum_le_sum each).trans upper

theorem relative_loss {p H N : ℕ} [h : Fact p.Prime] (hh : 0<H) (hp : H+1<p) (hn : H≤N) :
    ((2*H-(endValues p H).card:ℕ):ℝ)/H≤totalMass p N := by
  apply le_trans _ (hits_charge h.out hn)
  gcongr
  exact_mod_cast loss_le_hits hh hp

private theorem one_pair_budget (Q : Finset ℕ) {z : Label×Label} {N : ℕ}
    (hz : z∈pairs N) : ∑ p∈Q, mass p z*log p ≤ 2*log (2*(N:ℝ)) := by
  let r := radius z.1 z.2
  let D := (det z.1 z.2).natAbs
  have pr : (0:ℝ)<r := by exact_mod_cast radius_pos z.1 z.2
  have dp : 0<D := Int.natAbs_pos.mpr (det_ne (mem_filter.mp hz).2)
  have ub : (D:ℝ)≤(2*(r:ℝ))^(2*r) := by exact_mod_cast det_size z.1 z.2
  have ll := log_le_log (Nat.cast_pos.mpr dp) ub
  rw [log_pow] at ll
  have vv := (PrimeSpacing.valuation_log_le Q D).trans ll
  have eq (p : ℕ) : mass p z*log p=((D.factorization p:ℝ)*log p)/(r:ℝ) := by
    unfold mass
    dsimp [D,r]
    ring
  simp_rw [eq]
  rw [←sum_div,div_le_iff₀ pr]
  have rn : (r:ℝ)≤N := by exact_mod_cast radius_le hz
  have mono := Real.log_le_log (by positivity : 0<2*(r:ℝ))
    (mul_le_mul_of_nonneg_left rn (by norm_num : (0:ℝ)≤2))
  push_cast at vv
  nlinarith only [vv,mul_le_mul_of_nonneg_right mono pr.le]

/-- One weight controls all smaller windows. Summing valuations before summing
over the ordered pairs costs only one logarithm. -/
theorem total_budget (Q : Finset ℕ) {N : ℕ} (hn : 0<N) :
    ∑ p∈Q, totalMass p N*log p ≤ 8*(N:ℝ)^2*log (2*(N:ℝ)) := by
  simp only [totalMass,sum_mul]
  rw [sum_comm]
  apply (sum_le_sum (fun z hz => one_pair_budget Q hz)).trans
  rw [sum_const,nsmul_eq_mul]
  have sz : (pairs N).card≤(2*N)^2 := by
    simpa only [pairs,card_product,marks_card,pow_two] using
      card_le_card (filter_subset (fun z : Label×Label => z.1≠z.2) ((marks N) ×ˢ (marks N)))
  have sz' : ((pairs N).card:ℝ)≤(2*(N:ℝ))^2 := by exact_mod_cast sz
  have npos : (1:ℝ)≤N := by exact_mod_cast hn
  have lg : 0≤log (2*(N:ℝ)) := log_nonneg (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right sz' lg]

#print axioms hits_charge
#print axioms relative_loss
#print axioms total_budget
end
end Erdos478.EndWindows

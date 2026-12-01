import RunnerWideWindow

/-! The exact endpoint atom and the two sides of its transition scale in the original speed box. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset Filter Topology

theorem isolated_endpoint {k N H : ℕ} (hH : 3≤H) (hlarge : 4*N<H) :
    upperWindow (k+1) N H=hits (k+1) N := by
  classical
  rw [window_split (by omega) (by omega)]
  suffices nearMisses (k+1) N H=∅ by simp [this]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (cell_cover hH hv)
  obtain ⟨P,hP,hp⟩ := mem_biUnion.mp hj
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hp
  have hP' := mem_Icc.mp hP
  have hg : 0<P.gcd a := Nat.gcd_pos_of_pos_left _ hP'.1
  have hge : H≤H*P.gcd a := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left H hg
  have hn : ¬H*P.gcd a≤4*P := by omega
  simp [cell,hn] at ha

theorem exact_atom_frequency {k : ℕ} (hk : 1≤k) :
    Tendsto (fun N : ℕ => ((distinctPart (hits (k+1) N)).card:ℝ)/
      (distinctPart (box (k+1) N)).card) atTop (𝓝 (1/((2:ℝ)^(k+1)-1))) := by
  let H (N : ℕ) := (N+3)^2
  have hh (N) : 3≤H N := by dsimp [H]; ring_nf; omega
  have hbig (N) : 4*N<H N := by dsimp [H]; ring_nf; omega
  have small : Tendsto (fun N : ℕ => (N:ℝ)/(H N:ℝ)^k) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (0:ℝ)<N := by exact_mod_cast hN
    have hp : (1:ℝ)≤(H N:ℝ) := by exact_mod_cast (hh N).trans' (by decide : 1≤3)
    have hpow := le_self_pow₀ hp (by omega : k≠0)
    apply (div_le_div_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hp) _) hn).mpr
    rw [one_mul]
    apply le_trans _ hpow
    dsimp [H]
    push_cast
    nlinarith
  have ht := distinct_window_limit hk (Eventually.of_forall hh) small
  simpa only [fun N => isolated_endpoint (k:=k) (hh N) (hbig N)] using ht

theorem critical_windows (k : ℕ) (H : ℕ → ℕ) (hH : ∀ᶠ N in atTop,3≤H N) :
    (Tendsto (fun N : ℕ => (N:ℝ)/(H N:ℝ)^(k+1)) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => ((distinctPart (upperWindow (k+2) N (H N))).card:ℝ)/
        (distinctPart (box (k+2) N)).card) atTop (𝓝 (1/((2:ℝ)^(k+2)-1)))) ∧
    (Tendsto (fun N : ℕ => (H N:ℝ)^(k+1)/N) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => ((distinctPart (upperWindow (k+2) N (H N))).card:ℝ)/
        (distinctPart (box (k+2) N)).card) atTop (𝓝 1)) := by
  refine ⟨distinct_window_limit (by omega) hH,wide_window_limit ?_⟩
  filter_upwards [hH] with N hn
  omega

#print axioms LonelyRunnerConjecture.HalfScale.isolated_endpoint
#print axioms LonelyRunnerConjecture.HalfScale.exact_atom_frequency
#print axioms LonelyRunnerConjecture.HalfScale.critical_windows

end LonelyRunnerConjecture.HalfScale

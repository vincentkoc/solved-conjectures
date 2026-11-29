import Erdos478MovingSpanEnvelope

/-! Crude bounds for the small primes discarded when averaging the untruncated collision count. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology WindowAverage
noncomputable section

theorem energy_coarse (p B : ℕ) : maximalEnergy p B≤(B:ℝ)+1 := by
  apply energy_le (by positivity)
  intro H a hh hb _ _
  apply (energy_iff hh (by positivity)).mpr
  have indexed (s : ℕ) (hs : s∈range (H+1)) :
      (∑ i∈range s,if (a+i).factorial%p=(a+s).factorial%p then 1 else 0)≤H := by
    have h := sum_le_sum (s:=range s) (fun i _ =>
      show (if (a+i).factorial%p=(a+s).factorial%p then 1 else 0)≤(1:ℕ) by split <;> decide)
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h
    exact h.trans (Nat.le_of_lt_succ (mem_range.mp hs))
  have all := sum_le_sum indexed
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at all
  have f : (pairEnergy p a H:ℝ)≤((H:ℝ)+1)*H := by exact_mod_cast all
  have cmp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb : (H:ℝ)≤B) (Nat.cast_nonneg H)
  linarith only [f,cmp]

theorem energy_mono (p : ℕ) : Monotone (maximalEnergy p) := by
  intro B C bc
  exact energy_le (energy_nonneg ..) (fun _ _ h b a e => collision_le_maximum h (b.trans bc) a e)

theorem energy_trunc (p B : ℕ) : maximalEnergy p (min B p)=maximalEnergy p B := by
  apply le_antisymm (energy_mono p (min_le_left ..))
  exact energy_le (energy_nonneg ..) (fun _ _ h b a e => collision_le_maximum h (le_min b (by omega)) a e)

theorem subcritical_sqrt_bound {b : ℕ→ℕ} (short : Tendsto (fun n : ℕ => (b n:ℝ)/scale n) atTop (𝓝 0)) :
    ∃ C : ℕ,∀ p : ℕ,(b p:ℝ)≤C+sqrt p := by
  have logs : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((short.eventually_lt_const (by norm_num : (0:ℝ)<1)).and
    ((logs.eventually_ge_atTop 1).and (eventually_ge_atTop 2)))
  let C := (range N).sup b
  refine ⟨C,fun p => ?_⟩
  by_cases hi : N≤p
  · obtain ⟨small,log1,p2⟩ := hN p hi
    have pos : (1:ℝ)<p := by exact_mod_cast p2
    have rat : 0<(p:ℝ)/log p := div_pos (by linarith) (log_pos pos)
    have scalePos : 0<scale p := rpow_pos_of_pos rat _
    have sb := (div_lt_one scalePos).mp small
    have a := rpow_le_rpow rat.le (div_le_self (Nat.cast_nonneg p) log1) (by norm_num : (0:ℝ)≤2/5)
    have c := rpow_le_rpow_of_exponent_le pos.le (by norm_num : (2/5:ℝ)≤1/2)
    have h : scale p≤sqrt p := (a.trans c).trans_eq (sqrt_eq_rpow _).symm
    linarith only [sb,h,Nat.cast_nonneg (α:=ℝ) C]
  · have member : p∈range N := mem_range.mpr (by omega)
    have raw : (b p:ℝ)≤C := Nat.cast_le.mpr (Finset.le_sup member)
    linarith only [raw,sqrt_nonneg (p:ℝ)]

#print axioms energy_coarse
#print axioms energy_mono
#print axioms energy_trunc
#print axioms subcritical_sqrt_bound
end
end Erdos478.MaximalWindows
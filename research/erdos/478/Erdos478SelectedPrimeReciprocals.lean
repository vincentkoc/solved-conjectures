import Erdos478ReciprocalPrimeMass

/-! # The leading log-log term of the selected-prime reciprocal sum -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BandWeights
noncomputable section

theorem loglog_grows : Tendsto (fun J : ℕ => log (log J)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem reciprocal_limit {P : ℕ → Prop} {c : ℝ} (hc : 0<c) (input : countingInput P c) :
    Tendsto (fun J : ℕ => harmonicMass P J/log (log J)) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d,ad,dc⟩ := exists_between (max_lt ha hc)
    obtain ⟨A,_,h⟩ := harmonic_sandwich input (le_max_right a 0 |>.trans ad.le) dc (show c<c+1 by linarith)
    have L := (tendsto_const_nhds (x:=d)).sub (loglog_grows.const_div_atTop A)
    rw [sub_zero] at L
    filter_upwards [eventually_ge_atTop 3,loglog_grows.eventually_gt_atTop 0,
      L.eventually_const_lt ((le_max_left a 0).trans_lt ad)] with J hJ pos low
    apply low.trans_le
    apply (le_div_iff₀ pos).mpr
    have eq : (d-A/log (log J))*log (log J)=d*log (log J)-A := by field_simp
    exact eq.trans_le (h J hJ).1
  · intro b hb
    obtain ⟨e,ce,eb⟩ := exists_between hb
    obtain ⟨_,B,h⟩ := harmonic_sandwich input le_rfl hc ce
    have U := (tendsto_const_nhds (x:=e)).add (loglog_grows.const_div_atTop B)
    rw [add_zero] at U
    filter_upwards [eventually_ge_atTop 3,loglog_grows.eventually_gt_atTop 0,U.eventually_lt_const eb]
      with J hJ pos high
    apply lt_of_le_of_lt _ high
    apply (div_le_iff₀ pos).mpr
    have eq : (e+B/log (log J))*log (log J)=e*log (log J)+B := by field_simp
    exact (h J hJ).2.trans_eq eq.symm

#print axioms reciprocal_limit
end
end Erdos478.CollisionPatterns

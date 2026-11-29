import ThetaHardyLabelAbel

/-! A complete period gives a quadratic, rather than quadratic-logarithmic, count moment. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyCountMoment
open ThetaHardyLabelAbel ThetaHardyLabelMoment ThetaPeriodMeans

theorem complete : ∃ C : ℝ,0≤C ∧ ∀ Q H P : ℕ,0<P →
    (∀ d∈Icc 2 Q,d∣P) → mean P (fun n => (unweighted Q H n)^2)≤C*H^2 := by
  obtain ⟨C,hC,hw⟩ := weighted_complete
  refine ⟨4*C,by positivity,?_⟩
  intro Q H P hP hd
  have pc : 0<(P:ℝ) := by exact_mod_cast hP
  have E (k : ℕ) : (∑ n∈range P,(weighted Q k n)^2)≤C*P := by
    exact (div_le_iff₀ pc).mp (hw Q k P hP hd)
  have point (n : ℕ) : (unweighted Q H n)^2≤
      2*(H:ℝ)^2*(weighted Q H n)^2+2*H*∑ k∈range H,(weighted Q k n)^2 := by
    rw [abel]
    have cs := sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) (fun k => weighted Q k n)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at cs
    nlinarith only [cs,sq_nonneg ((H:ℝ)*weighted Q H n+∑ k∈range H,weighted Q k n)]
  have total : (∑ n∈range P,(unweighted Q H n)^2)≤4*C*H^2*P := by
    apply (sum_le_sum (s:=range P) (fun n _ => point n)).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s:=range P) (t:=range H)]
    have T := sum_le_sum (s:=range H) (fun k _ => E k)
    simp only [sum_const,card_range,nsmul_eq_mul] at T
    calc
      _ ≤ 2*(H:ℝ)^2*(C*P)+2*H*((H:ℝ)*(C*P)) := by gcongr; exact E H
      _ = _ := by ring
  exact (div_le_iff₀ pc).mpr total

end Arxiv.«2501.03234».ThetaHardyCountMoment
#print axioms Arxiv.«2501.03234».ThetaHardyCountMoment.complete

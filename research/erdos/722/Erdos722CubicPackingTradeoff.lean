import Erdos722CubicPackingBudget

/-! # A finite tradeoff for any cubic-order carrier design with local block size five -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem cubic_model_tradeoff {q : ℕ} (hq : 6≤q) (M : Model (Fin (q^3+1)) 3 5 (q+1))
    {x : ℝ} (nonneg : 0≤x) (small : x≤1) :
    ∃ F,M.Separated ((1+2*x)*M.fraction) F ∧
      exp (x^2*(q:ℝ)^4-log ((q^3+1).factorial))≤F.card := by
  have ⟨lo,hi⟩ := density_bounds hq M
  have qm : 5≤q+1 := by omega
  have pos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have legal : (1+2*x)*M.fraction≤1 := by
    have p := mul_le_mul_of_nonneg_left hi (by linarith : 0≤1+2*x)
    linarith only [p,small]
  obtain ⟨F,sep,bound⟩ := M.moving_family nonneg small legal (M.pattern_positive qm) qm
  have size := cubic_master_count (by omega : 4≤q) M
  have sj : (q:ℝ)^6≤(M.master.card:ℝ) := by exact_mod_cast (show q^6≤M.master.card by rw [size];omega)
  have nf : 0≤M.fraction := (by positivity : (0:ℝ)≤2/(q:ℝ)^2).trans lo
  have rate : x^2*(q:ℝ)^4≤M.fraction*x^2/2*M.master.card := by
    calc _ = (2/(q:ℝ)^2)*x^2/2*(q:ℝ)^6 := by field_simp
         _ ≤ _ := by gcongr
  have pf : (0:ℝ)<(q^3+1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨F,sep,?_⟩
  rw [exp_sub,exp_log pf,div_le_iff₀ pf]
  simpa only [Fintype.card_fin] using (exp_le_exp.mpr rate).trans bound

#print axioms cubic_model_tradeoff
end
end Erdos722.BlockRefinements

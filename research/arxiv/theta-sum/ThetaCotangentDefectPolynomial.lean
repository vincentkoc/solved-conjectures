import ThetaCotangentDefectSeries

/-! Finite polynomials with a uniform relative error for the cotangent defect. -/
namespace Arxiv.«2501.03234».ThetaCotangentDefectPolynomial
open Real Finset ThetaCotangentDefectSeries
noncomputable section

def coefficient (r : ℕ) := ∑' j : ℕ,((base j)^(2*r+2))⁻¹
def model (z : ℝ) (N : ℕ) := ∑ r∈range N,2*z^(2*r+1)*coefficient r
def row (z : ℝ) (j N : ℕ) := ∑ r∈range N,2*z^(2*r+1)*((base j)^(2*r+2))⁻¹

theorem coefficients (r : ℕ) : Summable (fun j : ℕ => ((base j)^(2*r+2))⁻¹) := by
  have H := (Real.summable_nat_pow_inv (p:=2*r+2)).mpr (by omega)
  have hh := (summable_nat_add_iff 1).mpr H
  simpa only [Nat.cast_add_one,base] using hh

theorem model_sum (z : ℝ) (N : ℕ) : HasSum (fun j => row z j N) (model z N) := by
  induction N with
  | zero => simpa [row,model] using (hasSum_zero (β:=ℕ) (α:=ℝ))
  | succ N ih =>
    have h := ih.add ((coefficients N).hasSum.mul_left (2*z^(2*N+1)))
    simpa only [row,model,sum_range_succ,coefficient] using h

theorem remainder {z : ℝ} (hz : 0<z) (hz' : z≤1/2) (j N : ℕ) :
    full z j-row z j N=full z j*(ratio z j)^N := by
  have hb : 0<base j := by dsimp [base];positivity
  have hq : 0<(base j)^2-z^2 := by
    have hg : 0<base j-z := by dsimp [base];linarith only [hz',Nat.cast_nonneg j (α:=ℝ)]
    rw [sq_sub_sq];exact mul_pos (add_pos hb hz) hg
  have hu : full z j*(1-ratio z j)=2*z*(base j)⁻¹^2 := by
    dsimp [full,ratio];field_simp
  induction N with
  | zero => simp [row]
  | succ N ih =>
    have ha : 2*z^(2*N+1)*((base j)^(2*N+2))⁻¹=(2*z*(base j)⁻¹^2)*(ratio z j)^N := by
      dsimp [ratio];simp only [pow_add,pow_mul,div_pow,pow_one]
      field_simp
    rw [row,sum_range_succ]
    change full z j-(row z j N+_)=_
    rw [←sub_sub,ih,ha,←hu,pow_succ];ring

theorem uniform {z : ℝ} (hz : 0<z) (hz' : z≤1/2) (N : ℕ) :
    0≤defect z-model z N ∧ defect z-model z N≤(1/4:ℝ)^N*defect z := by
  have h := expansion hz hz'
  have m := model_sum z N
  have E := h.sub m
  have P := h.mul_left ((1/4:ℝ)^N)
  have hn (j : ℕ) : 0≤full z j-row z j N := by
    rw [remainder hz hz'];exact mul_nonneg (bounds hz hz' j).1 (pow_nonneg (bounds hz hz' j).2.1 _)
  refine ⟨E.nonneg hn,?_⟩
  apply hasSum_le _ E P;intro j
  rw [remainder hz hz',mul_comm ((1/4:ℝ)^N)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bounds hz hz' j).2.1 (bounds hz hz' j).2.2 _) (bounds hz hz' j).1

#print axioms uniform
end
end Arxiv.«2501.03234».ThetaCotangentDefectPolynomial

import Green51MarkEventArithmetic
import Green51MesoscopicOmissionRate

/-! # Conditional probabilities from a labelled discrepancy bound -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Classical Pointwise

theorem ratio_error {a b B r δ k : ℝ} (pos : 0< k) (nn : 0≤δ) (rr : r∈Set.Icc (0:ℝ) 1)
    (mass : 1≤4*k*B) (small : 8*k*δ≤1)
    (num : |a-r*B|≤δ) (den : |b-B|≤δ) : 0< b ∧ |a/b-r|≤16*k*δ := by
  obtain ⟨d₁,d₂⟩ := abs_le.mp den
  obtain ⟨n₁,n₂⟩ := abs_le.mp num
  have lower : 1≤8*k*b := by
    nlinarith [mul_nonneg pos.le (show 0≤ b-B+δ by linarith)]
  have bp : 0< b := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le bad]
  have r1 := rr.1
  have r2 := rr.2
  have dx : |a-r*b|≤2*δ := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg r1 (show 0≤ b-B+δ by linarith),
      mul_nonneg r1 (show 0≤ B-b+δ by linarith),mul_nonneg (sub_nonneg.mpr r2) nn]
  refine ⟨bp,?_⟩
  rw [show a/b-r=(a-r*b)/b by field_simp,abs_div,abs_of_pos bp,div_le_iff₀ bp]
  exact dx.trans (by nlinarith [mul_nonneg nn (sub_nonneg.mpr lower)])

noncomputable def tracking (n : ℕ) (p : ℝ) (P : Finset (Cube (n+2)) → Prop) :=
  prob p univ (fun A => P ((sites n)∩(A+A)ᶜ))

theorem physical_discrepancy {n : ℕ} {p : ℝ} (lo : 0≤ p) (hi : p≤1) (live : 1≤ hole_mean n p)
    (small : budget n p≤1/1024) (P : Finset (Cube (n+2)) → Prop) :
    |tracking n p P-prob (vacancy n p) (sites n) P|≤32*Real.sqrt (budget n p) := by
  apply mesoscopic_rate lo hi live small (fun D => if P D then 1 else 0)
  intro D
  by_cases h : P D <;> simp [h]

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.ratio_error
#print axioms Green51ConditionalPlaneRanks.physical_discrepancy

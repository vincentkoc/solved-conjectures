import GoodmanRationalTaylor
import GoodmanRationalLagrange
import Mathlib.Analysis.Analytic.Polynomial

/-! Transfer from disk-regular polynomial quotients to contractive recurrences. -/
open Filter Polynomial
open scoped Topology
namespace GoodmanConjecture.RationalCoefficients

noncomputable def reciprocalRoots (Q : Polynomial ℂ) := Q.roots.toList.map Inv.inv

private theorem split_list (Q : Polynomial ℂ) (z : ℂ) :
    Q.eval z = Q.leadingCoeff*(Q.roots.toList.map (z-·)).prod := by
  have eq := (IsAlgClosed.splits Q).eval_eq_prod_roots z
  conv at eq => rhs; arg 2; rw [← Multiset.coe_toList Q.roots]
  simpa using eq

private theorem normalize_list (rs : List ℂ) (h : ∀ r ∈ rs, r ≠ 0) (z : ℂ) :
    (rs.map (z-·)).prod = (rs.map (0-·)).prod*denominator (rs.map Inv.inv) z := by
  induction rs with
  | nil => simp [denominator]
  | cons r rs ih =>
    have hr := h r (by simp)
    have factor : z-r = (0-r)*(1-r⁻¹*z) := by field_simp; ring
    have rest := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.prod_cons] at *
    rw [factor,rest]
    simp [denominator]
    ring

theorem normalized_denominator (Q : Polynomial ℂ) (hzero : Q.eval 0 ≠ 0) (z : ℂ) :
    Q.eval z = Q.eval 0*denominator (reciprocalRoots Q) z := by
  have hq : Q ≠ 0 := by rintro rfl; simp at hzero
  have ok : ∀ r ∈ Q.roots.toList, r ≠ 0 := by
    intro r hr eq
    subst r
    exact hzero ((Polynomial.mem_roots hq).mp (Multiset.mem_toList.mp hr))
  calc
    Q.eval z = Q.leadingCoeff*(Q.roots.toList.map (z-·)).prod := split_list Q z
    _ = Q.eval 0*denominator (reciprocalRoots Q) z := by
      rw [normalize_list _ ok z, ← mul_assoc, ← split_list Q 0]
      rfl

theorem rational_recurrence {P Q : Polynomial ℂ} {p : ℕ}
    (hP : P.natDegree ≤ p) (hQ : Q.natDegree ≤ p)
    (regular : ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) :
    Contractive p (fun n => coeff (fun z => P.eval z/Q.eval z) (n+1)) := by
  have hz := regular 0 (by simp)
  have hq : Q ≠ 0 := by rintro rfl; simp at hz
  let rs := reciprocalRoots Q
  let us := List.replicate (p-Q.natDegree) (0 : ℂ)++rs
  have len : us.length=p := by
    simp [us,rs,reciprocalRoots, ← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    omega
  have hu : ∀ u ∈ us, ‖u‖ ≤ 1 := by
    intro u hm
    rcases List.mem_append.mp hm with h|h
    · have eq := (List.mem_replicate.mp h).2
      subst u
      simp
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      have root := (Polynomial.mem_roots hq).mp (Multiset.mem_toList.mp hr)
      have size : 1 ≤ ‖r‖ := le_of_not_gt (fun lt => regular r lt root)
      simpa [norm_inv] using (inv_le_one_of_one_le₀ size)
  have den (z : ℂ) : denominator us z=denominator rs z := by
    simp [us,denominator]
  have analytic : AnalyticAt ℂ (fun z => P.eval z/Q.eval z) 0 :=
    (AnalyticOnNhd.eval_polynomial P 0 trivial).div (AnalyticOnNhd.eval_polynomial Q 0 trivial) hz
  let R := Polynomial.C (Q.eval 0)⁻¹*P
  have degree : R.natDegree < 1+us.length := by
    rw [len]
    exact (Polynomial.natDegree_C_mul_le ..).trans_lt (by omega)
  have germ : (fun z => denominator us z*(P.eval z/Q.eval z)) =ᶠ[𝓝 0] R.eval := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz'
    have nz := regular z (by simpa [Metric.mem_ball] using hz')
    have eq := normalized_denominator Q hz z
    rw [den]
    change denominator (reciprocalRoots Q) z*(P.eval z/Q.eval z) = _
    simp only [R,Polynomial.eval_mul,Polynomial.eval_C]
    field_simp
    linear_combination -(P.eval z)*eq
  simpa [len] using contractive_of_factors analytic us hu R 1 degree germ

#print axioms GoodmanConjecture.RationalCoefficients.normalized_denominator
#print axioms GoodmanConjecture.RationalCoefficients.rational_recurrence
end GoodmanConjecture.RationalCoefficients

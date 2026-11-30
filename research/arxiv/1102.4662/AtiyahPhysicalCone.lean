import AtiyahConeProductBound
import AtiyahConeDirectionCharts

/-! An explicit cone of nonsingular configurations for the pinned point polynomials. -/

open Finset Polynomial

namespace AtiyahSutcliffe.Cone

private noncomputable def dehom : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval (fun i : Fin 2 => if i=0 then 1 else X)

private theorem dehom_factor (z w : ℂ) :
    dehom (linearFactor (z,w)) = C z - C w*X := by
  simp [dehom, linearFactor, MvPolynomial.aeval_X]

private theorem horizontal_neg (v : Point) : horizontal (-v) = -horizontal v := by
  simp [horizontal, add_comm]

private def exponent {n : ℕ} (i j : Fin n) : ℕ := if j < i then 1 else 0

private theorem rank_sum {n : ℕ} (i : Fin n) :
    ∑ j ∈ univ.erase i, exponent i j = (i:ℕ) := by
  classical
  unfold exponent
  rw [Finset.sum_boole]
  have h : ((univ.erase i).filter (fun j : Fin n => j < i)) = Iio i := by
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
    exact and_iff_right_of_imp fun h => ne_of_lt h
  simp [h, Fin.card_Iio]

/-- The order is by increasing third coordinate. The horizontal norm of each chord
is at most twice `δ` times its vertical increase. -/
def ChordCone {n : ℕ} (x : Fin n → Point) (δ : ℝ) : Prop :=
  ∀ i j, i < j → 0 < (x j-x i) 2 ∧ ‖horizontal (x j-x i)‖ ≤ 2*δ*(x j-x i) 2

private noncomputable def scale {n : ℕ} (x : Fin n → Point) (i j : Fin n) : ℂ :=
  if j < i then -(directionLift (x j-x i)).2 else (directionLift (x j-x i)).1

private noncomputable def errorTerm {n : ℕ} (x : Fin n → Point) (i j : Fin n) : ℂ :=
  if j < i then (directionLift (x j-x i)).1 / scale x i j
  else -(directionLift (x j-x i)).2 / scale x i j

private theorem row_factor {n : ℕ} {x : Fin n → Point} {δ : ℝ} (hd : 0≤δ)
    (cone : ChordCone x δ) (i j : Fin n) (ne : j≠i) :
    scale x i j ≠ 0 ∧ ‖errorTerm x i j‖ ≤ δ ∧
    dehom (linearFactor (directionLift (x j-x i))) =
      C (scale x i j) * (X^(exponent i j)+C (errorTerm x i j)*X^(1-exponent i j)) := by
  let p := directionLift (x j-x i)
  change _ ∧ _ ∧ dehom (linearFactor (p.1,p.2)) = _
  rw [dehom_factor]
  rcases lt_or_gt_of_ne ne with h | h
  · obtain ⟨positive, small⟩ := cone j i h
    have negv : x j-x i = -(x i-x j) := (neg_sub ..).symm
    have neg2 : (x j-x i) 2 = -(x i-x j) 2 := by rw [negv]; rfl
    have back := backward_chart (x j-x i) hd (by linarith) (by
      rw [negv, horizontal_neg, norm_neg]; simpa using small)
    change p.2 ≠ 0 ∧ ‖p.1‖ ≤ δ*‖p.2‖ at back
    simp only [scale, errorTerm, exponent, if_pos h, pow_one, Nat.sub_self, pow_zero, mul_one]
    change -p.2 ≠ 0 ∧ ‖p.1 / -p.2‖ ≤ δ ∧ C p.1 - C p.2*X = C (-p.2)*(X+C (p.1/ -p.2))
    refine ⟨neg_ne_zero.mpr back.1, ?_, ?_⟩
    · rw [norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.mpr back.1)]
      exact back.2
    · have eq : -p.2*(p.1/ -p.2) = p.1 := by field_simp [back.1]
      rw [mul_add, ← map_mul, eq, map_neg]; ring
  · have hh := not_lt.mpr h.le
    obtain ⟨positive, small⟩ := cone i j h
    have front := forward_chart (x j-x i) hd positive small
    change p.1 ≠ 0 ∧ ‖p.2‖ ≤ δ*‖p.1‖ at front
    simp only [scale, errorTerm, exponent, if_neg hh, pow_zero, Nat.sub_zero, pow_one]
    change p.1 ≠ 0 ∧ ‖-p.2/p.1‖ ≤ δ ∧ C p.1 - C p.2*X = C p.1*(1+C (-p.2/p.1)*X)
    refine ⟨front.1, ?_, ?_⟩
    · rw [norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.mpr front.1)]
      exact front.2
    · have eq : p.1*(-p.2/p.1) = -p.2 := by field_simp [front.1]
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, eq, map_neg]; ring

theorem original_cone {n : ℕ} (x : Fin n → Point) {δ : ℝ} (hd : 0≤δ)
    (cone : ChordCone x δ) (budget : (1+δ)^(n-1)<2) :
    LinearIndependent ℂ (pointPolynomial x) := by
  classical
  let S (i : Fin n) := univ.erase i
  let P (i : Fin n) : ℂ[X] := ∏ j ∈ S i,
    (X^(exponent i j)+C (errorTerm x i j)*X^(1-exponent i j))
  let a (i : Fin n) := ∏ j ∈ S i, scale x i j
  have scaled (i : Fin n) : dehom (pointPolynomial x i) = C (a i)*P i := by
    rw [pointPolynomial, map_prod]
    change (∏ j ∈ S i, _) = _
    simp only [P, a, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun j hj => (row_factor hd cone i j (mem_erase.mp hj).1).2.2
  have anz (i : Fin n) : a i ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    (row_factor hd cone i j (mem_erase.mp hj).1).1
  have ind : LinearIndependent ℂ P := by
    apply independent_of_mass
    intro i
    have bd := mass_product n (S i) (exponent i) (fun j => 1-exponent i j) (errorTerm x i)
    change mass n (P i-X^(∑ j ∈ univ.erase i, exponent i j)) ≤ _ at bd
    rw [rank_sum] at bd
    have bh : (∏ j ∈ S i, (1+‖errorTerm x i j‖)) ≤ ∏ _j ∈ S i, (1+δ) :=
      prod_le_prod (fun _ _ => by positivity) fun j hj =>
        add_le_add_right (row_factor hd cone i j (mem_erase.mp hj).1).2.1 _
    have card : (S i).card=n-1 := by simp [S]
    rw [prod_const, card] at bh
    linarith
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro c rel i
  have h := congrArg dehom rel
  simp only [map_sum, map_smul, map_zero, scaled, smul_eq_C_mul, ← mul_assoc, ← map_mul] at h
  have ci := ind (fun j => c j*a j) (by simpa only [smul_eq_C_mul] using h) i
  exact (mul_eq_zero.mp ci).resolve_right (anz i)

#print axioms AtiyahSutcliffe.Cone.original_cone

end AtiyahSutcliffe.Cone

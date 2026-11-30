import Green51VacantPlaneFamily
import Green51MarkEventArithmetic

/-! # Comparing the plane event with the binomial count threshold -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green53BasisHoles
open scoped Classical
noncomputable def below (q : ℝ) (n k : ℕ) := prob q (sites n) (fun D => D.card<k)

theorem enclosed_lower {q : ℝ} (lo : 0≤q) (hi : q≤1) (n : ℕ) :
    below q n (n+2)≤prob q (sites n) enclosed :=
  prob_mono lo hi _ fun D _ h => small_enclosed D h

theorem enclosed_upper {q : ℝ} (lo : 0≤q) (hi : q≤1) (n t : ℕ) :
    prob q (sites n) enclosed≤below q n (n+2+t)+4/(2:ℝ)^t := by
  let k := n+2+t
  let P (D : Finset (Cube (n+2))) := D.card<k
  let Q (D : Finset (Cube (n+2))) := enclosed D ∧ k≤D.card
  have hh : prob q (sites n) enclosed ≤ prob q (sites n) (fun D => P D ∨ Q D) :=
    prob_mono lo hi _ fun D _ enc => by
      by_cases h : D.card<k
      · exact Or.inl h
      · exact Or.inr ⟨enc,Nat.le_of_not_gt h⟩
  have htail : prob q (sites n) Q ≤ (2:ℝ)^(n+2)*2*(2/(2:ℝ)^k) := by
    calc _ = expect q (sites n) (fun D => if enclosed D ∧ k≤D.card then (1:ℝ) else 0) := by
               apply expect_congr_on
               intro D _
               by_cases h : enclosed D ∧ k≤D.card <;> simp [Q,h]
         _ ≤ _ := plane_family_tail lo hi n k
  have simple : (2:ℝ)^(n+2)*2*(2/(2:ℝ)^k)=4/(2:ℝ)^t := by
    dsimp [k]; rw [pow_add (2:ℝ) (n+2) t]; field_simp <;> ring
  exact (hh.trans (prob_union lo hi _ P Q)).trans (add_le_add le_rfl (htail.trans_eq simple))

theorem finite_count_window {q : ℝ} (lo : 0≤q) (hi : q≤1) (n t : ℕ) :
    below q n (n+2)≤prob q (sites n) enclosed ∧
    prob q (sites n) enclosed≤below q n (n+2+t)+4/(2:ℝ)^t :=
  ⟨enclosed_lower lo hi n,enclosed_upper lo hi n t⟩

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.enclosed_lower
#print axioms Green51OmissionHyperplaneWindow.enclosed_upper
#print axioms Green51OmissionHyperplaneWindow.finite_count_window

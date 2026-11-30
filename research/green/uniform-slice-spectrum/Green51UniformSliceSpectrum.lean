import Green51SliceSpectrumMoments
import Green51PhysicalPopularRows

/-! # The complete joint inventory and variance of popular layers for a uniform subset -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51PopularGraphDimensions
namespace Green51UniformSliceSpectrum
open scoped Classical Pointwise

noncomputable def punctured_layer {n : ℕ} (A : Finset (Cube n)) (h : ℕ) : ℕ :=
  ((popular A h).erase 0).card

theorem layer_score {n : ℕ} (A : Finset (Cube n)) (h : ℕ) :
    weighted_spectrum (fun r => if h≤r then 1 else 0) A=(punctured_layer A h:ℝ) := by
  classical
  have cut : ((univ : Finset (Cube n)).erase 0).filter (fun a => h≤(representatives A a).card)=
      (popular A h).erase 0 := by ext x;simp [popular,and_comm]
  unfold weighted_spectrum punctured_layer
  rw [←cut,card_filter]
  push_cast
  rfl

theorem all_thresholds {n : ℕ} (large : 3≤Fintype.card (Cube n)) (s : ℕ) (possible : s≤Fintype.card (Cube n)) :
    ∀ h : ℕ, let N := Fintype.card (Cube n)
    let B : ℝ := N.choose s
    let pop (r : ℕ) : ℝ := if h≤r then 1 else 0
    let μ := ((N-1:ℕ):ℝ)*pair_tests N s (fun r _ => pop r)/B
    (∑ A∈slice n s, (punctured_layer A h:ℝ))/B=μ ∧
    slice_variance s (fun A : Finset (Cube n) => (punctured_layer A h:ℝ))=
      ((N-1:ℕ):ℝ)*(pair_tests N s (fun r _ => (pop r)^2)+
        ((N-2:ℕ):ℝ)*pair_tests N s (fun r t => pop r*pop t))/B-μ^2 := by
  intro h
  dsimp only
  simp only [←layer_score]
  exact ⟨congrArg (· /((Fintype.card (Cube n)).choose s:ℝ)) (first_moment large s _),
    variance_formula large s possible _⟩

theorem fixed_size_law {n : ℕ} {a b : Cube n} (ha : a≠0) (hb : b≠0) (ne : a≠b) (s : ℕ) :
    ∀ r t : ℕ, (univ.filter (fun A : Finset (Cube n) => A.card=s ∧ (representatives A a).card=r ∧
      (representatives A b).card=t)).card=(slice_polynomial (Fintype.card (Cube n))).coeff (s,r,t) :=
  joint_count ha hb ne s

end Green51UniformSliceSpectrum

#print axioms Green51UniformSliceSpectrum.punctured_layer
#print axioms Green51UniformSliceSpectrum.layer_score
#print axioms Green51UniformSliceSpectrum.all_thresholds
#print axioms Green51UniformSliceSpectrum.fixed_size_law

import Green51CircuitSignPatterns
import Green51DirectionalSignMass
import Green51HalfDensityEdgeCounts

/-! # A quadratic obstruction for the length of a circuit of rare directions -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold Green51GirthFrame Green51PopularLayers Module
open scoped Classical
namespace Green51PopularHyperplanes

theorem weighted_zeros {n : ℕ} (C : Finset (Cube n)) (w : Dual F (Cube n) → ℝ) :
    ∑ χ, (zeros C χ).card*w χ = ∑ d ∈ C, ∑ χ ∈ univ.filter (fun χ : Dual F (Cube n) => χ d=0), w χ := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  rw [show ((zeros C χ).card:ℝ)*w χ=∑ _ ∈ zeros C χ, w χ by simp]
  simp only [zeros,sum_filter]

theorem circuit_energy {n m : ℕ} (A : Finset (Cube n)) (half : 2^n≤2*A.card)
    {C D : Finset (Cube n)} (c : ShortestOddCircuit D C)
    (rare : ∀ d∈C, (representatives A d).card≤ m) :
    3*(2^n)^2 ≤ C.card*(2*m)*2^n+2*C.card*2^(n+1-C.card)*(2*m)^2 := by
  let w (χ : Dual F (Cube n)) : ℝ := (coefficient (signOf A) χ)^2
  let P := univ.filter fun χ : Dual F (Cube n) => (zeros C χ).card=1
  have er (d) (hd : d∈C) : (errors A d 1).card ≤ 2*m := by
    have sc := same_count A d
    have low := rare d hd
    omega
  have pos χ : 0 ≤ w χ := sq_nonneg _
  have key (χ : Dual F (Cube n)) : 3*w χ ≤ (zeros C χ).card*w χ+2*(if χ∈P then w χ else 0) := by
    obtain ⟨j,hj⟩ := odd_zeros c χ
    by_cases one : (zeros C χ).card=1
    · simp [P,one]; linarith
    · have three : (3:ℝ)≤(zeros C χ).card := by exact_mod_cast (show 3≤(zeros C χ).card by omega)
      simpa [P,one] using mul_le_mul_of_nonneg_right three (pos χ)
  have single (χ) (hχ : χ∈P) : w χ ≤ (2*(m:ℝ))^2 := by
    obtain ⟨d,hd⟩ := card_eq_one.mp (mem_filter.mp hχ).2
    have hmem : d∈zeros C χ := by rw [hd]; simp
    obtain ⟨inC,ann⟩ := mem_filter.mp hmem
    have cmp : ((errors A d 1).card:ℝ) ≤ 2*m := by exact_mod_cast er d inC
    have hb := (coefficient_bound A ann).trans cmp
    exact (sq_le_sq).mpr (by simpa [abs_of_nonneg (by positivity : 0≤2*(m:ℝ))] using hb)
  have massP : ∑ χ ∈ P, w χ ≤ C.card*(2:ℝ)^(n+1-C.card)*(2*m)^2 := by
    have cmp : (P.card:ℝ) ≤ C.card*(2:ℝ)^(n+1-C.card) := by exact_mod_cast single_bound c
    calc _ ≤ ∑ _ ∈ P, (2*(m:ℝ))^2 := sum_le_sum single
         _ = (P.card:ℝ)*(2*m)^2 := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right cmp (sq_nonneg _)
  have all : ∑ χ, (zeros C χ).card*w χ ≤ C.card*(2*(m:ℝ))*2^n := by
    rw [weighted_zeros]
    calc _ = ∑ d ∈ C, ((errors A d 1).card:ℝ)*2^n := sum_congr rfl (fun d _ => failure_mass A d)
         _ ≤ ∑ _ ∈ C, (2*(m:ℝ))*2^n := sum_le_sum fun d hd =>
                mul_le_mul_of_nonneg_right (by exact_mod_cast er d hd) (by positivity)
         _ = _ := by simp [mul_assoc]
  have joined := sum_le_sum (s:=univ) (fun χ _ => key χ)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter] at joined
  have mass : ∑ χ, w χ=(2^n:ℝ)^2 := square_mass A
  rw [mass] at joined
  have filterP : univ.filter (fun χ => χ∈P)=P := by ext χ; simp
  rw [filterP] at joined
  have total : 3*(2^n:ℝ)^2 ≤ C.card*(2*(m:ℝ))*2^n+2*C.card*(2:ℝ)^(n+1-C.card)*(2*m)^2 := by
    linarith only [all,massP,joined]
  exact_mod_cast total

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.weighted_zeros
#print axioms Green51PopularHyperplanes.circuit_energy

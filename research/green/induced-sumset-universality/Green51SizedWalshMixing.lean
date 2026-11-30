import Green51WalshCutDiscrepancy
import Green51CayleyRectangleMass

/-! # Spectral control with both vertex set sizes retained -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PoissonCayleyMixing
namespace Green51InducedSumsetUniversality
open scoped Classical Pointwise

noncomputable def mask {n : ℕ} (U : Finset (Cube n)) (x : Cube n) : ℝ := if x∈U then 1 else 0

theorem mask_energy {n : ℕ} (U : Finset (Cube n)) :
    ∑ r,(fourier (mask U) r)^2=(2:ℝ)^n*U.card := by
  rw [energy]
  have eq (x : Cube n) : (mask U x)^2=mask U x := by unfold mask;split_ifs <;> norm_num
  simp_rw [eq]
  simp [mask]

theorem sized_rectangle {n : ℕ} (f : Cube n→ℝ) (U V : Finset (Cube n)) {B : ℝ} (bp : 0≤B)
    (bound : ∀ r,|fourier f r|≤B) : (∑ x∈U,∑ y∈V,f (x+y))^2≤B^2*U.card*V.card := by
  classical
  let u := fourier (mask U)
  let v := fourier (mask V)
  let N := (2:ℝ)^n
  have hN : 0<N^2 := by dsimp [N];positivity
  have b (r : Cube n) : (fourier f r*u r)^2≤B^2*(u r)^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound r) 2
  have lim : (∑ r,(fourier f r*u r)^2)≤B^2*(N*U.card) := by
    calc _ ≤ ∑ r,B^2*(u r)^2 := sum_le_sum fun r _ => b r
         _ = _ := by rw [←mul_sum,show (∑ r,(u r)^2)=N*U.card from mask_energy U]
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube n)) (fun r => fourier f r*u r) v
  have vb : (∑ r,(v r)^2)=N*V.card := mask_energy V
  change (∑ r,fourier f r*u r*v r)^2≤_ at cs
  rw [vb] at cs
  have total := cs.trans (mul_le_mul_of_nonneg_right lim (show 0≤N*V.card by dsimp [N];positivity))
  have pair := pair_expansion f (mask U) (mask V)
  change N*(∑ x,∑ y,(if x∈U then (1:ℝ) else 0)*(if y∈V then (1:ℝ) else 0)*f (x+y))=
    ∑ r,fourier f r*u r*v r at pair
  rw [restricted_sums] at pair
  rw [←pair,mul_pow] at total
  apply le_of_mul_le_mul_left (a:=N^2) _ hN
  calc _ ≤ _ := total
       _ = _ := by ring

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.mask
#print axioms Green51InducedSumsetUniversality.mask_energy
#print axioms Green51InducedSumsetUniversality.sized_rectangle

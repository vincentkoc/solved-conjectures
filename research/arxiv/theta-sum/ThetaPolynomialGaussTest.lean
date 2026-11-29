import ThetaPrimeGaussTest

/-! A fixed finite character polynomial gives a uniformly bounded additive test at every modulus. -/
namespace Arxiv.«2501.03234».ThetaPolynomialGaussTest
open Finset Complex DirichletCharacter ThetaOddCharacterMean ThetaPrimeGaussTest
open scoped ZMod
noncomputable section
variable {q : ℕ} [NeZero q] {ι : Type*}

def phase (a : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) := χ (a:ZMod q)⁻¹

theorem phase_mul (x y : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) :
    phase (x*y) χ=phase x χ*phase y χ := by
  unfold phase
  rw [ZMod.inv_coe_unit (x*y),ZMod.inv_coe_unit x,ZMod.inv_coe_unit y,mul_inv_rev,Units.val_mul,map_mul,mul_comm]

def poly (s : Finset ι) (c : ι → ℂ) (b : ι → (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) :=
  ∑ j∈s,c j*phase (b j) χ

def test (s : Finset ι) (c : ι → ℂ) (b : ι → (ZMod q)ˣ) (x : (ZMod q)ˣ) :=
  (∑ χ∈oddChars q,(phase x χ*gaussSum χ ZMod.stdAddChar)*poly s c b χ)/(q.totient:ℂ)

theorem bounded (s : Finset ι) (c : ι → ℂ) (b : ι → (ZMod q)ˣ) (x : (ZMod q)ˣ) :
    ‖test s c b x‖ ≤ ∑ j∈s,‖c j‖ := by
  classical
  have h (j : ι) : ‖∑ χ∈oddChars q,phase (x*b j) χ*gaussSum χ ZMod.stdAddChar‖ ≤ q.totient :=
    ThetaPrimeGaussTest.bound _
  have E : (∑ χ∈oddChars q,(phase x χ*gaussSum χ ZMod.stdAddChar)*poly s c b χ)=
      ∑ j∈s,c j*(∑ χ∈oddChars q,phase (x*b j) χ*gaussSum χ ZMod.stdAddChar) := by
    simp only [poly,mul_sum,phase_mul]
    rw [sum_comm]
    apply sum_congr rfl;intro j _;apply sum_congr rfl;intro χ _;ring
  rw [test,norm_div,norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))),E,sum_mul]
  exact (norm_sum_le ..).trans (sum_le_sum (fun j _ => by rw [norm_mul];exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)))

#print axioms bounded
end
end Arxiv.«2501.03234».ThetaPolynomialGaussTest

import Erdos478ReflectedProductStability
import Erdos478ParityProductValueBounds

/-! # The three-eighths mixed-product bound on the canonical factorial image -/
namespace Erdos478.SignedProducts

open Finset Filter Real
open Erdos478.ParityProducts
open Arxiv.«2501.03234».ThetaReciprocalCutoff (discrepancy)

variable {p : ℕ} [Fact p.Prime]

theorem factorial_reflected (hp : p%2=1) : Reflected (parityValues p 0) (parityValues p 1) where
  even_mem hx := by simpa using reflected_value hp hx
  odd_mem hx := by simpa using reflected_value hp hx

theorem factorial_mixed_bound (hp : p%2=1) :
    8*(mixedProducts p).card ≤ 3*(imageSize p)^2+16 := by
  have free (x : ZMod p) (hx : x ∈ parityValues p 0 ∪ parityValues p 1) : -x ≠ x := by
    have nz : x ≠ 0 := by rcases mem_union.mp hx with h|h <;> exact no_zero h
    have pp := (Fact.out : p.Prime).two_le
    have ht : (2 : ZMod p) ≠ 0 := by
      intro eq
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq))
    intro eq
    have z : 2*x=0 := by rw [two_mul]; simpa only [eq] using neg_add_cancel x
    exact (mul_ne_zero ht nz) z
  have b := (factorial_reflected hp).product_bound free
  have prod : products (parityValues p 0) (parityValues p 1) = mixedProducts p := by
    ext z
    simp [products,mem_mixed]
    grind
  have union : parityValues p 0 ∪ parityValues p 1 = allValues p := by ext; simp [allValues]
  simpa only [prod,union,host_card,imageSize] using b

theorem factorial_pointwise (hp : p%2=1) :
    16*p ≤ 9*(imageSize p)^2+56 := by
  have b := factorial_mixed_bound hp
  have h := mixed_pointwise hp
  omega

theorem factorial_discrepancy (hp : p%2=1) :
    6*((p:ℝ)-1) ≤ 3*(imageSize p:ℝ)^2+16+4*discrepancy p := by
  have b : 8*((mixedProducts p).card:ℝ) ≤ 3*(imageSize p:ℝ)^2+16 := by
    exact_mod_cast factorial_mixed_bound hp
  linarith only [b,mixed_discrepancy hp]

/-- Every coefficient strictly below the historical square-root-two bound holds
eventually on the prime filter of Erdős 478, using positive factorial indices. -/
theorem factorial_sqrt_two (c : ℝ) (hc : 0≤c) (hgap : c^2<2) :
    ∀ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime}, c*sqrt p ≤ (imageSize p:ℝ) := by
  let δ := (2-c^2)/8
  have pos : 0<δ := by dsimp [δ]; linarith
  rw [eventually_inf_principal]
  filter_upwards [relative_discrepancy δ pos,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (22/δ),
    eventually_ge_atTop (3:ℕ)] with p disc size hp prime
  have pr : p.Prime := prime
  let : Fact p.Prime := ⟨pr⟩
  have odd : p%2=1 := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have pp : (0:ℝ)<p := by positivity
  have slack : 22 ≤ δ*p := by simpa [mul_comm] using (div_le_iff₀ pos).mp size
  have id : 6*(p:ℝ) = 3*c^2*p+24*δ*p := by dsimp [δ]; ring
  by_contra! small
  have sq := (sq_le_sq₀ (by positivity : 0≤(imageSize p:ℝ)) (mul_nonneg hc (sqrt_nonneg _))).mpr small.le
  rw [mul_pow,sq_sqrt pp.le] at sq
  nlinarith only [factorial_discrepancy odd,disc,slack,sq,id,mul_pos pos pp]

#print axioms factorial_reflected
#print axioms factorial_mixed_bound
#print axioms factorial_pointwise
#print axioms factorial_discrepancy
#print axioms factorial_sqrt_two
end Erdos478.SignedProducts

import CunninghamBonferroniProduct

/-! The exact exponent k for the surviving mass in a prime sieve which forbids
at most k nonzero residues per prime. The summable error starts beyond H. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset Real Filter
open scoped Classical
noncomputable section

theorem local_product_bound (k : ℕ) {a p : ℝ} (hp : 2 ≤ p) (big : k ≤ p-1)
    (ak : a ≤ k) :
    1-4*(k:ℝ)^2*(p^2)⁻¹ ≤ (1-a/(p-1))*((1-1/p)⁻¹)^k := by
  let t := (p-1)⁻¹
  have pos : 0<p-1 := by linarith
  have nn : 0 ≤ t := inv_nonneg.mpr pos.le
  have le : (k:ℝ)*t ≤ 1 := by simpa [t,← div_eq_mul_inv,div_le_one pos] using big
  have au : a*t ≤ (k:ℝ)*t := mul_le_mul_of_nonneg_right ak nn
  have lin := one_add_mul_le_pow (show -(2:ℝ) ≤ t by linarith) k
  have step := mul_le_mul (show 1-(k:ℝ)*t ≤ 1-a*t by linarith) lin
    (by positivity : 0 ≤ 1+(k:ℝ)*t) (by linarith : 0 ≤ 1-a*t)
  have inv_eq : (1-1/p)⁻¹=1+t := by dsimp [t];field_simp;ring
  have tp : t*p ≤ 2 := by
    dsimp [t];rw [inv_mul_le_iff₀ pos];linarith
  have sq := mul_self_le_mul_self (mul_nonneg nn (by linarith)) tp
  have norm : t^2 ≤ 4*(p^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0<p^2)]
    nlinarith only [sq]
  have bounded := mul_le_mul_of_nonneg_left norm (sq_nonneg (k:ℝ))
  rw [inv_eq,div_eq_mul_inv]
  change _ ≤ (1-a*t)*(1+t)^k
  nlinarith only [step,bounded]

theorem normalized_product (H k x : ℕ) (hp : 0<H) (hwide : 8*k^2 ≤ H)
    (T : Finset ℕ) (sub : T ⊆ x.primesLE) (above : ∀ q∈T, H<q) (a : ℕ → ℕ)
    (width : ∀ q∈T, a q ≤ k) :
    (1:ℝ)/2 ≤ (∏ q∈T,(1-(a q:ℝ)/q.totient)) * (∏ q∈x.primesLE,(1-1/(q:ℝ))⁻¹)^k := by
  classical
  let u (q : ℕ) := 4*(k:ℝ)^2*((q:ℝ)^2)⁻¹
  have prime {q} (h : q∈T) := Nat.prime_of_mem_primesLE (sub h)
  have wide : 8*(k:ℝ)^2 ≤ H := by exact_mod_cast hwide
  have tail := tail_square_sum hp (show H < max H x+1 by omega) T (fun q h =>
    ⟨above q h,by have := (Nat.mem_primesLE.mp (sub h)).1;omega⟩)
  have total : ∑ q∈T,u q ≤ 1/2 := by
    simp only [u,←mul_sum]
    have h := mul_le_mul_of_nonneg_left tail (by positivity : 0 ≤ 4*(k:ℝ)^2)
    refine h.trans ?_
    rw [←div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast hp : (0:ℝ)<H)]
    linarith only [wide]
  have prob (q) (h : q∈T) : 0 ≤ u q ∧ u q ≤ 1 := by
    have single := single_le_sum (s:=T) (f:=u) (fun j _ => (by dsimp [u];positivity)) h
    exact ⟨by dsimp [u];positivity, by linarith⟩
  have point (q) (h : q∈T) : 1-u q ≤ (1-(a q:ℝ)/q.totient)*((1-1/(q:ℝ))⁻¹)^k := by
    have qp := prime h
    rw [Nat.totient_prime qp, Nat.cast_sub qp.one_lt.le,Nat.cast_one]
    apply local_product_bound k (by exact_mod_cast qp.two_le)
    · have hks := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k
      have qh := above q h
      exact_mod_cast (show (k:ℤ) ≤ (q:ℤ)-1 by omega)
    · exact_mod_cast width q h
  have main := (product_complement T u prob).trans (prod_le_prod
    (fun q h => sub_nonneg.mpr (prob q h).2) point)
  rw [prod_mul_distrib,prod_pow] at main
  have unit (q) (h : q∈x.primesLE) : 1 ≤ (1-1/(q:ℝ))⁻¹ := by
    have qp : (1:ℝ)<q := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    exact one_le_inv₀ (sub_pos.mpr ((div_lt_one (by linarith)).mpr qp)) |>.mpr (by linarith [one_div_pos.mpr (by linarith : 0<(q:ℝ))])
  have mass : 0 ≤ ∏ q∈T,(1-(a q:ℝ)/q.totient) := by
    apply prod_nonneg
    intro q h
    have qp := prime h
    rw [Nat.totient_prime qp, Nat.cast_sub qp.one_lt.le, Nat.cast_one]
    have kq := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k
    have wh := width q h
    have ah := above q h
    have aq : (a q:ℝ) ≤ (q:ℝ)-1 := by exact_mod_cast (show (a q:ℤ) ≤ (q:ℤ)-1 by omega)
    exact sub_nonneg.mpr ((div_le_one (by have := (show (1:ℝ)<q by exact_mod_cast qp.one_lt);linarith)).mpr aq)
  refine (show (1:ℝ)/2 ≤ 1-(∑ q∈T,u q) by linarith only [total]).trans (main.trans ?_)
  apply mul_le_mul_of_nonneg_left _ mass
  apply pow_le_pow_left₀ (prod_nonneg fun q h => (unit q (sub h)).trans' zero_le_one)
  exact prod_le_prod_of_subset_of_one_le sub (fun q h => (unit q (sub h)).trans' zero_le_one) (fun q h _ => unit q h)

#print axioms local_product_bound
#print axioms normalized_product
end
end CunninghamChain.PrimeModulusSieve

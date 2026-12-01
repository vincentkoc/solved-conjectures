import Erdos34PrimeWeightFactors
import Erdos34MultiplicativeSieve
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! A self-contained qualitative multiplication table estimate from the
divergence of the reciprocal prime sum and periodic positive weights. -/

open Finset Filter Erdos34PrimeWeightFactors Erdos34MultiplicativeSieve Erdos34WeightedProductValues
open scoped Topology

namespace Erdos34VanishingProductDensity

def modulus (S : Finset Nat.Primes) : ℕ := ∏ p∈S,p.val

instance modulus_nonzero (S : Finset Nat.Primes) : NeZero (modulus S) :=
  ⟨(prod_pos (fun p _ => p.property.pos)).ne'⟩

def admissible (N : ℕ) (t : ℝ) : Prop :=
  ∃ h : NeZero N, letI := h; ∃ w : ZMod N → ℝ, (∀ x,0<w x) ∧
    capacity w ≤ (N:ℝ)^3*Real.exp (-t/12)

theorem weights (S : Finset Nat.Primes) :
    admissible (modulus S) (∑ p∈S,1/(p.val:ℝ)) := by
  induction S using Finset.induction_on with
  | empty =>
    have e : modulus ∅=1 := by simp [modulus]
    rw [e,sum_empty]
    refine ⟨inferInstance,fun _ => 1,fun _ => zero_lt_one,?_⟩
    simp [capacity]
  | @insert p S hp ih =>
    obtain ⟨_,f,hf,bound⟩ := ih
    have : Fact p.val.Prime := ⟨p.property⟩
    have cop : Nat.Coprime p.val (modulus S) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact (Nat.coprime_primes p.property r.property).mpr
        (fun e => hp (Subtype.ext e ▸ hr))
    have eq : modulus (insert p S)=p.val*modulus S := by simp [modulus,hp]
    simp only [eq,Finset.sum_insert hp]
    refine ⟨inferInstance,Erdos34MultiplicativeSieve.join cop (localWeight p.val) f,join_pos cop (positive p.val) hf,?_⟩
    rw [join_capacity]
    have pos : 0≤capacity f := mul_nonneg (sum_nonneg (fun x _ => (hf x).le))
      (sum_nonneg (fun x _ => sum_nonneg (fun y _ => inv_nonneg.mpr (hf _).le)))
    apply (mul_le_mul (decay p.val) bound pos (by positivity)).trans_eq
    push_cast
    rw [show -(1/(p.val:ℝ)+(∑ r∈S,1/(r.val:ℝ)))/12 =
      -(1/(p.val:ℝ))/12 + (-(∑ r∈S,1/(r.val:ℝ))/12) by ring,Real.exp_add]
    ring

theorem at_large_scale (S : Finset Nat.Primes) (N : ℕ) (hn : modulus S≤N) :
    ((table N).card:ℝ)^2 ≤ 16*(N:ℝ)^4 * Real.exp (-(∑ p∈S,1/(p.val:ℝ))/12) := by
  let Q := modulus S
  let b := N/Q+1
  have hq : 0<Q := Nat.pos_of_ne_zero (NeZero.ne _)
  have lo : N≤b*Q := by
    have eq := Nat.mod_add_div N Q
    have lt := Nat.mod_lt N hq
    dsimp [b]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (N/Q) Q]
    omega
  have hi : b*Q≤2*N := by
    dsimp [b]
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self N Q
    omega
  have sub : table N⊆table (b*Q) := image_subset_image (product_subset_product
    (range_mono lo) (range_mono lo))
  have sq : ((table N).card:ℝ)^2 ≤ ((table (b*Q)).card:ℝ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (card_le_card sub) 2
  obtain ⟨_,w,hw,h⟩ := weights S
  set X := Real.exp (-(∑ p∈S,1/(p.val:ℝ))/12)
  have h' : capacity w ≤ (Q:ℝ)^3*X := h
  have hhi : (b:ℝ)*Q≤2*(N:ℝ) := by exact_mod_cast hi
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(b:ℝ)*Q) hhi 4
  calc
    _ ≤ _ := sq.trans (block_bound w hw b)
    _ ≤ (b:ℝ)^4*Q*((Q:ℝ)^3*X) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = ((b:ℝ)*Q)^4*X := by ring
    _ ≤ (2*(N:ℝ))^4*X := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = _ := by ring

theorem sparse (ε : ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ((table N).card:ℝ) ≤ ε*N^2 := by
  let R := 12*Real.log (16/ε^2)
  obtain ⟨S,hS⟩ : ∃ S : Finset Nat.Primes,R < ∑ p∈S,1/(p.val:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  have hExp : Real.exp (-(∑ p∈S,1/(p.val:ℝ))/12) ≤ ε^2/16 := by
    have l : -(∑ p∈S,1/(p.val:ℝ))/12 ≤ -Real.log (16/ε^2) := by dsimp [R] at hS; linarith
    apply (Real.exp_le_exp.mpr l).trans_eq
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
  filter_upwards [eventually_ge_atTop (modulus S)] with N hn
  have bnd := (at_large_scale S N hn).trans
    (mul_le_mul_of_nonneg_left hExp (by positivity : 0≤16*(N:ℝ)^4))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  nlinarith only [bnd]

end Erdos34VanishingProductDensity

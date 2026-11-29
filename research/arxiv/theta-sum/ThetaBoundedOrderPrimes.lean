import ThetaPrimeRationalSeparation
import Mathlib.GroupTheory.OrderOfElement

/-! Prime divisors at which the original prime has small multiplicative order. -/
namespace Arxiv.«2501.03234».ThetaBoundedOrderPrimes
open Finset Real
noncomputable section

def bad (p H : ℕ) := (Icc 1 H).biUnion (fun d => (p^d-1).primeFactors)
theorem prime {p H q : ℕ} (h : q∈bad p H) : q.Prime := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp h;exact Nat.prime_of_mem_primeFactors hd

private theorem count_factors {m : ℕ} (hm : 0<m) : (m.primeFactors.card:ℝ)≤2*log (m:ℝ) := by
  let P := m.primeFactors
  have h₂ : 2^P.card≤∏ q∈P,q := by
    simpa using prod_le_prod' (g:=fun q : ℕ => q) (f:=fun _ => 2)
      (fun q (hq : q∈P) => (Nat.prime_of_mem_primeFactors hq).two_le)
  have h := h₂.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
  have hh := log_le_log (show 0<(2:ℝ)^P.card by positivity) (show (2:ℝ)^P.card≤m by exact_mod_cast h)
  rw [log_pow] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg P.card (α:=ℝ))]

theorem card {p : ℕ} (hp : 1<p) (H : ℕ) : ((bad p H).card:ℝ)≤2*H^2*log (p:ℝ) := by
  have hlog : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast hp.le)
  have one (d : ℕ) (hd : d∈Icc 1 H) : (((p^d-1).primeFactors.card):ℝ)≤2*H*log (p:ℝ) := by
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    have ht : 1<p^d := Nat.one_lt_pow (by omega) hp
    have hz : 0<p^d-1 := by omega
    have hl := log_le_log (Nat.cast_pos.mpr hz) (show ((p^d-1:ℕ):ℝ)≤(p:ℝ)^d by exact_mod_cast Nat.sub_le (p^d) 1)
    rw [log_pow] at hl
    nlinarith only [count_factors hz,hl,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd₂) hlog]
  have cnt : (bad p H).card≤∑ d∈Icc 1 H,(p^d-1).primeFactors.card := card_biUnion_le
  calc _ ≤ ∑ d∈Icc 1 H,((p^d-1).primeFactors.card:ℝ) := by exact_mod_cast cnt
       _ ≤ ∑ _d∈Icc 1 H,2*H*log (p:ℝ) := sum_le_sum one
       _ = _ := by simp;ring

theorem not_modEq {p H q : ℕ} (hp : 1<p) (hq : q.Prime) (h : q∉bad p H) {d : ℕ}
    (hd : 0<d) (hH : d≤H) : ¬Nat.ModEq q (p^d) 1 := by
  intro he
  have ht := Nat.one_lt_pow hd.ne' hp
  have hz : p^d-1≠0 := by omega
  have hq' := (Nat.modEq_iff_dvd' ht.le).mp he.symm
  exact h (mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,hH⟩,Nat.mem_primeFactors.mpr ⟨hq,hq',hz⟩⟩)

theorem order_gt {p H q : ℕ} (hp : 1<p) (hq : q.Prime) (hc : p.Coprime q)
    (h : q∉bad p H) : H<orderOf (ZMod.unitOfCoprime p hc) := by
  letI : Fact q.Prime := ⟨hq⟩
  let a := ZMod.unitOfCoprime p hc
  by_contra! hn
  have hu : 0<orderOf a := orderOf_pos a
  apply not_modEq hp hq h hu hn
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have he := congrArg (fun x : (ZMod q)ˣ => (x:ZMod q)) (pow_orderOf_eq_one a)
  simpa only [Nat.cast_pow,Nat.cast_one,Units.val_pow_eq_pow_val,Units.val_one,a,ZMod.coe_unitOfCoprime] using he

#print axioms card
#print axioms not_modEq
#print axioms order_gt
end
end Arxiv.«2501.03234».ThetaBoundedOrderPrimes

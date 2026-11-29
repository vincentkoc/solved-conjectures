import Erdos478RationalStartBox

/-! # Dyadic boxes for the product of numerator size, denominator and squared gap -/
namespace Erdos478.RationalStarts
open Finset PrimeSpacing
noncomputable section

def binCert (R b k : ℕ) :=
  if b*k^2≤R then boxCert (R/(b*k^2)) (2*b) (2*k) else 1

def hyperCert (R : ℕ) :=
  ∏ j ∈ range (Nat.log 2 R+1), ∏ l ∈ range (Nat.log 2 R+1), binCert R (2^j) (2^l)

def SmallLift (p R : ℕ) : Prop :=
  ∃ i k : ℕ, Collision p i k ∧ 2≤k ∧ ∃ (a : ℤ) (b : ℕ), 0<b ∧
    (a:ZMod p)=(b:ZMod p)*i ∧ (a.natAbs+1)*b*k^2≤R

theorem bin_pos (R b k : ℕ) : 0<binCert R b k := by
  unfold binCert
  split
  · exact box_pos ..
  · decide

theorem hyper_pos (R : ℕ) : 0<hyperCert R :=
  prod_pos (fun _ _ => prod_pos (fun _ _ => bin_pos ..))

private theorem dyadic (b : ℕ) (hb : 0<b) :
    2^Nat.log 2 b≤b ∧ b≤2*2^Nat.log 2 b := by
  have lt := Nat.lt_pow_of_log_lt (by decide : 1<2) (Nat.lt_succ_self (Nat.log 2 b))
  rw [pow_succ] at lt
  exact ⟨Nat.pow_log_le_self _ hb.ne',by omega⟩

theorem small_dvd {p R : ℕ} (hp : p.Prime) (small : SmallLift p R) : p∣hyperCert R := by
  obtain ⟨i,k,hit,hk,a,b,hb,lift,cost⟩ := small
  let B := 2^Nat.log 2 b
  let K := 2^Nat.log 2 k
  obtain ⟨b₀,b₁⟩ := dyadic b hb
  obtain ⟨k₀,k₁⟩ := dyadic k (by omega)
  have cap : (a.natAbs+1)*(B*K^2)≤R :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul b₀ (Nat.pow_le_pow_left k₀ 2))).trans (by simpa [Nat.mul_assoc] using cost)
  have pos : 0<B*K^2 := by dsimp [B,K];positivity
  have ar : a.natAbs≤R/(B*K^2) := by have := (Nat.le_div_iff_mul_le pos).mpr cap;omega
  have budget : B*K^2≤R := (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans cap
  have actual : b*k^2≤R := (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ a.natAbs)).trans (by simpa [Nat.mul_assoc] using cost)
  have br : b≤R := (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0<k) _)).trans actual
  have kr : k≤R := (Nat.le_self_pow (by decide) k).trans ((Nat.le_mul_of_pos_left _ hb).trans actual)
  have inside (x : ℕ) (h : x≤R) : Nat.log 2 x∈range (Nat.log 2 R+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h))
  have first : p∣binCert R B K := by
    rw [binCert,if_pos budget]
    exact box_dvd hp hit hk k₁ a ar hb b₁ lift
  have middle := dvd_prod_of_mem (fun l => binCert R B (2^l)) (inside k kr)
  exact (first.trans middle).trans
    (dvd_prod_of_mem (fun j => ∏ l ∈ range (Nat.log 2 R+1),binCert R (2^j) (2^l)) (inside b br))

#print axioms binCert
#print axioms hyperCert
#print axioms SmallLift
#print axioms bin_pos
#print axioms hyper_pos
#print axioms small_dvd
end
end Erdos478.RationalStarts

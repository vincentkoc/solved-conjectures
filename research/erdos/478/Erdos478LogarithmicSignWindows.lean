import Erdos478GrowingFactorialSignWords
import Mathlib.Data.Nat.Log

/-! Choose the word length from the observation prime itself. Both the
relative frequency error and the required fraction of sampled starts shrink. -/
namespace Erdos478.LocalSignWindows
open Finset FactorialSignWords Filter
open scoped BigOperators Classical

def primeWidth (p : ℕ) := Nat.log 2 p/32

theorem width_lower {p k : ℕ} (large : 2^(32*k)≤p) : k≤primeWidth p := by
  have h := Nat.le_log_of_pow_le (b:=2) (by decide) large
  dsimp [primeWidth]
  omega

theorem width_power (p : ℕ) (pos : 0<p) : 2^(32*primeWidth p)≤p := by
  apply le_trans _ (Nat.pow_log_le_self 2 pos.ne')
  apply Nat.pow_le_pow_right (by decide)
  dsimp [primeWidth]
  omega

theorem threshold_at_width {k : ℕ} (seven : 7≤k) : movingThreshold k≤2^(32*k) := by
  have linear : k+3≤2^k := by
    induction k,seven using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ];omega
  have c : 100000000≤2^(4*k) := by
    apply le_trans (show 100000000≤2^28 by decide)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    movingThreshold k ≤ 2^(4*k)*(2^k)^13*(2^k)^15 := by unfold movingThreshold;gcongr
    _ = _ := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add];congr 1;omega

theorem width_tendsto : Tendsto primeWidth atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2^(32*k))] with p hp
  exact width_lower hp

theorem prime_width_windows (p : ℕ) [hp : Fact p.Prime] (large : 2^224≤p) (A L : ℕ)
    (S : Finset ℕ) (sub : S⊆range (primeWidth p)) (h : ℕ) (height : ∀ i∈S,i≤h) (fit : A+L+h≤p)
    (long : p≤2^(primeWidth p)*L) (e : ℕ → ℤ) (signs : ∀ i∈S,e i=1 ∨ e i= -1) :
    ((primeWidth p+1:ℕ):ℤ)*|(2:ℤ)^S.card*(literalStarts p A L S e).card-L|≤L := by
  have seven : 7≤primeWidth p := width_lower large
  rw [literal_count p A L h S height fit]
  exact growing_cyclic_windows p _ L ((threshold_at_width seven).trans (width_power p hp.out.pos))
    (by omega) long S sub _ e signs

theorem window_power_length (p L : ℕ) (pos : 0<p) (long : p≤2^(primeWidth p)*L) : p^31≤L^32 := by
  have h := Nat.pow_le_pow_left long 32
  rw [mul_pow,←pow_mul,Nat.mul_comm (primeWidth p) 32] at h
  have bound := h.trans (Nat.mul_le_mul_right (L^32) (width_power p pos))
  apply Nat.le_of_mul_le_mul_right _ pos
  simpa only [←pow_succ,mul_comm (L^32) p] using bound

end Erdos478.LocalSignWindows

#print axioms Erdos478.LocalSignWindows.primeWidth
#print axioms Erdos478.LocalSignWindows.width_lower
#print axioms Erdos478.LocalSignWindows.width_power
#print axioms Erdos478.LocalSignWindows.threshold_at_width
#print axioms Erdos478.LocalSignWindows.width_tendsto
#print axioms Erdos478.LocalSignWindows.prime_width_windows
#print axioms Erdos478.LocalSignWindows.window_power_length

import Erdos478LocalLegendreExpansion

/-! An explicit polynomial cutoff in the height, number of signs, and
number of shifts suffices for every subset in the Walsh expansion. -/
namespace Erdos478.LocalSignWindows
open Finset FactorialSignWords Green35SidonCharacterPatterns
open scoped BigOperators

def windowCutoff (k H : ℕ) :=
  k+H+1+4*H*(k+H)+characterThreshold (k*H) (2*H)

theorem all_lag_cutoffs {S : Finset ℕ} {k H : ℕ} (size : S.card≤k) :
    shiftCutoff S k H≤windowCutoff k H := by
  apply Finset.sup_le
  intro h hh
  have bound : h≤H := by have := mem_range.mp hh;omega
  dsimp [windowCutoff,characterThreshold,width]
  gcongr

theorem polynomial_cutoff (k H : ℕ) : windowCutoff k H≤512*(k+3)^3*(H+1)^5 := by
  dsimp [windowCutoff,characterThreshold,width]
  ring_nf
  omega

def movingShifts (k : ℕ) := 8*(k+1)^2*(2^k)^3
def movingThreshold (k : ℕ) := 100000000*(k+3)^13*(2^k)^15

theorem moving_room (k : ℕ) : windowCutoff k (movingShifts k)≤movingThreshold k ∧
    4*((k+1)*2^k)*(movingShifts k)*2^k≤movingThreshold k := by
  let B := 2^k
  have pB : 0<B := by dsimp [B];positivity
  have oneB : 1≤B := pB
  have bound : movingShifts k+1≤9*(k+3)^2*B^3 := by
    have h1 : 1≤(k+3)^2*B^3 := by change 0 < (k+3)^2*B^3;positivity
    dsimp [movingShifts]
    change 8*(k+1)^2*B^3+1≤_
    calc
      _ ≤ 8*(k+3)^2*B^3+((k+3)^2*B^3) := by gcongr;omega
      _ = _ := by ring
  constructor
  · apply (polynomial_cutoff ..).trans
    calc
      _ ≤ 512*(k+3)^3*(9*(k+3)^2*B^3)^5 := by gcongr
      _ ≤ _ := by change _≤100000000*(k+3)^13*B^15;ring_nf;omega
  · change 4*((k+1)*B)*(8*(k+1)^2*B^3)*B≤100000000*(k+3)^13*B^15
    have base : 32*(k+1)^3*B^5≤100000000*(k+3)^13*B^15 := by
      gcongr <;> omega
    calc
      _ = 32*(k+1)^3*B^5 := by ring
      _ ≤ _ := base

end Erdos478.LocalSignWindows

#print axioms Erdos478.LocalSignWindows.windowCutoff
#print axioms Erdos478.LocalSignWindows.all_lag_cutoffs
#print axioms Erdos478.LocalSignWindows.polynomial_cutoff
#print axioms Erdos478.LocalSignWindows.movingShifts
#print axioms Erdos478.LocalSignWindows.movingThreshold
#print axioms Erdos478.LocalSignWindows.moving_room

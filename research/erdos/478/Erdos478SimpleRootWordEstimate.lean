import Green35SidonSimpleRootCancellation

/-! Reuse the checked Stepanov bound with one prescribed simple root.
All remaining roots may have arbitrary multiplicities. -/
namespace Erdos478.FactorialSignWords
open Finset Polynomial Green35SidonCharacterPatterns
open scoped BigOperators Polynomial

def characterThreshold (D H : ℕ) :=
  let m := H*(D+3)+1
  2*width m D+2*m*D+3

theorem simple_sum_bound (D H p : ℕ) [Fact p.Prime] (large : characterThreshold D H≤p)
    (f : (ZMod p)[X]) (deg : f.natDegree≤D) (a : ZMod p) (root : f.rootMultiplicity a=1) :
    (H:ℤ)*|∑ x : ZMod p,quadraticChar (ZMod p) (f.eval x)|≤p := by
  let m := H*(D+3)+1
  change 2*width m D+2*m*D+3≤p at large
  let V := |∑ x : ZMod p,quadraticChar (ZMod p) (f.eval x)|
  have h := simple_root_cancellation (m:=m) (by dsimp [m];omega) (by omega) f deg a root
  change (2*m:ℤ)*V≤_ at h
  have loss : 2*width m D+2*m*D≤p := by omega
  have loss' : 2*(width m D:ℤ)+2*m*D≤p := by exact_mod_cast loss
  have mul : ((D:ℤ)+3)*H≤2*m := by dsimp [m];nlinarith
  have scaled := mul_le_mul_of_nonneg_right mul (abs_nonneg _ : 0≤V)
  change (H:ℤ)*V≤p
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(D:ℤ)+3)).mp
  nlinarith only [scaled,h,loss']

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.characterThreshold
#print axioms Erdos478.FactorialSignWords.simple_sum_bound

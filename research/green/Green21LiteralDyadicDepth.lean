import Green21ExactDyadicOrder
import FormalConjectures.GreensOpenProblems.«21»

/-! # Reading the pinned maximum depth from integer coefficient sums -/

namespace Green21LiteralDyadicDepth

open Finset Green21 Green21ExactDyadicOrder

theorem residue_dvd {r s : ℕ} (hs : s≤r) (z : ℤ) (h : (2:ℤ)^s∣z) :
    2^s ∣ (z : ZMod (2^r)).val := by
  have mod : (2:ℤ)^s ∣ (2:ℤ)^r := pow_dvd_pow _ hs
  have hz : (2:ℤ)^s ∣ z % (2:ℤ)^r := by
    rw [Int.emod_def]
    exact dvd_sub h (dvd_mul_of_dvd_left mod _)
  have eq := ZMod.val_intCast (n := 2^r) z
  push_cast at eq
  rw [←eq] at hz
  exact_mod_cast hz

theorem certified {k r s : ℕ} (a : Fin k → ℤ) (I : Finset (Fin k)) (hi : I.Nonempty)
    (sr : s≤r) (h : (2:ℤ)^s ∣ ∑ i∈I,a i) :
    s ≤ maxDepth (r := r) (fun i => (a i : ZMod (2^r))) := by
  apply le_csSup (show BddAbove _ from ⟨r,fun _ hd => hd.1⟩)
  refine ⟨sr,I,hi,?_⟩
  simpa using residue_dvd sr (∑ i∈I,a i) h

theorem min_order {k r : ℕ} (a : Fin k → ℤ) (I : Finset (Fin k)) (hi : I.Nonempty) :
    min r (ord (∑ i∈I,a i)) ≤ maxDepth (r := r) (fun i => (a i : ZMod (2^r))) := by
  apply certified _ I hi (min_le_left ..)
  exact divides.mpr (Or.inr (min_le_right ..))

theorem zero_depth {k r : ℕ} (a : Fin k → ℤ) (I : Finset (Fin k)) (hi : I.Nonempty)
    (h : ∑ i∈I,a i=0) :
    r ≤ maxDepth (r := r) (fun i => (a i : ZMod (2^r))) := by
  apply certified _ I hi le_rfl
  simp [h]

end Green21LiteralDyadicDepth

#print axioms Green21LiteralDyadicDepth.min_order

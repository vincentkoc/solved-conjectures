import Erdos722InvolutionAtomLimits
import Erdos722InvolutionOrbitCoordinates
import Erdos722OddPackingUniformLaw

/-! For a uniform point matching, the zero atom of the mixed collision law
gives the probability that its copy is block-disjoint from the given family. -/
namespace Erdos722.PrescribedInvolution
open Finset Filter Topology Equiv OddRegularPoisson RegularPacking RegularPoisson HigherRegularPacking PoissonOverlap
open scoped Classical
noncomputable section

def packingError (v r : ℕ) : ℝ := overlapError v r (2*r)+lawError v r

theorem packing_error_vanish {r : ℕ} (rank : 0<r) : Tendsto (fun v => packingError v r) atTop (𝓝 0) := by
  simpa only [packingError,add_zero] using (overlap_error_vanish r).add (law_error_vanish rank)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem marked_zero_for_instance (X : Type*) [Fintype X] [d : DecidableEq X]
    (P T : Finset (Finset X×Finset X)) {rate : ℝ} (nn : 0≤rate) :
    |markedAtom P T 0-Real.exp (-rate)|≤∑' j,|markedAtom P T j-poissonAtom rate j| := by
  have eq : d=(fun a b : X => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  rw [eq]
  exact marked_zero_atom_error P T nn

theorem prescribed_avoidance_bound {r : ℕ} (rank : 2≤r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    {p : Perm G} (square : p^2=1) (free : ∀ x,p x≠x) (large : 8*(2*r)≤Fintype.card G) :
    |PrescribedInvolution.packingFraction D p-Real.exp (-(boundaryMean r (coverage D r (2*r))))|≤
      packingError (Fintype.card G) r := by
  obtain ⟨s,ord,iso⟩ := matching_as_shift square free
  rw [packing_fraction_conjugate D iso]
  let k := 2*r
  let rate := boundaryMean r (coverage D r k)
  have nn : 0≤rate := by dsimp [rate,boundaryMean,coverage];positivity
  have shape : (∑' j,|mixedAtom D s k j-poissonAtom rate j|)≤lawError (Fintype.card G) r := uniform_boundary_law rank D uniform thin ord large
  have atom : |mixedAtom D s k 0-Real.exp (-rate)|≤lawError (Fintype.card G) r :=
    (marked_zero_for_instance G (mixedSources D) (mixedTargets s k) nn).trans shape
  have gap := zero_packing_gap D (by dsimp [k];omega : 0<k) uniform thin (by dsimp [k];omega) ord (by omega)
  rw [abs_sub_comm] at gap
  exact (abs_sub_le _ (mixedAtom D s k 0) _).trans (add_le_add gap atom)

theorem matching_avoidance_bound {r : ℕ} (rank : 2≤r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (even : 2∣Fintype.card G) (large : 8*(2*r)≤Fintype.card G) :
    |matchingFraction D-Real.exp (-(boundaryMean r (coverage D r (2*r))))|≤packingError (Fintype.card G) r := by
  obtain ⟨s,ord⟩ := exists_prime_orderOf_dvd_card (G:=G) 2 even
  have sq : (Equiv.mulRight s)^2=1 := by
    have e : s*s=1 := by simpa only [ord,pow_two] using pow_orderOf_eq_one s
    ext x
    change (x*s)*s=x
    rw [mul_assoc,e,mul_one]
  have free (x : G) : Equiv.mulRight s x≠x := by
    intro eq
    have e : s=1 := mul_eq_left.mp eq
    simp [e] at ord
  rw [matching_fraction_eq D sq free]
  exact prescribed_avoidance_bound rank D uniform thin sq free large

#print axioms packingError
#print axioms packing_error_vanish
#print axioms prescribed_avoidance_bound
#print axioms matching_avoidance_bound
end
end Erdos722.PrescribedInvolution

import Green51CardinalMarkedMixtures
import Green51IidCountError

/-! # Finite logarithmic error with independent nonzero omissions -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green39WeightedSubsetAverage Real
open scoped Classical

theorem marked_deviation (n : ℕ) {r : ℕ} (hr : 0< r) {q t : ℝ} (lo : 0≤ q) (hi : q≤1)
    (ht : log 2≤ t) :
    let T := (univ : Finset (Cube (n+r))).erase 0
    let m := (T.card:ℝ)*q
    prob q T (fun D => largeError n r D.card t D)≤ errorCap r t+(m*(1-q)+m^2)/(2:ℝ)^(n+r) := by
  intro T m
  let P := fun (k : ℕ) (D : Finset (Cube (n+r))) => largeError n r k t D
  have b := (abs_le.mp (marked_mixture (n+r) P lo hi)).2
  have small : expect q T (fun D => trialProb (n+r) D.card (P D.card))≤ expect q T (fun _ => errorCap r t) :=
    avg_mono lo (sub_nonneg.mpr hi) T fun D _ => iid_deviation n D.card hr t ht
  rw [expect_const] at small
  change prob q T (fun D => P D.card D)-expect q T (fun D => trialProb (n+r) D.card (P D.card))≤_ at b
  change prob q T (fun D => P D.card D)≤_
  linarith

theorem dimension_deviation (d : ℕ) {r : ℕ} (hr : 0< r) (room : r≤ d) {q t : ℝ}
    (lo : 0≤ q) (hi : q≤1) (ht : log 2≤ t) :
    let T := (univ : Finset (Cube d)).erase 0
    let m := (T.card:ℝ)*q
    prob q T (fun D => largeError (d-r) r D.card t D)≤ errorCap r t+(m*(1-q)+m^2)/(2:ℝ)^d := by
  obtain ⟨n,eq⟩ : ∃ n,n+r=d := ⟨d-r,Nat.sub_add_cancel room⟩
  subst d
  simpa only [Nat.add_sub_cancel] using marked_deviation n hr lo hi ht

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.marked_deviation
#print axioms Green51FlatMultiplicityLaw.dimension_deviation

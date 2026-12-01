import Green51FrobeniusWordSupport
import Green51PowerOrbitHeadroom

/-! # the precise attainable hit words at every Frobenius exponent -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open scoped Classical

namespace Green51FrobeniusCubicOrbit

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem frequency_bound (m : ℕ) (card : Fintype.card K=2^m) (s : ℕ) (room : 2*s+6*Nat.sqrt m ≤ m)
    (hm : 2 ≤ m) (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) (w : I → F) :
    |frequency (fun i => polynomial (u i) (b i) (z i) e) w-
      mass (modelMap u b) (w-parityVector K I)| ≤ 1/((2:ℝ)^m-1)+2/(2:ℝ)^s := by
  let j := e+m-2
  have eq : j+2=e+m := by dsimp [j];omega
  have h := finite_error u b z nu j w
  simp_rw [eq,periodic m e card] at h
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at h
  have cut := budget j (by omega : 0 < m) room
  refine h.trans ?_
  linarith only [cut]

theorem word_present (m : ℕ) (card : Fintype.card K=2^m) (room : 2*(Fintype.card I+3)+6*Nat.sqrt m ≤ m)
    (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) (w : I → F) :
    0 < frequency (fun i => polynomial (u i) (b i) (z i) e) w ↔ w-parityVector K I∈(modelMap u b).range := by
  have hm : 2 ≤ m := by omega
  constructor
  · intro hp
    by_contra off
    let j := e+m-2
    have eq : j+2=e+m := by dsimp [j];omega
    have zero := off_image u b z nu j w off
    simp_rw [eq,periodic m e card] at zero
    linarith
  · intro ins
    have err := frequency_bound m card (Fintype.card I+3) room hm u b z nu e w
    have strict := err.trans_lt (row_loss room)
    have weight := image_lower (modelMap u b) ins
    have lo := (abs_lt.mp strict).1
    linarith

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.frequency_bound
#print axioms Green51FrobeniusCubicOrbit.word_present

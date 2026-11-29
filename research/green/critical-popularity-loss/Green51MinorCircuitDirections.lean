import Green51DominantCircuitDirections

/-! # A small equal-colour fibre on a spanning odd circuit -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularHyperplanes Green51CircuitQuantization Green51GirthFrame Green53ParityThreshold
open scoped Classical
namespace Green51SharpLoss

theorem minor_errors {h : ℕ} (A : Finset (Cube h)) {C D : Finset (Cube h)} (c : ShortestOddCircuit D C)
    (full : Submodule.span F (C : Set (Cube h))=⊤) :
    ∃ v∈C, 2*(C.card-1)*(errors A v 1).card+5*2^h≤5*total A C := by
  obtain ⟨d,hd,dom⟩ := dominant A c full
  obtain ⟨v,hv,least⟩ := C.exists_min_image (fun x => (errors A x 1).card) ⟨d,hd⟩
  refine ⟨v,hv,?_⟩
  have h := sum_le_sum (s:=C.erase d) (fun x hx => least x (mem_of_mem_erase hx))
  rw [sum_const,card_erase_of_mem hd,nsmul_eq_mul] at h
  have eq := sum_erase_add C (fun x => (errors A x 1).card) hd
  unfold total at *
  nlinarith only [h,eq,dom]

end Green51SharpLoss

#print axioms Green51SharpLoss.minor_errors

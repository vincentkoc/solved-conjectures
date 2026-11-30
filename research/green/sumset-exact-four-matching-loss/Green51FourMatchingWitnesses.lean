import Green51MatchingFrameExtensions
import Green51FourMatchingReadout

/-! # Four explicit expanding codes on six vertices -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency Green51MatchingParityExtremum
namespace Green51ExactFourMatchingLoss

def codes : Fin 4 → Fin 4 → Mask := ![![4681,5410,8868,18448],
  ![4681,5410,8789,19145],
  ![4681,9532,10722,19606],
  ![4681,9524,10658,17574]]
def profile : Fin 4 → Fin 4 → ℕ := ![![0,0,0,18],![0,0,6,12],![0,3,3,12],![0,6,6,6]]
def assigned (v : Fin 4 → Mask) (e : Edge) : Finset (Fin 4) :=
  univ.filter (fun j => (v j).getLsbD (edgeIndex e))

private theorem witness_table : ∀ j : Fin 4, ∀ b : Factor,
    ∀ x : Fin 3 → Bool,(onFrame b x).card≤(bits (assigned (codes j)) (onFrame b x)).card := by
  decide +kernel

theorem extremal_witnesses (i : Fin 4) :
    (∀ j,(cost (codes i j)).toNat=profile i j) ∧
    ∀ M,IsMatching M → M.card≤(bits (assigned (codes i)) M).card := by
  have all : ∀ i j : Fin 4,(cost (codes i j)).toNat=profile i j := by decide +kernel
  refine ⟨all i,?_⟩
  intro M hm
  obtain ⟨b,hb⟩ := extends_to_frame M hm
  have check := witness_table i b (fun j => decide (edgeAt b j∈M))
  rwa [encode_subset hb] at check

theorem physical_witness : ∑ j : Fin 4,penalty (edgeMarks (assigned (codes 0)) j) = 12/35 := by
  have equal : ∀ j : Fin 4,encode (edgeMarks (assigned (codes 0)) j)=codes 0 j := by decide +kernel
  simp only [encoded_penalty,equal]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  decide +kernel

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.extremal_witnesses
#print axioms Green51ExactFourMatchingLoss.physical_witness

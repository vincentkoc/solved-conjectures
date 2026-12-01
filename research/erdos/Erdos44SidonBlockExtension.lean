import Erdos44IntegerStartAveraging

/-! Extend a prescribed Sidon prefix using any cyclic seed. The estimates
record the rotated edge count and the number of deleted three-block collisions. -/

open Finset Erdos44TranslatedBlockCollisions Erdos44CyclicEdgeRotation
  Erdos44IntegerStartAveraging

namespace Erdos44SidonBlockExtension

theorem extend_seed {Q W N : ℕ} [NeZero Q] (D : Finset (ZMod Q))
    (sd : IsSidon (D:Set (ZMod Q))) (A : Finset ℕ) (sa : IsSidon (A:Set ℕ))
    (old : ∀ a∈A, a≤N) (hn : N≤W) (hw : 0<W) (gap : 2*N+2*W<Q) :
    ∃ (B : Finset ℕ) (e f : ℕ), B⊆Ioc N (2*Q-W) ∧ IsSidon (↑(A∪B):Set ℕ) ∧
      D.card≤B.card+A.card^2+f ∧ Q*e≤D.card*(6*W) ∧ W*f≤A.card*e^3 := by
  obtain ⟨S,hS,ss,hs,he⟩ := rotated_window D sd (3*W)
  obtain ⟨T,hT,hf⟩ := good_start hS old hn (by omega) hw
  obtain ⟨lo,hi⟩ := mem_Ico.mp hT
  have ht : 2*N<T := by omega
  let U := keep A S T
  refine ⟨shift T U,(S∩edge Q (3*W)).card,(offenders A S T).card,?_,
    block_sidon old ht sa ss,?_,?_,hf⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have ux := mem_range.mp (hS (mem_sdiff.mp hx).1)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · have card : (shift T U).card=U.card := card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    rw [card,←hs]
    exact card_keep A S T ss
  · simpa only [show 2*(3*W)=6*W by omega] using he

end Erdos44SidonBlockExtension

import Erdos722FirstCorrectionLimit

/-! # Fixed-path classes of Steiner quadruple systems on the canonical finite carrier -/
namespace Erdos722.PathTransport
open Finset QuadSwitch FourPoint QuadCompletion
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- Exact ordinary isomorphism-class count and a representative of each class at
the prescribed binary incidence rank. -/
theorem exact_path_systems (d : ℕ) (hd : 3≤d) :
    (fillingClasses d hd).card=classNumerator d/4^(2^d) ∧
      ∀ c∈fillingClasses d hd, ∃ D : Finset (Finset (Fin (4*2^d))),
        classOf D=c ∧ D.IsBlockDesign 3 4 ∧ (binaryIncidence D).rank=4*2^d-(d+1) := by
  refine ⟨exact_class_count d hd,?_⟩
  intro c hc
  obtain ⟨a,_,rfl⟩ := mem_image.mp hc
  obtain ⟨blocks,rank⟩ := design_rank d hd a
  exact ⟨_,rfl,blocks,by omega⟩

/-- The order-32 specialization gives a lower bound for all rank-28 classes
by counting exactly the classes in this construction. -/
theorem thirtytwo_rank_classes :
    ∃ C : Finset (DesignClass (Fin 32)),
      C.card=38126953072314029194194246359699400579568896314556600658427904 ∧
      ∀ c∈C, ∃ D : Finset (Finset (Fin 32)), classOf D=c ∧ D.IsBlockDesign 3 4 ∧
        (binaryIncidence D).rank=28 :=
  ⟨fillingClasses 3 (by decide),thirtytwo_classes,(exact_path_systems 3 (by decide)).2⟩

#print axioms exact_path_systems
#print axioms thirtytwo_rank_classes
end
end Erdos722.PathTransport

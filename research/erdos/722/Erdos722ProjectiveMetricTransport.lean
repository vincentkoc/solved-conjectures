import Erdos722IntrinsicOriginSpheres

/-! A projective change of coordinates preserves the two input block
families together and carries the scalar sphere counts to every proper frame. -/
namespace Erdos722.PencilDistances
open CompositumPencils SublinePencils OnePoint Finset
open scoped Classical
variable {K V : Type*} [Field K] [DecidableEq K] [Fintype K] [Fintype V] [DecidableEq V]
variable (E F : Subfield K) [Fintype E] [Fintype F]

theorem frame_shell_card (l : V ≃ OnePoint K) (t : V) (f : V × V) (proper : properFrame t f) (n : ℕ) :
    Nat.card {z // shell (Sublines.blocks E.subtype l∪Sublines.blocks F.subtype l) t f n z}=
    Nat.card {z // shell (design E∪design F) ∞ (finiteFrame (0:K) 1) n z} := by
  obtain ⟨g,hi,hx,hy⟩ := Sublines.exists_frame (l.injective.ne proper.1.symm)
    (l.injective.ne proper.2.1.symm) (l.injective.ne proper.2.2)
  let e := chartEquiv l g
  have ht : e ∞=t := l.symm_apply_eq.mpr hi
  have hf : pairMap e (finiteFrame (0:K) 1)=f := by
    apply Prod.ext
    · exact l.symm_apply_eq.mpr hx
    · simpa only [pairMap,finiteFrame,e,chartEquiv,Equiv.trans_apply,MulAction.toPerm_apply,zero_add] using l.symm_apply_eq.mpr hy
  have blocks (B : Finset (OnePoint K)) : B∈design E∪design F ↔
      B.map e.toEmbedding∈Sublines.blocks E.subtype l∪Sublines.blocks F.subtype l := by
    rw [mem_union,mem_union,chart_blocks E l g,chart_blocks F l g]
  simpa only [ht,hf] using (shell_card_map e blocks ∞ (finiteFrame (0:K) 1) n).symm

theorem quadratic_frame_spheres (size : Nat.card (↥(E⊔F))=(Nat.card F)^2) (l : V ≃ OnePoint K)
    (t : V) (f : V × V) (proper : properFrame t f) :
    Nat.card {z // shell (Sublines.blocks E.subtype l∪Sublines.blocks F.subtype l) t f 1 z}=
      Nat.card (scalarUnits E⊔scalarUnits F : Subgroup Kˣ) ∧
    Nat.card {z // shell (Sublines.blocks E.subtype l∪Sublines.blocks F.subtype l) t f 2 z}=
      Nat.card (↥(E⊔F))-1-Nat.card (scalarUnits E⊔scalarUnits F : Subgroup Kˣ) := by
  rw [frame_shell_card E F l t f proper 1,frame_shell_card E F l t f proper 2,
    ←point_spheres E F 1 (by decide),←point_spheres E F 2 (by decide)]
  exact displacement_spheres E F size 0 1

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.frame_shell_card
#print axioms Erdos722.PencilDistances.quadratic_frame_spheres

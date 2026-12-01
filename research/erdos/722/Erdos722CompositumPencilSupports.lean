import Erdos722AlternatingPencilComponents

/-! The union of a connected class of ordered pairs, completed by its pole,
is exactly the compositum block through the starting pair and the pole. -/
namespace Erdos722.CompositumPencils
open Finset OnePoint SublinePencils
open scoped Classical
variable {V : Type*} [Fintype V]

noncomputable def support (D : Finset (Finset V)) (t : V) (f : V × V) : Finset V :=
  univ.filter (fun z ↦ z=t ∨ ∃ g,connected D t f g ∧ g.1=z)

theorem mem_support (D : Finset (Finset V)) (t z : V) (f : V × V) :
    z∈support D t f ↔ z=t ∨ ∃ g,connected D t f g ∧ g.1=z := by simp [support]

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K) [Fintype E] [Fintype F]

theorem finite_support_iff (x u z : K) (hu : u≠0) :
    (↑z : OnePoint K)∈support (design E∪design F) ∞ (finiteFrame x u) ↔ ∃ a∈E⊔F,z=x+u*a := by
  rw [mem_support]
  constructor
  · rintro (h|⟨g,hg,eq⟩)
    · exact (OnePoint.coe_ne_infty z h).elim
    · obtain ⟨y,v,walk,rfl⟩ := connected_coordinates E F hu hg
      have yz : y=z := OnePoint.coe_eq_coe.mp eq
      exact yz ▸ (frame_invariants E F walk).1
  · rintro ⟨a,ha,rfl⟩
    exact Or.inr ⟨_,walk_connected E F hu (join_shifts E F ha x u),rfl⟩

theorem support_at_pole [Fintype (E⊔F : Subfield K)] (x u : K) (hu : u≠0) :
    ∃ B∈design (E⊔F),∞∈B ∧ (↑x : OnePoint K)∈B ∧ (↑(x+u) : OnePoint K)∈B ∧
      support (design E∪design F) ∞ (finiteFrame x u)=B := by
  obtain ⟨B,hB,hi,hm⟩ := scale_pencil_block (E⊔F) x u hu
  refine ⟨B,hB,hi,(hm x).mpr ⟨0,(E⊔F).zero_mem,by simp⟩,
    (hm _).mpr ⟨1,(E⊔F).one_mem,by simp⟩,?_⟩
  ext z
  cases z with
  | infty => exact iff_of_true ((mem_support ..).mpr (Or.inl rfl)) hi
  | coe z => exact (finite_support_iff E F x u z hu).trans (hm z).symm

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.support
#print axioms Erdos722.CompositumPencils.mem_support
#print axioms Erdos722.CompositumPencils.finite_support_iff
#print axioms Erdos722.CompositumPencils.support_at_pole

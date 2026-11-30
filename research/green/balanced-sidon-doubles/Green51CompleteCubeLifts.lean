import Green51BinaryProductWitness

/-! # Full-cube lifts preserve sumset density -/

open scoped Pointwise

open Finset Module Green53BasisHoles Green51ExponentialDensityRate
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2

theorem full_lift {n : ℕ} (l : ℕ) (A : Finset (Cube n)) :
    ∃ C : Finset (Cube (n+l)),C.card=A.card*2^l ∧ (C+C).card=(A+A).card*2^l ∧
      maxCosetDim F (Cube (n+l)) (↑(C+C):Set _)≤ maxCosetDim F (Cube n) (↑(A+A):Set _)+l := by
  classical
  let E : (Cube n×Cube l) ≃ₗ[F] Cube (n+l) := LinearEquiv.ofFinrankEq _ _ (by simp [Cube,Module.finrank_prod])
  let B : Finset (Cube l) := univ
  let C := (A×ˢB).map E.toEquiv.toEmbedding
  let D := ((A+A)×ˢB).map E.toEquiv.toEmbedding
  have sum : C+C=D := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      refine mem_map.mpr ⟨i+j,mem_product.mpr ⟨add_mem_add (mem_product.mp hi).1 (mem_product.mp hj).1,mem_univ _⟩,?_⟩
      exact E.map_add i j
    · intro hz
      obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_map.mp hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (mem_product.mp h).1
      have left : E (a,y)∈C := mem_map.mpr ⟨(a,y),mem_product.mpr ⟨ha,mem_univ _⟩,rfl⟩
      have right : E (b,0)∈C := mem_map.mpr ⟨(b,0),mem_product.mpr ⟨hb,mem_univ _⟩,rfl⟩
      have hit := add_mem_add left right
      rw [←map_add] at hit
      simpa [Prod.add_def] using hit
  have incl : (↑D:Set _)⊆E.symm ⁻¹' ((↑(A+A):Set _) ×ˢ (Set.univ:Set (Cube l))) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    change E.symm (E i)∈((↑(A+A):Set (Cube n)) ×ˢ (Set.univ:Set (Cube l)))
    rw [E.symm_apply_apply]
    exact ⟨(mem_product.mp hi).1,Set.mem_univ _⟩
  refine ⟨C,?_,?_,?_⟩
  · simp [C,B,Cube,Fintype.card_pi]
  · simp [sum,D,B,Cube,Fintype.card_pi]
  · rw [sum]
    have le := (maxCosetDim_mono F _ incl).trans ((image_dimension_le E.symm _).trans (product_dimension_le _ _))
    simpa [Cube,maxCosetDim_univ] using le

end Green51SidonThinning

#print axioms Green51SidonThinning.full_lift

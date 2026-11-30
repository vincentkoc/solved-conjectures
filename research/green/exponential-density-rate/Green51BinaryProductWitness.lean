import Green51AffineProductProjections

/-! # Product witnesses in the original binary-coordinate model -/

open scoped Pointwise

open Module Finset Green53BasisHoles Green51DensityRadiusBound
namespace Green51ExponentialDensityRate
open scoped Classical
local notation "F" => ZMod 2

theorem product_witness {m n : ℕ} (A : Finset (Cube m)) (B : Finset (Cube n)) :
    ∃ C : Finset (Cube (m+n)),(C.dens:ℝ)=(A.dens:ℝ)*B.dens ∧
    maxCosetDim F (Cube (m+n)) (↑(C+C):Set _)≤
      maxCosetDim F (Cube m) (↑(A+A):Set _)+maxCosetDim F (Cube n) (↑(B+B):Set _) := by
  classical
  let e : (Cube m×Cube n) ≃ₗ[F] Cube (m+n) := LinearEquiv.ofFinrankEq _ _ (by simp [Cube,Module.finrank_prod])
  let C := (A×ˢB).map e.toEquiv.toEmbedding
  refine ⟨C,?_,?_⟩
  · rw [show C.dens=(A×ˢB).dens from dens_map_equiv _]
    rw [nnratCast_dens,nnratCast_dens,nnratCast_dens,card_product,Fintype.card_prod]
    push_cast; ring
  · have inc : (↑(C+C):Set _)⊆e.symm ⁻¹' ((↑(A+A):Set _) ×ˢ (↑(B+B):Set _)) := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      have eqn : e.symm (e.toEquiv.toEmbedding i+e.toEquiv.toEmbedding j)=i+j := by
        change e.symm (e i+e j)=i+j
        rw [←map_add,e.symm_apply_apply]
      rw [Set.mem_preimage,eqn]
      exact ⟨add_mem_add (mem_product.mp hi).1 (mem_product.mp hj).1,
        add_mem_add (mem_product.mp hi).2 (mem_product.mp hj).2⟩
    exact (maxCosetDim_mono _ _ inc).trans ((image_dimension_le e.symm _).trans (product_dimension_le _ _))

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.product_witness

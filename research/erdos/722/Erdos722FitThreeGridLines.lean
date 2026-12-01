import Erdos722ThreeCommonDirections

/-! Choose a scalar-square chart in which any three specified blocks
through the anchor and infinity are its row, column and diagonal. -/
namespace Erdos722.TransversalGrids
open Set Finset OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

omit [DecidableEq K] [Fintype K] in
theorem scaled_path_block (o u : K) (a : E) (nz : a≠0) (B : Finset (OnePoint K)) (bi : ∞∈B)
    (mem : ∀ x : K,(↑x : OnePoint K)∈B ↔ x∈axis E o u) :
    pathBlock (fun i : E ↦ o+(i:K)*((a:K)*u))=B := by
  ext p
  cases p with
  | infty => exact iff_of_true (path_pole _) bi
  | coe x =>
    rw [path_affine_mem,mem]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i*a,by push_cast;ring⟩
    · rintro ⟨k,rfl⟩
      refine ⟨k/a,?_⟩
      change o+((k/a:E):K)*((a:K)*u)=_
      rw [←mul_assoc,←Subfield.coe_mul,div_mul_cancel₀ _ nz]

theorem fit_three_blocks (square : Fintype.card K=Fintype.card E*Fintype.card E) (o : K)
    (A B C : Finset (OnePoint K)) (ab : A≠B) (ac : A≠C) (bc : B≠C)
    (data : ∀ D∈({A,B,C} : Finset _),D∈design E ∧ ∞∈D ∧ (↑o : OnePoint K)∈D) :
    ∃ u v : K,Function.Bijective (point E o u v) ∧
      {A,B,C}⊆gridBlocks (fun i j : E ↦ point E o u v (i,j)) := by
  obtain ⟨da,ai,ao⟩ := data A (by simp)
  obtain ⟨db,bi,bo⟩ := data B (by simp)
  obtain ⟨dc,ci,co⟩ := data C (by simp)
  obtain ⟨u,uz,aspec⟩ := block_direction E o A da ai ao
  obtain ⟨v,vz,bspec⟩ := block_direction E o B db bi bo
  obtain ⟨w,wz,cspec⟩ := block_direction E o C dc ci co
  have ind := distinct_directions E o u v vz A B da db ai bi ab aspec bspec
  have wu := distinct_directions E o u w wz A C da dc ai ci ac aspec cspec
  have wv := distinct_directions E o v w wz B C db dc bi ci bc bspec cspec
  obtain ⟨⟨a,b⟩,coords⟩ := (scalar_square_basis E square 0 u v uz ind).2 w
  change 0+(a:K)*u+(b:K)*v=w at coords
  rw [zero_add] at coords
  have az : a≠0 := by
    intro eq
    exact wv ⟨b,by simpa [eq] using coords.symm⟩
  have bz : b≠0 := by
    intro eq
    exact wu ⟨a,by simpa [eq] using coords.symm⟩
  let U := (a:K)*u
  let V := (b:K)*v
  let g (i j : E) := point E o U V (i,j)
  have row : rowBlock g 0=A := by
    simpa [rowBlock,g,point,U] using scaled_path_block E o u a az A ai aspec
  have col : colBlock g 0=B := by
    simpa [colBlock,g,point,V] using scaled_path_block E o v b bz B bi bspec
  have diag : diagonalBlock g=C := by
    have eq : (fun i : E ↦ g i i)=(fun i : E ↦ o+(i:K)*((1:E):K)*w) := by
      funext i
      dsimp [g,point,U,V]
      rw [←coords];ring
    rw [diagonalBlock,eq]
    simpa using scaled_path_block E o w 1 one_ne_zero C ci cspec
  refine ⟨U,V,scaled_basis E (scalar_square_basis E square o u v uz ind) a b az bz,?_⟩
  intro D hD
  apply (grid_membership g).mpr
  rcases mem_insert.mp hD with rfl|hD
  · exact Or.inr (Or.inl ⟨0,row.symm⟩)
  rcases mem_insert.mp hD with rfl|hD
  · exact Or.inr (Or.inr ⟨0,col.symm⟩)
  exact Or.inl ((mem_singleton.mp hD).trans diag.symm)

#print axioms scaled_path_block
#print axioms fit_three_blocks
end Erdos722.TransversalGrids

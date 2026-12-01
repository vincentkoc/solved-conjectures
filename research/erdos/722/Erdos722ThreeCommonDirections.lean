import Erdos722PointedNineBlockCharts

/-! Distinct blocks through infinity and an affine anchor give distinct
scalar directions. In a scalar square any two form a basis. -/
namespace Erdos722.TransversalGrids
open Finset OnePoint SublinePencils ErasedDirections
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

theorem block_direction (o : K) (B : Finset (OnePoint K)) (dm : B∈design E) (hi : ∞∈B)
    (ho : (↑o : OnePoint K)∈B) : ∃ u : K,u≠0 ∧ ∀ x : K,(↑x : OnePoint K)∈B ↔ x∈axis E o u := by
  obtain ⟨x,y,xy,hx,hy⟩ := block_two_finite E B dm hi
  obtain ⟨z,oz,hz⟩ : ∃ z : K,o≠z ∧ (↑z : OnePoint K)∈B := by
    by_cases eq : o=x
    · exact ⟨y,eq ▸ xy,hy⟩
    · exact ⟨x,eq,hx⟩
  obtain ⟨A,hA,ai,mem⟩ := affine_block E oz
  have eq := pencil_unique E oz dm hA hi ho hz ai ((mem o).mpr ⟨0,by simp⟩) ((mem z).mpr ⟨1,by simp⟩)
  exact ⟨z-o,sub_ne_zero.mpr oz.symm,eq ▸ mem⟩

theorem distinct_directions (o u v : K) (vz : v≠0) (A B : Finset (OnePoint K)) (dmA : A∈design E)
    (dmB : B∈design E) (ai : ∞∈A) (bi : ∞∈B) (ne : A≠B)
    (a : ∀ x : K,(↑x : OnePoint K)∈A ↔ x∈axis E o u)
    (b : ∀ x : K,(↑x : OnePoint K)∈B ↔ x∈axis E o v) : v∉axis E 0 u := by
  rintro ⟨k,hk⟩
  apply ne
  apply pencil_unique E (show o≠o+v by simpa using vz) dmA dmB ai ((a o).mpr ⟨0,by simp⟩) _ bi
    ((b o).mpr ⟨0,by simp⟩) ((b _).mpr ⟨1,by simp⟩)
  exact (a _).mpr ⟨k,by simpa using congrArg (o+·) hk⟩

omit [DecidableEq K] in
theorem scalar_square_basis (square : Fintype.card K=Fintype.card E*Fintype.card E)
    (o u v : K) (uz : u≠0) (ind : v∉axis E 0 u) : Function.Bijective (point E o u v) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨point_injective E o u v uz ind,by rw [Fintype.card_prod,square]⟩

omit [DecidableEq K] [Fintype K] [Fintype E] in
theorem scaled_basis {o u v : K} (basis : Function.Bijective (point E o u v)) (a b : E) (az : a≠0) (bz : b≠0) :
    Function.Bijective (point E o ((a:K)*u) ((b:K)*v)) := by
  let scale (p : E×E) : E×E := (p.1*a,p.2*b)
  have eq : point E o ((a:K)*u) ((b:K)*v)=point E o u v ∘ scale := by
    funext p
    simp [point,scale,mul_assoc]
  apply eq ▸ basis.comp _
  exact ⟨fun x y h ↦ Prod.ext (mul_right_cancel₀ az (congrArg Prod.fst h)) (mul_right_cancel₀ bz (congrArg Prod.snd h)),
    fun p ↦ ⟨(p.1/a,p.2/b),Prod.ext (div_mul_cancel₀ _ az) (div_mul_cancel₀ _ bz)⟩⟩

#print axioms block_direction
#print axioms distinct_directions
#print axioms scalar_square_basis
#print axioms scaled_basis
end Erdos722.TransversalGrids

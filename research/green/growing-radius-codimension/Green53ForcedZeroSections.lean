import Green53UniformPairGeometry
import Green53CommonParityFlats

/-! # Linear sections with prescribed zero coordinates in every chart -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53ExactMedianCaps Green53MedianAffineBlocking Green53ThreeZeroHammingWindow
namespace Green53GrowingRadiusCodimension
open scoped Classical
local notation "F" => ZMod 2

def zero_projection {K n s : ℕ} (b : Fin K→Frame n) (len : s≤n) :
    Cube n→ₗ[F] (Fin K×Fin s→F) := LinearMap.pi fun j => (LinearMap.proj (Fin.castLE len j.2)).comp (b j.1).toLinearMap

theorem section_zeros {K n s : ℕ} (b : Fin K→Frame n) (len : s≤n)
    {y : Cube n} (hy : y∈(zero_projection b len).ker) (i : Fin K) :
    s≤(zeros (b i y)).card := by
  classical
  let f := fun j : Fin s => Fin.castLE len j
  have sub : univ.image f ⊆ zeros (b i y) := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,congrFun (LinearMap.mem_ker.mp hy) (i,k)⟩
  have inj : Function.Injective f := fun a d h => Fin.ext (congrArg (fun z : Fin n => z.val) h)
  simpa [card_image_of_injective _ inj] using card_le_card sub

theorem forced_dimension {K n R s : ℕ} {b : Fin K→Frame n} (good : exact_caps b)
    (len : s≤n) (rad : 2*(R+1)≤n+s) (admitted : R≤n/2+n/cap_scale K)
    (c : Fin K→Cube n) (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) :
    n-K*s≤radius_dimension b c R T := by
  let Q := zero_projection b len
  have dim := Q.finrank_range_add_finrank_ker
  have mx : Module.finrank F Q.range≤K*s := by simpa [Fintype.card_prod] using Submodule.finrank_le Q.range
  rw [show Module.finrank F (Cube n)=n by simp] at dim
  apply (show n-K*s≤Module.finrank F Q.ker by omega).trans
  have sub : (Q.ker : Set (Cube n))⊆erased_uncovered b c R T+erased_uncovered b c R T := by
    intro y hy
    apply (exact_sumset good c R admitted T small y).mpr
    intro i
    have z := section_zeros b len hy i
    omega
  unfold radius_dimension maxCosetDim
  apply le_csSup
  · exact ⟨n,by rintro _ ⟨V,_,rfl⟩; simpa using Submodule.finrank_le V.direction⟩
  · exact ⟨Q.ker.toAffineSubspace,sub,by rw [Submodule.toAffineSubspace_direction]⟩

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.zero_projection
#print axioms Green53GrowingRadiusCodimension.section_zeros
#print axioms Green53GrowingRadiusCodimension.forced_dimension

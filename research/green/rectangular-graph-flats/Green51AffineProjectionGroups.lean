import Green51SidonFlatFamilies
import Mathlib.LinearAlgebra.Projection

/-! # A small input subgroup for the projections of an affine flat -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51RectangularGraphFlats
open scoped Classical
local notation "F" => ZMod 2

theorem projection_group {n k x y : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube y)
    {U : Finset (Cube n)} (hU : U∈Green51SidonThinning.targets k univ) :
    ∃ H : Submodule F (Cube x), (∀ z∈U, (E z).1∈H) ∧ Fintype.card H≤2^(k+1) := by
  classical
  obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_filter.mp hU).1
  let v := (E p.1).1
  let g := (LinearMap.fst F (Cube x) (Cube y)).comp (E.toLinearMap.comp p.2)
  let L : F→ₗ[F]Cube x := (LinearMap.id (R:=F) (M:=F)).smulRight v
  let M := g.coprod L
  refine ⟨M.range,?_,?_⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    refine ⟨(w,1),?_⟩
    simp [M,g,L,v,add_comm]
  · have h := Fintype.card_le_of_surjective M.rangeRestrict (by rintro ⟨w,v,hv⟩;exact ⟨v,Subtype.ext hv⟩)
    simpa [Cube,Fintype.card_pi,pow_succ] using h

theorem complementary_chart {x : ℕ} (H : Submodule F (Cube x)) :
    ∃ K : Submodule F (Cube x), ∃ e : (K×H)≃ₗ[F] Cube x,
      (∀ (i : K) (h : H), e (i,h)=(i:Cube x)+(h:Cube x)) ∧
      Fintype.card K*Fintype.card H=2^x := by
  classical
  obtain ⟨K,compl⟩ := exists_isCompl H
  let e := Submodule.prodEquivOfIsCompl K H compl.symm
  exact ⟨K,e,fun _ _ => rfl,by simpa [Cube,Fintype.card_pi] using Fintype.card_congr e.toEquiv⟩

theorem block_card_powers {x : ℕ} (K : Submodule F (Cube x)) :
    Fintype.card K=2^Module.finrank F K := by rw [Module.card_eq_pow_finrank (K:=F)];simp

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.projection_group
#print axioms Green51RectangularGraphFlats.complementary_chart
#print axioms Green51RectangularGraphFlats.block_card_powers

import Green51CosetCharts
import Green51CosetOccupancyEstimate
import Green51TypicalGraphDoubles

/-! # Transporting random graph samples to independent coset functions -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings
namespace Green51RectangularGraphFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

def restrict_cube {I H X Y : Type*} (c : (I×H)≃X) : (X→Y) ≃ (I→H→Y) where
  toFun f i h := f (c (i,h))
  invFun w x := w (c.symm x).1 (c.symm x).2
  left_inv _ := by funext x;simp
  right_inv _ := by funext i h;simp

noncomputable def hitting {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (U : Finset (Cube n)) : Finset (Cube x→Cube y) :=
  univ.filter fun f => U⊆sample e.toEquiv f+sample e.toEquiv f

theorem restricted_count {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (U : Finset (Cube n))
    (K H : Submodule F (Cube x)) (c : (K×H)≃ₗ[F] Cube x)
    (add : ∀ (i : K) (h : H), c (i,h)=(i:Cube x)+(h:Cube x)) :
    (hitting e U).card≤(block_cover K (local_targets e H U)).card := by
  classical
  let E := restrict_cube (Y:=Cube y) c.toEquiv
  have sub : (hitting e U).map E.toEmbedding⊆block_cover K (local_targets e H U) := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hg
    simp only [block_cover,mem_filter,mem_univ,true_and]
    intro w hw
    obtain ⟨nw,wU⟩ := (mem_filter.mp hw).2
    obtain ⟨v,good⟩ := (sum_row e f _).mp ((mem_filter.mp hf).2 wU)
    simp only [AddEquiv.apply_symm_apply] at good
    obtain ⟨⟨i,h⟩,rfl⟩ := c.surjective v
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,h,?_⟩⟩
    change f (c (i,h))+f (c (i,h+w.1))=w.2
    simpa [add,add_assoc] using good
  simpa only [card_map] using card_le_card sub

theorem restricted_probability {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (U : Finset (Cube n))
    (K H : Submodule F (Cube x)) (c : (K×H)≃ₗ[F] Cube x)
    (add : ∀ (i : K) (h : H), c (i,h)=(i:Cube x)+(h:Cube x)) :
    Green51TypicalGraphDoubles.fraction (hitting e U)≤coverage_fraction K (local_targets e H U) := by
  have size : Fintype.card (Cube x)=Fintype.card H*Fintype.card K := by
    simpa only [Fintype.card_prod,Nat.mul_comm] using (Fintype.card_congr c.toEquiv).symm
  unfold Green51TypicalGraphDoubles.fraction coverage_fraction
  rw [←pow_mul,←size]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast restricted_count e U K H c add

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.restrict_cube
#print axioms Green51RectangularGraphFlats.hitting
#print axioms Green51RectangularGraphFlats.restricted_count
#print axioms Green51RectangularGraphFlats.restricted_probability

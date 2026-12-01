import Green51OrbitAdditiveWordBounds
import Green51OrderedCoverSamples

/-! # Factorial savings for unordered additive relations in the power image -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ExactTilingMenus Green51PowerOrbitOptima
open scoped Classical BigOperators

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def zeroSets (H : Finset K) (r : ℕ) : Finset (Finset K) :=
  (H.powersetCard r).filter (fun S => (∑ v∈S,v)=0)

theorem zero_sets_weight (H : Finset K) (r : ℕ) :
    ((zeroSets H r).card:ℝ)*r.factorial≤wordWeight H r 0 := by
  classical
  let W := univ.filter (fun x : Fin r → H => (∑ i,(x i:K))=0)
  let toField := fun (x : Fin r → H) (i : Fin r) => (x i:K)
  have sub : univ.filter (fun x : Fin r → K => sample_image x∈zeroSets H r) ⊆ W.image toField := by
    intro x hx
    obtain ⟨cardmem,z⟩ := mem_filter.mp (mem_filter.mp hx).2
    obtain ⟨inside,sz⟩ := mem_powersetCard.mp cardmem
    let u := fun i => (⟨x i,inside (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩ : H)
    have inj := (image_card x).mp sz
    have sum : (∑ i,x i)=0 := by
      simpa only [sample_image,sum_image (fun a _ b _ h => inj h)] using z
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,sum⟩,rfl⟩
  have card := (card_le_card sub).trans card_image_le
  rw [ordered_event (zeroSets H r) (fun S h => (mem_powersetCard.mp (mem_filter.mp h).1).2)] at card
  have weight : (W.card:ℝ)=wordWeight H r 0 := by
    unfold W wordWeight
    rw [card_filter]
    push_cast
    simp only [add_zero]
  rw [←weight]
  exact_mod_cast card

theorem zero_sets_bound {j : ℕ} (pos : 0<j) (k : ℕ) :
    let H := orbit K j
    ((zeroSets H (k+3)).card:ℝ)≤
      (H.card:ℝ)^(k+2)*((H.card:ℝ)/Fintype.card K+Real.sqrt (Fintype.card K)/H.card)/(k+3).factorial := by
  apply (le_div_iff₀ (by positivity)).mpr
  exact (zero_sets_weight _ _).trans (orbit_word_bound pos k 0)

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.zeroSets
#print axioms Green51AdaptiveShearRepair.zero_sets_weight
#print axioms Green51AdaptiveShearRepair.zero_sets_bound

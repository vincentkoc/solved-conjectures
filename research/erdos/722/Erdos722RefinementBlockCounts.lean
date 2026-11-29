import Erdos722IndependentBlockRefinements

/-! # Counting all available blocks and bounding a target's blocks inside one carrier -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem union_shadow_card {H : Finset (Finset V)} {t k s : ℕ} (design : H.IsBlockDesign t k)
    (ts : t≤s) (L : Finset (Finset V)) (sub : L⊆H) :
    (L.biUnion (fun P => P.powersetCard s)).card=L.card*k.choose s := by
  rw [card_biUnion]
  · have term : ∀ P∈L,(P.powersetCard s).card=k.choose s := fun P hp => by rw [card_powersetCard,design.1 P (sub hp)]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_congr (s₁:=L) rfl term
  · exact fun _ hp _ hq ne => disjoint_options design ts (sub hp) (sub hq) ne

theorem design_size [Fintype V] {H : Finset (Finset V)} {t k : ℕ} (design : H.IsBlockDesign t k) :
    H.card*k.choose t = (Fintype.card V).choose t := by
  have full : H.biUnion (fun P => P.powersetCard t)=(univ : Finset V).powersetCard t := by
    ext T
    constructor
    · intro h
      obtain ⟨P,_,hT⟩ := mem_biUnion.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hT).2⟩
    · intro h
      have ht := (mem_powersetCard.mp h).2
      obtain ⟨P,⟨hp,tp⟩,_⟩ := design.2 T ht
      exact mem_biUnion.mpr ⟨P,hp,mem_powersetCard.mpr ⟨tp,ht⟩⟩
  rw [←union_shadow_card design le_rfl H (subset_refl _),full,card_powersetCard,card_univ]

/-- A global target has at most one local design's worth of whole blocks inside any fixed carrier. -/
theorem target_capacity {H : Finset (Finset V)} {t k : ℕ} (design : H.IsBlockDesign t k)
    (P : Finset V) :
    (H.filter fun C => C⊆P).card*k.choose t ≤ P.card.choose t := by
  let L := H.filter fun C => C⊆P
  have incl : L.biUnion (fun C => C.powersetCard t) ⊆ P.powersetCard t := by
    intro T ht
    obtain ⟨C,hC,tc⟩ := mem_biUnion.mp ht
    obtain ⟨sub,card⟩ := mem_powersetCard.mp tc
    exact mem_powersetCard.mpr ⟨sub.trans (mem_filter.mp hC).2,card⟩
  simpa only [union_shadow_card design le_rfl L (filter_subset ..),card_powersetCard] using card_le_card incl

/-- The reciprocal inclusion density, in integers, depends only on the three local parameters. -/
theorem design_density [Fintype V] {H : Finset (Finset V)} {t k : ℕ} (design : H.IsBlockDesign t k)
    (tk : t≤k) :
    H.card*((Fintype.card V-t).choose (k-t))=(Fintype.card V).choose k := by
  have calcSize := design_size design
  apply Nat.eq_of_mul_eq_mul_right (Nat.choose_pos tk)
  calc (H.card*((Fintype.card V-t).choose (k-t)))*k.choose t
       = (H.card*k.choose t)*((Fintype.card V-t).choose (k-t)) := by ring
       _ = _ := by rw [calcSize]; exact (Nat.choose_mul tk).symm

#print axioms design_size
#print axioms target_capacity
#print axioms design_density
end
end Erdos722.BlockRefinements

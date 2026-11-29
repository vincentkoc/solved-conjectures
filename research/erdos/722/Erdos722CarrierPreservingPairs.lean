import Erdos722SteinerLowerDeviation

/-! Master-preserving point permutations keep every supported block inside the carrier pool. -/
namespace Erdos722.BlockRefinements.Model
open Finset Equiv Erdos722.RefinementPacking
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem carrier_preserves_support {H : Finset (Finset V)} (sub : H⊆M.pool) (g : Perm V)
    (preserves : relabel g M.master=M.master) : relabel g H⊆M.pool := by
  rw [relabel_eq]
  intro A h
  obtain ⟨B,hB,rfl⟩ := mem_transport.mp h
  obtain ⟨P,hP,bP⟩ := mem_biUnion.mp (sub hB)
  have gp : P.map g.toEmbedding∈M.master := by
    rw [←preserves,relabel_eq];exact mem_transport.mpr ⟨P,hP,rfl⟩
  obtain ⟨b,s⟩ := mem_powersetCard.mp bP
  exact mem_biUnion.mpr ⟨_,gp,mem_powersetCard.mpr ⟨map_subset_map.mpr b,by rw [card_map,s]⟩⟩

theorem all_supported_pairs {θ ε : ℝ} {F : Finset (Finset (Finset V))}
    (separation : M.Separated θ F) (low : M.LowerSupported (ε*M.fullMean) F)
    {H K : Finset (Finset V)} (h : H∈F) (k' : K∈F) (ne : H≠K) (g : Perm V)
    (inside : relabel g K⊆M.pool) :
    (1-ε)*M.fullMean<((H∩relabel g K).card:ℝ) := by
  obtain ⟨w,ew⟩ := (separation.1 K k').2
  have mean : M.supportMean (relabel g K)=M.fullMean := by
    rw [supportMean,inter_eq_right.mpr inside,relabel,card_map,←ew,M.size,Nat.cast_mul,fullMean]
  have actual := low H h K k' ne g
  rw [mean] at actual
  linarith only [actual]

theorem all_carrier_pairs {θ ε : ℝ} {F : Finset (Finset (Finset V))}
    (sep : M.Separated θ F) (low : M.LowerSupported (ε*M.fullMean) F)
    {H K : Finset (Finset V)} (h : H∈F) (k' : K∈F) (ne : H≠K) (g : Perm V)
    (preserves : relabel g M.master=M.master) :
    (1-ε)*M.fullMean<((H∩relabel g K).card:ℝ) := by
  obtain ⟨w,ew⟩ := (sep.1 K k').2
  exact M.all_supported_pairs sep low h k' ne g
    (M.carrier_preserves_support (ew ▸ M.blocks_in_pool w) g preserves)

#print axioms carrier_preserves_support
#print axioms all_supported_pairs
#print axioms all_carrier_pairs
end
end Erdos722.BlockRefinements.Model
import Green51OptimalSeedRepairs
import Green51MaskedLiftScaleBudgets
import Green33BinaryBasisConstant

/-! # Transporting a repaired seed to the binary cube -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections Green33PowerBasisMinimum Green33MultiplicityGraphLift
open Green33PowerPatch
open scoped Classical Pointwise Topology

namespace Green51MaskLift

theorem sum_univ_iff {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] (S : Finset H) :
    S+S=univ ↔ Basis false 1 S := by
  constructor
  · intro full z
    obtain ⟨a,ha,b,hb,sum⟩ := mem_add.mp (show z ∈ S+S by rw [full];exact mem_univ _)
    exact card_pos.mpr ⟨(a,b),mem_pairs.mpr ⟨ha,hb,sum⟩⟩
  · intro h
    apply eq_univ_of_forall
    intro z
    obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (h z)
    obtain ⟨ha,hb,sum⟩ := mem_pairs.mp hab
    exact mem_add.mpr ⟨a,ha,b,hb,sum⟩

theorem minimum_lower {n : ℕ} (D W : Finset (Cube n)) (eq : W+W=Dᶜ) :
    minimum (Cube n) false 1 ≤ W.card+D.card+1 := by
  let B := W ∪ insert 0 D
  have full : B+B=univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ D
    · have a : (0 : Cube n) ∈ B := mem_union_right W (mem_insert_self ..)
      have b : z ∈ B := mem_union_right W (mem_insert_of_mem hz)
      have h := add_mem_add a b
      simpa only [zero_add] using h
    · apply add_subset_add (show W ⊆ B from subset_union_left) (show W ⊆ B from subset_union_left)
      rw [eq];exact mem_compl.mpr hz
  have sz : B.card ≤ W.card+(D.card+1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le ..) _)
  exact (minimum_le ((sum_univ_iff B).mp full)).trans (by simpa [Nat.add_assoc] using sz)

theorem transport_seed {b : ℕ} (B : Finset (Cube b)) (all : B+B=univ)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ m : ℕ in atTop,∀ D : Finset (Cube (b+2*m)),0 ∉ D →
      (D.card : ℝ) ≤ ((2 : ℝ)^(b+2*m))^(1/4-ε) →
      ∃ W : Finset (Cube (b+2*m)),W+W=Dᶜ ∧ W.card ≤ (B.card+3)*2^m := by
  classical
  obtain ⟨k,kp,ev⟩ := scale_budget b (B.card+2) (by omega) pos
  filter_upwards [ev,eventually_ge_atTop 1] with m limits positive
  intro D zero small
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have sz : Fintype.card K=2^m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m (by omega))
  have two (x : Cube b × (K × K)) : x+x=0 := Prod.ext (cube_two _) (Prod.ext
    (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _))
  have szV : Fintype.card (Cube b × (K × K))=Fintype.card (Cube (b+2*m)) := by
    simp only [Fintype.card_prod,cube_card,sz,←pow_add]
    congr 1;omega
  obtain ⟨e⟩ := elementary_equiv two cube_two szV
  let T := D.map e.symm.toEmbedding
  have card : T.card=D.card := card_map _
  have rel (x : Cube b × (K × K)) : x ∈ T ↔ e x ∈ D := by
    change x ∈ D.map e.toEquiv.symm.toEmbedding ↔ _
    rw [mem_map_equiv];rfl
  have nz : 0 ∉ T := fun h => zero (by simpa using (rel 0).mp h)
  obtain ⟨sl,sp,sc,cap⟩ := limits D.card small
  obtain ⟨S,eqW,cost⟩ := one_more_seed cube_two B all T nz m k sz kp
    (by rwa [sz,card]) (by rwa [card]) sc (by rwa [card,sz])
  refine ⟨S.image e.toAddMonoidHom,Green51RepeatedAxes.projected_mask e.toAddMonoidHom
    e.surjective D T S rel eqW,card_image_le.trans (by simpa only [sz] using cost)⟩

end Green51MaskLift

#print axioms Green51MaskLift.sum_univ_iff
#print axioms Green51MaskLift.minimum_lower
#print axioms Green51MaskLift.transport_seed

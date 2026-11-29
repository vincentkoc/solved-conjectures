import Erdos722FreeCyclicCoordinates
import Erdos722CyclicMatchProbability
import Mathlib.Tactic

/-! Representatives for translations up to inversion, including the possible
element of order two. Reversing a match interchanges its two free sets. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
noncomputable section

def halfStep {N : ℕ} (i : Fin (N/2)) : ZMod N := (i.val+1:ℕ)

theorem halfStep_ne_zero {N : ℕ} [NeZero N] (i : Fin (N/2)) : halfStep i≠0 := by
  intro eq
  have v := congrArg ZMod.val eq
  have h := i.isLt
  rw [halfStep,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at v
  omega

theorem halfStep_or_neg {N : ℕ} [NeZero N] {d : ZMod N} (nz : d≠0) :
    ∃ i : Fin (N/2),halfStep i=d ∨ halfStep i= -d := by
  have pick (a : ZMod N) (ne : a≠0) (small : a.val≤N/2) : ∃ i : Fin (N/2),halfStep i=a := by
    have pos := ZMod.val_pos.mpr ne
    refine ⟨⟨a.val-1,by omega⟩,?_⟩
    change ((a.val-1+1:ℕ):ZMod N)=a
    rw [Nat.sub_add_cancel (by omega),ZMod.natCast_zmod_val]
  by_cases lo : d.val≤N/2
  · obtain ⟨i,h⟩ := pick d nz lo
    exact ⟨i,Or.inl h⟩
  · have hi : (-d).val≤N/2 := by rw [ZMod.neg_val,if_neg nz];omega
    obtain ⟨i,h⟩ := pick (-d) (neg_ne_zero.mpr nz) hi
    exact ⟨i,Or.inr h⟩

theorem reverse_turn_match {X : Type*} {N : ℕ} (e : X ≃ ZMod N) (d : ZMod N)
    {A B : Finset X} (hit : A.map (turn e d).toEmbedding=B) :
    B.map (turn e (-d)).toEmbedding=A := by
  have cancel : (turn e d).toEmbedding.trans (turn e (-d)).toEmbedding=Function.Embedding.refl X := by
    ext x
    change turn e (-d) (turn e d x)=x
    simp [turn_apply]
  rw [←hit,map_map,cancel,map_refl]

theorem turn_label_match_iff {X : Type*} [DecidableEq X] {N : ℕ} (e : X ≃ ZMod N)
    (g : Perm X) (A B : Finset X) (d : ZMod N) :
    A.map (turn (g.trans e) d).toEmbedding=B ↔ translateMatch A B (turn e d) g := by
  have permutes : (A.map (turn (g.trans e) d).toEmbedding).map g.toEmbedding=
      (A.map g.toEmbedding).map (turn e d).toEmbedding := by
    rw [map_map,map_map]
    congr 1
    ext x
    simp [turn_apply]
  exact ⟨fun h => permutes.symm.trans (congrArg (fun S : Finset X => S.map g.toEmbedding) h),
    fun h => map_injective _ (permutes.trans h)⟩

#print axioms halfStep_ne_zero
#print axioms halfStep_or_neg
#print axioms reverse_turn_match
#print axioms turn_label_match_iff
end
end Erdos722.CyclicPacking

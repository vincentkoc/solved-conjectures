import MinModulusCriticalBasis
import Mathlib.Data.Fintype.CardEmbedding

/-! Cardinality of ordered distinct collision systems and a uniform bound on every deficient rank. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset Module Submodule RandomValidity

noncomputable def ordered {α : Type} (k : ℕ) (U : Finset α) : Finset (Fin k → α) := by
  classical exact (Fintype.piFinset fun _ : Fin k => U).filter Function.Injective

theorem mem_ordered {α : Type} {k : ℕ} {U : Finset α} {v : Fin k → α} :
    v ∈ ordered k U ↔ (∀ i, v i ∈ U) ∧ Function.Injective v := by
  classical simp [ordered,Fintype.mem_piFinset]

theorem ordered_card {α : Type} (k : ℕ) (U : Finset α) :
    (ordered k U).card = U.card.descFactorial k := by
  classical
  let e : ↥(ordered k U) ≃ (Fin k ↪ U) :=
    { toFun := fun v => ⟨fun i => ⟨v.val i, (mem_ordered.mp v.property).1 i⟩,
        fun _ _ h => (mem_ordered.mp v.property).2 (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨fun i => (v i).val, mem_ordered.mpr
        ⟨fun i => (v i).property, fun _ _ h => v.injective (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa [Fintype.card_embedding_eq] using Fintype.card_congr e

noncomputable def slice (k n p : ℕ) [Fact p.Prime] (r : ℕ) : Finset (Matrix (Fin k) (Fin n) (ZMod p)) := by
  classical exact (ordered k (witnesses n p)).filter fun v => (Matrix.of v).rank = r

open Classical in
theorem completions_bound {r n p : ℕ} [Fact p.Prime] (T : Table r n) :
    ((witnesses n p).filter (· ∈ span (ZMod p) (Set.range (deviations (p:=p) T)))).card ≤ (n+1)^r := by
  classical
  let U := (witnesses n p).filter (· ∈ span (ZMod p) (Set.range (deviations (p:=p) T)))
  let A : Finset (ZMod p) := (range (n+1)).image fun j : ℕ => (j : ZMod p)-1
  have ha : A.Nonempty := ⟨(0 : ZMod p)-1,mem_image.mpr ⟨0,by simp,by simp⟩⟩
  have ac : A.card ≤ n+1 := by simpa [A] using (card_image_le (s:=range (n+1)) (f:=fun j => (j : ZMod p)-1))
  let M : Matrix (Fin r) (Fin n) (ZMod p) := Matrix.of (deviations T)
  have hr : finrank (ZMod p) (span (ZMod p) (Set.range (deviations (p:=p) T))) ≤ r := by
    change finrank (ZMod p) (span (ZMod p) (Set.range M.row)) ≤ r
    rw [← M.rank_eq_finrank_span_row]
    simpa using M.rank_le_card_height
  apply (coordinate_bound _ A ha U (fun _ h => (mem_filter.mp h).2) ?_).trans
  · exact (Nat.pow_le_pow_left ac _).trans (Nat.pow_le_pow_right (by omega) hr)
  · intro u hu j
    obtain ⟨m,hm,rfl⟩ := mem_image.mp (mem_erase.mp (mem_filter.mp hu).1).2
    exact mem_image.mpr ⟨m j,mem_range.mpr (Nat.lt_succ_of_le (entry_bound hm j)),rfl⟩

theorem slice_bound {k n p r : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp : 2*n+r+4 < p) (hr : r<k) :
    (slice k n p r).card ≤ (poor r n).card * (n+1)^(r*k) := by
  classical
  let C (T : Table r n) := (witnesses n p).filter (· ∈ span (ZMod p) (Set.range (deviations (p:=p) T)))
  let F (T : Table r n) := Fintype.piFinset (fun _ : Fin k => C T)
  have fits : slice k n p r ⊆ (poor r n).biUnion F := by
    intro v hv
    obtain ⟨hv,rank⟩ := mem_filter.mp (show v ∈ (ordered k (witnesses n p)).filter _ from hv)
    obtain ⟨mem,inj⟩ := mem_ordered.mp hv
    obtain ⟨T,good,sp⟩ := poor_basis v hn hp rank hr inj mem
    exact mem_biUnion.mpr ⟨T,good,Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem i,sp i⟩⟩
  apply (card_le_card fits).trans
  apply card_biUnion_le_card_mul
  intro T _
  change (Fintype.piFinset (fun _ : Fin k => C T)).card ≤ _
  rw [Fintype.card_piFinset]
  simpa [C, ←pow_mul] using Nat.pow_le_pow_left (completions_bound (p:=p) T) k

#print axioms Arxiv.«2607.08366».CriticalProfiles.mem_ordered
#print axioms Arxiv.«2607.08366».CriticalProfiles.ordered_card
#print axioms Arxiv.«2607.08366».CriticalProfiles.completions_bound
#print axioms Arxiv.«2607.08366».CriticalProfiles.slice_bound

end Arxiv.«2607.08366».CriticalProfiles

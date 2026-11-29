import Erdos722ConditionalSubsetCounts

/-! # Joint hits of disjoint source blocks in a uniformly relabelled local design -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V]

def matchingHits (e : X ↪ V) (H : Finset (Finset V)) (D : Finset (Finset X)) :=
  (univ : Finset (Perm X)).filter fun g => ∀ B∈D,B.map (g.toEmbedding.trans e)∈H

theorem matchingHits_insert (e : X ↪ V) (H : Finset (Finset V)) (D : Finset (Finset X)) (A : Finset X) :
    matchingHits e H (insert A D)=(matchingHits e H D).filter (fun g => A.map (g.toEmbedding.trans e)∈H) := by
  ext g
  simp [matchingHits,and_comm]

omit [Fintype X] [DecidableEq X] in
private theorem fixed_on_block {u : Perm X} {B : Finset X} (fix : ∀ x∈B,u x=x) :
    B.map u.toEmbedding=B := by
  apply eq_of_subset_of_card_le _ (by simp)
  rintro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  simpa only [Equiv.toEmbedding_apply,fix x hx] using hx

/-- Earlier hits depend only on the already exposed source points. -/
theorem matchingHits_stable (e : X ↪ V) (H : Finset (Finset V)) (D : Finset (Finset X))
    (u g : Perm X) (fix : ∀ x∉(D.biUnion id)ᶜ,u x=x) :
    g*u∈matchingHits e H D ↔ g∈matchingHits e H D := by
  simp only [matchingHits,mem_filter,mem_univ,true_and]
  have same (B : Finset X) (hb : B∈D) : B.map ((g*u).toEmbedding.trans e)=B.map (g.toEmbedding.trans e) := by
    have fixed := fixed_on_block (B:=B) (u:=u) (fun x hx => fix x (by
      simpa only [notMem_compl] using (mem_biUnion.mpr ⟨B,hb,hx⟩ : x∈D.biUnion id)))
    calc _ = (B.map u.toEmbedding).map (g.toEmbedding.trans e) := by rw [map_map];rfl
         _ = _ := by rw [fixed]
  exact ⟨fun h B hb => (same B hb) ▸ h B hb,fun h B hb => (same B hb).symm ▸ h B hb⟩

/-- Any prescribed submatching has a multiplicative cost for each block. -/
theorem matching_joint_hits (e : X ↪ V) {H : Finset (Finset V)} {t k s : ℕ}
    (target : H.IsBlockDesign t k) (tk : t≤k) (D : Finset (Finset X))
    (uniform : ∀ B∈D,B.card=k) (apart : (D:Set (Finset X)).PairwiseDisjoint id)
    (room : k*D.card+s≤Fintype.card X) :
    ((s-t).choose (k-t))^D.card*(matchingHits e H D).card≤Fintype.card (Perm X) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [matchingHits]
  | @insert A D fresh ih =>
    have uni (B : Finset X) (hb : B∈D) := uniform B (mem_insert_of_mem hb)
    have ds : (D:Set (Finset X)).PairwiseDisjoint id := by
      intro B hB C hC ne
      exact apart (mem_insert_of_mem hB) (mem_insert_of_mem hC) ne
    have fit : k*D.card+s≤Fintype.card X := by
      have le := Nat.mul_le_mul_left k (card_le_card (subset_insert A D));omega
    have prior := ih uni ds fit
    let U := (D.biUnion id)ᶜ
    have hits : A⊆U := by
      intro x hx
      apply mem_compl.mpr
      intro xu
      obtain ⟨B,hb,xb⟩ := mem_biUnion.mp xu
      have ne : A≠B := fun eq => fresh (eq ▸ hb)
      exact disjoint_left.mp (apart (mem_insert_self A D) (mem_insert_of_mem hb) ne) hx xb
    have count : (D.biUnion id).card≤k*D.card := by
      exact card_biUnion_le.trans ((sum_le_sum (fun B hb => (uni B hb).le)).trans_eq (by simp [Nat.mul_comm]))
    have space : s≤U.card := by rw [show U=(D.biUnion id)ᶜ from rfl,card_compl];omega
    have step := protected_target_bound hits e target tk (uniform A (mem_insert_self ..))
      (matchingHits e H D) (matchingHits_stable e H D)
    rw [←matchingHits_insert] at step
    have cs := Nat.choose_le_choose (k-t) (Nat.sub_le_sub_right space t)
    let q := (s-t).choose (k-t)
    have red : q*(matchingHits e H (insert A D)).card≤(matchingHits e H D).card :=
      (Nat.mul_le_mul_right _ cs).trans step
    rw [card_insert_of_notMem fresh,pow_succ]
    change (q^D.card*q)*(matchingHits e H (insert A D)).card≤_
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ red).trans prior

#print axioms matchingHits_stable
#print axioms matching_joint_hits
end
end Erdos722.BlockRefinements

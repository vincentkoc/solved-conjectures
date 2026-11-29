import Erdos722MatchingProbabilityMoment
import Erdos722RefinementWordDesigns

/-! # Matching scores across independent local permutations of a Steiner refinement -/
namespace Erdos722.BlockRefinements
open Finset Equiv Real
noncomputable section

theorem transported_hit_count {X V : Type*} [DecidableEq V] (e : X ↪ V)
    (D : Finset (Finset X)) (T : Finset (Finset V)) :
    (transport e D ∩ T).card=(D.filter (fun B => B.map e∈T)).card := by
  have eq : transport e (D.filter fun B => B.map e∈T)=transport e D ∩ T := by
    ext C
    simp only [mem_transport,mem_inter,mem_filter]
    constructor
    · rintro ⟨B,⟨hB,hit⟩,rfl⟩
      exact ⟨⟨B,hB,rfl⟩,hit⟩
    · rintro ⟨⟨B,hB,rfl⟩,hit⟩
      exact ⟨B,⟨hB,hit⟩,rfl⟩
  rw [←eq,card_transport]

theorem product_moment_bound {J G : Type*} [Fintype J] [DecidableEq J] [Fintype G] (f : J → G → ℕ)
    {a K : ℝ} (ha : 0≤a) (rows : ∀ j,∑ g : G,a^f j g≤K) :
    ∑ w : J → G,a^(∑ j,f j (w j))≤K^Fintype.card J := by
  classical
  calc _ = ∑ w : J → G,∏ j,a^f j (w j) := by simp only [Finset.prod_pow_eq_pow_sum]
       _ = ∏ j : J,∑ g : G,a^f j g := (Fintype.prod_sum (fun j (g : G) => a^f j g)).symm
       _ ≤ ∏ _j : J,K := prod_le_prod (fun _ _ => sum_nonneg fun _ _ => pow_nonneg ha _) (fun j _ => rows j)
       _ = _ := by simp

namespace Model
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

def scored (D : Finset (Finset (Fin m))) (T : Finset (Finset V)) (j : M.master) (g : Perm (Fin m)) :=
  D.filter fun B => B.map (g.toEmbedding.trans (carrierEmbedding j.val (M.design.1 _ j.property)))∈T

def matchingScore (D : Finset (Finset (Fin m))) (T : Finset (Finset V)) (w : M.Word) : ℕ :=
  ∑ j,(M.scored D T j (w j)).card

theorem whole_score (T : Finset (Finset V)) (w : M.Word) :
    M.matchingScore M.pattern T w=(M.blocks w ∩ T).card := by
  rw [M.common_blocks]
  exact sum_congr rfl (fun j _ => (transported_hit_count _ _ _).symm)

theorem score_colours {C : Type*} [Fintype C] [DecidableEq C] (c : Finset (Fin m) → C)
    (T : Finset (Finset V)) (w : M.Word) :
    (M.blocks w ∩ T).card=∑ i : C,M.matchingScore (M.pattern.filter (fun B => c B=i)) T w := by
  rw [←M.whole_score,matchingScore]
  unfold matchingScore
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have count := card_eq_sum_card_fiberwise (s:=M.scored M.pattern T j (w j)) (t:=univ)
    (f:=c) (fun _ _ => mem_univ _)
  rw [count]
  apply sum_congr rfl
  intro i _
  congr 1
  ext A
  simp only [scored,mem_filter]
  tauto

theorem matching_word_moment (D : Finset (Finset (Fin m))) (sub : D⊆M.pattern)
    (apart : (D:Set (Finset (Fin m))).PairwiseDisjoint id) {s u : ℕ}
    (ks : k≤s) (width : D.card≤u) (room : k*u+s≤m)
    {T : Finset (Finset V)} (target : T.IsBlockDesign t k) {z : ℝ} (hz : 0≤z) :
    ∑ w : M.Word,(1+z)^M.matchingScore D T w ≤
      (Fintype.card (Perm (Fin m))*(1+z/((s-t).choose (k-t):ℝ))^u)^M.master.card := by
  let J := (1+z/((s-t).choose (k-t):ℝ))
  have realJ : 1≤J := le_add_of_nonneg_right (div_nonneg hz (Nat.cast_nonneg _))
  have row (j : M.master) : (∑ g : Perm (Fin m),(1+z)^(M.scored D T j g).card)≤
      Fintype.card (Perm (Fin m))*J^u := by
    have fit : k*D.card+s≤Fintype.card (Fin m) := by
      rw [Fintype.card_fin];exact (Nat.add_le_add_right (Nat.mul_le_mul_left k width) s).trans room
    exact (matching_moment (carrierEmbedding j.val (M.design.1 _ j.property)) target M.order D (fun B hb => M.inner.1 B (sub hb)) apart fit ks hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ realJ width) (Nat.cast_nonneg _))
  have global := product_moment_bound (fun j g => (M.scored D T j g).card)
    (a:=1+z) (by linarith) row
  simpa only [matchingScore,Fintype.card_coe] using global

#print axioms whole_score
#print axioms score_colours
#print axioms matching_word_moment
end Model
end
end Erdos722.BlockRefinements

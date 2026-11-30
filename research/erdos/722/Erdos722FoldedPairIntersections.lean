import Erdos722FoldedAffineTransport
import Erdos722FoldedBlockCounts

/-! Double counts for the uniform intersection of distinct finite rows. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

private theorem exchange {X Y : Type*} (S : Finset X) (T : Finset Y) (R : X → Y → Prop)
    [DecidableRel R] :
    (∑ x ∈ S, (T.filter (R x)).card) = ∑ y ∈ T, (S.filter fun x ↦ R x y).card := by
  simp only [card_filter]
  rw [sum_comm]

private theorem quartets_row (t : OnePoint K) :
    (quartets K).filter (fun B ↦ B ∈ row t) = row t := by
  ext B
  rw [mem_filter,and_iff_right_of_imp]
  intro h
  exact mem_powersetCard.mpr ⟨subset_univ _,(row_design t).1 B h⟩

theorem total_labels : (∑ B ∈ quartets K, (labels B).card) =
    (Fintype.card K+1)*(row (∞ : OnePoint K)).card := by
  classical
  have sizes (t : OnePoint K) : (row t).card = (row (∞ : OnePoint K)).card := by
    have h := row_size t
    have h' := row_size (∞ : OnePoint K)
    omega
  change (∑ B ∈ quartets K, (univ.filter fun t ↦ B ∈ row t).card) = _
  rw [exchange (quartets K) univ fun B t ↦ B ∈ row t]
  simp_rw [quartets_row,sizes]
  rw [sum_const,card_univ,nsmul_eq_mul]
  congr 1
  exact (Fintype.card_congr (Equiv.refl (Option K))).trans (Fintype.card_option (α := K))

private theorem off_count {X : Type*} (S : Finset X) : S.offDiag.card = S.card*(S.card-1) := by
  rw [offDiag_card,Nat.mul_sub_one]

theorem total_finite_pairs (s t : K) (hst : s ≠ t) :
    (∑ B ∈ quartets K, (finiteLabels B).card*((finiteLabels B).card-1)) =
      Fintype.card K*(Fintype.card K-1)*overlap (↑s : OnePoint K) (↑t : OnePoint K) := by
  classical
  let P := (univ : Finset K).offDiag
  let R (B : Finset K) (w : K × K) := B ∈ row (↑w.1 : OnePoint K) ∧ B ∈ row (↑w.2 : OnePoint K)
  have hleft (B : Finset K) : P.filter (R B) = (finiteLabels B).offDiag := by
    ext w
    simp only [P,R,mem_filter,mem_offDiag,mem_univ,true_and,mem_finiteLabels]
    tauto
  have hright (w : K × K) : (quartets K).filter (R · w) = row (↑w.1 : OnePoint K) ∩ row (↑w.2 : OnePoint K) := by
    ext B
    simp only [R,mem_filter,mem_inter]
    exact and_iff_right_of_imp fun h ↦ mem_powersetCard.mpr ⟨subset_univ _,(row_design _).1 B h.1⟩
  have same (w : K × K) (hw : w ∈ P) : ((quartets K).filter (R · w)).card =
      overlap (↑s : OnePoint K) (↑t : OnePoint K) := by
    rw [hright]
    exact finite_pair_transitive (mem_offDiag.mp hw).2.2 hst
  have h := exchange (quartets K) P R
  simp_rw [hleft,off_count] at h
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul] at h
  simpa only [P,off_count,card_univ,Nat.cast_id] using h

theorem intersection_equation (s t : K) (hst : s ≠ t) :
    Fintype.card K*(Fintype.card K-1)*overlap (↑s : OnePoint K) (↑t : OnePoint K)
      + 2*(Fintype.card K).choose 4 =
    2*((Fintype.card K+1)*(row (∞ : OnePoint K)).card)+4*(fiveFamily K).card := by
  classical
  have h := sum_congr (s₁ := quartets K) rfl (fun B h ↦ pair_weight B (mem_powersetCard.mp h).2)
  rw [sum_add_distrib,sum_add_distrib,total_finite_pairs s t hst,← mul_sum,total_labels,
    sum_const,nsmul_eq_mul] at h
  have he : (∑ B ∈ quartets K, if B ∈ fiveFamily K then 4 else 0) = 4*(fiveFamily K).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    congr 1
    apply congrArg card
    ext B
    rw [mem_filter,and_iff_right_of_imp]
    intro hb
    exact mem_powersetCard.mpr ⟨subset_univ _,((mem_fiveFamily B).mp hb).1⟩
  rw [he,quartets,card_powersetCard,card_univ] at h
  simpa only [mul_comm _ 2,Nat.cast_id] using h

#print axioms total_labels
#print axioms total_finite_pairs
#print axioms intersection_equation
end Erdos722.FoldedSystems

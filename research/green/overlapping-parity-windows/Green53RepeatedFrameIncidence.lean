import Green53WalshFrameRows
import Green53AlignedBallPatterns

/-! # Column incidence and Hamming distances for translated readings -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Green53SparseFrameReadings Green53WalshSyndromeCounts
open Green53AlignedBallPatterns (outside damaged_starts)
open scoped Classical Pointwise
variable {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]

theorem repeat_degree (b:I → V J ≃ₗ[F] V J) (j:J) :
    (univ.filter (fun e:(P×I)×J => b e.1.2 (Pi.single j 1) e.2≠0)).card =
      Fintype.card P*(univ.filter (fun e:I×J => b e.1 (Pi.single j 1) e.2≠0)).card := by
  classical
  simp only [card_filter,Fintype.sum_prod_type]
  let z : ℕ := ∑ i:I,∑ k:J,if b i (Pi.single j 1) k≠0 then 1 else 0
  calc
    _ = ∑ _u:P,z := by
      apply sum_congr rfl
      intro u _
      rfl
    _ = Fintype.card P*z := by simp [nsmul_eq_mul]

theorem translate_distance (x y c:V J) : hammingDist (x+y) c=hammingDist x (c+y) := by
  unfold hammingDist
  apply congrArg Finset.card
  apply filter_congr
  intro j _
  exact (show ∀ a b d:F,a+b≠d ↔ a≠d+b from by decide) _ _ _

theorem outside_mem (b:I → V J ≃ₗ[F] V J) (c:I → V J) (R:ℕ) (x:V J) :
    x∈outside b c R ↔ ∀ i, R<hammingDist (b i x) (c i) := by
  unfold outside
  simp only [mem_filter,mem_univ,true_and]

theorem counted_erasures (b:I → V J ≃ₗ[F] V J) (c:I → V J) (R:ℕ) (p:P → V J) (T:Finset (V J)) :
    (univ.filter (fun x:V J => ∀ u,x+p u∈outside b c R)).card ≤
      (univ.filter (fun x:V J => ∀ u,x+p u∈outside b c R \ T)).card+Fintype.card P*T.card := by
  let G := univ.filter (fun x:V J => ∀ u,x+p u∈outside b c R)
  apply (damaged_starts G p T).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro x hx
  obtain ⟨hg,havoid⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,fun u => mem_sdiff.mpr ⟨(mem_filter.mp hg).2 u,havoid u⟩⟩
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.repeat_degree
#print axioms Green53CorrelatedReadings.translate_distance
#print axioms Green53CorrelatedReadings.counted_erasures
#print axioms Green53CorrelatedReadings.outside_mem

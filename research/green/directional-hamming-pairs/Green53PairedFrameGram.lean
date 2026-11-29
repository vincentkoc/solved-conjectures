import Green53PairedFrameSplits
import Green53WalshCovarianceForms

/-! # Diagonal Gram matrix for the two groups of rows -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Matrix Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53CorrelatedReadings
open scoped Classical
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J]

noncomputable def splitCount (b:I→V J≃ₗ[F]V J) (y:V J) (p:I×Bool) : ℕ :=
  (univ.filter (fun j:J=>decide (b p.1 y j≠0)=p.2)).card

theorem split_disjoint (b:I→V J≃ₗ[F]V J) (c:I→V J) (y:V J)
    (ind:Function.Injective (fun e:I×J=>row (b e.1) e.2))
    {p q:I×Bool} (diff:p≠q) (r:V J) (mem:r∈rows b) :
    splitWeight b c y p r * splitWeight b c y q r=0 := by
  classical
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp mem
  rw [split_at b c y ind,split_at b c y ind]
  split_ifs with h₁ h₂ h₂ <;> try simp
  exact (diff (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))).elim

theorem split_variance (b:I→V J≃ₗ[F]V J) (c:I→V J) (y:V J)
    (ind:Function.Injective (fun e:I×J=>row (b e.1) e.2)) (p:I×Bool) :
    ∑ r∈rows b,splitWeight b c y p r * splitWeight b c y p r = (splitCount b y p:ℝ) := by
  classical
  rw [rows,sum_image (fun e _ f _ h=>ind h),Fintype.sum_prod_type]
  simp_rw [split_at b c y ind]
  have step (i:I) (j:J) :
      (if i=p.1 ∧ decide (b i y j≠0)=p.2 then orientation p.2 * spin (c p.1 j) else 0) *
      (if i=p.1 ∧ decide (b i y j≠0)=p.2 then orientation p.2 * spin (c p.1 j) else 0) =
      if i=p.1 then (if decide (b i y j≠0)=p.2 then (1:ℝ) else 0) else 0 := by
    have unit : (orientation p.2 * spin (c p.1 j))*(orientation p.2 * spin (c p.1 j))=1 := by
      cases p.2 <;> by_cases z:c p.1 j=0 <;> norm_num [orientation,spin,z]
    by_cases e:i=p.1
    · subst i
      simp only [true_and,if_true,eq_self]
      split <;> simp_all only [mul_zero,unit]
    · simp only [e,false_and,if_false,zero_mul]
  simp_rw [step]
  simp [splitCount,sum_ite_irrel,Finset.sum_boole]

theorem split_gram (b:I→V J≃ₗ[F]V J) (c:I→V J) (y:V J) (h:ℝ)
    (ind:Function.Injective (fun e:I×J=>row (b e.1) e.2)) :
    gram_entry (rows b) (fun p r=>splitWeight b c y p r/h) =
      diagonal (fun p=> (splitCount b y p:ℝ)/h^2) := by
  classical
  ext p q
  by_cases eq':p=q
  · subst q
    simp only [gram_entry,diagonal_apply_eq,div_mul_div_comm,←sum_div,split_variance b c y ind,sq]
  · simp only [gram_entry,diagonal_apply_ne _ eq',div_mul_div_comm]
    apply sum_eq_zero
    intro r hr
    rw [split_disjoint b c y ind eq' r hr,zero_div]
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.splitCount
#print axioms Green53DirectionalPairs.split_disjoint
#print axioms Green53DirectionalPairs.split_variance
#print axioms Green53DirectionalPairs.split_gram

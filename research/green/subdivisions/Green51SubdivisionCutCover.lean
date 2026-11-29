import Green51SubdivisionCutMaps

/-! # An optimal fractional cover by cuts -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold Green51RetractionBoundary Green51FanoLinePacking
open scoped Classical

def lineForm (i:Fin 7) := linear (⟨i.val+1,by omega⟩ : Fin 8)

theorem three_lines : ∀ j:J, (univ.filter (fun i:Fin 7 => lineForm i (j:V)=0)).card = 3 := by
  decide +kernel

/-- Each of the seven planes through zero supplies a cut for each slot. Exactly three
of these cuts miss any prescribed direction. -/
theorem fractional_attained (s:ℕ) :
    ∃ L:G s →ₗ[F] (Fin 7 × Option (Fin (2*s)) → F), ∀ x q,
      hammingDist (L (x+edge s q)) (fun i => 1+L x i) = 3 := by
  classical
  let w (q:Slot J (2*s)) (i:Fin 7 × Option (Fin (2*s))) : F :=
    1+(if q.2=i.2 ∧ lineForm i.1 q.1=0 then 1 else 0)
  have odd : ((2*s+1:ℕ):F)=1 := by push_cast;rw [show (2:F)=0 by decide,zero_mul,zero_add]
  have rowSum (j:J) (i:Fin 7 × Option (Fin (2*s))) :
      (∑ a,w (j,a) i)=lineForm i.1 j := by
    have bits : ∀ a:F,a=0 ∨ a=1 := by decide
    rcases bits (lineForm i.1 j) with z|z <;>
      simp [w,sum_add_distrib,z,Fintype.card_option,odd,show (1+1:F)=0 by decide]
  obtain ⟨L,agree⟩ := row_extend w (fun i => lineForm i.1) rowSum
  refine ⟨L,fun x q => ?_⟩
  rw [map_add,agree,Green51OddWordPaths.one_errors]
  have eq : univ.filter (fun i => (L x+w q) i=L x i) =
      (univ.filter (fun i:Fin 7 => lineForm i (q.1:V)=0)) ×ˢ {q.2} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,Pi.add_apply,mem_product,mem_singleton,w]
    by_cases h : q.2=i.2 <;> by_cases z : lineForm i.1 q.1=0 <;>
      simp [h,z,Ne.symm,show (1+1:F)=0 by decide,eq_comm]
  rw [eq,card_product,three_lines,card_singleton,mul_one]

theorem fractional_optimal (s : ℕ) (n b:ℕ) (word:G s → Fin n → F)
    (cover:∀ x q,hammingDist (word (x+edge s q)) (fun i => 1+word x i)≤b) :
    3*n ≤ (7*(2*s+1))*b := by simpa [mul_assoc] using word_bound s b word cover
end Green51OddSubdivision

#print axioms Green51OddSubdivision.lineForm
#print axioms Green51OddSubdivision.three_lines
#print axioms Green51OddSubdivision.fractional_attained
#print axioms Green51OddSubdivision.fractional_optimal

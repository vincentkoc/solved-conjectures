import Green51AvoidanceTupleMoments

/-! # Counting carriers that avoid one tuple and contain a second tuple -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green51FixedCodimensionFlats
open scoped Classical
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]

abbrev Sample (V : Type*) (k h : ℕ) := (Fin k → V) × (Fin h → V)
noncomputable def rows (k h : ℕ) (s : Finset V) : Finset (Sample V k h) := clean k s ×ˢ clean h sᶜ
noncomputable def yes {k h : ℕ} (s : I → Finset V) (a : Sample V k h) := univ.filter (fun i => a∈rows k h (s i))

theorem rows_count (k h : ℕ) (s : Finset V) : (rows k h s).card=sᶜ.card^k*s.card^h := by
  rw [rows,card_product,tuple_count,tuple_count,compl_compl]

theorem rows_intersection (k h : ℕ) (s t : Finset V) :
    (rows k h s∩rows k h t).card=(s∪t)ᶜ.card^k*(s∩t).card^h := by
  have e : rows k h s∩rows k h t=(clean k s∩clean k t) ×ˢ (clean h sᶜ∩clean h tᶜ) := by
    ext a
    simp only [rows,mem_inter,mem_product]
    tauto
  simp only [e,card_product,pair_count,compl_union,compl_compl]

theorem mixed_first (k h : ℕ) (s : I → Finset V) :
    (∑ a : Sample V k h,(yes s a).card)=∑ i : I,(s i)ᶜ.card^k*(s i).card^h := by
  simp only [yes,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←rows_count]
  simp

theorem mixed_second (k h : ℕ) (s : I → Finset V) :
    (∑ a : Sample V k h,(yes s a).card^2)=∑ i : I,∑ j : I,(s i∪s j)ᶜ.card^k*(s i∩s j).card^h := by
  let mark (a : Sample V k h) (i : I) := if a∈rows k h (s i) then 1 else (0:ℕ)
  have cnt (a : Sample V k h) : (yes s a).card=∑ i,mark a i := card_filter ..
  simp_rw [cnt,pow_two,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←rows_intersection]
  have term (a : Sample V k h) : mark a i*mark a j=(if a∈rows k h (s i)∩rows k h (s j) then 1 else 0) := by
    by_cases hi : a∈rows k h (s i) <;> by_cases hj : a∈rows k h (s j) <;> simp [mark,hi,hj]
  simp_rw [term]
  simp
  congr 1
  ext x
  simp

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.rows_count
#print axioms Green51HiddenQuotientExperiments.rows_intersection
#print axioms Green51HiddenQuotientExperiments.mixed_first
#print axioms Green51HiddenQuotientExperiments.mixed_second

import Green39MonotoneSampleSizes
import Green39SampleSizeDeviation

/-! # Comparing monotone exact-slice events to two nearby Bernoulli sample sizes -/

open Finset Real Green39SliceExtensions Green39IndependentSliceProbability Green39IndependentHitting
open Green39WeightedSubsetAverage Green39ModalSliceMass Green39MonotoneSampleSizes
open Green39ForcedBernoulliSampling Green39SampleSizeDeviation
open scoped Classical

namespace Green39ProgressionSliceSandwich

variable {X : Type*} [Fintype X]

private theorem card_event (P : ℕ → Prop) (j : ℕ) (legal : j≤Fintype.card X) :
    chance (fun A : Finset X => P A.card) j=mark (P j) := by
  let V := (univ : Finset X).powersetCard j
  have den : 0<((Fintype.card X).choose j:ℝ) := by exact_mod_cast Nat.choose_pos legal
  by_cases yes : P j
  · have eq : good (fun A : Finset X => P A.card) j=V := by
      ext A;simp only [mem_good,V,mem_powersetCard,subset_univ,true_and]
      exact and_iff_left_of_imp (fun h => h ▸ yes)
    simp [chance,eq,V,mark,yes,den.ne']
  · have eq : good (fun A : Finset X => P A.card) j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha;obtain ⟨sz,h⟩ := mem_good.mp ha;exact yes (sz ▸ h)
    simp [chance,eq,mark,yes]

private theorem range_chance (P : Finset X → Prop) {k : ℕ} (legal : k≤Fintype.card X) :
    0≤chance P k ∧ chance P k≤1 := by
  have h : (good P k).card ≤ (Fintype.card X).choose k := by
    simpa only [good,card_powersetCard,card_univ] using card_le_card (filter_subset P ((univ : Finset X).powersetCard k))
  have den : 0<((Fintype.card X).choose k:ℝ) := by exact_mod_cast Nat.choose_pos legal
  unfold chance
  exact ⟨by positivity, (div_le_one den).mpr (by exact_mod_cast h)⟩

theorem sandwich (P : Finset X → Prop) (up : ∀ A B,A⊆B → P A → P B) {k : ℕ}
    (fit : k≤Fintype.card X) {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t) :
    let R := avg s t univ (fun A => mark (P A))
    R ≤ chance P k+avg s t univ (fun A : Finset X => mark (k<A.card)) ∧
    chance P k ≤ R+avg s t univ (fun A : Finset X => mark (A.card<k)) := by
  let N := Fintype.card X
  let U := range (N+1)
  let M := mass N s t
  have legal (j) (hj : j∈U) : j≤N := Nat.le_of_lt_succ (mem_range.mp hj)
  have weights (j) : 0≤M j := by unfold M mass;positivity
  have total : ∑ j∈U,M j=1 := by
    dsimp [U,M]
    calc
      _ = (s+t)^N := by rw [add_pow];apply sum_congr rfl;intro j _;unfold mass;ring
      _ = 1 := by rw [norm,one_pow]
  have cm := range_chance P fit
  have atom (j) (hj : j∈U) := range_chance P (legal j hj)
  have card (Q : ℕ → Prop) : avg s t univ (fun A : Finset X => mark (Q A.card))=
      ∑ j∈U,M j*mark (Q j) := by
    rw [mix];apply sum_congr rfl;intro j hj;rw [card_event Q _ (legal j hj)]
  dsimp only
  rw [mix,card (fun j => k<j),card (fun j => j<k)]
  have coeff : (∑ j∈U,M j*chance P k)=chance P k := by rw [←sum_mul,total,one_mul]
  rw [←coeff]
  constructor
  · rw [←sum_add_distrib];apply sum_le_sum;intro j hj
    rw [←mul_add];apply mul_le_mul_of_nonneg_left _ (weights j)
    by_cases small : j≤k
    · simpa [mark,not_lt.mpr small] using mono P up small fit
    · have high : k<j := by omega
      simp [mark,high];linarith only [cm.1,(atom j hj).2]
  · rw [←sum_add_distrib];apply sum_le_sum;intro j hj
    rw [←mul_add];apply mul_le_mul_of_nonneg_left _ (weights j)
    by_cases large : k≤j
    · simpa [mark,not_lt.mpr large] using mono P up large (legal j hj)
    · have low : j<k := by omega
      simp [mark,low];linarith only [cm.2,(atom j hj).1]

#print axioms sandwich

end Green39ProgressionSliceSandwich

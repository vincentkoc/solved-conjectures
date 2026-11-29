import Green51MatchingRepairCount
import Green51MatchingTagAssignments

/-! # Shared coordinates vanish on at least a fifteenth of assignments -/

open Finset Green51SixBlocks
namespace Green51MatchingFrequency
variable {ι σ β : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [DecidableEq β]

theorem lift_pair_count (i j : ι) (ne : i ≠ j) (v : ι → σ → Tag) (x : ι → σ) (K : ℕ)
    (many : ∀ t, K ≤ countPairs (v i) (v j) t) :
    K ≤ (univ.filter (fun y : ι → σ => (∑ b, v b (y b))=0 ∧ ∀ b, b ≠ i → b ≠ j → x b=y b)).card := by
  classical
  let C := ((univ : Finset ι).erase i).erase j
  let c := ∑ b ∈ C, v b (x b)
  let H := univ.filter fun p : σ × σ => v i p.1 + v j p.2= -c
  let applyAt (p : σ × σ) (b : ι) := if b=i then p.1 else if b=j then p.2 else x b
  have inj : Function.Injective applyAt := by
    intro a b eq
    exact Prod.ext (by simpa [applyAt] using congrFun eq i)
      (by simpa [applyAt, ne.symm] using congrFun eq j)
  have incl : H.image applyAt ⊆ univ.filter (fun y : ι → σ => (∑ b, v b (y b))=0 ∧
      ∀ b, b ≠ i → b ≠ j → x b=y b) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    have ev := (mem_filter.mp hp).2
    have away (b : ι) (hi : b ≠ i) (hj : b ≠ j) : x b=applyAt p b := by simp [applyAt, hi, hj]
    refine mem_filter.mpr ⟨mem_univ _,?_, away⟩
    have tail : (∑ b ∈ C, v b (applyAt p b))=c := by
      apply sum_congr rfl
      intro b hb
      have hj := mem_erase.mp hb
      rw [← away b (mem_erase.mp hj.2).1 hj.1]
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ hj]
    change v i (applyAt p i) + (v j (applyAt p j)+∑ b ∈ C, v b (applyAt p b))=0
    rw [tail]
    simp only [applyAt, if_pos rfl, if_true, if_neg ne.symm,← add_assoc, ev, neg_add_cancel]
  have high := card_le_card incl
  rw [card_image_of_injective H inj] at high
  exact (many (-c)).trans high

theorem shared_frequency (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : (shared Z Q).card ≤ 15 * (Z.card - 3 * Fintype.card ι) := by
  classical
  let dead (x : ι → Assignment) := Z.filter fun z => (∑ b, localSignal Q b z (x b))=0
  have bound := average_at_two (shared Z Q) dead (Z.card - 3 * Fintype.card ι) 10935 (dead_cap Z Q sub grow) (by
    intro z hz
    obtain ⟨i, j, ne, ⟨e, he⟩, ⟨f, hf⟩⟩ := (mem_filter.mp hz).2
    refine ⟨i, j,?_⟩
    intro x
    have n := lift_pair_count i j ne (fun b => localSignal Q b z) x 10935 (paired_choices Q i j z he hf)
    apply n.trans (card_le_card ?_)
    intro y hy
    obtain ⟨_, zero, away⟩ := mem_filter.mp hy
    have zy : z ∈ dead y := mem_filter.mpr ⟨(mem_filter.mp hz).1, zero⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨zy, away⟩)
  have n : Fintype.card Assignment=405 := by norm_num [Assignment, Factor, Palette, Fintype.card_prod]
  rw [n] at bound
  omega

end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.lift_pair_count
#print axioms Green51MatchingFrequency.shared_frequency

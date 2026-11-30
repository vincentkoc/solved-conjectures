import DiophantineOriginalExtension
import DiophantinePairCountingLaw

/-! # Counting the larger third entries of genuine Diophantine triples -/

open Finset Filter
open scoped Topology
namespace DiophantineTuple.RegularDescent

open scoped Classical in
noncomputable def largerThirds (a b N : ℕ) :=
  (range N).filter (fun c => b<c ∧ IsIntegralDiophantineTuple {a,b,c})

theorem count_partition {a b N : ℕ} (ha : 0 < a) (hab : a < b)
    (hr : IsSquare (a*b+1)) (hN : b < N) :
    (largerThirds a b N).card + (seeds a b).card = (entries a b N).card := by
  classical
  have hpart : ∀ c, c ∈ largerThirds a b N ↔ c ∈ entries a b N ∧ b<c := by
    intro c
    simp only [largerThirds,entries,mem_filter,mem_range]
    by_cases hbc : b < c
    · have hiff := complete_triple ha hab hbc hr
      constructor
      · rintro ⟨hn,_,ht⟩
        obtain ⟨⟨e,k⟩,⟨he,hec,hk⟩,_⟩ := hiff.mp ht
        exact ⟨⟨hn,(orbit_iff ha hab.le hr _).mpr ⟨e,he,hec,k,hk⟩⟩,hbc⟩
      · rintro ⟨⟨hn,hc⟩,_⟩
        obtain ⟨e,he,hec,k,hk⟩ := (orbit_iff ha hab.le hr c).mp hc
        refine ⟨hn,hbc,hiff.mpr ⟨(e,k),⟨he,hec,hk⟩,?_⟩⟩
        rintro ⟨f,l⟩ ⟨hf,_,hl⟩
        have hu := orbit_unique ha hf he l k (hl.trans hk.symm)
        exact Prod.ext hu.1 hu.2
    · simp [hbc]
  have hi : largerThirds a b N ∪ seeds a b = entries a b N := by
    ext c
    simp only [mem_union,hpart,seeds,entries,mem_filter,mem_range]
    constructor
    · rintro (⟨hc,_⟩ | ⟨hc,hco⟩)
      · exact hc
      · exact ⟨by omega,hco⟩
    · intro hc
      by_cases hh : b<c
      · exact Or.inl ⟨hc,hh⟩
      · exact Or.inr ⟨by omega,hc.2⟩
  have dis : Disjoint (largerThirds a b N) (seeds a b) := by
    apply Finset.disjoint_left.mpr
    intro c hc hs
    have h1 := (hpart c).mp hc
    have h2 := mem_range.mp (mem_filter.mp (show c ∈ seeds a b from hs)).1
    omega
  rw [← hi,card_union_of_disjoint dis]

/-- The leading coefficient includes every seed, including zero.
The additive remainder is bounded for each fixed pair. -/
theorem larger_thirds_logarithmic {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hr : IsSquare (a*b+1)) :
    ∃ C : ℝ, ∀ N : ℕ, b < N →
      |((largerThirds a b N).card:ℝ) -
        ((seeds a b).card:ℝ)/Real.log (multiplier a b)*Real.log N| ≤ C := by
  obtain ⟨C,hC⟩ := count_discrepancy ha hab.le hr
  have hL := Real.log_pos (multiplier_gt_one ha (ha.trans hab))
  refine ⟨C/Real.log (multiplier a b)+(seeds a b).card,?_⟩
  intro N hN
  have hi := hC N hN
  have he := count_partition ha hab hr hN
  have hh : ((largerThirds a b N).card:ℝ)+(seeds a b).card=(entries a b N).card := by
    exact_mod_cast he
  rw [← hh] at hi
  have hdiv := div_le_div_of_nonneg_right hi hL.le
  have hdiv' : |(((largerThirds a b N).card+(seeds a b).card:ℝ)*Real.log (multiplier a b)-
        (seeds a b).card*Real.log N)/Real.log (multiplier a b)| ≤ C/Real.log (multiplier a b) := by
    simpa only [abs_div,abs_of_pos hL] using hdiv
  have hx : (↑(largerThirds a b N).card : ℝ) -
      (seeds a b).card/Real.log (multiplier a b)*Real.log N =
      (((largerThirds a b N).card+(seeds a b).card:ℝ)*Real.log (multiplier a b)-
        (seeds a b).card*Real.log N)/Real.log (multiplier a b) - (seeds a b).card := by
    field_simp
    ring
  rw [hx]
  refine (abs_sub_le _ 0 _).trans ?_
  simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ ((seeds a b).card:ℝ))] using add_le_add_left hdiv' ((seeds a b).card:ℝ)

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.count_partition
#print axioms DiophantineTuple.RegularDescent.larger_thirds_logarithmic

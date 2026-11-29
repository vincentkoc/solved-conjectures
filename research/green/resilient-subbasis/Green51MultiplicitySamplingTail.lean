import Green51LowerSamplingTail
import Green51SampledPairCounts

/-! # Lower-tail estimate for the number of ordered representations retained in a direction -/

open scoped Pointwise

open Finset Real Green35SidonRounding Green50Downsets Green51PopularLayers Green51SparseExtraction
open scoped Classical Pointwise
namespace Green51SparseReliability

noncomputable def below {n : ℕ} (A : Finset (Cube n)) (p : ℝ) (z : Cube n) (j : ℕ) : ℝ :=
  expect A (fun _ => p) (fun B => if (representatives B z).card < j then 1 else 0)

theorem rare_after_sampling {n : ℕ} (A : Finset (Cube n)) (p : ℝ) (hp : p∈Set.Icc 0 1)
    (z : Cube n) (j : ℕ) :
    below A p z j ≤ exp ((j:ℝ)-p^2*(representatives A z).card/4) := by
  classical
  by_cases nz : z=0
  · subst z
    have dis : (A:Set (Cube n)).PairwiseDisjoint (fun x => ({x}:Finset (Cube n))) := by
      intro x _ y _ ne
      simpa using ne
    have tail := low_block_mass A (fun _ => p) (fun _ _ => hp) A (fun x => {x})
      (fun x hx => singleton_subset_iff.mpr hx) dis j
    unfold below
    refine (expect_on_subsets _ _ _ _ ?_).le.trans (tail.trans ?_)
    · intro B sub
      rw [singleton_count A B sub]
      simp [representatives]
    · simp only [prod_singleton,sum_const,nsmul_eq_mul,representatives,zero_add,filter_mem_eq_inter,inter_self]
      apply Real.exp_le_exp.mpr
      have le : p^2 ≤ 2*p := by nlinarith only [mul_nonneg hp.1 (sub_nonneg.mpr hp.2),hp.1]
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0≤(A.card:ℝ) by positivity)]
  · obtain ⟨i,hi⟩ : ∃ i,z i ≠ 0 := by
      by_contra! allzero
      exact nz (funext allzero)
    have zi : z i=1 := (show ∀ a:ZMod 2,a≠0 → a=1 by decide) _ hi
    let E := edgeStarts A z i
    have tail := low_block_mass A (fun _ => p) (fun _ _ => hp) E (ends z)
      (edge_inside A z i) (edge_disjoint A z i zi) j
    unfold below
    refine (expect_mono (fun x (_:x∈A) => hp) ?_).trans (tail.trans_eq ?_)
    · intro B sub
      have eq := sampled_edge_count A B sub z i zi
      change (if (representatives B z).card < j then (1:ℝ) else 0) ≤
        (if groupCount (edgeStarts A z i) (ends z) B < j then 1 else 0)
      split_ifs <;> norm_num <;> omega
    · have mass : (∑ x∈E,∏ _y∈ends z x,p)=(E.card:ℝ)*p^2 := by
        calc _ = ∑ _x∈E,p^2 := by
                  apply sum_congr rfl
                  intro x _
                  have ne : x≠z+x := fun eq => nz (add_right_cancel
                    (show z+x=0+x by simpa only [zero_add] using eq.symm))
                  simp [ends,ne,pow_two]
             _ = _ := by simp
      rw [mass]
      have size : 2*(E.card:ℝ)=(representatives A z).card := by
        exact_mod_cast edge_size A z i zi
      rw [←size]
      congr 1
      ring

end Green51SparseReliability

#print axioms Green51SparseReliability.below
#print axioms Green51SparseReliability.rare_after_sampling

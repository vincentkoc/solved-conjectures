import Green51EightWordBound

/-! # Agreements of two binary words on eight points -/

namespace Green51TwoLayerWords
open Finset
open scoped Classical
variable {X I:Type*} [Fintype X] [Fintype I]

theorem scalar_cost (a b d:ℕ) (ha:a≤8) (hb:b≤8) (h:a≤b+d) (h':b≤a+d) :
    32≤a*b+(8-a)*(8-b)+4*d := by
  interval_cases a <;> interval_cases b <;> omega

theorem cross_count (eight:Fintype.card X=8) (f g:X → ZMod 2) :
    32 ≤ (∑ x:X,∑ y:X,if f x=g y then (1:ℕ) else 0)+
      4*(univ.filter (fun x => f x≠g x)).card := by
  classical
  let A := univ.filter (fun x => f x=0)
  let B := univ.filter (fun x => g x=0)
  let C := univ.filter (fun x => g x≠0)
  let M := univ.filter (fun x => f x≠g x)
  have count (x:X) : (∑ y:X,if f x=g y then (1:ℕ) else 0)=if f x=0 then B.card else C.card := by
    by_cases h:f x=0
    · simp [B,h,eq_comm]
    · rw [if_neg h]
      have test : ∀ a b:ZMod 2,a≠0 → (a=b ↔ b≠0) := by decide
      simp_rw [test _ _ h]
      rw [←sum_filter]
      simp [C]
  let A' := univ.filter (fun x => f x≠0)
  have aa : A.card + A'.card=8 := by simpa [A,A',eight] using card_filter_add_card_filter_not (s:=(univ:Finset X)) (fun x => f x=0)
  have bb : B.card+C.card=8 := by simpa [B,C,eight] using card_filter_add_card_filter_not (s:=(univ:Finset X)) (fun x => g x=0)
  have l : A⊆B∪M := by
    intro x h
    have e := (mem_filter.mp h).2
    by_cases t:g x=0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun eq => t (eq.symm.trans e)⟩)
  have r : B⊆A∪M := by
    intro x h
    have e := (mem_filter.mp h).2
    by_cases t:f x=0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun eq => t (eq.trans e)⟩)
  have bound := scalar_cost A.card B.card M.card (by omega) (by omega)
    ((card_le_card l).trans (card_union_le _ _)) ((card_le_card r).trans (card_union_le _ _))
  simp_rw [count]
  rw [sum_ite]
  simp only [sum_const,nsmul_eq_mul]
  change 32 ≤ A.card*B.card+A'.card*C.card+4*M.card
  rwa [show A'.card=8-A.card by omega,show C.card=8-B.card by omega]
end Green51TwoLayerWords

#print axioms Green51TwoLayerWords.scalar_cost
#print axioms Green51TwoLayerWords.cross_count

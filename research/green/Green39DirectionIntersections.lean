import Green39PrescribedGapPositions

/-!
# Ratios of directions with large intersections

For two homothetic copies of a set, a common point lets us translate their intersection
into their difference sets. Averaging over nonzero ratios counts ordered pairs exactly.
-/

open Finset
open scoped Classical Pointwise

namespace Green39DirectionIntersections

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def overlap (S : Finset K) (r : K) : ℕ := (S.filter fun x => r*x∈S).card

theorem mass (S : Finset K) (away : 0∉S) :
    ∑ r∈(univ : Finset K).erase 0, overlap S r = S.card^2 := by
  classical
  have col (x : K) (hx : x∈S) :
      (((univ : Finset K).erase 0).filter (fun r => r*x∈S)).card=S.card := by
    have xp : x≠0 := fun eq => away (eq ▸ hx)
    have eq : ((univ : Finset K).erase 0).filter (fun r => r*x∈S) = S.image (fun y => y/x) := by
      ext r
      constructor
      · intro hr
        exact mem_image.mpr ⟨r*x,(mem_filter.mp hr).2,mul_div_cancel_right₀ _ xp⟩
      · intro hr
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
        have yp : y≠0 := fun eq => away (eq ▸ hy)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨div_ne_zero yp xp,mem_univ _⟩,
          by simpa only [div_mul_cancel₀ _ xp] using hy⟩
    rw [eq,card_image_of_injective _ (fun a b h => (div_left_inj' xp).mp h)]
  calc
    _ = ∑ r∈(univ : Finset K).erase 0, ∑ x∈S, if r*x∈S then 1 else 0 := by
      apply sum_congr rfl;intro r _
      simp [overlap,Finset.sum_boole]
    _ = ∑ x∈S, ∑ r∈(univ : Finset K).erase 0, if r*x∈S then 1 else 0 := sum_comm
    _ = ∑ _x∈S,S.card := by
      apply sum_congr rfl;intro x hx
      simpa [Finset.sum_boole] using col x hx
    _ = _ := by simp [pow_two]

theorem exceptional (S : Finset K) (away : 0∉S) (L : ℕ) :
    let B := ((univ : Finset K).erase 0).filter (fun r => L≤overlap S r)
    B.card*L ≤ S.card^2 := by
  intro B
  calc
    _ = ∑ _r∈B,L := by simp
    _ ≤ ∑ r∈B,overlap S r := sum_le_sum (fun r hr => (mem_filter.mp hr).2)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => Nat.zero_le _)).trans (mass S away).le

omit [Fintype K] in
/-- Each intersection of translated windows is controlled by the ratio alone. -/
theorem translated (W : Finset K) (a b r : K) (nz : r≠0) :
    let S := (W-W).erase 0
    let U := (W.image (fun w => a+w)) ∩ (W.image (fun w => b+r*w))
    U.card ≤ 1+overlap S r := by
  intro S U
  by_cases yes : U.Nonempty
  · obtain ⟨x,hx⟩ := yes
    have halves := mem_inter.mp hx
    obtain ⟨v,hv,xv⟩ := mem_image.mp halves.1
    obtain ⟨w,hw,xw⟩ := mem_image.mp halves.2
    have bound : (U.erase x).card ≤ (S.filter fun t => r*t∈S).card := by
      apply card_le_card_of_injOn (fun y => (y-x)/r)
      · intro y hy
        obtain ⟨ne,inside⟩ := mem_erase.mp hy
        have h := mem_inter.mp inside
        obtain ⟨v',hv',yv⟩ := mem_image.mp h.1
        obtain ⟨w',hw',yw⟩ := mem_image.mp h.2
        have dy : y-x≠0 := sub_ne_zero.mpr ne
        have right : (y-x)/r=w'-w := by apply (div_eq_iff nz).mpr;rw [← yw,← xw];ring
        have left : y-x=v'-v := by rw [← yv,← xv];ring
        have rcomp : r*((y-x)/r)=y-x := by field_simp
        apply mem_filter.mpr
        constructor
        · apply mem_erase.mpr
          exact ⟨div_ne_zero dy nz,mem_sub.mpr ⟨w',hw',w,hw,right.symm⟩⟩
        · rw [rcomp]
          exact mem_erase.mpr ⟨dy, mem_sub.mpr ⟨v',hv',v,hv,left.symm⟩⟩
      · intro y _ z _ eq
        exact sub_left_inj.mp ((div_left_inj' nz).mp eq)
    have add := card_erase_add_one hx
    unfold overlap
    omega
  · rw [not_nonempty_iff_eq_empty.mp yes,card_empty];omega

#print axioms translated

#print axioms mass
#print axioms exceptional

end Green39DirectionIntersections

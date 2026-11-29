import Green53IndependentPeel

/-! # Extending a bounded-load orientation by one removed layer -/

open scoped Pointwise

namespace Green53ThinBasisPeeling
open Finset Green53SparseFrameReadings
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J]

/-- The orientation and load records concern only characters wholly supported
in the current set U. Colours increase toward removed inputs. -/
structure Schedule (S : E → Finset J) (U : Finset J) (D L : ℕ) where
  col : J → ℕ
  pivot : E → J
  small : ∀ j∈U, col j < L
  orient : ∀ e∈internalRows S U, pivot e∈S e ∧ ∀ h∈S e,h≠pivot e → col h<col (pivot e)
  load : ∀ j, ((internalRows S U).filter fun e => pivot e=j).card ≤ D

noncomputable def pivotAfter (S : E → Finset J) (Y : Finset J) (v : E → J) (e : E) : J :=
  if h : ((S e) ∩ Y).Nonempty then h.choose else v e

theorem pivot_hit (S : E → Finset J) (Y : Finset J) (v : E → J) (e : E)
    (hit : ((S e) ∩ Y).Nonempty) : pivotAfter S Y v e ∈ (S e) ∩ Y := by
  simpa only [pivotAfter,dif_pos hit] using hit.choose_spec

theorem stays_inside (S : E → Finset J) (U Y : Finset J) (e : E) (active : e∈internalRows S U)
    (miss : ¬((S e) ∩ Y).Nonempty) : e∈internalRows S (U \ Y) := by
  refine mem_filter.mpr ⟨mem_univ _,fun h hh => mem_sdiff.mpr ⟨(mem_filter.mp active).2 hh,?_⟩⟩
  exact fun hy => miss ⟨h,mem_inter.mpr ⟨hh,hy⟩⟩

noncomputable def extend_schedule (S : E → Finset J) (U Y : Finset J) (D L : ℕ)
    (old : Schedule S (U \ Y) D L)
    (local_load : ∀ j∈Y, (localEdges S U j).card ≤ D)
    (single : ∀ e∈internalRows S U, ∀ j∈Y, j∈S e → ∀ h∈Y, h∈S e → h=j) :
    Schedule S U D (L+1) where
  col j := if j∈Y then L else old.col j
  pivot := pivotAfter S Y old.pivot
  small j hu := by
    by_cases hy:j∈Y
    · simp [hy]
    · simpa [hy] using Nat.lt_succ_of_lt (old.small j (mem_sdiff.mpr ⟨hu,hy⟩))
  orient e active := by
    classical
    by_cases hit:((S e)∩Y).Nonempty
    · obtain ⟨ps,py⟩ := mem_inter.mp (pivot_hit S Y old.pivot e hit)
      refine ⟨ps,fun h hs ne => ?_⟩
      have out : h∉Y := fun hy => ne (single e active _ py ps h hy hs)
      simpa [py,out] using old.small h (mem_sdiff.mpr ⟨(mem_filter.mp active).2 hs,out⟩)
    · have rest := stays_inside S U Y e active hit
      obtain ⟨ps,low⟩ := old.orient e rest
      have out (h:J) (hs : h∈S e) : h∉Y := fun hy => hit ⟨h,mem_inter.mpr ⟨hs,hy⟩⟩
      simp only [pivotAfter,dif_neg hit]
      refine ⟨ps,fun h hs ne => ?_⟩
      simpa [out h hs,out _ ps] using low h hs ne
  load j := by
    classical
    by_cases hy:j∈Y
    · apply le_trans _ (local_load j hy)
      apply card_le_card
      intro e he
      obtain ⟨active,assign⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨active,?_⟩
      by_cases hit:((S e)∩Y).Nonempty
      · exact assign ▸ (mem_inter.mp (pivot_hit S Y old.pivot e hit)).1
      · have oldj : old.pivot e=j := by simpa [pivotAfter,hit] using assign
        exact oldj ▸ (old.orient e (stays_inside S U Y e active hit)).1
    · apply le_trans _ (old.load j)
      apply card_le_card
      intro e he
      obtain ⟨active,assign⟩ := mem_filter.mp he
      have miss : ¬((S e)∩Y).Nonempty := fun hit => hy (assign ▸ (mem_inter.mp (pivot_hit S Y old.pivot e hit)).2)
      exact mem_filter.mpr ⟨stays_inside S U Y e active miss,by simpa [pivotAfter,miss] using assign⟩
end Green53ThinBasisPeeling

#print axioms Green53ThinBasisPeeling.Schedule
#print axioms Green53ThinBasisPeeling.pivotAfter
#print axioms Green53ThinBasisPeeling.pivot_hit
#print axioms Green53ThinBasisPeeling.stays_inside
#print axioms Green53ThinBasisPeeling.extend_schedule

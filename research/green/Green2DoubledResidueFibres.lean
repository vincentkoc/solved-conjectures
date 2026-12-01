import Green2MidpointRunGaps
import FormalConjectures.GreensOpenProblems.«2»

/-! The ordered midpoint bound on a single residue class of an integer set. -/

namespace Green2DoubledResidueFibres

open Green2MidpointRunGaps

def fibre (A : Finset ℤ) {h : ℕ} (r : ZMod h) : Finset ℤ :=
  A.filter fun x => (x : ZMod h) = r

def occupied (A : Finset ℤ) (h : ℕ) : Finset (ZMod h) :=
  A.image fun x : ℤ => (x : ZMod h)

theorem starts_fibre (A : Finset ℤ) {h : ℕ} (r : ZMod h) :
    starts (fibre A r) h = fibre (starts A h) r := by
  ext x
  by_cases hr : (x : ZMod h) = r <;> simp [starts, fibre, hr]

theorem canonical_bound {A S : Finset ℤ} (hs : S ⊆ A)
    (avoid : ∀ x ∈ S, ∀ y ∈ S, x < y → x + y ∉ A) :
    S.card ≤ Green2.maxRestrictedSumAvoidingSubsetSize A := by
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, Finset.disjoint_left.mpr ?_⟩
  intro z hz
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact avoid x hx y hy hl
  · simpa [add_comm] using avoid y hy x hx hl

theorem budget (A : Finset ℤ) {h : ℕ} (hh : 0 < h) (r : ZMod h) :
    2 * (fibre A r).card ≤ (fibre A (2*r)).card +
      (fibre (starts A h) (2*r)).card +
      2 * (Green2.maxRestrictedSumAvoidingSubsetSize A *
        ((fibre (starts A h) (2*r)).card + 1)) := by
  rw [← starts_fibre]
  apply fibre_budget (by exact_mod_cast hh)
  · intro x hx y hy
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub y x h).mp
    exact (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm
  · intro x hx b hb
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (2*x) b h).mp
    push_cast
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hb).2]
  · intro S hs hsum
    apply canonical_bound (hs.trans (Finset.filter_subset _ _))
    intro x hx y hy hxy ha
    apply hsum x hx y hy hxy
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    push_cast
    rw [(Finset.mem_filter.mp (hs hx)).2, (Finset.mem_filter.mp (hs hy)).2, two_mul]

theorem nonempty_start {A : Finset ℤ} {h : ℕ} (hh : 0 < h) {r : ZMod h}
    (hr : r ∈ occupied A h) : (fibre (starts A h) r).Nonempty := by
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hr
  have hu : (fibre A r).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,he⟩⟩
  let a := (fibre A r).min' hu
  have ha : a ∈ fibre A r := (fibre A r).min'_mem hu
  rw [← starts_fibre]
  refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
  intro hp
  have hl : a ≤ a - h := (fibre A r).min'_le _ hp
  omega

theorem occupied_card (A : Finset ℤ) {h : ℕ} (hh : 0 < h) :
    (occupied A h).card ≤ (starts A h).card := by
  calc
    _ ≤ (occupied (starts A h) h).card := Finset.card_le_card (by
      intro r hr
      obtain ⟨x, hx⟩ := nonempty_start hh hr
      exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
    _ ≤ _ := Finset.card_image_le

end Green2DoubledResidueFibres

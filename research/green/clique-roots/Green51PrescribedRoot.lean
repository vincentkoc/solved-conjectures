import Green51MaximumRoot

/-! # An explicit input root for every prescribed vertical pattern -/

namespace Green51FibreGraphs
open Finset Green51FibreDefect
open scoped Pointwise Classical
variable {G W : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

def markerRow (R : Finset G) (site : G ↪ W) (w : W) : Finset G :=
  insert 0 (R.filter fun v => site v = w)

def certificate (R : Finset G) (site : G ↪ W) (f : W → G) : Finset (W × G) :=
  pack (shifted f (markerRow R site))

theorem certificate_exact (R : Finset G) (zero : 0 ∈ R) (site : G ↪ W)
    {f : W → G} (complete : Complete f) : Exact R (certificate R site f) := by
  have anchor (w : W) : 0 ∈ markerRow R site w := mem_insert_self _ _
  have safe (w : W) : markerRow R site w + markerRow R site w ⊆ R := by
    intro t ht
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp ht
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · simpa using zero
    · simpa using (mem_filter.mp hy).1
    · simpa using (mem_filter.mp hx).1
    · have eq := site.injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      simpa only [eq, ZModModule.add_self] using zero
  intro w t
  refine (lift_exact complete (markerRow R site) anchor w t).trans (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨i,hi⟩
    exact safe i hi
  · intro ht
    have mark : t ∈ markerRow R site (site t) := mem_insert_of_mem (mem_filter.mpr ⟨ht,rfl⟩)
    exact ⟨site t, by simpa using add_mem_add (anchor _) mark⟩

end Green51FibreGraphs

#print axioms Green51FibreGraphs.markerRow
#print axioms Green51FibreGraphs.certificate
#print axioms Green51FibreGraphs.certificate_exact

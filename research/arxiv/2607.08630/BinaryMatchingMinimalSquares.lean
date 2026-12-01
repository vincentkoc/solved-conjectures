import BinaryProfilePairings

/-! A nontrivial change between two perfect matchings moves at least four vertices.
At the minimum the two matchings differ by an alternating square. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset

variable {V : Type*} [Fintype V]

noncomputable def moved (f g : Pairing V) : Finset V := by
  classical exact univ.filter (fun x => f.mate x ≠ g.mate x)

@[simp] theorem mem_moved {f g : Pairing V} {x : V} :
    x ∈ moved f g ↔ f.mate x ≠ g.mate x := by classical simp [moved]

theorem mate_moved {f g : Pairing V} {x : V} (hx : x ∈ moved f g) :
    f.mate x ∈ moved f g := by
  apply mem_moved.mpr
  intro h
  have he : x = g.mate (f.mate x) := (f.back x).symm.trans h
  exact mem_moved.mp hx (((congrArg g.mate he).trans (g.back _)).symm)

theorem other_moved {f g : Pairing V} {x : V} (hx : x ∈ moved f g) :
    g.mate x ∈ moved f g :=
  mem_moved.mpr (Ne.symm (mem_moved.mp (mate_moved (f:=g) (g:=f)
    (mem_moved.mpr (Ne.symm (mem_moved.mp hx))))))

theorem square_vertices {f g : Pairing V} {x : V} (hx : x ∈ moved f g) :
    let y := f.mate x
    let u := g.mate x
    let v := g.mate y
    y ≠ x ∧ u ≠ x ∧ v ≠ x ∧ u ≠ y ∧ v ≠ y ∧ v ≠ u := by
  dsimp only
  have h : f.mate x ≠ g.mate x := mem_moved.mp hx
  refine ⟨f.free x,g.free x,?_,h.symm,g.free _,?_⟩
  · intro he
    exact h (((g.back _).symm.trans (congrArg g.mate he)))
  · exact fun he => f.free x (g.back.injective he)

open Classical in
theorem square_subset {f g : Pairing V} {x : V} (hx : x ∈ moved f g) :
    {x,f.mate x,g.mate x,g.mate (f.mate x)} ⊆ moved f g := by
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact hx
  · exact mate_moved hx
  · exact other_moved hx
  · exact other_moved (mate_moved hx)

open Classical in
theorem square_card {f g : Pairing V} {x : V} (hx : x ∈ moved f g) :
    ({x,f.mate x,g.mate x,g.mate (f.mate x)} : Finset V).card = 4 := by
  obtain ⟨yx,ux,vx,uy,vy,vu⟩ := square_vertices hx
  simp [yx.symm,ux.symm,vx.symm,uy.symm,vy.symm,vu.symm]

theorem four_le_moved {f g : Pairing V} (h : f ≠ g) : 4 ≤ (moved f g).card := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, f.mate x ≠ g.mate x := by
    by_contra! eq
    exact h (Pairing.ext (funext eq))
  have m := mem_moved.mpr hx
  simpa only [square_card m] using card_le_card (square_subset m)

open Classical in
theorem minimal_square {f g : Pairing V} (hc : (moved f g).card = 4) {x : V} (hx : x ∈ moved f g) :
    moved f g = {x,f.mate x,g.mate x,g.mate (f.mate x)} ∧
      f.mate (g.mate x) = g.mate (f.mate x) := by
  have eq := eq_of_subset_of_card_le (square_subset hx) (by rw [hc,square_card hx])
  refine ⟨eq.symm,?_⟩
  have mem := mate_moved (other_moved hx)
  rw [← eq] at mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with h|h|h|h
  · exact False.elim ((mem_moved.mp hx) ((congrArg f.mate h).symm.trans (f.back _)))
  · exact False.elim (g.free x (f.back.injective h))
  · exact False.elim (f.free _ h)
  · exact h

#print axioms Arxiv.«2607.08630».ProfileCounts.four_le_moved
#print axioms Arxiv.«2607.08630».ProfileCounts.minimal_square

end Arxiv.«2607.08630».ProfileCounts

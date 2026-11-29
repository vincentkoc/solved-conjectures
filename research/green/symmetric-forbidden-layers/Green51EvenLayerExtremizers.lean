import Green51EvenLayerCapacity

/-! # Extremal radial families at every even distance in even dimension -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset
open scoped Classical BigOperators

def extremes (n s f : ℕ) : Finset ℕ := range s ∪ (range f).image (n - ·)

theorem extremes_inside {n s f : ℕ} (fit : 2 * s ≤ n) : extremes n s f ⊆ range (n + 1) := by
  intro i h
  rcases mem_union.mp h with low|high
  · have := mem_range.mp low; exact mem_range.mpr (by omega)
  · obtain ⟨u,_,rfl⟩ := mem_image.mp high
    exact mem_range.mpr (by omega)

theorem extremes_avoid {n s f : ℕ} (fit : 2 * s ≤ n) (count : f ≤ s)
    (room : ∀ i < f, i + s ≤ n - 2 * s) : Avoids n (2 * s) (extremes n s f) := by
  intro i hi j hj poss
  have bounds := shellBounds poss
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
  · have ai := mem_range.mp a; have bj := mem_range.mp b; omega
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp b
    have r := room v (mem_range.mp hv)
    have ai := mem_range.mp a
    omega
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp a
    have r := room u (mem_range.mp hu)
    have bj := mem_range.mp b
    omega
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp a
    obtain ⟨v,hv,rfl⟩ := mem_image.mp b
    have us := mem_range.mp hu; have vs := mem_range.mp hv
    omega

theorem extremes_mass {n s f : ℕ} (fit : 2 * s ≤ n) (count : f ≤ s) :
    totalWeight (n.choose ·) (extremes n s f) = ballSum n s + ballSum n f := by
  have dis : Disjoint (range s) ((range f).image (n - ·)) := by
    apply disjoint_left.mpr
    intro i l r
    obtain ⟨v,h,eq⟩ := mem_image.mp r
    have ri := mem_range.mp l; have rv := mem_range.mp h; omega
  have inj : Set.InjOn (n - ·) (range f) := by
    intro x hx y hy eq
    have lx := mem_range.mp hx; have ly := mem_range.mp hy
    change n - x = n - y at eq
    omega
  unfold ballSum totalWeight extremes
  rw [sum_union dis,sum_image (fun _ h _ h' eq => inj h h' eq)]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact Nat.choose_symm (by have := mem_range.mp hi; omega)

theorem even_attained (m s : ℕ) (sm : s ≤ m) :
    ∃ S ⊆ range (2 * m + 1), Avoids (2 * m) (2 * s) S ∧
      totalWeight ((2 * m).choose ·) S = ballSum (2 * m) s + ballSum (2 * m) (min s (2 * m + 1 - 3 * s)) := by
  let f := min s (2 * m + 1 - 3 * s)
  have cap : f ≤ s := min_le_left ..
  exact ⟨extremes (2 * m) s f,extremes_inside (by omega),
    extremes_avoid (by omega) cap (fun i hi => by dsimp [f] at hi; omega),extremes_mass (by omega) cap⟩

theorem even_maximum (m s : ℕ) (sm : s ≤ m) :
    IsGreatest {u : ℕ | ∃ S ⊆ range (2 * m + 1), Avoids (2 * m) (2 * s) S ∧
      totalWeight ((2 * m).choose ·) S = u}
      (ballSum (2 * m) s + ballSum (2 * m) (min s (2 * m + 1 - 3 * s))) := by
  refine ⟨even_attained m s sm,?_⟩
  rintro _ ⟨S,inside,avoid,rfl⟩
  exact even_bound sm inside avoid

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.extremes
#print axioms Green51SymmetricLayers.extremes_inside
#print axioms Green51SymmetricLayers.extremes_avoid
#print axioms Green51SymmetricLayers.extremes_mass
#print axioms Green51SymmetricLayers.even_attained
#print axioms Green51SymmetricLayers.even_maximum

import Green33DenseArcMarks

/-! Progressions on which a few translates of a set explain a positive fraction of sites. -/
namespace Green33DenseProgressions
open Finset Green33IntervalBlocks Green33TranslateOverlap
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Union of all progressions containing at least two labels and having
length at most `B` times their number of distinct labels. -/
def denseRegion (S : Finset G) (d : G) (B : ℕ) : Finset G :=
  (((univ : Finset G) ×ˢ range (B*S.card+1)).filter (fun p =>
    2≤(S∩cell p.1 d p.2).card ∧ p.2≤B*(S∩cell p.1 d p.2).card)).biUnion
    (fun p => cell p.1 d p.2)

theorem arc_subset_region (S : Finset G) (z d : G) (L B : ℕ)
    (many : 2≤(S∩cell z d L).card) (dense : L≤B*(S∩cell z d L).card) :
    cell z d L⊆denseRegion S d B := by
  have bound := dense.trans (Nat.mul_le_mul_left B (card_le_card (inter_subset_left : S∩cell z d L⊆S)))
  intro y hy
  exact mem_biUnion.mpr ⟨(z,L),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (by omega)⟩,many,dense⟩,hy⟩

theorem region_bound (S : Finset G) (d : G) (B : ℕ) :
    (denseRegion S d B).card≤18*B^2*maxDifference S := by
  apply (arc_cover_bound d _ (marked S d (3*B)) (2*B) ?_).trans
  · have h := Nat.mul_le_mul_left (3*(2*B)) (marked_card S d (3*B))
    nlinarith only [h]
  · intro p hp
    obtain ⟨_,hm,hd⟩ := mem_filter.mp hp
    have h := Nat.mul_le_mul_left B (half_marked S p.1 d p.2 B hm hd)
    exact hd.trans (by simpa only [←Nat.mul_assoc,Nat.mul_comm B 2] using h)

omit [Fintype G] in
private theorem subtract_arc {x z y d : G} {L : ℕ} :
    x+y∈cell z d L ↔ y∈cell (z-x) d L := by
  simp only [mem_cell]
  constructor <;> rintro ⟨i,hi,h⟩ <;> exact ⟨i,hi,by grind⟩

/-- A progression qualifies when at most `m` selected translates cover
more sites than selected translates, and at least a `1/b` fraction of its
requested length. Both inputs and covered sites may be reused across cells. -/
def Qualifies (S : Finset G) (d z : G) (L m b : ℕ) : Prop :=
  ∃ X⊆S,X.card≤ m ∧ X.card<(cell z d L∩(X+S)).card ∧ L≤b*(cell z d L∩(X+S)).card

/-- All sites of all qualifying progressions, including sites missed by
the selected translates. -/
noncomputable def explained (S : Finset G) (d : G) (m b : ℕ) : Finset G := by
  classical
  exact (((univ : Finset G) ×ˢ range (b*Fintype.card G+1)).filter
    (fun p => Qualifies S d p.1 p.2 m b)).biUnion (fun p => cell p.1 d p.2)

theorem mem_explained {S : Finset G} {z d y : G} {L m b : ℕ}
    (h : Qualifies S d z L m b) (hy : y∈cell z d L) : y∈explained S d m b := by
  classical
  obtain ⟨X,hX,hm,hn,hL⟩ := h
  have len := hL.trans (Nat.mul_le_mul_left _ (card_le_univ _))
  exact mem_biUnion.mpr ⟨(z,L),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (by omega)⟩,
    X,hX,hm,hn,hL⟩,hy⟩

private theorem qualifies_subset {S : Finset G} {z d : G} {L m b : ℕ}
    (h : Qualifies S d z L m b) : cell z d L⊆S+denseRegion S d (b*m) := by
  classical
  obtain ⟨X,sub,budget,more,frac⟩ := h
  let row (x : G) := S∩cell (z-x) d L
  let hits := cell z d L∩(X+S)
  have rows : hits⊆X.biUnion (fun x => (row x).image (x+·)) := by
    intro y hy
    obtain ⟨ha,hab⟩ := mem_inter.mp hy
    obtain ⟨x,hx,s,hs,eq⟩ := Finset.mem_add.mp hab
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨s,mem_inter.mpr ⟨hs,subtract_arc.mp (eq ▸ ha)⟩,eq⟩⟩
  have sumrows : hits.card≤∑ x∈X,(row x).card :=
    (card_le_card rows).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))
  have ne : X.Nonempty := by
    by_contra! empty
    have zero : hits.card≤0 := sumrows.trans_eq (by rw [empty];simp)
    change X.card<hits.card at more
    omega
  obtain ⟨x,hx,hmax⟩ := exists_max_image X (fun y => (row y).card) ne
  have bound := sumrows.trans (sum_le_sum hmax)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  change X.card<hits.card at more
  have many : 2≤(row x).card := by
    by_contra! tiny
    have one := Nat.mul_le_mul_left X.card (show (row x).card≤1 by omega)
    omega
  have size : L≤(b*m)*(row x).card := by
    calc
      L ≤ b*hits.card := frac
      _ ≤ b*(X.card*(row x).card) := Nat.mul_le_mul_left _ bound
      _ ≤ (b*m)*(row x).card := by rw [←Nat.mul_assoc];gcongr
  intro y hy
  have rep : x+(y-x)=y := by abel
  exact Finset.mem_add.mpr ⟨x,sub hx,y-x,arc_subset_region S (z-x) d L (b*m) many size
    (subtract_arc.mp (by rw [rep];exact hy)),rep⟩

/-- Uniform finite obstruction, for arbitrary changing anchor sets and
possibly non-generating common difference. -/
theorem explained_bound (S : Finset G) (d : G) (m b : ℕ) :
    (explained S d m b).card≤18*(b*m)^2*S.card*maxDifference S := by
  classical
  have sub : explained S d m b⊆S+denseRegion S d (b*m) := by
    intro y hy
    obtain ⟨_,hp,hq⟩ := mem_biUnion.mp hy
    exact qualifies_subset (mem_filter.mp hp).2 hq
  calc
    _ ≤ S.card*(denseRegion S d (b*m)).card := (card_le_card sub).trans (card_add_le ..)
    _ ≤ S.card*(18*(b*m)^2*maxDifference S) := Nat.mul_le_mul_left _ (region_bound ..)
    _ = _ := by ring

#print axioms denseRegion
#print axioms arc_subset_region
#print axioms region_bound
#print axioms Qualifies
#print axioms explained
#print axioms mem_explained
#print axioms explained_bound
end Green33DenseProgressions

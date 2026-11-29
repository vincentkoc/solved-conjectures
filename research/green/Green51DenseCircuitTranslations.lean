import Green51CircuitContraction

/-! # Removing translated circuit coordinates from odd-girth estimates -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Circuit elements that a given translation sends to directions. -/
def choices (D C : Finset G) (y : G) := C.filter fun c => y + c ∈ D

omit [Module F G] in
/-- Choose one distinct circuit element per translation while avoiding a prescribed set. -/
theorem moves {D C : Finset G} (ys : List G) (P : Finset G)
    (room : ∀ y ∈ ys, P.card + ys.length ≤ (choices D C y).card) :
    ∃ U ⊆ C, Disjoint U P ∧ U.card = ys.length ∧
      ∃ V : List G, V.length = ys.length ∧ (∀ v ∈ V, v ∈ D) ∧ ys.sum + (∑ u ∈ U, u) = V.sum := by
  classical
  induction ys generalizing P with
  | nil => exact ⟨∅, empty_subset _, by simp, by simp, [], by simp, by simp, by simp⟩
  | cons y ys ih =>
    have card := room y (by simp)
    have missing : ¬choices D C y ⊆ P := by
      intro a
      have le := card_le_card a
      simp only [List.length_cons] at card
      omega
    obtain ⟨c, good, cp⟩ := not_subset.mp missing
    obtain ⟨cc, cd⟩ := mem_filter.mp good
    have rest (z : G) (hz : z ∈ ys) : (insert c P).card + ys.length ≤ (choices D C z).card := by
      have r := room z (List.mem_cons_of_mem _ hz)
      rw [card_insert_of_notMem cp]; simp only [List.length_cons] at r; omega
    obtain ⟨U, uc, dis, sz, V, vs, vd, eq⟩ := ih (insert c P) rest
    have absent : c ∉ U := fun h => disjoint_left.mp dis h (mem_insert_self _ _)
    refine ⟨insert c U, insert_subset cc uc, ?_, ?_, (y + c)::V, by simp [vs], ?_, ?_⟩
    · apply disjoint_left.mpr
      intro z hz p
      exact (mem_insert.mp hz).elim (fun eq => cp (eq ▸ p)) (fun u => disjoint_left.mp dis u (mem_insert_of_mem p))
    · rw [card_insert_of_notMem absent, sz, List.length_cons]
    · intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e ▸ cd) (fun m => vd z m)
    · simp only [List.sum_cons, sum_insert absent, ←eq]
      abel

/-- A presentation can ignore dense translations when bounding the size of its circuit part. -/
theorem dense_contraction {D C S : Finset G} (m : ShortestOddCircuit D C) (sc : S ⊆ C)
    (ys xs : List G) (inside : ∀ z ∈ xs, z ∈ D) (par : S.card % 2 = xs.length % 2)
    (eq : (∑ s ∈ S, s) = ys.sum + xs.sum)
    (dense : ∀ y ∈ ys, 3 * ys.length + xs.length ≤ (choices D C y).card) : S.card ≤ xs.length := by
  classical
  have bound {U : Finset G} (uc : U ⊆ C) (sz : U.card = ys.length) {V : List G} (vs : V.length = ys.length)
      (vd : ∀ v ∈ V, v ∈ D) (move : ys.sum + (∑ u ∈ U, u) = V.sum) : (S∆U).card ≤ ys.length + xs.length := by
    have ssub : S∆U ⊆ C := fun z hz => (mem_symmDiff.mp hz).elim (fun a => sc a.1) (fun a => uc a.1)
    have wt := (card_symmDiff_parts S U).2
    have eligible (z : G) (hz : z ∈ V++xs) : z ∈ D := (List.mem_append.mp hz).elim (vd z) (inside z)
    have sums := Green51FourSpace.subset_sum_add id S U
    simp only [id_eq] at sums
    have matchSum : (∑ s ∈ S∆U, s) = (V++xs).sum := by
      rw [sums, List.sum_append, ←move, eq]; abel
    have same : (S∆U).card % 2 = (V++xs).length % 2 := by rw [List.length_append, vs]; omega
    simpa only [List.length_append, vs] using contraction m ssub (V++xs) eligible same matchSum
  have initial (y) (hy : y ∈ ys) : (∅ : Finset G).card + ys.length ≤ (choices D C y).card := by
    have := dense y hy; simp; omega
  obtain ⟨U, uc, _, sz, V, vs, vd, move⟩ := moves ys ∅ initial
  have h := bound uc sz vs vd move
  have wt := (card_symmDiff_parts S U).2
  have common : (S∩U).card ≤ U.card := card_le_card inter_subset_right
  have enough (y) (hy : y ∈ ys) : S.card + ys.length ≤ (choices D C y).card := by have := dense y hy; omega
  obtain ⟨T, tc, dis, tz, W, ws, wd, move2⟩ := moves ys S enough
  have h2 := bound tc tz ws wd move2
  have w2 := (card_symmDiff_parts S T).2
  have emp : S∩T = ∅ := Finset.disjoint_iff_inter_eq_empty.mp dis.symm
  rw [emp, card_empty, mul_zero, add_zero] at w2
  omega

end Green51CircuitContraction
#print axioms Green51CircuitContraction.moves
#print axioms Green51CircuitContraction.dense_contraction
#print axioms Green51CircuitContraction.choices

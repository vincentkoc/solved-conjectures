import Erdos478WeightedMatchKeys

/-! # A rational-key fibre of unaligned factorial pairs has size at most three -/
namespace Erdos478.WeightedOverlaps
open Finset AnchorQuotients RisingOverlaps RisingOverlaps.RationalWindow
open scoped Classical
variable {p ℓ v : ℕ} [Fact p.Prime] {a b : Anchor ℓ v p} {c e : ZMod p}
variable {ι : Type*} {D : Finset ι} {i j : ι → ℕ} {L h M k : ℕ}

omit [Fact p.Prime] in
/-- The modular values of different entries may coincide. Only the source indices must be
distinct. Equality of rational keys recovers injectivity on the target indices. -/
theorem coherent_slots (inject : Set.InjOn i D)
    (left : ∀ x∈D,L ≤ i x ∧ i x≤h) (right : ∀ x∈D,M ≤ j x ∧ j x≤k)
    (matchVal : ∀ x∈D,valAt a c (i x)=valAt b e (j x))
    (key : ∀ x∈D,∀ y∈D,matchKey a b (i x) (j x)=matchKey a b (i y) (j y))
    (apart : ∀ x∈D,a≠b ∨ i x≠j x) {n : ℕ} (enough : n≤D.card) :
    ∃ T : Matches a b c e L h M k n,T.Coherent ∧ ∀ t,a≠b ∨ T.left t≠T.right t := by
  let S := D.image i
  have size : n≤S.card := (card_image_of_injOn inject).symm ▸ enough
  let pick (t : Fin n) := S.orderEmbOfFin rfl (t.castLE size)
  have mono : StrictMono pick := fun x y xy => (S.orderEmbOfFin rfl).strictMono (by exact xy : x.castLE size<y.castLE size)
  have rep (t : Fin n) : ∃ x∈D,i x=pick t := mem_image.mp (S.orderEmbOfFin_mem rfl (t.castLE size))
  choose r inside eq using rep
  have inj (s t : Fin n) (same : j (r s)=j (r t)) : s=t := by
    have sameKey := key _ (inside s) _ (inside t)
    rw [same] at sameKey
    exact mono.injective ((eq s).symm.trans ((left_of_equal_right a b sameKey).trans (eq t)))
  let T : Matches a b c e L h M k n := ⟨pick,fun t => j (r t),mono,(fun {_ _} h => inj _ _ h),fun t => eq t ▸ left _ (inside t),
    fun t => right _ (inside t),fun t => eq t ▸ matchVal _ (inside t)⟩
  refine ⟨T,?_,?_⟩
  · intro x y
    change Agree a b (pick x) (pick y) (j (r x)) (j (r y))
    rw [←eq x,←eq y]
    exact (key_iff ..).mp (key _ (inside x) _ (inside y))
  · intro x
    change a≠b ∨ pick x≠j (r x)
    rw [←eq x]
    exact apart _ (inside x)

theorem cap_at_key (inject : Set.InjOn i D)
    (left : ∀ x∈D,L ≤ i x ∧ i x≤h) (right : ∀ x∈D,M ≤ j x ∧ j x≤k)
    (matchVal : ∀ x∈D,valAt a c (i x)=valAt b e (j x))
    (key : ∀ x∈D,∀ y∈D,matchKey a b (i x) (j x)=matchKey a b (i y) (j y))
    (apart : ∀ x∈D,a≠b ∨ i x≠j x) :
    D.card≤3 ∧ (Shared a b ∨ 0<L ∨ 0<M → D.card≤2) ∧ (¬Shared a b → 0<L → 0<M → D.card≤1) := by
  have get := fun {n} (hn : n≤D.card) => coherent_slots inject left right matchVal key apart hn
  have bound (sup : Shared a b) : D.card≤2 := by
    by_contra! many
    obtain ⟨T,ok,off⟩ := get (by omega : 3≤D.card)
    have grow := T.right_increases ok sup
    have lo : (0:Fin 3)<1 := by decide
    have hi : (1:Fin 3)<2 := by decide
    have aligned := increasing_triple (T.increasing lo) (T.increasing hi) (grow lo) (grow hi) (ok 0 1) (ok 0 2)
    exact (off 0).elim (fun h => h aligned.1) (fun h => h aligned.2)
  refine ⟨?_,?_,?_⟩
  · by_cases sup : Shared a b
    · exact (bound sup).trans (by decide)
    · by_contra! many
      obtain ⟨T,ok,_⟩ := get (by omega : 4≤D.card)
      exact T.no_four_disjoint ok sup
  · intro trim
    by_cases sup : Shared a b
    · exact bound sup
    · by_contra! many
      obtain ⟨T,ok,_⟩ := get (by omega : 3≤D.card)
      exact T.no_three_one_tail ok sup (trim.resolve_left sup)
  · intro sup l r
    by_contra! many
    obtain ⟨T,ok,_⟩ := get (by omega : 2≤D.card)
    exact T.no_two_both_tails ok sup l r

#print axioms coherent_slots
#print axioms cap_at_key
end Erdos478.WeightedOverlaps

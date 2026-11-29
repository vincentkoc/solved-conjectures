import Green33ExactTileBudgets

/-! Count unordered pairs that miss all endpoints in a menu of directions. -/
namespace Green33ExactInterval
open Finset
open scoped Pointwise

/-- An exact sum-count sandwich for a marked subset, with each unordered
pair, including a diagonal pair, counted once. -/
theorem marked_sum_bounds {G : Type*} [AddCommGroup G] [DecidableEq G] (S T : Finset G) (sub : T⊆S) :
    (S+S).card≤(T+S).card+((S\T).card+1).choose 2 ∧
      (T+S).card+((S\T).card+1).choose 2≤(S.card+1).choose 2 := by
  classical
  let R := S\T
  let f : Sym2 G→G := Sym2.lift ⟨(·+·),add_comm⟩
  have low : S+S⊆(T+S)∪R.sym2.image f := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    by_cases xt : x∈T
    · exact mem_union_left _ (add_mem_add xt hy)
    by_cases yt : y∈T
    · exact mem_union_left _ (by simpa [add_comm] using add_mem_add yt hx)
    exact mem_union_right _ (mem_image.mpr ⟨Sym2.mk x y,mk_mem_sym2_iff.mpr
      ⟨mem_sdiff.mpr ⟨hx,xt⟩,mem_sdiff.mpr ⟨hy,yt⟩⟩,rfl⟩)
  have high : T+S⊆(S.sym2\R.sym2).image f := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    apply mem_image.mpr
    refine ⟨Sym2.mk x y,mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨sub hx,hy⟩,?_⟩,rfl⟩
    exact fun bad => (mem_sdiff.mp (mk_mem_sym2_iff.mp bad).1).2 hx
  have inc : R.sym2⊆S.sym2 := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mk_mem_sym2_iff.mp h
    exact mk_mem_sym2_iff.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩
  have count := (card_le_card high).trans card_image_le
  rw [card_sdiff_of_subset inc,card_sym2,card_sym2] at count
  have sizes := card_le_card inc
  rw [card_sym2,card_sym2] at sizes
  have lower := (card_le_card low).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [card_sym2] at lower
  exact ⟨lower,by change (T+S).card+(R.card+1).choose 2≤_;omega⟩

variable {N : ℕ} [NeZero N]

/-- Labels missed by the endpoints in every designated direction. -/
def unmarked (S : Finset (ZMod N)) (D : Finset (ZMod N)ˣ) :=
  S\D.biUnion fun d => stepEndpoints S (d:ZMod N)

theorem unmarked_budget (S : Finset (ZMod N)) (D : Finset (ZMod N)ˣ)
    (large : 2≤N) (sparse : 3*(S.card+1)^2≤8*N+4) :
    let W := (progressionOutputs S D).card+((unmarked S D).card+1).choose 2
    (S+S).card≤W ∧ W≤(S.card+1).choose 2 := by
  let T := D.biUnion fun d => stepEndpoints S (d:ZMod N)
  have inc : T⊆S := by
    intro x hx
    obtain ⟨d,hd,hit⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hit with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ha).2
  have eq : progressionOutputs S D=T+S := progression_outputs_eq S D large sparse
  simpa only [eq,unmarked,T] using marked_sum_bounds S T inc

#print axioms marked_sum_bounds
#print axioms unmarked
#print axioms unmarked_budget
end Green33ExactInterval

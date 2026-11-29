import Green51FlatDeletionMatching
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # The binomial moments of the surviving flat points -/

open Finset Green51TenDimensions
open scoped Classical Pointwise
namespace Green51FlatDeletions
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

noncomputable def kept (C : Finset G) (W : Submodule F G) (t : G) :=
  univ.filter fun w : W => t+w.val∈C+C

theorem marked_sample {A : Finset G} (free : ¬FlatAt A 0) (W : Submodule F G) (t : G)
    (inside : t +ᵥ (W : Set G) ⊆ ↑(A+A)) (high : 3≤Module.finrank F W) (U : Finset W) (h : ℕ) :
    ((A.powersetCard h).filter fun R => U⊆kept (A\R) W t).card=(A.card-2*U.card).choose h := by
  classical
  obtain ⟨e,ea,_,hit⟩ := matching free W t inside high
  let B := (U ×ˢ (univ : Finset Bool)).map e
  have ba : B⊆A := by rintro z hz;obtain ⟨i,_,rfl⟩ := mem_map.mp hz;exact ea i
  have sz : B.card=2*U.card := by simp [B,mul_comm]
  have eq : ((A.powersetCard h).filter fun R => U⊆kept (A\R) W t) = (A\B).powersetCard h := by
    ext R
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨ra,rs⟩,safe⟩
      refine ⟨fun z hz => mem_sdiff.mpr ⟨ra hz,?_⟩,rs⟩
      intro bz
      obtain ⟨⟨w,i⟩,wi,rfl⟩ := mem_map.mp bz
      have h := (hit (A\R) sdiff_subset w).mp ((mem_filter.mp (safe (mem_product.mp wi).1)).2)
      cases i
      · exact (mem_sdiff.mp h.1).2 hz
      · exact (mem_sdiff.mp h.2).2 hz
    · rintro ⟨ra,rs⟩
      refine ⟨⟨ra.trans sdiff_subset,rs⟩,?_⟩
      intro w hw
      have keep (b : Bool) : e (w,b)∈A\R := by
        refine mem_sdiff.mpr ⟨ea _,fun rz => (mem_sdiff.mp (ra rz)).2 ?_⟩
        exact mem_map.mpr ⟨(w,b),mem_product.mpr ⟨hw,mem_univ _⟩,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,(hit _ sdiff_subset w).mpr ⟨keep false,keep true⟩⟩
  rw [eq,card_powersetCard,card_sdiff_of_subset ba,sz]

/-- All binomial moments of the number of surviving points on one represented flat. -/
theorem surviving_moments {A : Finset G} (free : ¬FlatAt A 0) (W : Submodule F G) (t : G)
    (inside : t +ᵥ (W : Set G) ⊆ ↑(A+A)) (high : 3≤Module.finrank F W) (h j : ℕ) :
    (∑R∈A.powersetCard h,(kept (A\R) W t).card.choose j) =
      (2^Module.finrank F W).choose j*(A.card-2*j).choose h := by
  classical
  let all := (univ : Finset W).powersetCard j
  let rel (R : Finset G) (U : Finset W) := U⊆kept (A\R) W t
  have row (R : Finset G) : all.bipartiteAbove rel R=(kept (A\R) W t).powersetCard j := by
    ext U
    simp [all,rel,mem_powersetCard,and_comm]
  have col (U : Finset W) (hu : U∈all) :
      ((A.powersetCard h).bipartiteBelow rel U).card=(A.card-2*j).choose h := by
    have sz := (mem_powersetCard.mp hu).2
    change ((A.powersetCard h).filter fun R => U⊆kept (A\R) W t).card=_
    simpa only [sz] using marked_sample free W t inside high U h
  calc
    _ = ∑R∈A.powersetCard h,(all.bipartiteAbove rel R).card := by simp only [row,card_powersetCard]
    _ = ∑U∈all,((A.powersetCard h).bipartiteBelow rel U).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ = _ := by
      rw [sum_congr rfl col,sum_const,smul_eq_mul]
      simp only [all,card_powersetCard,card_univ]
      rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]

end Green51FlatDeletions
#print axioms Green51FlatDeletions.marked_sample
#print axioms Green51FlatDeletions.surviving_moments

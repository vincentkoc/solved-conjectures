import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples
import Mathlib.Data.Finset.Sort

/-! # Realizing ordered finite configurations in the canonical extremal function -/

namespace Arxiv.«1609.08688».TypeClasses

private theorem attainable_bdd (n : ℕ) :
    BddAbove {List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n)
      (_ : IsIncreasing₂ s)} := by
  refine ⟨(n+2)^2, ?_⟩
  rintro _ ⟨s,hs,hp,rfl⟩
  by_contra! h
  have upper (a) (ha : a ∈ s) : Set.range a ⊆ Set.Icc 1 (n+2) := by
    intro v hv
    obtain ⟨hl,hu⟩ := hs a ha hv
    exact ⟨hl,by omega⟩
  obtain ⟨i,j,hij,h0,h1⟩ := exists_pair_of_mem_Icc (by omega : 2≤n+2) upper h
  rcases lt_or_gt_of_ne hij with hi | hj
  · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.ge h1.ge)
      (List.pairwise_iff_get.1 hp i j hi)
  · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.le h1.le)
      (List.pairwise_iff_get.1 hp j i hj)

theorem original_mono : Monotone maximalLength := by
  intro m n hmn
  apply csSup_le_csSup' (attainable_bdd n)
  rintro _ ⟨s,hs,hp,rfl⟩
  refine ⟨s,?_,hp,rfl⟩
  intro a ha v hv
  obtain ⟨lo,hi⟩ := hs a ha hv
  exact ⟨lo,hi.trans hmn⟩

/-- The size of any ordered finite configuration with coordinates in `Fin n`
is bounded by the literal supremum on lists in the upstream problem. -/
theorem card_le_original {A : Type*} [Fintype A] [LinearOrder A] {n : ℕ}
    (x : A → Fin 3 → Fin n) (hx : ∀ a b, a < b → lt₂ (x a) (x b)) :
    Fintype.card A ≤ maximalLength n := by
  let e := Fintype.orderIsoFinOfCardEq A rfl
  let s := List.ofFn (fun i : Fin (Fintype.card A) => fun j => (x (e i) j).val+1)
  have hs : s.length = Fintype.card A := List.length_ofFn
  apply le_csSup (attainable_bdd n)
  refine ⟨s,?_,?_,hs⟩
  · intro a ha v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := hv
    have h := (x (e i) j).isLt
    change 1 ≤ (x (e i) j).val + 1 ∧ (x (e i) j).val + 1 ≤ n
    omega
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have ih : i < Fintype.card A := by simpa [s] using hi
    have jh : j < Fintype.card A := by simpa [s] using hj
    obtain ⟨a,b,hab,ha,hb⟩ := hx _ _ (e.strictMono (show (⟨i,ih⟩ : Fin _) < ⟨j,jh⟩ from hij))
    simp only [s,List.getElem_ofFn]
    exact ⟨a,b,hab,Nat.succ_lt_succ ha,Nat.succ_lt_succ hb⟩

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.original_mono
#print axioms Arxiv.«1609.08688».TypeClasses.card_le_original

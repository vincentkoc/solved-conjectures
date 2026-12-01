import Green51TwoSheetObstruction
import Green51TaggedDerivativeSlices
import Green51CubicTraceCover

/-! # The number of binary sumsets required by a punctured subspace -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical Pointwise

namespace Green51PunctureUnions

def possible (m k : ℕ) := ∃ B : Fin k → Finset (Cube m×Cube m),covers B

private theorem reindex {X Y I J : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [DecidableEq X] [DecidableEq Y]
    {B : J → Finset (X×Y)} (hb : covers B) (e : I ≃ J) : covers (fun i => B (e i)) := by
  intro x v
  constructor
  · rintro ⟨i,mem⟩;exact (hb x v).mp ⟨e i,mem⟩
  · intro h;obtain ⟨j,mem⟩ := (hb x v).mpr h
    exact ⟨e.symm j,by simpa using mem⟩

theorem possible_mono {m k l : ℕ} (le : k ≤ l) (start : possible m k) : possible m l := by
  classical
  obtain ⟨B,ok⟩ := start
  let A (i : Fin l) := if h : i.val < k then B ⟨i.val,h⟩ else ∅
  refine ⟨A,?_⟩
  intro x v
  constructor
  · rintro ⟨i,mem⟩
    by_cases h : i.val < k
    · exact (ok x v).mp ⟨⟨i.val,h⟩,by simpa [A,h] using mem⟩
    · simp [A,h] at mem
  · intro h;obtain ⟨i,mem⟩ := (ok x v).mpr h
    exact ⟨⟨i.val,lt_of_lt_of_le i.isLt le⟩,by simpa [A,i.isLt] using mem⟩

theorem even_three (m : ℕ) (hm : 2 ≤ m) (ev : Even m) : possible m 3 := by
  classical
  let K := GaloisField 2 m
  letI : Fintype K := Fintype.ofFinite _
  have dm : Module.finrank F K=m := GaloisField.finrank 2 (by omega)
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),dm];simp [F]
  have big : 4 ≤ Fintype.card K := by rw [card];exact Nat.pow_le_pow_right (show 0 < 2 by decide) hm
  obtain ⟨b,hb⟩ := exists_mem_notMem_of_card_lt_card (s := ({0,1} : Finset K)) (t := univ) (by
    have h := card_insert_le 0 ({1}: Finset K);simp only [card_singleton,card_univ] at h ⊢;omega)
  have nb : b ≠ 0 := fun h => hb.2 (by simp [h])
  have no : b ≠ 1 := fun h => hb.2 (by simp [h])
  have bc : 1+b ≠ 0 := fun h => no (add_left_cancel (h.trans (CharTwo.add_self_eq_zero 1).symm))
  have tr : Algebra.trace F K 1=0 := by
    have s := Algebra.trace_algebraMap (R := F) (S := K) (1:F)
    rw [map_one,dm] at s
    obtain ⟨j,eq⟩ := ev
    rw [s,eq,add_nsmul,CharTwo.add_self_eq_zero]
  let e : Cube m ≃ₗ[F] K := LinearEquiv.ofFinrankEq (R := F) _ _ (by
    change Module.finrank F (Cube m) = Module.finrank F K
    simp [Cube,dm])
  let g (i : Fin 3) (x : Cube m) := e.symm ((e x)^3/(![1,b,1+b] i))
  have all : hits g := by
    intro h nh v
    have nz : e h ≠ 0 := fun eq => nh (e.map_eq_zero_iff.mp eq)
    obtain ⟨i,x,ok⟩ := three_field_sheets b nb bc tr (e h) nz (e v)
    refine ⟨i,e.symm x,?_⟩
    apply e.injective
    simpa [g] using ok
  exact ⟨_,graph_hits _ all⟩

theorem all_bounds (m : ℕ) (large : 2 ≤ m) :
    possible m 4 ∧ (∀ k,possible m k → 3 ≤ k) ∧ (Even m → ∀ k,possible m k ↔ 3 ≤ k) := by
  obtain ⟨B,ok⟩ := four_roots m large
  have four : possible m 4 := ⟨_,reindex ok (Fintype.equivFinOfCardEq
    (show Fintype.card TwoLabels=4 by simp [TwoLabels])).symm⟩
  have lo (k : ℕ) (yes : possible m k) : 3 ≤ k := by
    by_contra! lt
    obtain ⟨A,hA⟩ := possible_mono (show k ≤ 2 by omega) yes
    exact two_impossible m large ⟨_,reindex hA (Fintype.equivFinOfCardEq (show Fintype.card F=2 by simp [F]))⟩
  exact ⟨four,lo,fun ev k => ⟨lo k,fun room => possible_mono room (even_three m large ev)⟩⟩

end Green51PunctureUnions

#print axioms Green51PunctureUnions.possible_mono
#print axioms Green51PunctureUnions.even_three
#print axioms Green51PunctureUnions.all_bounds

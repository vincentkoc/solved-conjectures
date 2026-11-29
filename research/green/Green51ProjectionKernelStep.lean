import Mathlib

/-! # Successive projections of finite binary families

The averaging step is Lemma 2.1 of Alon–Dietzfelbinger–Miltersen–Petrank–Tardos,
*Linear Hash Functions*. We apply it to uncovered cosets of a growing kernel.
-/

open Finset Module
open scoped Classical Pointwise
namespace Green51QuotientCover
local notation "F" => ZMod 2

/-- Some translate of a finite family meets it in at most the average number of points. -/
theorem sparse_shift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (C : Finset G) :
    ∃ x : G, Fintype.card G * (C.filter (fun z => z+x ∈ C)).card ≤ C.card^2 := by
  classical
  let k (x : G) := (C.filter (fun z => z+x ∈ C)).card
  have row (z : G) : (∑ x : G, if z+x ∈ C then 1 else 0) = C.card := by
    calc
      _ = ∑ y : G, if y ∈ C then 1 else 0 := Equiv.sum_comp (Equiv.addLeft z) (fun y => if y ∈ C then (1:ℕ) else 0)
      _ = _ := by simp
  have total : (∑ x, k x) = C.card^2 := by
    unfold k
    simp_rw [card_filter]
    rw [sum_comm]
    simp [row,pow_two]
  obtain ⟨x, _, least⟩ := exists_min_image univ k ⟨0,mem_univ _⟩
  have le := sum_le_sum (s:=univ) (fun y hy => least y hy)
  refine ⟨x,?_⟩
  simpa [total, k] using le

variable {n : ℕ}
abbrev Cube (n : ℕ) := Fin n → F

noncomputable def holes (D : Finset (Cube n)) (W : Submodule F (Cube n)) : Finset (Cube n) :=
  univ.filter fun y => ∀ z ∈ D, y-z ∉ W

@[simp] theorem mem_holes {D : Finset (Cube n)} {W : Submodule F (Cube n)} {y : Cube n} :
    y ∈ holes D W ↔ ∀ z ∈ D, y-z ∉ W := by simp [holes]

theorem extend_one (W : Submodule F (Cube n)) (space : finrank F W < n) (x : Cube n) :
    ∃ V : Submodule F (Cube n), W ≤ V ∧ x ∈ V ∧ finrank F V = finrank F W + 1 := by
  have ext (y : Cube n) (hy : y ∉ W) : ∃ V : Submodule F (Cube n),
      W ≤ V ∧ y ∈ V ∧ finrank F V = finrank F W + 1 := by
    refine ⟨W ⊔ Submodule.span F {y}, le_sup_left, ?_, Submodule.finrank_sup_span_singleton hy⟩
    exact (show Submodule.span F {y} ≤ W ⊔ Submodule.span F {y} from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton y))
  by_cases hit : x ∈ W
  · obtain ⟨y,hy⟩ := W.exists_of_finrank_lt (by simpa [Cube] using space)
    obtain ⟨V,sub,_,rank⟩ := ext y (by simpa using hy 1 one_ne_zero)
    exact ⟨V,sub,sub hit,rank⟩
  · exact ext x hit

private theorem holes_refine {D : Finset (Cube n)} {W V : Submodule F (Cube n)}
    {x : Cube n} (sub : W ≤ V) (xv : x ∈ V) :
    holes D V ⊆ (holes D W).filter (fun z => z+x ∈ holes D W) := by
  intro y hy
  have h := mem_holes.mp hy
  apply mem_filter.mpr
  constructor
  · exact mem_holes.mpr fun z hz non => h z hz (sub non)
  · apply mem_holes.mpr
    intro z hz non
    apply h z hz
    have inside := V.sub_mem (sub non) xv
    rwa [show y+x-z-x=y-z by abel] at inside

theorem extend_holes (D : Finset (Cube n)) (W : Submodule F (Cube n)) (space : finrank F W < n) :
    ∃ V : Submodule F (Cube n), W ≤ V ∧ finrank F V = finrank F W + 1 ∧
      2^n * (holes D V).card ≤ (holes D W).card^2 := by
  obtain ⟨x, good⟩ := sparse_shift (G:=Cube n) (holes D W)
  obtain ⟨V,sub,xv,rank⟩ := extend_one W space x
  have inc := holes_refine (D:=D) (W:=W) (V:=V) (x:=x) sub xv
  refine ⟨V,sub,rank,?_⟩
  have size : Fintype.card (Cube n) = 2^n := by simp [Cube,Fintype.card_pi]
  rw [size] at good
  calc
    2^n * (holes D V).card ≤ 2^n * ((holes D W).filter (fun z => z+x ∈ holes D W)).card :=
      Nat.mul_le_mul_left _ (card_le_card inc)
    _ ≤ _ := good

end Green51QuotientCover
#print axioms Green51QuotientCover.Cube
#print axioms Green51QuotientCover.sparse_shift
#print axioms Green51QuotientCover.holes
#print axioms Green51QuotientCover.mem_holes
#print axioms Green51QuotientCover.extend_one
#print axioms Green51QuotientCover.extend_holes

import Green51SparseGraphPacking
import Green51SparseSampleInclusion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! # Sampling disjoint patterns without replacing labels -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical
variable {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V]

noncomputable def packings (C : Finset (Finset V)) (j : ℕ) :=
  (C.powersetCard j).filter separated

noncomputable def packing_hits (e : V ≃ X × Y) (C : Finset (Finset V)) (j : ℕ) :=
  (packings C j).biUnion fun P => containing e (P.biUnion id)

theorem pack_probability (e : V ≃ X × Y) (C : Finset (Finset V)) (j r : ℕ)
    (size : ∀ w ∈ C, w.card = r) :
    (packing_hits e C j).card * Fintype.card Y ^ (j*r) ≤
      C.card.choose j * Fintype.card Y ^ Fintype.card X := by
  classical
  have sizeP (P) (hP : P ∈ packings C j) : (P.biUnion id).card = j*r := by
    obtain ⟨h,sep⟩ := mem_filter.mp hP
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    rw [card_biUnion (show (P : Set (Finset V)).PairwiseDisjoint id from
      fun _ hx _ hy hne => sep _ hx _ hy hne)]
    calc
      _ = ∑ _ ∈ P, r := sum_congr rfl fun w hw => size _ (sub hw)
      _ = _ := by simp [sz]
  have bound := @card_biUnion_le _ _ _ (packings C j) (fun P => containing e (P.biUnion id))
  calc
    _ ≤ (∑ P ∈ packings C j, (containing e (P.biUnion id)).card) * Fintype.card Y ^ (j*r) :=
      Nat.mul_le_mul_right _ bound
    _ = ∑ P ∈ packings C j, (containing e (P.biUnion id)).card * Fintype.card Y ^ (j*r) := sum_mul ..
    _ ≤ ∑ _ ∈ packings C j, Fintype.card Y ^ Fintype.card X := by
      apply sum_le_sum
      intro P hP
      rw [← sizeP P hP]
      exact forced_bound e _
    _ = (packings C j).card * Fintype.card Y ^ Fintype.card X := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_powersetCard ..).le)

theorem packing_mem {e : V ≃ X × Y} {C P : Finset (Finset V)} {j : ℕ} {f : X → Y}
    (sub : P ⊆ C) (sep : separated P) (big : j ≤ P.card) (cover : ∀ w ∈ P, w ⊆ sample e f) :
    f ∈ packing_hits e C j := by
  classical
  obtain ⟨T,hT,sz⟩ := exists_subset_card_eq big
  refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hT.trans sub,sz⟩,?_⟩,?_⟩
  · exact fun x hx y hy => sep x (hT hx) y (hT hy)
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro x hx
    obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hx
    exact cover _ (hT hw) hx

theorem choose_linear (a t n : ℕ) (h : n ≤ a*t) : n.choose t ≤ (3*a)^t := by
  have u := Nat.choose_le_pow_div (α:=ℝ) t n
  have v := Real.pow_div_factorial_le_exp (t:ℝ) (show 0 ≤ (t:ℝ) by positivity) t
  have ex : Real.exp (t:ℝ) ≤ (3:ℝ)^t := by
    simpa using (show Real.exp (t * (1:ℝ)) ≤ (3:ℝ)^t by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _)
  have h' : (n:ℝ) ≤ (a:ℝ)*t := by exact_mod_cast h
  have key : (n.choose t : ℝ) ≤ ((3:ℝ)*a)^t := calc
    _ ≤ (n:ℝ)^t / t.factorial := u
    _ ≤ ((a:ℝ)*t)^t / t.factorial := by gcongr
    _ = (a:ℝ)^t * ((t:ℝ)^t / t.factorial) := by rw [mul_pow]; ring
    _ ≤ (a:ℝ)^t * 3^t := mul_le_mul_of_nonneg_left (v.trans ex) (by positivity)
    _ = _ := by rw [mul_pow,mul_comm]
  exact_mod_cast key

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.packings
#print axioms Green51SparseFlatMatchings.packing_hits
#print axioms Green51SparseFlatMatchings.pack_probability
#print axioms Green51SparseFlatMatchings.packing_mem
#print axioms Green51SparseFlatMatchings.choose_linear

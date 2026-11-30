import Green51UniformSliceSpectrum
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # A uniform sample contains a typical smaller uniform sample -/

open scoped Pointwise

open Finset Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51HereditaryEditRadius
open scoped Classical

noncomputable def forced_inside {V : Type*} [DecidableEq V] (P : Finset V) (s t : ℕ) (D : Finset (Finset V)) :=
  (P.powersetCard s).filter fun A => A.powersetCard t ⊆ D

theorem nested_count_on {V : Type*} [DecidableEq V] (P : Finset V) (s t : ℕ) (ts : t≤ s) (D : Finset (Finset V)) (good : D⊆P.powersetCard t) :
    (forced_inside P s t D).card*(P.card).choose t ≤ D.card*(P.card).choose s := by
  classical
  let F := forced_inside P s t D
  let rel (A B : Finset V) := B⊆A
  have row (A : Finset V) (hA : A∈F) : (D.bipartiteAbove rel A).card=s.choose t := by
    obtain ⟨ha,inc⟩ := mem_filter.mp hA
    have eq : D.bipartiteAbove rel A=A.powersetCard t := by
      ext B
      rw [mem_bipartiteAbove, mem_powersetCard]
      exact ⟨fun ⟨h,i⟩ => ⟨i,(mem_powersetCard.mp (good h)).2⟩,fun ⟨i,h⟩ => ⟨inc (mem_powersetCard.mpr ⟨i,h⟩),i⟩⟩
    rw [eq,card_powersetCard,(mem_powersetCard.mp ha).2]
  have col (B : Finset V) (hb : B∈D) :
      (F.bipartiteBelow rel B).card≤(P.card-t).choose (s-t) := by
    have sz := (mem_powersetCard.mp (good hb)).2
    have count := card_filter_powersetCard_subset B P s (mem_powersetCard.mp (good hb)).1 (sz ▸ ts)
    have inc : F.bipartiteBelow rel B ⊆ (P.powersetCard s).filter (B⊆·) := by
      intro A h
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp a).1,b⟩
    simpa only [count,sz] using card_le_card inc
  have collect : F.card*s.choose t ≤ D.card*(P.card-t).choose (s-t) := calc
    _ = ∑ A∈F,(D.bipartiteAbove rel A).card := by rw [sum_congr rfl row,sum_const,smul_eq_mul]
    _ = ∑ B∈D,(F.bipartiteBelow rel B).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ ≤ _ := by simpa only [sum_const,smul_eq_mul] using sum_le_sum col
  have total := Nat.choose_mul (n:=P.card) (k:=s) ts
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos ts)
  calc
    (F.card*(P.card).choose t)*s.choose t = (F.card*s.choose t)*(P.card).choose t := by ring
    _ ≤ (D.card*(P.card-t).choose (s-t))*(P.card).choose t := Nat.mul_le_mul_right _ collect
    _ = D.card*((P.card).choose t*(P.card-t).choose (s-t)) := by ring
    _ = _ := by rw [←total];ring

noncomputable def forced_slices (n s t : ℕ) (D : Finset (Finset (Cube n))) := forced_inside univ s t D

theorem nested_count (n s t : ℕ) (ts : t≤ s) (D : Finset (Finset (Cube n))) (good : D⊆slice n t) :
    (forced_slices n s t D).card*(2^n).choose t ≤ D.card*(2^n).choose s := by
  have cnt := nested_count_on (univ : Finset (Cube n)) s t ts D good
  have size : (univ : Finset (Cube n)).card=2^n := by simp [Cube,Fintype.card_pi]
  simpa only [size,forced_slices] using cnt

theorem nested_fraction (n s t : ℕ) (ts : t≤ s) (sn : s≤2^n) (D : Finset (Finset (Cube n))) (good : D⊆slice n t) :
    ((forced_slices n s t D).card:ℝ)/((2^n).choose s:ℝ) ≤ (D.card:ℝ)/((2^n).choose t:ℝ) := by
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos sn) (by exact_mod_cast Nat.choose_pos (ts.trans sn))]
  exact_mod_cast nested_count n s t ts D good

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.forced_inside
#print axioms Green51HereditaryEditRadius.nested_count_on
#print axioms Green51HereditaryEditRadius.forced_slices
#print axioms Green51HereditaryEditRadius.nested_count
#print axioms Green51HereditaryEditRadius.nested_fraction

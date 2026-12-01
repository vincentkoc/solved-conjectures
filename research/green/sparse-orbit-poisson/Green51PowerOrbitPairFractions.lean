import Green51PowerOrbitTripleBound

/-! # Pair sums staying inside a translate of the power image -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerOrbitOptima
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem triple_indicator (D : Finset K) (a : K) :
    tripleCount D a=∑ x∈D,∑ y∈D,if x+y+a∈D then (1:ℤ) else 0 := by
  classical
  unfold tripleCount
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have eq (z : K) : (x+y+z+a=0) ↔ (x+y+a=z) := by
    rw [show x+y+z+a=(x+y+a)+z by ring,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self]
  simp_rw [eq]
  simp

theorem orbit_pair_fraction {j : ℕ} (pj : 0 < j) (a : K) :
    (tripleCount (orbit K j) a:ℝ)/((orbit K j).card:ℝ)^2 ≤
      ((orbit K j).card:ℝ)/Fintype.card K+Real.sqrt (Fintype.card K)/(orbit K j).card := by
  let h : ℝ := (orbit K j).card
  let q : ℝ := Fintype.card K
  let t : ℝ := tripleCount (orbit K j) a
  have hq : 0 < q := by
    dsimp only [q]
    exact_mod_cast Fintype.card_pos (α:=K)
  have mem : ((1:Kˣ):K)^j∈orbit K j := mem_image.mpr ⟨1,mem_univ _,rfl⟩
  have hh : 0 < h := by
    dsimp only [h]
    exact_mod_cast (card_pos.mpr ⟨_,mem⟩)
  have b : q*t≤h^3+Real.sqrt q*(h*q) := shifted_triple_bound pj a
  change t/h^2≤h/q+Real.sqrt q/h
  calc
    _ = q*t/(q*h^2) := by field_simp
    _ ≤ (h^3+Real.sqrt q*(h*q))/(q*h^2) :=
      div_le_div_of_nonneg_right b (by positivity)
    _ = _ := by field_simp <;> ring

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.triple_indicator
#print axioms Green51SparseOrbitCounts.orbit_pair_fraction

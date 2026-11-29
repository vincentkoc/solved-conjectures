import Green51AxisSeedDimensions

/-! # Rows attaining the second root-size bound at every sufficiently large admissible support size -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Finset Green51OneHoleRoots Green51ExceptionalRoots Green51BoundaryPairs Green51HyperplaneRoots Module
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem dyadic_attaining_count {n : ℕ} (hn : 8 ≤ n) (dim : finrank (ZMod 2) V=n+3) :
    ∃ s : ℕ, s^2 ≤ 576*2^n ∧ ∀ d : ℕ, s≤ d → 1< d →
      (2^n-s).choose (d-s) ≤ (attainingRows V d).card := by
  let i := (n-6)/2
  let j := n-6-i
  have hi : 6+i+j=n := by dsimp [i,j]; omega
  have range : i≤ j ∧ j≤ i+1 ∧ 0< j := by dsimp [i,j]; omega
  refine ⟨seedSize i j,by simpa only [hi] using seed_size_bound range.1 range.2.1,?_⟩
  intro d hd big
  simpa only [hi] using axes_dimension_count (V:=V) range.2.2 (show finrank (ZMod 2) V=(6+i+j)+3 by rwa [hi]) hd big

theorem guaranteed_rows {n d : ℕ} (hn : 8 ≤ n) (dim : finrank (ZMod 2) V=n+3)
    (room : d≤2^n) (threshold : 576*2^n ≤ d^2) :
    (attainingRows V d).Nonempty := by
  obtain ⟨s,bound,all⟩ := dyadic_attaining_count hn dim
  have sd : s≤ d := by
    by_contra! h
    nlinarith [Nat.mul_self_lt_mul_self h]
  have p := pow_pos (by decide : 0<(2:ℕ)) n
  have big : 1< d := by
    by_contra! nd
    interval_cases d <;> norm_num at threshold <;> omega
  exact card_pos.mp ((Nat.choose_pos (Nat.sub_le_sub_right room s)).trans_le (all d sd big))

theorem all_large_slices {n k : ℕ} (hn : 8 ≤ n) (dim : finrank (ZMod 2) V=n+3)
    (div : 4∣k) (upper : k ≤ 4*2^n) (threshold : 1152*(8*2^n) ≤ k^2) :
    ∃ (B : Finset V) (u : V) (A : Finset (ZMod 2×V)), B.card=k ∧ u≠0 ∧ B+B=univ.erase u ∧
      A+A=modified B ∧ A.card=k/4+4 ∧ (slab {0} B).card=k+1 ∧ A.card< k+1 := by
  obtain ⟨d,rfl⟩ := div
  have dd : 576*2^n≤ d^2 := by nlinarith
  have room : d≤2^n := by omega
  obtain ⟨B,hB⟩ := guaranteed_rows hn dim room dd
  obtain ⟨irr,A,root,ac⟩ := mem_filter.mp hB
  obtain ⟨one,_⟩ := mem_filter.mp irr
  have p := pow_pos (by decide : 0<(2:ℕ)) n
  have big : 1< d := by
    by_contra! nd
    interval_cases d <;> norm_num at dd <;> omega
  have vsize : Fintype.card V=2^(n+3) := by rw [Module.card_eq_pow_finrank (K:=ZMod 2),dim,ZMod.card]
  have vbig : 1 < Fintype.card V := by rw [vsize,pow_add]; norm_num; omega
  obtain ⟨sz,u,nz,hole⟩ := unique_rows_data (by omega : 0<4*d) vbig B one
  refine ⟨B,u,A,sz,nz,hole,root,by omega,?_,by omega⟩
  rw [singleton_root_size,sz]

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.dyadic_attaining_count
#print axioms Green51SparseRootExamples.guaranteed_rows
#print axioms Green51SparseRootExamples.all_large_slices

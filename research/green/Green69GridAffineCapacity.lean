import Mathlib

/-! A real affine subspace of dimension t contains at most m^t points of an m-ary grid. -/
namespace Green69GridAffineCapacity
open Finset Module

abbrev Grid (m r : ℕ) := Fin r → Fin m
abbrev Space (r : ℕ) := Option (Fin r) → ℝ

def lift {m r : ℕ} (x : Grid m r) : Space r
  | none => 1
  | some i => (x i : ℕ)

theorem lift_injective {m r : ℕ} : Function.Injective (lift : Grid m r → Space r) := by
  intro x y eqn
  funext i
  apply Fin.ext
  exact_mod_cast (show ((x i:ℕ):ℝ)=(y i:ℕ) from congrFun eqn (some i))

theorem differences_bound {m r : ℕ} (hm : 0 < m) (d : ℕ) (W : Submodule ℝ (Space r))
    (dim : finrank ℝ W ≤ d) (S : Finset (Grid m r))
    (inside : ∀ x ∈ S, ∀ y ∈ S, lift x-lift y ∈ W) : S.card ≤ m^d := by
  classical
  induction d generalizing W S with
  | zero =>
    have zero : W=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    simp only [pow_zero]
    apply card_le_one.mpr
    intro x hx y hy
    apply lift_injective
    exact sub_eq_zero.mp (show lift x-lift y ∈ (⊥ : Submodule ℝ (Space r)) from zero ▸ inside x hx y hy)
  | succ d ih =>
    by_cases small : S.card ≤ 1
    · exact small.trans (Nat.one_le_pow _ _ hm)
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨i,diff⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using ne
    let coord : Space r →ₗ[ℝ] ℝ := LinearMap.proj (some i)
    let V := W ⊓ coord.ker
    have drop : V < W := inf_lt_left.mpr fun h => by
      have zero := LinearMap.mem_ker.mp (h (inside x hx y hy))
      change ((x i:ℕ):ℝ) - ((y i:ℕ):ℝ)=0 at zero
      apply diff
      apply Fin.ext
      exact_mod_cast sub_eq_zero.mp zero
    have rank : finrank ℝ V ≤ d := by have := Submodule.finrank_lt_finrank_of_lt drop;omega
    let T (a : Fin m) := S.filter fun x => x i=a
    have fiber (a : Fin m) : (T a).card ≤ m^d := by
      apply ih V rank _
      intro u hu v hv
      obtain ⟨us,ui⟩ := mem_filter.mp hu
      obtain ⟨vs,vi⟩ := mem_filter.mp hv
      refine ⟨inside u us v vs,LinearMap.mem_ker.mpr ?_⟩
      change ((u i:ℕ):ℝ)-((v i:ℕ):ℝ)=0
      rw [ui,vi,sub_self]
    have count : S.card=∑ a : Fin m, (T a).card :=
      card_eq_sum_card_fiberwise (f:=fun x : Grid m r => x i) (fun _ _ => mem_univ _)
    rw [count]
    exact (sum_le_sum (fun a _ => fiber a)).trans_eq (by simp [pow_succ,Nat.mul_comm])

theorem homogeneous_bound {m r t : ℕ} (hm : 0 < m) (W : Submodule ℝ (Space r))
    (dim : finrank ℝ W ≤ t+1) (S : Finset (Grid m r)) (h : ∀ x ∈ S, lift x ∈ W) :
    S.card ≤ m^t := by
  classical
  by_cases empty : S=∅
  · simp [empty]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  let coord : Space r →ₗ[ℝ] ℝ := LinearMap.proj none
  let V := W ⊓ coord.ker
  have drop : V < W := inf_lt_left.mpr fun sub => by
    have bad : (1:ℝ)=0 := LinearMap.mem_ker.mp (sub (h x hx))
    exact one_ne_zero bad
  have rank := Submodule.finrank_lt_finrank_of_lt drop
  apply differences_bound hm t V (by omega)
  intro x hx y hy
  exact ⟨W.sub_mem (h x hx) (h y hy), LinearMap.mem_ker.mpr (sub_self (1:ℝ))⟩

#print axioms Green69GridAffineCapacity.Grid
#print axioms Green69GridAffineCapacity.Space
#print axioms Green69GridAffineCapacity.lift
#print axioms Green69GridAffineCapacity.lift_injective
#print axioms Green69GridAffineCapacity.differences_bound
#print axioms Green69GridAffineCapacity.homogeneous_bound
end Green69GridAffineCapacity

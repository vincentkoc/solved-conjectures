import Mathlib

/-! The mask product of a direct cyclic tiling. Integer representatives of
a sum cross the modulus at most once. -/
namespace Green33CyclicTileParity
open Finset Polynomial

noncomputable def tileMask {N : ℕ} [NeZero N] (A : Finset (ZMod N)) : ℤ[X] :=
  ∑ a : A, X ^ a.val.val

private theorem cycle_sum (N : ℕ) [NeZero N] :
    (∑ z : ZMod N,(X:ℤ[X])^z.val)=∑ i ∈ range N, X^i := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => exact Fin.sum_univ_eq_sum_range (fun i => (X:ℤ[X])^i) (k+1)

private theorem wrap_sum {N : ℕ} [NeZero N] (f : ZMod N → ℕ)
    (reduce : ∀ z, f z % N=z.val) (bound : ∀ z, f z<N+N) :
    ∃ W : ℤ[X], (∑ z,X^f z)=(∑ i ∈ range N,(X:ℤ[X])^i)*W ∧ W.eval 1=1 := by
  classical
  let carry (z : ZMod N) : ℤ[X] := if f z < N then 0 else X^z.val
  have split (z : ZMod N) : (X:ℤ[X])^f z = X^z.val+(X^N-1)*carry z := by
    by_cases h : f z < N
    · have h0 := reduce z
      rw [Nat.mod_eq_of_lt h] at h0
      simp only [carry,if_pos h,mul_zero,add_zero,h0]
    have zval := reduce z
    rw [Nat.mod_eq_sub_mod (by omega : N ≤ f z), Nat.mod_eq_of_lt (by have := bound z;omega)] at zval
    have eq : f z=N+z.val := by omega
    rw [eq,pow_add]
    simp only [carry,if_neg h]
    ring
  let J : ℤ[X] := ∑ i ∈ range N, X^i
  have geo : (X:ℤ[X])^N-1=J*(X-1) := (geom_sum_mul X N).symm
  refine ⟨1+(X-1)*(∑ z,carry z),?_,by simp⟩
  calc
    (∑ z,(X:ℤ[X])^f z) = ∑ z : ZMod N, ((X:ℤ[X])^z.val+(X^N-1)*carry z) :=
      sum_congr rfl (fun z _ => split z)
    _ = J+(X^N-1)*∑ z,carry z := by rw [sum_add_distrib,← mul_sum,cycle_sum]
    _ = _ := by rw [geo];ring

private theorem mask_sum_entries {N : ℕ} [NeZero N] (A B : Finset (ZMod N)) :
    tileMask A*tileMask B = ∑ v : A × B, (X:ℤ[X])^(v.1.val.val+v.2.val.val) := by
  rw [Fintype.sum_prod_type]
  unfold tileMask
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  exact (pow_add (X:ℤ[X]) _ _).symm

theorem mask_product {N : ℕ} [NeZero N] (A B : Finset (ZMod N))
    (tile : Function.Bijective (fun v : A × B => (v.1:ZMod N)+(v.2:ZMod N))) :
    ∃ W : ℤ[X], tileMask A*tileMask B=(∑ i ∈ range N,(X:ℤ[X])^i)*W ∧ W.eval 1=1 := by
  classical
  let e : A × B ≃ ZMod N := Equiv.ofBijective (fun v => (v.1:ZMod N)+(v.2:ZMod N)) tile
  let f (v : A × B) := v.1.val.val+v.2.val.val
  have reduce (z : ZMod N) : f (e.symm z) % N = z.val := by
    have h := congrArg ZMod.val (e.apply_symm_apply z)
    simpa only [e,Equiv.ofBijective_apply,ZMod.val_add,f] using h
  have bound (z : ZMod N) : f (e.symm z) < N+N :=
    Nat.add_lt_add (ZMod.val_lt _) (ZMod.val_lt _)
  obtain ⟨W,eq,one⟩ := wrap_sum (fun z=>f (e.symm z)) reduce bound
  refine ⟨W,?_,one⟩
  calc
    tileMask A*tileMask B = ∑ v : A × B, (X:ℤ[X])^f v := mask_sum_entries A B
    _ = ∑ z : ZMod N,(X:ℤ[X])^f (e.symm z) :=
      (e.symm.sum_comp (fun v : A × B => (X:ℤ[X])^f v)).symm
    _ = _ := eq

#print axioms mask_product
end Green33CyclicTileParity

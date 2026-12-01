import CunninghamJonesAffineOrbitMarks
import CunninghamJonesDyadicOrbitWeight

/-! Summing disjoint pieces of multiplier orbits at arbitrary marked positions. -/
namespace CunninghamChain.CyclicJones
open Finset Function

theorem orbit_mark_budget {N : ℕ} [NeZero N] {I : Type*} [Fintype I]
    (z : I → ℤ) (inj : Injective z) (width : ∀ i j, z i-z j<960)
    (π : ZMod N →+* ZMod 61440) (t a : ZMod N) (ht : π t=961)
    (c : ℤ) (ha : π a=960*(c:ZMod 61440))
    (w : ZMod N → ℤ) (nn : ∀ x, 0≤w x) (inv : ∀ i, w (t*i-a)=w i) :
    ∑ i, (copies c (z i):ℤ)*w (z i:ZMod N) ≤ ∑ i,w i := by
  classical
  let f (i : ZMod N) := t*i-a
  let P := (i : I) × Fin (copies c (z i))
  let F (p : P) : ZMod N := f^[p.2.val] (z p.1:ZMod N)
  have embed : Injective F := by
    rintro ⟨i,k⟩ ⟨j,l⟩ eq
    have reduce := congrArg π eq
    change π (f^[k.val] _) = π (f^[l.val] _) at reduce
    simp only [f,marked_iterates π t a ht ha,map_intCast] at reduce
    obtain ⟨ij,kl⟩ := address_injective (by have := width j i;omega) (width i j) k.isLt l.isLt reduce
    obtain rfl := inj ij
    obtain rfl := Fin.ext kl
    rfl
  have same (p : P) : w (F p)=w (z p.1:ZMod N) := by
    have iter (k : ℕ) (x : ZMod N) : w (f^[k] x)=w x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply',show ∀ y,w (f y)=w y from inv,ih]
    exact iter _ _
  calc
    ∑ i, (copies c (z i):ℤ)*w (z i:ZMod N) = ∑ p : P,w (z p.1:ZMod N) := by
      simp [P,Fintype.sum_sigma]
    _ = ∑ p : P,w (F p) := sum_congr rfl fun p _ => (same p).symm
    _ = ∑ x ∈ univ.image F,w x := (sum_image fun _ _ _ _ h => embed h).symm
    _ ≤ ∑ i,w i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)

theorem two_sides_budget {N : ℕ} [NeZero N] (n : ℕ) (hn : 2*n≤960)
    (π : ZMod N →+* ZMod 61440) (t a : ZMod N) (ht : π t=961)
    (c : ℤ) (ha : π a=960*(c:ZMod 61440))
    (w : ZMod N → ℤ) (nn : ∀ x, 0≤w x) (inv : ∀ i, w (t*i-a)=w i) :
    ∑ k ∈ range n, ((copies (c%4) k:ℤ)*w (k:ZMod N)+
      (copies (c%4) (-1-(k:ℤ)):ℤ)*w (-1-(k:ZMod N))) ≤ ∑ i,w i := by
  let z : Fin n ⊕ Fin n → ℤ := Sum.elim (fun k => (k.val:ℤ)) (fun k => -1-(k.val:ℤ))
  have inj : Injective z := by
    rintro (i|i) (j|j) eq <;> simp [z] at eq ⊢ <;> omega
  have width (i j) : z i-z j<960 := by
    rcases i with i|i <;> rcases j with j|j <;> simp [z] <;> omega
  have h := orbit_mark_budget z inj width π t a ht c ha w nn inv
  simp only [Fintype.sum_sum_type,z,Sum.elim_inl,Sum.elim_inr,Int.cast_natCast,Int.cast_sub,
    Int.cast_neg,Int.cast_one] at h
  simp only [Finset.sum_add_distrib,copies_mod]
  rw [←Fin.sum_univ_eq_sum_range (fun k : ℕ => (copies c k:ℤ)*w (k:ZMod N)),
    ←Fin.sum_univ_eq_sum_range (fun k : ℕ => (copies c (-1-(k:ℤ)):ℤ)*w (-1-(k:ZMod N)))]
  exact h

#print axioms orbit_mark_budget
#print axioms two_sides_budget
end CunninghamChain.CyclicJones

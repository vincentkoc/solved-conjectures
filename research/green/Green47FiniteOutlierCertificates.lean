import Mathlib

/-! Every fixed finite set of signed integer labels stays distinct modulo all
sufficiently large moduli. Uniform finite-subset bounds imply finiteness. -/

namespace Green47FiniteOutlierCertificates

open Finset Filter

theorem injective_eventually (B : Finset ℤ) :
    ∀ᶠ p : ℕ in atTop, Set.InjOn (fun a : ℤ => (a:ZMod p)) (B:Set ℤ) := by
  apply (B.eventually_all.mpr (fun a _ => B.eventually_all.mpr (fun b _ => ?_))).mono
    (fun p h a ha b hb => h a ha b hb)
  filter_upwards [eventually_gt_atTop (b-a).natAbs] with p large
  intro eq
  by_contra neq
  have div := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp eq)
  rw [Int.natAbs_natCast] at div
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm neq))) large div

theorem finite_bound {α : Type*} (S : Set α) (h : ℕ)
    (bound : ∀ D : Finset α, (D:Set α) ⊆ S → D.card ≤ h) : S.Finite ∧ S.ncard ≤ h := by
  classical
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨T,sub,ht,size⟩ := (Set.not_finite.mp inf).exists_subset_ncard_eq (h+1)
    have cap := bound ht.toFinset (by simpa using sub)
    rw [←Set.ncard_eq_toFinset_card T ht,size] at cap
    omega
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  apply bound
  simp

end Green47FiniteOutlierCertificates

#print axioms Green47FiniteOutlierCertificates.injective_eventually
#print axioms Green47FiniteOutlierCertificates.finite_bound

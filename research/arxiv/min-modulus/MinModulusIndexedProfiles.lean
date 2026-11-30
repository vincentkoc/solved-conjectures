import FormalConjectures.Arxiv.«2607.08366».MinModulus

/-! # Indexed multiplicity profiles for the canonical modular validity predicate -/

open Finset Function
namespace Arxiv.«2607.08366».RandomValidity

def indexedValid {n p : ℕ} (x : Fin n → ZMod p) : Prop :=
  ∀ m : Fin n → ℕ, ∑ i, m i = n → ∑ i, (m i:ZMod p)*x i = ∑ i, x i → ∀ i, m i=1

theorem indexed_iff {n p : ℕ} (x : Fin n ↪ ZMod p) :
    IsValidMod (univ.map x) ↔ indexedValid x := by
  constructor
  · intro h m hsum heq i
    let M := Function.extend x m (fun _ => 0)
    have hm (j : Fin n) : M (x j)=m j := x.injective.extend_apply _ _ _
    apply (hm i) ▸ h M ?_ ?_ (x i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    · simpa [hm] using hsum
    · simpa [hm] using heq
  · intro h M hsum heq a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact h (fun j => M (x j)) (by simpa using hsum) (by simpa using heq) i

theorem invalid_of_profile {n p : ℕ} {x : Fin n → ZMod p} {m : Fin n → ℕ}
    (hs : ∑ i, m i = n) (bad : ∃ i, m i ≠ 1)
    (rel : ∑ i, ((m i:ZMod p)-1)*x i=0) : ¬indexedValid x := by
  intro valid
  obtain ⟨i,hi⟩ := bad
  apply hi (valid m hs ?_ i)
  simpa only [sub_mul,one_mul,sum_sub_distrib,sub_eq_zero] using rel

theorem original_type : (type_of% Arxiv.«2607.08366».min_modulus) ↔
    ∀ n N : ℕ, 2 ≤ n → 0 < N → N < minModulus n →
      ∀ A : Finset (ZMod N), A.card=n → ¬IsValidMod A := Iff.rfl

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.indexed_iff
#print axioms Arxiv.«2607.08366».RandomValidity.invalid_of_profile
#print axioms Arxiv.«2607.08366».RandomValidity.original_type

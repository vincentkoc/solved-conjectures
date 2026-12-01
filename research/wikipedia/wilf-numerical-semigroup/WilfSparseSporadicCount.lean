import FormalConjectures.Wikipedia.WilfNumericalSemigroupConjecture

/-! Counting nonmultiples below the conductor and locating the first such element. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open Finset AddSubmonoid
open scoped Classical

noncomputable def off (S : AddSubmonoid ℕ) (m : ℕ) : Finset ℕ := by
  classical exact (range (conductor S)).filter fun x => x∈S ∧ ¬m∣x

theorem mem_off {S : AddSubmonoid ℕ} {m x : ℕ} :
    x∈off S m ↔ x<conductor S ∧ x∈S ∧ ¬m∣x := by classical simp [off]

theorem multiple_mem {S : AddSubmonoid ℕ} {m : ℕ} (hm : m∈S) (k : ℕ) : m*k∈S := by
  simpa [nsmul_eq_mul,mul_comm] using S.nsmul_mem hm k

theorem multiples_below {S : AddSubmonoid ℕ} {m K s : ℕ} (hm : m∈S) (hs : s < m)
    (hc : conductor S=m*K+s+1) :
    ((range (conductor S)).filter fun x => x∈S ∧ m∣x)=(range (K+1)).image (fun k => m*k) := by
  classical
  ext x
  simp only [mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨hx,_,k,rfl⟩
    refine ⟨k,?_,rfl⟩
    by_contra! hk
    have h := Nat.mul_le_mul_left m hk
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  · rintro ⟨k,hk,rfl⟩
    exact ⟨by have := Nat.mul_le_mul_left m (show k≤K by omega); omega,multiple_mem hm k,⟨k,rfl⟩⟩

theorem sporadic_formula {S : AddSubmonoid ℕ} {m K s : ℕ} (hm : m∈S) (hs : s < m)
    (hc : conductor S=m*K+s+1) : sporadicCount S=K+1+(off S m).card := by
  classical
  let A := (range (conductor S)).filter (fun x => x∈S ∧ m∣x)
  have hu : (range (conductor S)).filter (fun x => x∈S)=A ∪ off S m := by
    ext x
    simp only [A,off,mem_union,mem_filter]
    tauto
  have hd : Disjoint A (off S m) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_off.mp hy).2.2 (mem_filter.mp hx).2.2
  have hA : A.card=K+1 := by
    dsimp [A]
    rw [multiples_below hm hs hc,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h),card_range]
  unfold sporadicCount
  rw [hu,card_union_of_disjoint hd,hA]

theorem first_off_bound {S : AddSubmonoid ℕ} {m x : ℕ} (hm : m∈S) (hpos : 0 < m)
    (hx : x∈S) (hmod : ¬m∣x) : conductor S ≤ x+m*(off S m).card := by
  classical
  let t := (off S m).card
  by_contra! hn
  have inc : (range (t+1)).image (fun k => x+m*k) ⊆ off S m := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have hle := Nat.mul_le_mul_left m (show k≤t by simpa using mem_range.mp hk)
    apply mem_off.mpr
    refine ⟨by dsimp [t] at hle; omega,S.add_mem hx (multiple_mem hm k),?_⟩
    intro h
    exact hmod ((Nat.dvd_add_iff_left (show m∣m*k from ⟨k,rfl⟩)).mpr h)
  have hc := card_le_card inc
  rw [card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel h)),card_range] at hc
  omega

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.sporadic_formula
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.first_off_bound

end WilfNumericalSemigroupConjecture.SparseDefect

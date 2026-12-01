import AgrawalReciprocalBlocks
import Mathlib.Data.ZMod.Basic

open Finset
namespace AgrawalConjecture.HarmonicPeriods

variable {p : ℕ} [Fact p.Prime]

private theorem cast_ne {n : ℕ} (h : 0 < n) (lt : n < p) : (n : ZMod p) ≠ 0 := by
  intro eq
  have := congrArg ZMod.val eq
  simp [ZMod.val_natCast_of_lt lt,h.ne'] at this

private theorem interval_bound {r a b k : ℕ} (hb : b < p) (hk : 0 < k) (hkp : k < p)
    (valid : ∀ j ∈ Ioc a b, ∀ i < k, 0 < j+i*r ∧ j+i*r < p)
    (zero : ∀ j ∈ Ioc a b, ∑ i ∈ range k, ((j+i*r : ℕ) : ZMod p)⁻¹ = 0) :
    b-a ≤ k-1 := by
  classical
  let f : ℕ → ZMod p := Nat.cast
  have inj : Set.InjOn f (Ioc a b : Finset ℕ) := by
    intro x hx y hy eq
    have hxy := congrArg ZMod.val eq
    simpa [f, ZMod.val_natCast_of_lt ((mem_Ioc.mp hx).2.trans_lt hb),
      ZMod.val_natCast_of_lt ((mem_Ioc.mp hy).2.trans_lt hb)] using hxy
  have cnt := zero_blocks_bound (r : ZMod p) ((Ioc a b).image f) (cast_ne hk hkp)
  rw [card_image_of_injOn inj,Nat.card_Ioc] at cnt
  apply cnt
  · intro x hx i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    simpa [f] using cast_ne (p := p) (valid j hj i hi).1 (valid j hj i hi).2
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    simpa [f] using zero j hj

/-- The short and long residue columns each obey their own degree bound. -/
theorem row_lengths {r k t : ℕ} (hr : 2 ≤ r) (small : r < p) (ht : t < r)
    (divide : p-1 = k*r+t)
    (zero : ∀ j, 0 < j → j ≤ r →
      ∑ i ∈ range (if j ≤ t then k+1 else k), ((j+i*r : ℕ) : ZMod p)⁻¹ = 0) :
    t ≤ k ∧ r-t ≤ k-1 := by
  have pp := (Fact.out : p.Prime).two_le
  have hk : 0 < k := by by_contra! h; simp [show k=0 by omega] at divide; omega
  have twice : 2*k ≤ k*r := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hr
  have hk' : k+1 < p := by omega
  constructor
  · simpa using interval_bound (p := p) (r := r) (a := 0) (b := t) (k := k+1)
      (by omega) (by omega) hk' (by
        intro j hj i hi
        obtain ⟨lo,le⟩ := mem_Ioc.mp hj
        have := Nat.mul_le_mul_right r (show i ≤ k by omega)
        constructor <;> omega) (by
        intro j hj
        obtain ⟨lo,le⟩ := mem_Ioc.mp hj
        simpa [le] using zero j lo (by omega))
  · apply interval_bound (p := p) (r := r) small hk (by omega)
    · intro j hj i hi
      obtain ⟨lo,le⟩ := mem_Ioc.mp hj
      have hm := Nat.mul_le_mul_right r (show i+1 ≤ k by omega)
      rw [Nat.add_mul,one_mul] at hm
      constructor <;> omega
    · intro j hj
      obtain ⟨lo,le⟩ := mem_Ioc.mp hj
      simpa [not_le.mpr lo] using zero j (by omega) le

theorem quadratic_period_bound {r k t : ℕ} (hr : 2 ≤ r) (small : r < p) (ht : t < r)
    (divide : p-1 = k*r+t)
    (zero : ∀ j, 0 < j → j ≤ r →
      ∑ i ∈ range (if j ≤ t then k+1 else k), ((j+i*r : ℕ) : ZMod p)⁻¹ = 0) :
    r*(r+1) ≤ 2*(p-1) := by
  obtain ⟨a,b⟩ := row_lengths hr small ht divide zero
  have hk : k ≠ 0 := by rintro rfl; simp at divide; omega
  have c : r+1 ≤ 2*k := by omega
  have m := Nat.mul_le_mul_left r c
  nlinarith

#print axioms AgrawalConjecture.HarmonicPeriods.row_lengths
#print axioms AgrawalConjecture.HarmonicPeriods.quadratic_period_bound
end AgrawalConjecture.HarmonicPeriods

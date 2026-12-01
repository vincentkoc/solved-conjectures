import Mathlib

/-! Directed square differences in the dyadic residue ring. The carrier of an
admissible set uses least natural representatives. -/

open Finset

namespace Green65DyadicFreedom

def Hit (n x y : ℕ) : Prop := ∃ z : ZMod (2^n), (y : ZMod (2^n))+z^2=x

instance (n x y : ℕ) : Decidable (Hit n x y) := by unfold Hit; infer_instance

def Free (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Hit n x y

instance (n : ℕ) (A : Finset ℕ) : Decidable (Free n A) := by unfold Free; infer_instance

theorem hit_iff_dvd (n x y : ℕ) : Hit n x y ↔
    ∃ z : ℤ, (2:ℤ)^n ∣ (x:ℤ)-y-z^2 := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨(w.val:ℤ),?_⟩
    have eq : (((y:ℤ)+(w.val:ℤ)^2 : ℤ) : ZMod (2^n))=((x:ℤ):ZMod (2^n)) := by
      simpa only [Int.cast_add,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val] using hw
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 eq
    simpa only [Nat.cast_pow,Nat.cast_ofNat,sub_add_eq_sub_sub] using h
  · rintro ⟨z,hz⟩
    refine ⟨(z:ZMod (2^n)),?_⟩
    have eq := (ZMod.intCast_eq_intCast_iff_dvd_sub ((y:ℤ)+z^2) x (2^n)).2
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat,sub_add_eq_sub_sub] using hz)
    simpa only [Int.cast_add,Int.cast_pow,Int.cast_natCast] using eq

theorem hit_reduce (m n x y : ℕ) (hm : m ≤ n) (h : Hit n x y) : Hit m x y := by
  obtain ⟨z,hz⟩ := (hit_iff_dvd ..).1 h
  exact (hit_iff_dvd ..).2 ⟨z,(pow_dvd_pow 2 hm).trans hz⟩

theorem hit_mod (n x y : ℕ) : Hit n (x%(2^n)) (y%(2^n)) ↔ Hit n x y := by
  simp only [Hit,ZMod.natCast_mod]

structure Extremal (n c : ℕ) : Prop where
  upper : ∀ A ⊆ range (2^n), Free n A → A.card ≤ c
  attained : ∃ A ⊆ range (2^n), Free n A ∧ A.card = c

end Green65DyadicFreedom

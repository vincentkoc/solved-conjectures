import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Explicit binary factors for gap-length tests in fields of orders
sixteen and thirty-two. The quotients certify both divisibilities. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section

def binaryCertificate (d j : ℕ) : Prop :=
  ∃ P : (ZMod 2)[X], 0 < P.natDegree ∧
    P ∣ X ^ (2 ^ d) - X ∧ P ∣ X * (X * (X + 1)) ^ j - 1

theorem binary_certificate_4_8 : binaryCertificate 4 8 := by
  refine ⟨X ^ 4 + X ^ 3 + 1, ?_, ⟨X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 5 + X ^ 4 + X, ?_⟩,
    ⟨X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + 1, ?_⟩⟩
  · calc
      0 < 4 := by decide
      _ = _ := by symm; compute_degree!
  · ring_nf
    reduce_mod_char
  · ring_nf
    reduce_mod_char

theorem binary_certificate_4_6 : binaryCertificate 4 6 := by
  refine ⟨X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_, ⟨X ^ 12 + X ^ 11 + X ^ 7 + X ^ 6 + X ^ 2 + X, ?_⟩,
    ⟨X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X + 1, ?_⟩⟩
  · calc
      0 < 4 := by decide
      _ = _ := by symm; compute_degree!
  · ring_nf
    reduce_mod_char
  · ring_nf
    reduce_mod_char

theorem binary_certificate_5_17 : binaryCertificate 5 17 := by
  refine ⟨X ^ 5 + X ^ 4 + X ^ 2 + X + 1, ?_, ⟨X ^ 27 + X ^ 26 + X ^ 25 + X ^ 22 + X ^ 21 + X ^ 19 + X ^ 18 + X ^ 17 + X ^ 16 + X ^ 15 +
      X ^ 13 + X ^ 9 + X ^ 6 + X ^ 4 + X ^ 2 + X, ?_⟩,
    ⟨X ^ 30 + X ^ 27 + X ^ 25 + X ^ 23 + X ^ 22 + X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 12 +
      X ^ 8 + X ^ 5 + X ^ 3 + X + 1, ?_⟩⟩
  · calc
      0 < 5 := by decide
      _ = _ := by symm; compute_degree!
  · ring_nf
    reduce_mod_char
  · ring_nf
    reduce_mod_char

theorem binary_certificate_5_2 : binaryCertificate 5 2 := by
  refine ⟨X ^ 5 + X ^ 3 + 1, ?_, ⟨X ^ 27 + X ^ 25 + X ^ 23 + X ^ 22 + X ^ 21 + X ^ 19 + X ^ 18 + X ^ 14 + X ^ 13 + X ^ 12 +
      X ^ 11 + X ^ 10 + X ^ 7 + X ^ 6 + X ^ 4 + X, ?_⟩,
    ⟨1, ?_⟩⟩
  · calc
      0 < 5 := by decide
      _ = _ := by symm; compute_degree!
  · ring_nf
    reduce_mod_char
  · ring_nf
    reduce_mod_char

theorem binary_certificate_5_19 : binaryCertificate 5 19 := by
  refine ⟨X ^ 5 + X ^ 3 + X ^ 2 + X + 1, ?_, ⟨X ^ 27 + X ^ 25 + X ^ 24 + X ^ 22 + X ^ 20 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 12 + X ^ 11 +
      X ^ 10 + X ^ 9 + X ^ 8 + X ^ 5 + X ^ 2 + X, ?_⟩,
    ⟨X ^ 34 + X ^ 33 + X ^ 31 + X ^ 29 + X ^ 25 + X ^ 24 + X ^ 23 + X ^ 21 + X ^ 20 + X ^ 19 +
      X ^ 15 + X ^ 14 + X ^ 13 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 4 + X +
      1, ?_⟩⟩
  · calc
      0 < 5 := by decide
      _ = _ := by symm; compute_degree!
  · ring_nf
    reduce_mod_char
  · ring_nf
    reduce_mod_char

theorem binary_certificate_5_11 : binaryCertificate 5 11 := by
  refine ⟨X ^ 5 + X ^ 4 + X ^ 3 + X + 1, ?_, ⟨X ^ 27 + X ^ 26 + X ^ 24 + X ^ 22 + X ^ 19 + X ^ 15 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 +
      X ^ 9 + X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + X, ?_⟩,
    ⟨X ^ 18 + X ^ 15 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 2 + X + 1, ?_⟩⟩
  · calc
      0 < 5 := by decide
      _ = _ := by symm; compute_degree!
  · ring_nf
    reduce_mod_char
  · ring_nf
    reduce_mod_char

theorem binary_certificate_5_28 : binaryCertificate 5 28 := by
  refine ⟨X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1, ?_, ⟨X ^ 27 + X ^ 26 + X ^ 23 + X ^ 20 + X ^ 19 + X ^ 18 + X ^ 17 + X ^ 16 + X ^ 14 + X ^ 13 +
      X ^ 12 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + X, ?_⟩,
    ⟨X ^ 52 + X ^ 51 + X ^ 47 + X ^ 45 + X ^ 44 + X ^ 42 + X ^ 40 + X ^ 39 + X ^ 37 + X ^ 36 +
      X ^ 35 + X ^ 32 + X ^ 29 + X ^ 26 + X ^ 25 + X ^ 22 + X ^ 19 + X ^ 18 + X ^ 17 +
      X ^ 16 + X ^ 15 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + 1, ?_⟩⟩
  · calc
      0 < 5 := by decide
      _ = _ := by symm; compute_degree!
  · ring_nf
    reduce_mod_char
  · ring_nf
    reduce_mod_char

theorem binary_certificate_5_13 : binaryCertificate 5 13 := by
  refine ⟨X ^ 5 + X ^ 2 + 1, ?_, ⟨X ^ 27 + X ^ 24 + X ^ 22 + X ^ 21 + X ^ 18 + X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 10 +
      X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 3 + X, ?_⟩,
    ⟨X ^ 22 + X ^ 21 + X ^ 19 + X ^ 13 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 +
      1, ?_⟩⟩
  · calc
      0 < 5 := by decide
      _ = _ := by symm; compute_degree!
  · ring_nf
    reduce_mod_char
  · ring_nf
    reduce_mod_char

#print axioms binaryCertificate
#print axioms binary_certificate_4_8
#print axioms binary_certificate_4_6
#print axioms binary_certificate_5_17
#print axioms binary_certificate_5_2
#print axioms binary_certificate_5_19
#print axioms binary_certificate_5_11
#print axioms binary_certificate_5_28
#print axioms binary_certificate_5_13
end
end Erdos478.PrimeLengthSieve
